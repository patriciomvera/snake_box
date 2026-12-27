import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s27588 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035951066443415563) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 1103492968776024076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5570600981) (lf 8781388857392947822624) (lf 5570600981) (lf 5570600981)) (lf 2105599)) (node (node (lf 774698310208405636) (lf 9371972893730832941080) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468655) (lf 1103503965503078436) (lf 16040468655) (lf 16040468655)) (node (lf 12913288357932668928030) (lf 7305793449980110340134) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3326247)) (node (node (lf 1252017190694215698) (lf 1144008871808401452) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 140200686117023) (lf 1103503967784779846) (lf 140200686117023) (lf 140200686117023)) (node (lf 1603336999258325028) (lf 8191327254005001420868) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3514795)) (node (node (lf 4228128799) (lf 9371981922920320254016) (lf 4228128799) (lf 4228128799)) (node (lf 5436416069) (lf 7969714097152671875092) (lf 5436416069) (lf 5436416069)) (lf 17114718383) (lf 1116976279532273688))) (node (node (node (lf 1204359) (lf 1144050653250650123) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 1103469879702585366) (lf 3288670245) (lf 3288670245)) (node (lf 14966907031) (lf 8191327234213792120864) (lf 14966907031) (lf 14966907031)) (lf 3416479)) (node (node (lf 1695883) (lf 125351036878888) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 101166479269930) (lf 11879702701) (lf 11879702701)) (node (lf 53332690018385) (lf 7674737340853250474026) (lf 53332690018385) (lf 53332690018385)) (lf 3424565)) (node (node (lf 2214797333) (lf 9372062976718496792620) (lf 2214797333) (lf 2214797333)) (node (lf 141300197744801) (lf 6124985642184786214924) (lf 141300197744801) (lf 141300197744801)) (lf 15503777959) (lf 3162479)) (node (node (lf 14966579351) (lf 1144039658134208584) (lf 14966579351) (lf 14966579351)) (node (lf 5436432397) (lf 8191237155624174780436) (lf 5436432397) (lf 5436432397)) (lf 974899) (lf 139646432772107))) (node (node (node (lf 2483134469) (lf 9371720692151699734552) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 1103512760656707606) (lf 26941055131685) (lf 26941055131685)) (node (lf 16711950553) (lf 936849888569327652) (lf 16711950553) (lf 16711950553)) (lf 3211535)) (node (node (lf 3288604689) (lf 1035947767908483112) (lf 3288604689) (lf 3288604689)) (node (lf 12416508055) (lf 1103500667773452336) (lf 12416508055) (lf 12416508055)) (node (lf 141302345490593) (lf 8781623053369664536624) (lf 141302345490593) (lf 141302345490593)) (lf 3227975)) (node (node (lf 972865490711134356) (lf 1144034160575987764) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 13624729795) (lf 7231844329804901122060) (lf 13624729795) (lf 13624729795)) (lf 109412288176132714901618730) (lf 3449251)) (node (node (lf 15100813457) (lf 9150621008329054142554) (lf 15100813457) (lf 15100813457)) (node (lf 6375989323) (lf 828759098526138390) (lf 6375989323) (lf 6375989323)) (lf 8523800679) (lf 136347495333899))) (node (node (node (lf 1188989885655154692) (lf 1035911484024619032) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 95119165653132) (lf 1103486373048336416) (lf 95119165653132) (lf 95119165653132)) (node (lf 122610245001371) (lf 6494019617145101828134) (lf 122610245001371) (lf 122610245001371)) (lf 3162395)) (node (node (lf 3422740499) (lf 864785690750517292) (lf 3422740499) (lf 3422740499)) (node (lf 1392794) (lf 1103489673596534846) (lf 1392794) (lf 1392794)) (node (lf 7181475939) (lf 972891881070067792) (lf 7181475939) (lf 7181475939)) (lf 3424597)) (node (node (lf 14832378011) (lf 1008911876090298432) (lf 14832378011) (lf 14832378011)) (node (lf 15302434948) (lf 7453367388276404027404) (lf 15302434948) (lf 15302434948)) (lf 1957999) (lf 3441023)) (node (node (lf 15235113123) (lf 9372063007504822370404) (lf 15235113123) (lf 15235113123)) (node (lf 1712209) (lf 8191291199919214952470) (lf 1712209) (lf 1712209)) (lf 2105565) (lf 128651921014856)))) (node (node (node (node (lf 155659) (lf 1035953265466703883) (lf 155659) (lf 155659)) (node (lf 56628003282983) (lf 1103512759985618956) (lf 56628003282983) (lf 56628003282983)) (node (lf 1531272257321074708) (lf 828759099197227040) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 17249018081)) (node (node (lf 253963) (lf 9372062965723380514840) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 1103478676869480486) (lf 12819226791) (lf 12819226791)) (node (lf 140202833862875) (lf 7674737338654227218470) (lf 140202833862875) (lf 140202833862875)) (lf 3195179)) (node (node (lf 10268893331) (lf 8634058105779951190060) (lf 10268893331) (lf 10268893331)) (node (lf 17114325167) (lf 1103500669920936016) (lf 17114325167) (lf 17114325167)) (node (lf 15369789605) (lf 8191327255104513048646) (lf 15369789605) (lf 15369789605)) (lf 3391845)) (node (node (lf 6375596059) (lf 1035947767908483144) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 828753600833699860) (lf 1663051) (lf 1663051)) (lf 2105583) (lf 94560953106443))) (node (node (node (lf 1335435) (lf 1008889885857480728) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1103475377260806166) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 122060287819926) (lf 7674593222366639472676) (lf 122060287819926) (lf 122060287819926)) (lf 3178761)) (node (node (lf 1433759) (lf 105557948629032) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 936842189236469802) (lf 11879686289) (lf 11879686289)) (node (lf 1585320401457315920) (lf 909828291610361904) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162431)) (node (node (lf 10330573015638421454868) (lf 119852807815220) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1153027620231119024) (lf 7010429357724455305228) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1892581) (lf 3285391)) (node (node (lf 53330676293657) (lf 1144042956669141064) (lf 53330676293657) (lf 53330676293657)) (node (lf 7315529741) (lf 7969930269934786052116) (lf 7315529741) (lf 7315529741)) (lf 811091) (lf 981879282806915083))) (node (node (node (lf 11074117765) (lf 1026904284635496472) (lf 11074117765) (lf 11074117765)) (node (lf 11068262641749675245580) (lf 1103473178505953306) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 136354476007576) (lf 7969849213937586257956) (lf 136354476007576) (lf 136354476007576)) (lf 3326223)) (node (node (lf 11879456909) (lf 1026943867054456872) (lf 11879456909) (lf 11879456909)) (node (lf 12752191638) (lf 134702926594110) (lf 12752191638) (lf 12752191638)) (node (lf 141302345441489) (lf 909834889216999492) (lf 141302345441489) (lf 141302345441489)) (lf 3457353)) (node (node (lf 1269787) (lf 1117015860944044084) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 828755799320117260) (lf 15235375299) (lf 15235375299)) (lf 129207851638955) (lf 3187075)) (node (node (lf 8265006124671624741008) (lf 8486529217773582450784) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7449862223) (lf 7969786155846221561878) (lf 7449862223) (lf 7449862223)) (lf 25233924214) (lf 1008911878707740736))) (node (node (node (lf 106507) (lf 8265123213309972791320) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1103512761327796256) (lf 3288719399) (lf 3288719399)) (node (lf 999920078253801626) (lf 7674638259462424887334) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293467)) (node (node (lf 10403111059) (lf 1035922479140732972) (lf 10403111059) (lf 10403111059)) (node (lf 1432179870104141854) (lf 1103500668712976446) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 106993846205060452603936802) (lf 1071975470918910040) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3359067)) (node (node (lf 10805747853) (lf 1116998268757803072) (lf 10805747853) (lf 10805747853)) (node (lf 1468229558448218178) (lf 7674755338759085572108) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 69826438291503) (lf 83571943735320)) (node (node (lf 55528357437477) (lf 9372063010803357253738) (lf 55528357437477) (lf 55528357437477)) (node (lf 15101206735) (lf 7453205266386399789082) (lf 15101206735) (lf 15101206735)) (lf 69826438225983) (lf 139646433034251)))) (node (node (node (node (lf 548883) (lf 1144039658134208523) (lf 548883) (lf 548883)) (node (lf 1324114368627277863) (lf 1103475377126588436) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 14564352199) (lf 936849888300892192) (lf 14564352199) (lf 14564352199)) (lf 17248821441)) (node (node (lf 9961593105864873607178) (lf 1008900880973791272) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 35737416622125) (lf 1103496269055787046) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101321375) (lf 8781587019075087368230) (lf 15101321375) (lf 15101321375)) (lf 3375405)) (node (node (lf 1237139) (lf 8634085127377715462188) (lf 1237139) (lf 1237139)) (node (lf 175926223028272) (lf 1071971068778758224) (lf 175926223028272) (lf 175926223028272)) (lf 61029808136231) (lf 3539301)) (node (node (lf 10805829787) (lf 1026943867054456904) (lf 10805829787) (lf 10805829787)) (node (lf 129207314800843) (lf 7305703368091958116372) (lf 129207314800843) (lf 129207314800843)) (lf 2105553) (lf 105557411561483))) (node (node (node (lf 1597603) (lf 1143997876691861528) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 134702523662358) (lf 11611234467) (lf 11611234467)) (node (lf 8120967257) (lf 828759099465662500) (lf 8120967257) (lf 8120967257)) (lf 3293449)) (node (node (lf 1187857) (lf 123151745351720) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 134702523875376) (lf 3557187603) (lf 3557187603)) (node (lf 123710025212121) (lf 7305793455477668479024) (lf 123710025212121) (lf 123710025212121)) (lf 3350935)) (node (node (lf 101715631349911) (lf 128649974579252) (lf 101715631349911) (lf 101715631349911)) (node (lf 1597507) (lf 7674512144379207122956) (lf 1597507) (lf 1597507)) (lf 16644882660) (lf 3359091)) (node (node (lf 10625756967207516176400) (lf 8634085152666482901082) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1495254454881517580) (lf 8781370837496880168982) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 2007267) (lf 105557411659787))) (node (node (node (lf 13221798021) (lf 1143997876691959832) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786243596) (lf 1103492969715548186) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12765696389844703002698) (lf 7969885242734605287460) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162391)) (node (node (lf 14027202705) (lf 1035953265466703912) (lf 14027202705) (lf 14027202705)) (node (lf 16711688377) (lf 111063023444042) (lf 16711688377) (lf 16711688377)) (node (lf 9445746397716005191888) (lf 1071964475802632260) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3490125)) (node (node (lf 10671579283) (lf 1144039658134208564) (lf 10671579283) (lf 10671579283)) (node (lf 6778593349) (lf 828759097855049740) (lf 6778593349) (lf 6778593349)) (lf 129207784521898) (lf 3416479)) (node (node (lf 2886000675) (lf 9150621011627589025888) (lf 2886000675) (lf 2886000675)) (node (lf 16040730831) (lf 936849887629803542) (lf 16040730831) (lf 16040730831)) (lf 16711884985) (lf 1116998268757737483))) (node (node (node (lf 1155211) (lf 9371927857734559154200) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 101166076616740) (lf 4228243499) (lf 4228243499)) (node (lf 1843421) (lf 882806693175001126) (lf 1843421) (lf 1843421)) (lf 3244321)) (node (node (lf 3556974613) (lf 864785691287486508) (lf 3556974613) (lf 3556974613)) (node (lf 1581247) (lf 1103492972534120516) (lf 1581247) (lf 1581247)) (node (lf 15369789603) (lf 7674737355146901635140) (lf 15369789603) (lf 15369789603)) (lf 3490139)) (node (node (lf 87971266199692) (lf 9150566950839874437184) (lf 87971266199692) (lf 87971266199692)) (node (lf 15503843527) (lf 8191327223218675843084) (lf 15503843527) (lf 15503843527)) (lf 16040943847) (lf 83571943997464)) (node (node (lf 88255274378863047984037892) (lf 1103464381473275916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 745555) (lf 7453277323980437848090) (lf 745555) (lf 745555)) (lf 14093884496544365527102) (lf 1035947767908483083)))) (node (node (node (node (lf 1138821) (lf 1117019160754192486) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 1103490770289606676) (lf 15503581351) (lf 15503581351)) (node (lf 14564253847) (lf 7305793446681575456800) (lf 14564253847) (lf 14564253847)) (lf 3252619)) (node (node (lf 1433745) (lf 105557411659816) (lf 1433745) (lf 1433745)) (node (lf 11215841098488869093392) (lf 1103512761730449446) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 17114587343) (lf 882806693443436586) (lf 17114587343) (lf 17114587343)) (lf 3178801)) (node (node (lf 1677910037) (lf 9150611975841031946284) (lf 1677910037) (lf 1677910037)) (node (lf 175926222913568) (lf 5534689831825006821388) (lf 175926222913568) (lf 175926222913568)) (lf 15504007367) (lf 3391851)) (node (node (lf 10671579287) (lf 1144037459110920264) (lf 10671579287) (lf 10671579287)) (node (lf 1053962173398212746) (lf 972878684514615316) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 140753461969072) (lf 126453166161960))) (node (node (node (lf 172037) (lf 8264916047727113371672) (lf 172037) (lf 172037)) (node (lf 15772016811) (lf 1103496267982045206) (lf 15772016811) (lf 15772016811)) (node (lf 8120901657) (lf 7969786163542802956324) (lf 8120901657) (lf 8120901657)) (lf 3244301)) (node (node (lf 5435957261) (lf 136347495497768) (lf 5435957261) (lf 5435957261)) (node (lf 1387137825643986964) (lf 1103490772168654896) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 141302345490649) (lf 7453376415266868084784) (lf 141302345490649) (lf 141302345490649)) (lf 3522881)) (node (node (lf 119307817394325) (lf 1026940568519524404) (lf 119307817394325) (lf 119307817394325)) (node (lf 13356277955) (lf 7453160222693544607756) (lf 13356277955) (lf 13356277955)) (lf 109412288176133265261609034) (lf 3252619)) (node (node (lf 10805780625) (lf 8634103167064992415834) (lf 10805780625) (lf 10805780625)) (node (lf 5436465223) (lf 828753600967917590) (lf 5436465223) (lf 5436465223)) (lf 2040053) (lf 123154362794036))) (node (node (node (lf 1630343) (lf 9150449835259330035736) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 1103472079396962336) (lf 97318390243469) (lf 97318390243469)) (node (lf 104576584825607806998102042) (lf 8781587017975575740452) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3293463)) (node (node (lf 1812111379) (lf 1117019159478976552) (lf 1812111379) (lf 1812111379)) (node (lf 12819194011) (lf 118759604838488) (lf 12819194011) (lf 12819194011)) (node (lf 9445746397715736690848) (lf 999907981276201030) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3293521)) (node (node (lf 14698111123) (lf 1117021358502264884) (lf 14698111123) (lf 14698111123)) (node (lf 13222035588) (lf 936849886958714892) (lf 13222035588) (lf 13222035588)) (lf 7315742765) (lf 3539325)) (node (node (lf 11476967587) (lf 9150621013826612281444) (lf 11476967587) (lf 11476967587)) (node (lf 14966972615) (lf 7674737329858134196246) (lf 14966972615) (lf 14966972615)) (lf 1007707) (lf 123154362794056))) (node (node (node (lf 1155085) (lf 9371954879332323426328) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 1103490771363348516) (lf 7449600047) (lf 7449600047)) (node (lf 69825498701855) (lf 972878685722574886) (lf 69825498701855) (lf 69825498701855)) (lf 3211559)) (node (node (lf 10268876933) (lf 1008900880974020652) (lf 10268876933) (lf 10268876933)) (node (lf 12953575599) (lf 1103512763743715396) (lf 12953575599) (lf 12953575599)) (node (lf 8634112179769926238370) (lf 7969903274725300846660) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342687)) (node (node (lf 120957017686156) (lf 9150593972437638709312) (lf 120957017686156) (lf 120957017686156)) (node (lf 4899528773) (lf 7305586274501646270484) (lf 4899528773) (lf 4899528773)) (lf 17114718439) (lf 1008889888475185176)) (node (node (lf 94569074278532) (lf 1103473177566429196) (lf 94569074278532) (lf 94569074278532)) (node (lf 1728659) (lf 8781623041275036631066) (lf 1728659) (lf 1728659)) (lf 140754602934462) (lf 1117012563684425818))))) (node (node (node (node (node (lf 155653) (lf 1053965465221333003) (lf 155653) (lf 155653)) (node (lf 125355869642884) (lf 1103496267310956556) (lf 125355869642884) (lf 125355869642884)) (node (lf 5973254165) (lf 828753601639006240) (lf 5973254165) (lf 5973254165)) (lf 17249067233)) (node (node (lf 139275) (lf 9371981900930087698456) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 1103512761596231716) (lf 11745452199) (lf 11745452199)) (node (lf 12913288357382577569822) (lf 7674728331454972461094) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3457321)) (node (node (lf 152834129723415) (lf 8265123224305089069100) (lf 152834129723415) (lf 152834129723415)) (node (lf 1564847) (lf 1103512763877933126) (lf 1564847) (lf 1564847)) (node (lf 13134568224772871192612) (lf 8781623064364780814404) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3539297)) (node (node (lf 6375612447) (lf 9150639008433912496192) (lf 6375612447) (lf 6375612447)) (node (lf 5973286981) (lf 828752501322055700) (lf 5973286981) (lf 5973286981)) (lf 140203773485287) (lf 1116976278524854283))) (node (node (node (lf 1335431) (lf 774702701744554008) (lf 1335431) (lf 1335431)) (node (lf 1333091880732508196) (lf 1103472078725873686) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 122060287918278) (lf 8781623044573571514400) (lf 122060287918278) (lf 122060287918278)) (lf 3449251)) (node (node (lf 1302663) (lf 128649974415400) (lf 1302663) (lf 1302663)) (node (lf 12953460911) (lf 855777395943653418) (lf 12953460911) (lf 12953460911)) (node (lf 53332690018337) (lf 855785096081817648) (lf 53332690018337) (lf 53332690018337)) (lf 3473717)) (node (node (lf 48930482233365) (lf 981890277923356724) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288670369) (lf 6272559594774731063308) (lf 106115288670369) (lf 106115288670369)) (lf 127008828350631) (lf 3211631)) (node (node (lf 14966841503) (lf 1117019159478976584) (lf 14966841503) (lf 14966841503)) (node (lf 7315480645) (lf 7674737328758622568468) (lf 7315480645) (lf 7315480645)) (lf 1007715) (lf 94561490010123))) (node (node (node (lf 4630683653) (lf 83567715975192) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 1071939182941552662) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101272217) (lf 972878685588357156) (lf 15101272217) (lf 15101272217)) (lf 3244303)) (node (node (lf 5436088337) (lf 1053962166686400552) (lf 5436088337) (lf 5436088337)) (node (lf 12819161239) (lf 972874284790382640) (lf 12819161239) (lf 12819161239)) (node (lf 123709890961617) (lf 891817192172601406) (lf 123709890961617) (lf 123709890961617)) (lf 3260743)) (node (node (lf 972878684850667668) (lf 1026943867054456884) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 14161600707) (lf 7453205258689818394636) (lf 14161600707) (lf 14161600707)) (lf 131407411962059) (lf 3473785)) (node (node (lf 15101075617) (lf 9150639022727563657306) (lf 15101075617) (lf 15101075617)) (node (lf 7449731147) (lf 7305703369191469744150) (lf 7449731147) (lf 7449731147)) (lf 1684415537923154022) (lf 139646432870411))) (node (node (node (lf 1188989886728896516) (lf 1053925882802536472) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 96768634421388) (lf 1103489671583268896) (lf 96768634421388) (lf 96768634421388)) (node (lf 120410684874907) (lf 828755801064947750) (lf 120410684874907) (lf 120410684874907)) (lf 3195163)) (node (node (lf 10134659219) (lf 981879282806980652) (lf 10134659219) (lf 10134659219)) (node (lf 12752076954) (lf 909831586588475454) (lf 12752076954) (lf 12752076954)) (node (lf 6778806339) (lf 999913478834339920) (lf 6778806339) (lf 6778806339)) (lf 3473749)) (node (node (lf 10403094669) (lf 1026926274868215872) (lf 10403094669) (lf 10403094669)) (node (lf 1630279) (lf 7674728317161321299980) (lf 1630279) (lf 1630279)) (lf 69826438324327) (lf 3539327)) (node (node (lf 1351717) (lf 9150639029324633423974) (lf 1351717) (lf 1351717)) (node (lf 5436465225) (lf 8781587010278994346006) (lf 5436465225) (lf 5436465225)) (lf 2007261) (lf 128652189450312)))) (node (node (node (node (lf 286731) (lf 1053967664244621323) (lf 286731) (lf 286731)) (node (lf 56628003266595) (lf 1103469879568367636) (lf 56628003266595) (lf 56628003266595)) (node (lf 186922480205844) (lf 7231916398394055458848) (lf 186922480205844) (lf 186922480205844)) (lf 17249018049)) (node (node (lf 385055) (lf 864785690750451752) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 792724802137096230) (lf 16040452263) (lf 16040452263)) (node (lf 123710025195679) (lf 7969885243834116915238) (lf 123710025195679) (lf 123710025195679)) (lf 3260715)) (node (node (lf 10671562903) (lf 9150566939844758159404) (lf 10671562903) (lf 10671562903)) (node (lf 17114325151) (lf 972891876976427088) (lf 17114325151) (lf 17114325151)) (node (lf 15369543845) (lf 8191327260602071187536) (lf 15369543845) (lf 15369543845)) (lf 3424613)) (node (node (lf 4228112407) (lf 1053962166686400584) (lf 4228112407) (lf 4228112407)) (node (lf 7181393995) (lf 7305658332095684329492) (lf 7181393995) (lf 7181393995)) (lf 1958097) (lf 94567328481320))) (node (node (node (lf 1597579) (lf 1026904284635398168) (lf 1597579) (lf 1597579)) (node (lf 10994736874783114616842) (lf 765694408279801878) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 122059885166742) (lf 7969741127546529169444) (lf 122059885166742) (lf 122059885166742)) (lf 3211529)) (node (node (lf 1695903) (lf 981890277923356712) (lf 1695903) (lf 1695903)) (node (lf 12953460881) (lf 1103500667370799146) (lf 12953460881) (lf 12953460881)) (node (lf 1585320401457315872) (lf 936849889374634032) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244351)) (node (node (lf 88520954929301) (lf 123151745351732) (lf 88520954929301) (lf 88520954929301)) (node (lf 1153027620231119008) (lf 7231790286609372577804) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16711999717) (lf 3309935)) (node (node (lf 10625612834976808763408) (lf 1144050653250650184) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1495254455284219972) (lf 8191327227616722354196) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 811059) (lf 1026915279751708683))) (node (node (node (lf 13221601413) (lf 1035911484024455192) (lf 13221601413) (lf 13221601413)) (node (lf 11068532859376786292772) (lf 1103475377529241626) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1794139) (lf 8191210142822503530532) (lf 1794139) (lf 1794139)) (lf 3178773)) (node (node (lf 14026940557) (lf 1035951066443415592) (lf 14026940557) (lf 14026940557)) (node (lf 12349390998) (lf 134703329247300) (lf 12349390998) (lf 12349390998)) (node (lf 123709622460577) (lf 936856486981271620) (lf 123709622460577) (lf 123709622460577)) (lf 3375437)) (node (node (lf 1270031589404983306) (lf 1144037459110920244) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1613893) (lf 7453250294686092181516) (lf 1613893) (lf 1613893)) (lf 130857656139978) (lf 3219847)) (node (node (lf 1335331) (lf 8634103170363527299168) (lf 1335331) (lf 1335331)) (node (lf 14027448523) (lf 8781442895090918227990) (lf 14027448523) (lf 14027448523)) (lf 206716307161176) (lf 1008911876090232843))) (node (node (node (lf 221195) (lf 8412697165899917639704) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 1103475378200330276) (lf 4228259887) (lf 4228259887)) (node (lf 990912328639266970) (lf 7969786164642314584102) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326235)) (node (node (lf 945840594210685075) (lf 1053936877918650412) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11732696719620923834398) (lf 1103512763341062206) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15504023779) (lf 7305793463174249873470) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 14832378005) (lf 1144019866924679232) (lf 14832378005) (lf 14832378005)) (node (lf 1468229558850879559) (lf 7969903243938975268876) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 13503516619794991923246) (lf 83565568262155)) (node (node (lf 55528894308389) (lf 134700510175258) (lf 55528894308389) (lf 55528894308389)) (node (lf 15101206673) (lf 7231862351899992031258) (lf 15101206673) (lf 15101206673)) (lf 14093884496544902529118) (lf 1008926169741606923)))) (node (node (node (node (lf 548899) (lf 1053968763756265483) (lf 548899) (lf 548899)) (node (lf 1324114368627269666) (lf 134702523645972) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 14564352151) (lf 972878685319921696) (lf 14564352151) (lf 14564352151)) (lf 3162371)) (node (node (lf 1187979) (lf 1053936877918584872) (lf 1187979) (lf 1187979)) (node (lf 35737416622121) (lf 936839990213214246) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070927) (lf 8191327237512327004198) (lf 14967070927) (lf 14967070927)) (lf 3391789)) (node (node (lf 1302679) (lf 9150593961442522431532) (lf 1302679) (lf 1302679)) (node (lf 175926223028256) (lf 1103503968992739416) (lf 175926223028256) (lf 175926223028256)) (lf 13208400242012121219142) (lf 3359079)) (node (node (lf 10805829783) (lf 1035951066443415624) (lf 10805829783) (lf 10805829783)) (node (lf 129207314768067) (lf 882806691967041556) (lf 129207314768067) (lf 129207314768067)) (lf 2105521) (lf 9060286504))) (node (node (node (lf 7158066364012550996100) (lf 774702702281457688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204227498147) (lf 1103486372377247766) (lf 129204227498147) (lf 129204227498147)) (node (lf 6510288921) (lf 7231916400593078714404) (lf 6510288921) (lf 6510288921)) (lf 3326217)) (node (node (lf 139277) (lf 125351037042728) (lf 139277) (lf 139277)) (node (lf 29140480991253) (lf 101166881923120) (lf 29140480991253) (lf 29140480991253)) (node (lf 123710025212113) (lf 7674728336952530599984) (lf 123710025212113) (lf 123710025212113)) (lf 3375425)) (node (node (lf 119307817394327) (lf 136347495497780) (lf 119307817394327) (lf 119307817394327)) (node (lf 4765294659) (lf 7969660049559096819724) (lf 4765294659) (lf 4765294659)) (lf 1925227) (lf 3391859)) (node (node (lf 10805829785) (lf 9150593986731289870426) (lf 10805829785) (lf 10805829785)) (node (lf 1495254455284170764) (lf 828752501456273430) (lf 1495254455284170764) (lf 1495254455284170764)) (lf 2007251) (lf 9060286516))) (node (node (node (lf 882795696851353733) (lf 864774696171208728) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 97318390292645) (lf 909811795379175450) (lf 97318390292645) (lf 97318390292645)) (node (lf 12765696389844703002650) (lf 8191246171619522560036) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3211543)) (node (node (lf 936845490254913676) (lf 1053967664244621352) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16711622809) (lf 134704134553680) (lf 16711622809) (lf 16711622809)) (node (lf 8302034753247350751392) (lf 909835988728627270) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178833)) (node (node (lf 1302683) (lf 1053968763756265524) (lf 1302683) (lf 1302683)) (node (lf 6778593349) (lf 7453277316283856453644) (lf 6778593349) (lf 6778593349)) (lf 1071985919098699946) (lf 3441021)) (node (node (lf 3422871587) (lf 9150639026026098540640) (lf 3422871587) (lf 3422871587)) (node (lf 13893198023) (lf 972878684648833046) (lf 13893198023) (lf 13893198023)) (lf 1153058410180837560) (lf 1144019866924613643))) (node (node (node (lf 1269899) (lf 8412724187497681911832) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 1103486373316771876) (lf 7449468971) (lf 7449468971)) (node (lf 1826911) (lf 891813892429758502) (lf 1826911) (lf 1826911)) (lf 3277089)) (node (node (lf 3556941829) (lf 8412580083304722071596) (lf 3556941829) (lf 3556941829)) (node (lf 12953575599) (lf 1103496271069052996) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 7969885260326791331908) (lf 15772475619) (lf 15772475619)) (lf 3162463)) (node (node (lf 120957017735316) (lf 9371927879724791709760) (lf 120957017735316) (lf 120957017735316)) (node (lf 1035941177349128326) (lf 8781623033578455236620) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 17114718443) (lf 83567715745803)) (node (node (lf 88255274414891845003001860) (lf 1103466580496564236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 679955) (lf 972878684917268506) (lf 679955) (lf 679955)) (lf 140203773386943) (lf 1053962166686400523)))) (node (node (node (node (lf 1204357) (lf 1144040757645852683) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 1103492969312894996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14967005383) (lf 7674728328156437577760) (lf 14967005383) (lf 14967005383)) (lf 3260675)) (node (node (lf 1695889) (lf 4832264232) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 1071947979034574886) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 17114587295) (lf 936849888971980842) (lf 17114587295) (lf 17114587295)) (lf 3244337)) (node (node (lf 48929945346069) (lf 9371972904725949218860) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691389105) (lf 5682263784414951669772) (lf 106115691389105) (lf 106115691389105)) (lf 15504007335) (lf 3441003)) (node (node (lf 12819095707) (lf 1035953265466703944) (lf 12819095707) (lf 12819095707)) (node (lf 1053962173196812426) (lf 7305793440084505690132) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1007735) (lf 128652189450280))) (node (node (node (lf 303109) (lf 8412490000317058220056) (lf 303109) (lf 303109)) (node (lf 15771984035) (lf 936831194120192022) (lf 15771984035) (lf 15771984035)) (node (lf 66526963769417) (lf 855785095276511268) (lf 66526963769417) (lf 66526963769417)) (lf 3293453)) (node (node (lf 270353) (lf 139646433034280) (lf 270353) (lf 270353)) (node (lf 169328347742228) (lf 891809491497566256) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025179297) (lf 7674737344151785357360) (lf 123710025179297) (lf 123710025179297)) (lf 3547567)) (node (node (lf 119309428007061) (lf 1035947767908483124) (lf 119309428007061) (lf 119309428007061)) (node (lf 13624713411) (lf 6272586616372495335436) (lf 13624713411) (lf 13624713411)) (lf 109412288176133265261609002) (lf 3375481)) (node (node (lf 12953329817) (lf 9150612001129799385178) (lf 12953329817) (lf 12953329817)) (node (lf 6376005711) (lf 7305658333195195957270) (lf 6376005711) (lf 6376005711)) (lf 2007269) (lf 125353654517812))) (node (node (node (lf 4899282961) (lf 981868287690866712) (lf 4899282961) (lf 4899282961)) (node (lf 96768634470564) (lf 1103473178908606496) (lf 96768634470564) (lf 96768634470564)) (node (lf 122610379350219) (lf 8191327236412815376420) (lf 122610379350219) (lf 122610379350219)) (lf 3326231)) (node (node (lf 3422724115) (lf 1144040757645852712) (lf 3422724115) (lf 3422724115)) (node (lf 1556650) (lf 134705074077790) (lf 1556650) (lf 1556650)) (node (lf 9445746396616225063072) (lf 1071965575314260038) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3342673)) (node (node (lf 1794203) (lf 1144042956669141044) (lf 1794203) (lf 1794203)) (node (lf 125357547602052) (lf 972878683977744396) (lf 125357547602052) (lf 125357547602052)) (lf 893029) (lf 3359103)) (node (node (lf 15235063971) (lf 9371981942711529554020) (lf 15235063971) (lf 15235063971)) (node (lf 16040714439) (lf 7969885235038023893014) (lf 16040714439) (lf 16040714439)) (lf 1007725) (lf 125353386082376))) (node (node (node (lf 9887652990688889487364) (lf 8486529178191163850776) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 1103492970386636836) (lf 11879702699) (lf 11879702699)) (node (lf 69825364451407) (lf 999900283486847014) (lf 69825364451407) (lf 69825364451407)) (lf 3227943)) (node (node (lf 83572884127876) (lf 1026915279751938092) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953575583) (lf 1103496271203270726) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 7969930296323065118788) (lf 1876069) (lf 1876069)) (lf 3408225)) (node (node (lf 1302559) (lf 8634103152771341254720) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 7969669061156398088212) (lf 48933703852103) (lf 48933703852103)) (lf 16040911055) (lf 1008889885857349643)) (node (node (lf 125355869642914) (lf 134702523580428) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698569923) (lf 7010501426313609642016) (lf 14698569923) (lf 14698569923)) (lf 1153061708313116862) (lf 1144034160575987723))))) (node (node (node (node (node (lf 286725) (lf 1117015861950873696) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 1103500665357533196) (lf 1368103) (lf 1368103)) (node (lf 186922882973764) (lf 7231871362397781671968) (lf 186922882973764) (lf 186922882973764)) (lf 17249067201)) (node (node (lf 253969) (lf 9150638986443679940632) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 1071946879522947108) (lf 12819226795) (lf 12819226795)) (node (lf 15101321435) (lf 7969876236634862157862) (lf 15101321435) (lf 15101321435)) (lf 3522857)) (node (node (lf 152834129715218) (lf 8412697176895033917484) (lf 152834129715218) (lf 152834129715218)) (node (lf 1564831) (lf 1103496271471706186) (lf 1564831) (lf 1564831)) (node (lf 1603340847750348836) (lf 7969930297422576746566) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3162467)) (node (node (lf 2080595991) (lf 9372062987713613070400) (lf 2080595991) (lf 2080595991)) (node (lf 5973352521) (lf 7305649324896429572116) (lf 5973352521) (lf 5973352521)) (lf 140203773485263) (lf 1116976279800709144))) (node (node (node (lf 1597575) (lf 83566373699608) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 738672810515529750) (lf 1400875) (lf 1400875)) (node (lf 122060287918230) (lf 828753601907441700) (lf 122060287918230) (lf 122060287918230)) (lf 3514795)) (node (node (lf 1433735) (lf 136347495333928) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 1103490771766001706) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332689952801) (lf 882806693846089776) (lf 53332689952801) (lf 53332689952801)) (lf 3506485)) (node (node (lf 5972893717) (lf 1008911876090232884) (lf 5972893717) (lf 5972893717)) (node (lf 141300197630113) (lf 6493920523659648335884) (lf 141300197630113) (lf 141300197630113)) (lf 131407143297191) (lf 3244399)) (node (node (lf 8191210140627843104918) (lf 1144040757645852744) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033730061) (lf 7969885233938512265236) (lf 5033730061) (lf 5033730061)) (lf 1007699) (lf 864785690750451723))) (node (node (node (lf 4630814725) (lf 981868287690702872) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 1103469879971020826) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711884953) (lf 1071957877390688292) (lf 16711884953) (lf 16711884953)) (lf 3260687)) (node (node (lf 5436219409) (lf 1117012562409111592) (lf 5436219409) (lf 5436219409)) (node (lf 104465954029718) (lf 1103503966308384816) (lf 104465954029718) (lf 104465954029718)) (node (lf 123709890961569) (lf 972881985465417790) (lf 123709890961569) (lf 123709890961569)) (lf 3293511)) (node (node (lf 972878685320454294) (lf 1035951066443415604) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 15235342531) (lf 7231862344203410636812) (lf 15235342531) (lf 15235342531)) (lf 131407411962027) (lf 3506553)) (node (node (lf 123705863905425) (lf 9371999951612480929882) (lf 123705863905425) (lf 123705863905425)) (node (lf 6375989319) (lf 7453277321781414592534) (lf 6375989319) (lf 6375989319)) (lf 2039929) (lf 105562176553024))) (node (node (node (lf 1188989886728962064) (lf 1116976278525247512) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 1433647) (lf 1103496268653133856) (lf 1433647) (lf 1433647)) (node (lf 999920078253867210) (lf 828759099599880230) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244315)) (node (node (lf 10403094675) (lf 1008900880973856812) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 1103496270666399806) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 1071971072872398928) (lf 6778806307) (lf 6778806307)) (lf 3490133)) (node (node (lf 14832328853) (lf 1035933474257174592) (lf 14832328853) (lf 14832328853)) (node (lf 1468216364308684866) (lf 7969876222341210996748) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 69826438324303) (lf 83571943604235)) (node (node (lf 29140078338083) (lf 9371999958209550696550) (lf 29140078338083) (lf 29140078338083)) (node (lf 6510223433) (lf 8191327228716233981974) (lf 6510223433) (lf 6510223433)) (lf 17181868252) (lf 136348502523976)))) (node (node (node (node (lf 548875) (lf 1117018059967332363) (lf 548875) (lf 548875)) (node (lf 1324083581899038754) (lf 1103472078591655956) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 186922882859028) (lf 882806692772347936) (lf 186922882859028) (lf 186922882859028)) (lf 2105569)) (node (node (lf 647199) (lf 94562832187432) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 134702523793446) (lf 16040583343) (lf 16040583343)) (node (lf 15101321423) (lf 7969930279830390702118) (lf 15101321423) (lf 15101321423)) (lf 3309867)) (node (node (lf 10671562903) (lf 9371927868729675431980) (lf 10671562903) (lf 10671562903)) (node (lf 1581121) (lf 1103503968455868496) (lf 1581121) (lf 1581121)) (node (lf 1099004218327990436) (lf 8781623070961850581072) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457381)) (node (node (lf 6375596055) (lf 1117012562409111624) (lf 6375596055) (lf 6375596055)) (node (lf 120410416439491) (lf 7674593213570546450452) (lf 120410416439491) (lf 120410416439491)) (lf 1958065) (lf 9328558120))) (node (node (node (lf 1335443) (lf 1035911484024356888) (lf 1335443) (lf 1335443)) (node (lf 10994736874783047434250) (lf 1103478675795738646) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1777753) (lf 8191102056431446442020) (lf 1777753) (lf 1777753)) (lf 3227913)) (node (node (lf 1695919) (lf 1026926274868150312) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 1103512761998884906) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12986944728738332016672) (lf 972878686393663536) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3277119)) (node (node (lf 101715094462613) (lf 125351037042740) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231053472) (lf 7305577262904345001996) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 2040039) (lf 3342703)) (node (node (lf 10625756950164884619280) (lf 8412724223781565628506) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1495239061718728716) (lf 828750302432985110) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 679987) (lf 1035922479140667403))) (node (node (node (lf 11074183301) (lf 1053925882802372632) (lf 11074183301) (lf 11074183301)) (node (lf 11068532859376786292748) (lf 134702523695130) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232909905995) (lf 7969876235535350530084) (lf 52232909905995) (lf 52232909905995)) (lf 3195157)) (node (node (lf 11879587985) (lf 1117015860944044072) (lf 11879587985) (lf 11879587985)) (node (lf 12752044182) (lf 134703463465030) (lf 12752044182) (lf 12752044182)) (node (lf 141302345441441) (lf 972885284000301124) (lf 141302345441441) (lf 141302345441441)) (lf 3391821)) (node (node (lf 1270064574753816586) (lf 1053967664244621364) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 565315) (lf 7674611223571009454092) (lf 565315) (lf 565315)) (lf 130857656139946) (lf 3375485)) (node (node (lf 2617548835) (lf 9150612004428334268512) (lf 2617548835) (lf 2617548835)) (node (lf 14027448519) (lf 882806692101259286) (lf 14027448519) (lf 14027448519)) (lf 25233924184) (lf 1026926274868150283))) (node (node (node (lf 352267) (lf 8634058094784834912280) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 1103478676735262756) (lf 7449485359) (lf 7449485359)) (node (lf 15101305051) (lf 8781442903887011250214) (lf 15101305051) (lf 15101305051)) (lf 3178785)) (node (node (lf 1220629) (lf 1116987273641361452) (lf 1220629) (lf 1220629)) (node (lf 11732696719620923834398) (lf 1071961173174108222) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15772459235) (lf 7969930293024530235454) (lf 15772459235) (lf 15772459235)) (lf 3440987)) (node (node (lf 14832377997) (lf 8265123235300205346880) (lf 14832377997) (lf 14832377997)) (node (lf 1468229558850871362) (lf 8191264172823892541452) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 13503584176538449985582) (lf 83572212170776)) (node (node (lf 55528894341157) (lf 134703328747588) (lf 55528894341157) (lf 55528894341157)) (node (lf 123159329751184) (lf 828753601236353050) (lf 123159329751184) (lf 123159329751184)) (lf 14093884496544902529086) (lf 1026940568519524363)))) (node (node (node (node (lf 9518817198302440800260) (lf 1117019160485757030) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 127005338427555) (lf 1103486372243030036) (lf 127005338427555) (lf 127005338427555)) (node (lf 14967054535) (lf 999900283084193824) (lf 14967054535) (lf 14967054535)) (lf 3187075)) (node (node (lf 1187975) (lf 1116987273641295912) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 1103500667102363686) (lf 35737416605737) (lf 35737416605737)) (node (lf 17114587355) (lf 8781623047872106397734) (lf 17114587355) (lf 17114587355)) (lf 3457325)) (node (node (lf 1253401) (lf 9371954890327439704108) (lf 1253401) (lf 1253401)) (node (lf 1441187619047604256) (lf 1103512765085892696) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 13208364209366475784230) (lf 3457383)) (node (node (lf 12819112095) (lf 1053965465221333064) (lf 12819112095) (lf 12819112095)) (node (lf 981897982089117834) (lf 891813891221798932) (lf 981897982089117834) (lf 981897982089117834)) (lf 1712305) (lf 123154362794024))) (node (node (node (lf 1089541) (lf 774702703623634968) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 1103489670912180246) (lf 15772000427) (lf 15772000427)) (node (lf 8120901705) (lf 7305703376888051138596) (lf 8120901705) (lf 8120901705)) (lf 3178765)) (node (node (lf 2214731789) (lf 126450682888232) (lf 2214731789) (lf 2214731789)) (node (lf 169328347856932) (lf 855780694478536752) (lf 169328347856932) (lf 169328347856932)) (node (lf 123710025212065) (lf 7969876242132420296752) (lf 123710025212065) (lf 123710025212065)) (lf 3408193)) (node (node (lf 119309428007063) (lf 139646433034292) (lf 119309428007063) (lf 119309428007063)) (node (lf 5033730115) (lf 8191020978444014092300) (lf 5033730115) (lf 5033730115)) (lf 61030211084363) (lf 3424627)) (node (node (lf 12953329823) (lf 9371954915616207143002) (lf 12953329823) (lf 12953329823)) (node (lf 1695823) (lf 7969732112650693017622) (lf 1695823) (lf 1695823)) (lf 1859795) (lf 4832264203))) (node (node (node (lf 1237127) (lf 8043645190834743672856) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 1103500666297057306) (lf 97318390292621) (lf 97318390292621)) (node (lf 12765696389844702937114) (lf 7969930278730879074340) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3227927)) (node (node (lf 1204243) (lf 1117018059967332392) (lf 1204243) (lf 1204243)) (node (lf 136902151184537) (lf 114361558327376) (lf 136902151184537) (lf 136902151184537)) (node (lf 9445746397716005191840) (lf 936857586492899398) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244369)) (node (node (lf 14698143899) (lf 1117019159478976564) (lf 14698143899) (lf 14698143899)) (node (lf 827461) (lf 882806691430170636) (lf 827461) (lf 827461)) (lf 7315742821) (lf 3473789)) (node (node (lf 6644097059) (lf 9371999954911015813216) (lf 6644097059) (lf 6644097059)) (node (lf 14966972619) (lf 7305793441184017317910) (lf 14966972619) (lf 14966972619)) (lf 1040507) (lf 119855827861576))) (node (node (node (lf 1400971) (lf 8634085116382599184408) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 855774097408770084) (lf 4228243495) (lf 4228243495)) (node (lf 69825498701915) (lf 909828290939273254) (lf 69825498701915) (lf 69825498701915)) (lf 3195173)) (node (node (lf 10182836929063844724740) (lf 9150449846254446313516) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953575583) (lf 1103500669115629636) (lf 12953575583) (lf 12953575583)) (node (lf 15772442819) (lf 8191246189211708604484) (lf 15772442819) (lf 15772442819)) (lf 3277151)) (node (node (lf 120957017735308) (lf 8412724209487914467392) (lf 120957017735308) (lf 120957017735308)) (node (lf 44535120453701) (lf 6124994653782087483412) (lf 44535120453701) (lf 44535120453701)) (lf 16040943823) (lf 981868290710913048)) (node (node (lf 125905692565667) (lf 1103469879031496716) (lf 125905692565667) (lf 125905692565667)) (node (lf 1794259) (lf 7453340374375221149722) (lf 1794259) (lf 1794259)) (lf 140754603065566) (lf 1117012563415990362)))) (node (node (node (node (lf 1335429) (lf 1117021358502264843) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 1103496267847827476) (lf 2751782949) (lf 2751782949)) (node (lf 14967005335) (lf 8191237162221244547104) (lf 14967005335) (lf 14967005335)) (lf 3318163)) (node (node (lf 1302667) (lf 119852807651368) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681310224) (lf 792727001160351786) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9371954918371161129118) (lf 972878685991010346) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3309873)) (node (node (lf 2214797335) (lf 9150638997438796218412) (lf 2214797335) (lf 2214797335)) (node (lf 106115691389089) (lf 5903624713299868942348) (lf 106115691389089) (lf 106115691389089)) (lf 16040911047) (lf 3457387)) (node (node (lf 14966579355) (lf 1053967664244621384) (lf 14966579355) (lf 14966579355)) (node (lf 8634058124478159274122) (lf 7674728321559367811092) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974947) (lf 136348502523944))) (node (node (node (lf 565253) (lf 8633850929201975492632) (lf 565253) (lf 565253)) (node (lf 8633859947400709554314) (lf 1103500666028621846) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53332287234073) (lf 882806693040783396) (lf 53332287234073) (lf 53332287234073)) (lf 3326221)) (node (node (lf 401425) (lf 1008926169741606952) (lf 401425) (lf 401425)) (node (lf 12819308711) (lf 909823890007081008) (lf 12819308711) (lf 12819308711)) (node (lf 141302345490641) (lf 7969885249331675054128) (lf 141302345490641) (lf 141302345490641)) (lf 3162439)) (node (node (lf 119309428072601) (lf 1053962166686400564) (lf 119309428072601) (lf 119309428072601)) (node (lf 14161584323) (lf 7453178237092054122508) (lf 14161584323) (lf 14161584323)) (lf 109412288176133265261412394) (lf 3408249)) (node (node (lf 15100813465) (lf 9371972930014716657754) (lf 15100813465) (lf 15100813465)) (node (lf 7449747535) (lf 7969741119849947774998) (lf 7449747535) (lf 7449747535)) (lf 8523817079) (lf 128651921014836))) (node (node (node (lf 4899282969) (lf 1008889885857742872) (lf 4899282969) (lf 4899282969)) (node (lf 792728653582860428) (lf 1103475377931894816) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510733373595) (lf 8781623046772594769956) (lf 121510733373595) (lf 121510733373595)) (lf 3408153)) (node (node (lf 5570207763) (lf 1117021358502264872) (lf 5570207763) (lf 5570207763)) (node (lf 1556634) (lf 134706147819630) (lf 1556634) (lf 1556634)) (node (lf 1859683) (lf 936859785516154954) (lf 1859683) (lf 1859683)) (lf 3375445)) (node (node (lf 10805797013) (lf 1144050653250650164) (lf 10805797013) (lf 10805797013)) (node (lf 125357547602052) (lf 7453340366678639755276) (lf 125357547602052) (lf 125357547602052)) (lf 7315693613) (lf 3383707)) (node (node (lf 11476983971) (lf 9150639028225121796196) (lf 11476983971) (lf 11476983971)) (node (lf 16040845519) (lf 8191246163922941165590) (lf 16040845519) (lf 16040845519)) (lf 25502367852) (lf 126452897726536))) (node (node (node (lf 11611021453) (lf 8634103130781108699160) (lf 11611021453) (lf 11611021453)) (node (lf 11879702695) (lf 1103496268921569316) (lf 11879702695) (lf 11879702695)) (node (lf 69825364451359) (lf 1071957877524906022) (lf 69825364451359) (lf 69825364451359)) (lf 3260711)) (node (node (lf 1237015) (lf 1053936877918814252) (lf 1237015) (lf 1237015)) (node (lf 17114341567) (lf 936857582399258694) (lf 17114341567) (lf 17114341567)) (node (lf 1603340847750594628) (lf 8191291225207982391364) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3440993)) (node (node (lf 2214846491) (lf 9150611986836148224064) (lf 2214846491) (lf 2214846491)) (node (lf 5436416071) (lf 828750302298767380) (lf 5436416071) (lf 5436416071)) (lf 16040911023) (lf 1026904286984699928)) (node (node (lf 1026915284114751620) (lf 1103489670241091596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698569875) (lf 7969732118148251156512) (lf 14698569875) (lf 14698569875)) (lf 140203706269886) (lf 1026943867054456843))))) (node (node (node (node (node (lf 548869) (lf 1117015860944044043) (lf 548869) (lf 548869)) (node (lf 56627600613411) (lf 1103503963892465676) (lf 56627600613411) (lf 56627600613411)) (node (lf 186922882973716) (lf 7969741125347505913888) (lf 186922882973716) (lf 186922882973716)) (lf 2105593)) (node (node (lf 385041) (lf 9371999915328597213208) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 1103475378334548006) (lf 16040452267) (lf 16040452267)) (node (lf 123710025195727) (lf 8191237165519779430438) (lf 123710025195727) (lf 123710025195727)) (lf 3162411)) (node (node (lf 10268893331) (lf 8486484153190006341676) (lf 10268893331) (lf 10268893331)) (node (lf 2089151) (lf 1103503968053215306) (lf 2089151) (lf 2089151)) (node (lf 15369789637) (lf 8781587036667273412678) (lf 15369789637) (lf 15369789637)) (lf 3375461)) (node (node (lf 4228112411) (lf 1026940568519524424) (lf 4228112411) (lf 4228112411)) (node (lf 12101460473106039095364) (lf 7674584206371291693076) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 9372022478413690945710) (lf 1143997877296545816))) (node (node (node (lf 1204363) (lf 981868287690604568) (lf 1204363) (lf 1204363)) (node (lf 10994466657705893576714) (lf 1103473178237517846) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 118761350283414) (lf 7305658340891777351716) (lf 118761350283414) (lf 118761350283414)) (lf 3383707)) (node (node (lf 1695879) (lf 139646432870440) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 1103496269324222506) (lf 12953460909) (lf 12953460909)) (node (lf 53332287299617) (lf 891813893100847152) (lf 53332287299617) (lf 53332287299617)) (lf 3522869)) (node (node (lf 5972959257) (lf 1026926274868150324) (lf 5972959257) (lf 5972959257)) (node (lf 869299194036617376) (lf 828743704692031500) (lf 869299194036617376) (lf 869299194036617376)) (lf 1071983720075411622) (lf 3260783)) (node (node (lf 1318945) (lf 1117021358502264904) (lf 1318945) (lf 1318945)) (node (lf 5436383245) (lf 8191246162823429537812) (lf 5436383245) (lf 5436383245)) (lf 1007667) (lf 94567060275244))) (node (node (node (lf 10000375941) (lf 1008889885857579032) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 1103472078994309146) (lf 26941055082509) (lf 26941055082509)) (node (lf 136904298930329) (lf 7674701308757696561188) (lf 136904298930329) (lf 136904298930329)) (lf 3293455)) (node (node (lf 10805715085) (lf 1144034160575987752) (lf 10805715085) (lf 10805715085)) (node (lf 12752191654) (lf 1071953476592713776) (lf 12752191654) (lf 12752191654)) (node (lf 123709890896033) (lf 891820490707484740) (lf 123709890896033) (lf 123709890896033)) (lf 3342663)) (node (node (lf 972878685320454292) (lf 1053965465221333044) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 14161633475) (lf 828753600296828940) (lf 14161633475) (lf 14161633475)) (lf 131407411765419) (lf 3539321)) (node (node (lf 123708011454617) (lf 9372063002007264231514) (lf 123708011454617) (lf 123708011454617)) (node (lf 7449731143) (lf 7674638250666331865110) (lf 7449731143) (lf 7449731143)) (lf 206716307161176) (lf 981890277923356683))) (node (node (node (lf 1138699) (lf 1143997876692123672) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 1103503965234642976) (lf 3288719403) (lf 3288719403)) (node (lf 999920078253867162) (lf 7305703377987562766374) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277083)) (node (node (lf 14161191059) (lf 1026915279751774252) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956079) (lf 936853184352747582) (lf 69823350956079) (lf 69823350956079)) (node (lf 7181492323) (lf 999917876880851032) (lf 7181492323) (lf 7181492323)) (lf 3539285)) (node (node (lf 14832328845) (lf 1053947873035092032) (lf 14832328845) (lf 14832328845)) (node (lf 12027736546106405347394) (lf 7674737324360576057356) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 69826438324271) (lf 9060024331)) (node (node (lf 29140078370853) (lf 9372063008604333998182) (lf 29140078370853) (lf 29140078370853)) (node (lf 12396644407632502259728) (lf 8781623039076013375510) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2089087) (lf 139647037456456)))) (node (node (node (node (lf 286739) (lf 1117018061242564708) (lf 286739) (lf 286739)) (node (lf 10847144907794660253730) (lf 1103473178103300116) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14967054547) (lf 891813892027105312) (lf 14967054547) (lf 14967054547)) (lf 2105537)) (node (node (lf 647215) (lf 981879282806915112) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 1103489671985922086) (lf 1450033) (lf 1450033)) (node (lf 17114603743) (lf 8191291208715307974694) (lf 17114603743) (lf 17114603743)) (lf 3326251)) (node (node (lf 1253527) (lf 8412724198492798189612) (lf 1253527) (lf 1253527)) (node (lf 35738356162593) (lf 1103512764549021776) (lf 35738356162593) (lf 35738356162593)) (lf 1892455) (lf 3506533)) (node (node (lf 6375858207) (lf 1144034160575987784) (lf 6375858207) (lf 6375858207)) (node (lf 129206509461699) (lf 828759098391920660) (lf 129206509461699) (lf 129206509461699)) (lf 16040730801) (lf 105562176487464))) (node (node (node (lf 1597587) (lf 1116976278524985368) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 792716006044074006) (lf 11745468587) (lf 11745468587)) (node (lf 6510288969) (lf 828755800930730020) (lf 6510288969) (lf 6510288969)) (lf 3260681)) (node (node (lf 7600842271574581133446) (lf 1035933474257109032) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557187619) (lf 1071950178057830442) (lf 3557187619) (lf 3557187619)) (node (lf 1585320401054597152) (lf 1071957878195994672) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326271)) (node (node (lf 119307280507029) (lf 126450682888244) (lf 119307280507029) (lf 119307280507029)) (node (lf 1153027619828400288) (lf 7453151215494289850380) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 2040037) (lf 3482023)) (node (node (lf 87046201075363972919787536) (lf 8486511200076538052698) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1495254455284219916) (lf 7969714098252183502870) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 13651140118577370775602) (lf 1116987273641295883))) (node (node (node (lf 13221666949) (lf 1116976278525083672) (lf 13221666949) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 1103486372645683226) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232909840411) (lf 7674737337554715590692) (lf 52232909840411) (lf 52232909840411)) (lf 3227925)) (node (node (lf 14027071633) (lf 1144037459110920232) (lf 14027071633) (lf 14027071633)) (node (lf 12953526425) (lf 134703731900490) (lf 12953526425) (lf 12953526425)) (node (lf 141302345375905) (lf 999906881764573252) (lf 141302345375905) (lf 141302345375905)) (lf 3457357)) (node (node (lf 10404368998033136959498) (lf 1117018059967332404) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 598085) (lf 8191120057635816423436) (lf 598085) (lf 598085)) (lf 130857655943338) (lf 3391869)) (node (node (lf 2885984291) (lf 9371972933313251541088) (lf 2885984291) (lf 2885984291)) (node (lf 14966989007) (lf 891813891356016662) (lf 14966989007) (lf 14966989007)) (lf 17249018073) (lf 1053947873035026443))) (node (node (node (lf 614411) (lf 9150566928849641881624) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 134702523777060) (lf 3154468903) (lf 3154468903)) (node (lf 1810651) (lf 855785095410728998) (lf 1810651) (lf 1810651)) (lf 3211553)) (node (node (lf 3556941843) (lf 1144008871808237612) (lf 3556941843) (lf 3556941843)) (node (lf 1432213954964602910) (lf 1103490773510832196) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15369789635) (lf 8191327250706466537534) (lf 15369789635) (lf 15369789635)) (lf 3473755)) (node (node (lf 14832279693) (lf 8412697187890150195264) (lf 14832279693) (lf 14832279693)) (node (lf 15503777987) (lf 8781559983183671934988) (lf 15503777987) (lf 15503777987)) (lf 13503584176538181550126) (lf 83571943833624)) (node (node (lf 55528894275589) (lf 1103463281961631756) (lf 55528894275589) (lf 55528894275589)) (node (lf 1728595) (lf 7453250302382673575962) (lf 1728595) (lf 1728595)) (lf 14093884496544902398014) (lf 1026940571136852058)))) (node (node (node (node (lf 1106053) (lf 1117019159478976523) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 1103489670777962516) (lf 15503515811) (lf 15503515811)) (node (lf 14967054487) (lf 7969849211738563002400) (lf 14967054487) (lf 14967054487)) (lf 3195139)) (node (node (lf 1302673) (lf 1144008871808172072) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 1103503965637296166) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14967070879) (lf 828759099868315690) (lf 14967070879) (lf 14967070879)) (lf 3522861)) (node (node (lf 18143619768341) (lf 8634103141776224976940) (lf 18143619768341) (lf 18143619768341)) (node (lf 1441187619047604256) (lf 1103512765488545886) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 13208400242012120989734) (lf 3359083)) (node (node (lf 14966595743) (lf 1117015860944044104) (lf 14966595743) (lf 14966595743)) (node (lf 1053955576127045770) (lf 936849887495585812) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 17248690353) (lf 125353654517800))) (node (node (node (lf 106501) (lf 8043555118842196099096) (lf 106501) (lf 106501)) (node (lf 11745452195) (lf 1103490770423824406) (lf 11745452195) (lf 11745452195)) (node (lf 5973286937) (lf 7674638258362913259556) (lf 5973286937) (lf 5973286937)) (lf 3195149)) (node (node (lf 3288473613) (lf 128649974579240) (lf 3288473613) (lf 3288473613)) (node (lf 169328347856916) (lf 1103489672657010736) (lf 169328347856916) (lf 169328347856916)) (node (lf 123710025179345) (lf 8191237171017337569328) (lf 123710025179345) (lf 123710025179345)) (lf 3440961)) (node (node (lf 101715631349909) (lf 1008926169741606964) (lf 101715631349909) (lf 101715631349909)) (node (lf 5033746499) (lf 8781316788803793485836) (lf 5033746499) (lf 5033746499)) (lf 61030076604459) (lf 3162487)) (node (node (lf 15100813471) (lf 8486529214475047567450) (lf 15100813471) (lf 15100813471)) (node (lf 5436465227) (lf 6494001593950499291158) (lf 5436465227) (lf 5436465227)) (lf 16376414418) (lf 119852807651339))) (node (node (node (lf 1368199) (lf 8265006119719660945432) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 1071941381964808218) (lf 95119232770189) (lf 95119232770189)) (node (lf 12765696388194831515674) (lf 8191291207615796346916) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3277079)) (node (node (lf 1543675923) (lf 1144039658134208552) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261784) (lf 134704671424600) (lf 136352328261784) (lf 136352328261784)) (node (lf 9445746397716005126304) (lf 972886383511928902) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3260753)) (node (node (lf 1269907) (lf 1144040757645852724) (lf 1269907) (lf 1269907)) (node (lf 15302435010) (lf 909828289194442764) (lf 15302435010) (lf 15302435010)) (lf 893035) (lf 3506557)) (node (node (lf 11208532131) (lf 9372063005305799114848) (lf 11208532131) (lf 11208532131)) (node (lf 16040714443) (lf 7674728322658879438870) (lf 16040714443) (lf 16040714443)) (lf 1007723) (lf 119852807815179))) (node (node (node (lf 1663115) (lf 9150593950447406153752) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 1103489671851704356) (lf 7449468967) (lf 7449468967)) (node (lf 69825498701903) (lf 936849888703545382) (lf 69825498701903) (lf 69825498701903)) (lf 3162407)) (node (node (lf 10268876947) (lf 981879282807144492) (lf 10268876947) (lf 10268876947)) (node (lf 17114341567) (lf 1103503967650562116) (lf 17114341567) (lf 17114341567)) (node (lf 15772442787) (lf 7674755369545411149892) (lf 15772442787) (lf 15772442787)) (lf 3318163)) (node (node (lf 120956615032972) (lf 8486511185782886891584) (lf 120956615032972) (lf 120956615032972)) (node (lf 48933166964805) (lf 828744804740546580) (lf 48933166964805) (lf 48933166964805)) (lf 16040943791) (lf 981868287690473483)) (node (node (lf 125905692565637) (lf 1103472078054785036) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 7305793443383040573466) (lf 1728707) (lf 1728707)) (lf 140754603065534) (lf 1117012562409111563)))) (node (node (node (node (lf 1597573) (lf 1144042956669141003) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 1103512760522489876) (lf 3288670247) (lf 3288670247)) (node (lf 14161600663) (lf 7969885240535582031904) (lf 14161600663) (lf 14161600663)) (lf 3350935)) (node (node (lf 1433739) (lf 123151745187880) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 134702523826218) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843297) (lf 7674728333653995716650) (lf 1843297) (lf 1843297)) (lf 3391797)) (node (node (lf 5972893719) (lf 9371999926323713490988) (lf 5972893719) (lf 5972893719)) (node (lf 106115691323553) (lf 6051198665889813790732) (lf 106115691323553) (lf 106115691323553)) (lf 16040911015) (lf 3506539)) (node (node (lf 12819095703) (lf 1117018059967332424) (lf 12819095703) (lf 12819095703)) (node (lf 5436432453) (lf 7969876226739257507860) (lf 5436432453) (lf 5436432453)) (lf 974931) (lf 136347495235595))) (node (node (node (lf 1409392645) (lf 9150359763266782461976) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1103503964563554326) (lf 1417261) (lf 1417261)) (node (lf 66526963769369) (lf 891813892295540772) (lf 66526963769369) (lf 66526963769369)) (lf 3162383)) (node (node (lf 663569) (lf 1026940568519524392) (lf 663569) (lf 663569)) (node (lf 12819308695) (lf 1103496269726875696) (lf 12819308695) (lf 12819308695)) (node (lf 123710025113761) (lf 7969903263730184568880) (lf 123710025113761) (lf 123710025113761)) (lf 3211591)) (node (node (lf 828750302635278484) (lf 1117012562409111604) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15235326147) (lf 6272613637970259607564) (lf 15235326147) (lf 15235326147)) (lf 109412288167125515646877738) (lf 3424633)) (node (node (lf 12953329809) (lf 8634112174264247173210) (lf 12953329809) (lf 12953329809)) (node (lf 5302214727) (lf 6494019608349008805910) (lf 5302214727) (lf 5302214727)) (lf 8121147495) (lf 128652189450292))) (node (node (node (lf 1188972293469110276) (lf 1026904284635660312) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 96768634470540) (lf 134702523744288) (lf 96768634470540) (lf 96768634470540)) (node (lf 122610245066955) (lf 8781650068370359042084) (lf 122610245066955) (lf 122610245066955)) (lf 3522841)) (node (node (lf 1812127763) (lf 1144050653250650152) (lf 1812127763) (lf 1812127763)) (node (lf 12752076954) (lf 130854232744046) (lf 12752076954) (lf 12752076954)) (node (lf 6913040483) (lf 972888582535184458) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 10805797005) (lf 981890277923422272) (lf 10805797005) (lf 10805797005)) (node (lf 125357547602052) (lf 7969849200743446724620) (lf 125357547602052) (lf 125357547602052)) (lf 892973) (lf 3408255)) (node (node (lf 15235080355) (lf 9371999957110039068772) (lf 15235080355) (lf 15235080355)) (node (lf 8781650092566125297862) (lf 7969930271034297679894) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2105589) (lf 126450682888203))) (node (node (node (lf 11610988677) (lf 9150611964845915668504) (lf 11610988677) (lf 11610988677)) (node (lf 12819243183) (lf 1103500666968145956) (lf 12819243183) (lf 12819243183)) (node (lf 12913153249393756454942) (lf 7969849215037097885734) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309863)) (node (node (lf 1252017190694215698) (lf 1116987273641525292) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 140200686117039) (lf 1103500669249847366) (lf 140200686117039) (lf 140200686117039)) (node (lf 1603340847750594596) (lf 8781587035567761784900) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3490145)) (node (node (lf 2214846487) (lf 9371972915721065496640) (lf 2214846487) (lf 2214846487)) (node (lf 5973286983) (lf 7305631310497920057364) (lf 5973286983) (lf 5973286983)) (lf 17114718415) (lf 1053925882802143243)) (node (node (lf 125355399856260) (lf 1103490769752735756) (lf 125355399856260) (lf 125355399856260)) (node (lf 5973368853) (lf 8191093047033168429088) (lf 5973368853) (lf 5973368853)) (lf 17249067257) (lf 1035951068658057312))))))
set_option maxRecDepth 524288 in
private def p27588 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b6e35886da8def1bdc39546f58e521bd2339c7290ce5185e3a586168ceb1d2c33a45dd8eb2177239bc7570bb91cc63a785dc8e0b1d542ee461b8ea617722e1c7370b8516be39885ae89d31c1427440158c36005230bc6170029184e30980149bff02ec6ff4db981be36e2723c17d1c8d358e03a8d629ac301d46b0439580ee0e52040c07101010e5e03b8396873701dc1cd421b80ae086a11ec07504790dce02c83728a1b16ec2864dff9bfe017a723c06b1c8d397e27a80329cbb1a8c34ac72f0d29365e05e8d969cb716242f2429784d6030418782968ccf01b40c3866702951b0606086c08ccf199c1164e59893a1a2e1fa846a8ccf1a2c33346618e921982020c069016e091c020807a9caf035c08b80fe9cab01cc0ce8e429ca7015c28f821a9ca3064c0574e4f83ae07fa322c10701d5024604886450e521bd423f4e4d850e161a725c3cf0b31392632280909c8f03640a54e4581a20f340574e4381a239061e780ae8d830c3c0d546438122190c39c86c11c4d38fe6d986289c7b01bc30f8e2c9b8337040484d9984de366271dc127035938e603a827b015d0e6603b83988c7f024431f87490c52018c00282029b5b0aa405746519b5a194271bc0611c6b001c1b2439d80ee0e7235ec6bd0e921b4c1f34e3380ae09f40574e31830e01ac06f8dc29c4b38941ce46478122191c717c6f70e5615ba716c3b7066e38ae1be83669c5301f41314e239c460242713c37d06d5389601280ae9c47190c31680628c9319240484e21823a040269bc4a51a6d387e31686d49c3b18fc0484e1b8a5207ea70cc23f0531080e101820e8e671d4439985ae9c2f087401d805e8d3718b434d4e15823a02ec10f82690cfd384e187829c9c2312941f34dcb8bd215ba33fcdcb0dee19fc106800f000a36826e5c6310cb2372a6e0cdc10421383e08e81029c1b17a417646ad8e521ab2705c23f0559382632a86648d1b1bdc3464e0783f607fc702c1d904bd1b1e35886c69c07012412b8e0183b207e2320c641012136be0488daf029534de04883e71a6e18fa6ffcdd7035537f609b82d69bf702cc03d80611bf318b431c422780da089a6fbcde30d071a0c3a14df5852a0c62345c7290d1537ce02681d7054e07e26f8c5d105ad37be34686f70c7537b6064825905591ade39f86b68c3b187436d4deb809205da6f4c5c91bcf177439e87510e9d1a0e3978683044537960dd832a9b130fc421c8d888c4b18943724de38b7a1722375c7510dd51cfe3a0873e9bc3191c04846df8ea21b7a310c6210bb91d6e3ae875b1b05377e1e880ae8d0f1d243434ddd861a0a726edc0bd1b8537660e88511042519ee39c867a9baf19c4316c7390c59365e10f8d969bab04740d54dc5819e132c0e44d978072017a31bc74b0c6d34966cb82988c4f16bc2ee8d250e6117be31385ee8d131d2c3444dc19b8a19ea33bc0b7048e0a6230fc6c70c3b024430f86488c2b19dc33f86150c3a18a43628dc09ba7190c0484619812218fc32186150c3218a43608dc19b82018a6e8c7390d81373e33f86f70d8937360e8820e9b97017c00180fe9b9301dc1e580ae9b8f371c04846558e7219526e3c6551b8b1ce43214dc38122190c30c865502091a7630e869c9b83001c1b34dbf8e9219426dec05f1b2b02446ca86289b771ca43334d9d9b3a19da6dcc18501fd36de14482ca9b6b1d2433b46638e96198a6d9c7490d7936c630c86c106c936be331874b0c8136b630a8dab8cda06b26d4c0970559369e06f8da58122190c6d1c6190caa040232bc6570e5219f26d0c0ff00be367e3288d9d8e9218a2326c74b0c99366e30e867e8e331d4438c42038cfe024430e864683f707ec00e82029b3307441064d9781221a646cac7490c7d36062de8d810bd9364e00f803103f136462e08d8f8bda189e3ad86270e9b1d342ee4d178b7a345a6c6c6010af217da6c5c1df0b6d362620385cb8dca172c312c6250e8936063ad86271b01361e08782ca9b0b16fc2e34d838b7a35ca34fc7510d3d188e39f86230d6e0c426c0c73b0b8d35fe14783108ba716e430582d10ba535f66a280329af7076402481fc9af306a41894d77895235d636f87510df535ce2ea85ee9a8f0adc350c5dd1a8e1a8239ac7350b5d1b863a086e09ae31b74374c75d0dd135be374875d0e7535b606682ac9ad7070c26d4d698e821a826b3c32d1acb0aac15180ae9ac70784143823c9ac30a0c11e4d5f89521cfc3a086fc9abb006c01783589ab707641704d5985ba0b8403a81d9050a08f269ac3411a69355e03b83d306820e726aac26b05360bac34c86a98e921aa26a9c6c31aa31ca432b4d4f86e614642db4d4d8142029c0194d4b8a0a35262ee870b1a8f1d043a94d4583b616da6a1c5d11a8304f42244d3f87ba02ba69ec5b5084934ee09c84488de71d243794d398b72174a69bc7490da534d603b83d30729133e26784c70bc912f625e84b30bc934be03b833b1a5d34ce1e68d3180b20ce41b94d2f87960e52696c5dd06221d3c3a886b48c431d4c31186a10e9e188439e8d109a5717641c585571a531144693c5dd0dd234963ae874c9a4717642ab838b0a7934862e484ff1a3f1cf4384c7510e1134762ec855f1a37092c2ee86950e5e1d5268cc5d90716115a68bc5c90bda1cec68ac75d0eb5344e21d85cc9a23172c687c5a10569) (q (ReplayFast.packedGroup 6 0x3d6606b80df1635353e6a7862a9eaf014428581fe9eab01440194f53839e091411347df87a61f7a6e3c17f1b8e040a409c81309513d4629d8f4f85ca089416d481785e20b6a400c32f1d26136a3d6c4df09fd1c4e38987068d971eb440b86070d951f7e1a083728d971f7c40086ca9e031c2c38d46cb8f5a3c0440b43618d960ec21abc357003e0d827a6c5b90c0e17927a5c04b06760d627a4c6e50e6d3d1e3048f018b721792400cf0108e22002780cf0100de01a437786cf07ca0d3c1d64f1f8d9e0ec277fc47509553bee39e8f1c8f5b1eb439e8f1e9013155477d47ad8f5a3bfc2ad8808903701ac0378eea8f5b1eb440d85d50e413cc636f870909fa16a42024f0b86aa0ec277fcf1f0e7a1bac77f88011e163cc277fceff069e1f7a7a2c15b02ed3bfe78f873d0d9a01bc0348eff07593d0e2ac853d8e9a1c5c29e4f41821e10aa79fc34f0dc2101279ec7050e3a14fa79dc4731b053c7e78f84350fbd3ce6376873f0b913cde08782c89e6b08d41704f33885a1342798c5bb1e5f18342f24f2d89da152a795c1c306553ca617282dc8d971c5c3654f278df612a277ac47508a91bf677a86fc9e4b01ac0378eeb07e23c8e37686e1080d3c861fa8f1588de3c5278fc7ad10363c762de85c69e2f1cf42e34eef8c1e1792409c6fb0dfa1b7c39f84070b3e171a3d6c6010f591fc61fa84668f5b3c7440987ad10023c5c3f8846d09123bbc2fa4f1d8f5a200478b87f1091215cc2fa4f178f5a20042478f169b5b0a846d64f179e2e1bbc38e85f500da15842b98d2310253bbe78b86ef0e3a3bbc2aa88091e3716ec2f24f198b66179278bc7ad100201ac2478f1707de17d42b988131e3234643f84f1987ea3c5e035806f1dd61fc43d68801091e3c2c78ac15b08cd3c4e2c0857f015e07041f584d69e23160405741c1838206dc0574f0d8e3a1c12785c06b00de11b47884f0180d601bc2378f108f5b3c344048f010aae157c40987ad09da3c2a788ceeb0fe13c3e17283129e1b156c7804f0b8ae63c1611a854c9e033c0478287f10bca16cc0ad849508cd3c2609d81729e0f17742cd85c69e0b1764035806f1a4e3baa781c23505b53c06035806f00d211bc3f88eeb0dde1b3c1d78eff87ca1f7a77ec1d904793bee037806d1de13be66f385c69def1bb477ac73f0b8d3bce1e783eb015d3bbe037806d0ac215cc7774ef189c214fa777c53d10253bb630885e49dd70fc422b4ee98d8a37446cd8dd30016083a773c06f07861c02772c071018e02ba771c04d03fd3b861b38e3f00c539060cb80cf1c813b7e01f80b500f61ce46df86349dbb16ec0ff4edb89e6152a76cc47102f13b5e01e837906ce3b5671f8060996b0de41bf8cb49da7124c26cc3f508c9134e26c85e109a53b461878ecf830237fa766c18b01fd3b2e285835e9d930fd4236848508c93b1e0b58e6c9cbf13dc72f4345891e13421a1c345068616da762c6c706c936be03682711b5d3b0e6ce820e864b0c942f24ec182da165a75fc3cd06e53af62bf85f49d7709fc066831f05593ae61f884509d6f356c0ff4eb5839a385c759cd9d04193ac61dd87009d5f12fc0e44ead8c06123c2fc4eab870a0184754c6330db60f9a753c5930bc93a962c285f49d4715cc2a74e5180aa3942750c4df0a053a7e05683ec9d3b133c1f64e9b8896053a74cc13d09963a5e2e884489d2b0bd405745978b2e1792749c27f0346390a69fc1a31a7d3a4619983649d1f15d40574d3f851a34fa32bc657042138f601b80b31c793a3625381ac9d170f341f64e898a5e07ea730ce610c513a1e19c83589d0b00c41ad4e7d8e02192431486c71cf93a0e14a81aa9d0318bc33981ac9cff0e140324e7d9c6a018a6d5c7011b5539ee0808e099c12053a73ccdef00f539de01181f89ceb05b4739c5910bc939c60b685e49cdf05b4190c3210bc939b626685e49cd70ccc1b34e698d721772733c03f00f539966a485029cc71ba42284e619b7e1cc272bc0cb0101391619c835c9c7b01ec6f782289c631a6414c4e2b8bba0cfe35c8312867b0cfc19e85b69c4306243804e1d80be367c6dc4e158bfe34e2709c603091e17d2708c6291b7e04026fdc7370dfe12a26e5c0cf07d9360636887368cf319e46a7c63700f5345e33e8d5102091d7608e8db88eb300dc03d47578792372a2f7c5d50bdd1d5602c8d4e8ea70efc71e466784e2199a3a8c3bb1c211d3e1358e128e9709d4718474980d237ea3a0c5d51a2d1ce60bf8e568e6b0164722473182fe3882397c17f1c291cb61dc8e2a8e5717546c045418bae150229ec5d70a7914fe2eb853e8a77175c29d45398bae14e222cc5d908b111562ec845488a31764228414b80d6052a114c06d0451053e035814e80f701a403d422d80da08b22f5c5d50bd5115e2ec845688a7176422945ed8baa17b22f8c5d50be108ae036822a829b01ac0a647298e821cd2385c7410e151c863a887308d9b1d4436646938ea21a4a327c7390c9d170e3a485c289d31d2427447018e923872309c7490c251aee3a487208d731aec35c46a78d761a9a34bc6bb0d2d1a1635d86848cbf1aec32f46ff8e021bfa378c7010de11b9638086e48da31c04368471d8e5e1c7238ac72f0e291b3e39786ce8d931cbc364470d8e5e1c322d7c75d0b5d1c5e3ae87168e271d7438946b18d621cb237cc6b10df1) (ReplayFast.packedGroup 6 0xdfc053809500ae14441f68c8ca0bf10bc1f284ad00b2015c6828c8b0b2a417c65e50618d3e0aea82bc3e5095a415c2178059174616545c880571716417e10f879d1abe173282bc3e506fe0de48198b9d00ae2e342568ceb170e087482b505d804a005c2dd835d142d10ee58e817f1631103e01b8dbc828b0f940538095028a0fb45cb4145828a10ec09c840e88770f940538095085e4172207c4ad089105162568055028a045421e844917a60474609414587ca12b4053809500aa103c0a28781087641761f68ce0a0b33354671c3791995103e21683e5004a005c82a837920b22b4c6718ccb081e0d7428385b6a0b30de402b90590b2a40d46758c7120b7087c6525035a05e40d282cc3e5095a415e409879ca0ab01648198cd4a057385c61f8ceb8a1640aa5fbcceb0e962fda829c5bd0bd5413630085e48c3f187c1b6504b82761122822c5cd0ab2379a6d3c1851b4d40fe012801706b140de39e90298d3e0ad27edc1ed0aba14127cec0a3012a04540e48b76895b12b42e88ed780ae01541654c67802600147704c298aba3f6a5dac05906fa0e045cd4b7780aa2dda5d6c37d0702331a5bec6291b660d92256c4ad175a1dc42978ed718ce30a402b801700462df40ff8bb50efa30ac191822118d52ed610e821f176a0c8c61c4ed7895a1e4a634c0f10819319e5d684ad1852319c3b880a3012a072400b80230efa08748148bb498cf028c04a81c900aa008400b8769208a2ebc08c8c68895b2eb461484ad0ba6028c04a805900ae005c01181c906fa3b5c6458c670ed13b5e02c805506fa2f6c08e8c1e98d303ec5c04bad9ece0b4c5d64c678a5e08740ff8c509853413c02b805505a60b2a613c3331dad2dd602c8057184e088463344ada06e0b4c256478f80b20154213476f80ae30a41108c688e071a8c15a469b8d360a62256d03f095a41343b4801700461c0c10e821f0ede40a462a476f802e008c2ca852f03fe30e2381c52f0edd12b62978f9d014602540e4903f002e008c0ff8b7520962ed402b8055043a1e543c79045095a1c0c35c831320a30b941664bb580aa2ed408e8bfc96eb005c010877d01f62dd23bec05700aa2ef408e8c068edf1dbc3b48057002e008c0ff877d03d630aa5bac05700aa047c0928b74a09f412c826c779085e1dc2825c43708661f627cec2d1206d2eb605380a300b2015469c85ff093a0fd42134b7d8146025402a81151f3a047c0938b7d17593e7608a80a3012a01545e9811d18262df67ce81c896ef2df408e812116ed2df65be81191759345e68b8212a093008400b80faa08f04645e850458f2a06a43c7504388de056c0b950418fb21dc40d487c4a07f174481b503d84a60ab281dc46f0bc940e602b8055060e0b3281bc05900ae009400b80230a5e0d740ff903319aa31dc6658c4106f208743c9503580ae31941108c24a067029c818c09507d940be10f821d186140b602c821d187d40ae00b802303fd40a629781fea04f11741ca50258a6e08b271bc62f0d860df471b50239b3e040a810c2690405185630a820ea03f073413b820ea03b35341b9501b87b60dca80cc5211f253af63008ebca02f02ac04d81330391405619d8394816f09b405b8dd2a02706346f0501187ee0d242db500f88c234d2806c26f0425402e0c280df022e39ea804c2290d1e1ac42b547978f2e15aa803c5b7200b0f5c2a18349072d400e382871d0a71400638e86ee9fff015c10d8029015d3ff639e870909f93fee2bc85f49ff3157c1d54ff18ab63fc27fbc3531feb138427e4fc38b3e16847e14ff388e2135a7ddc2fd1f753fc61a884fc9fdf16842e44fed832a3d727f5c3531e6110062d484010a053fa626f855b09fa0eac368870e87671c1436783b29fcf11d422842518aba07a414a82509fcb33441bc8cda9fc731c41bc8c729fc3318c63a853718f93f7e30d8d6905693b0e76180629fbb0e846654fdb83d214127ecc07700e611bc2344fd79ebe12aa7eac4411a713f4e37284049fa301c4013801900e603ec0bb4fcf86aa10127e6c071003201d401481ff04c13f2e038807504bd1a8e38686a28f7701c40398fca8f2f1bdc6f0478d8f1a079c0f687968f1b1e340f487ba9f9711c40e181749f9310cc7e3c3f1080d3f161c5853e9f87101c15b8fc18d4e1b9a7dfc071004e006403980fb02e13ef6038807504c13eee30285f89f7311147dbc6071a713ed676e82609f671c1438684fc9f631c7429d44eb89d616da7d7c2611f5b006401481fe9e1b3c3429d4fab87e211d46954fa9891e13527d3c47508a53e9603b80730d153e8e7a484049f4315cc2cc4f9f888a3e763058d389f370a0c0ee821a9f3309f47c94f97809602026c8c5d50ab2158c6c841e18b6e07841704f9580da099c6f04f9383ae086a7c8c0cd06460ab27c7c3c3066e14441b64f8d8a220daa7c5c06f07821c027c4c11f02053e1e25084809f0b14cc11e4f838b8217b27c0c0cd1eff06540574f7d819a3dee0cb80ae9ef333341c08ce09eef09ec2a5823c8eb71d6c39d4f759a3e17227b3c0551ecd3dce27085029ee33d740578f6f80e60b827b6c3a1073e2caa7b5c337077e0dfc76aced506c93da6599811f16313d9e02c84289ecb0f6c2fa4f63819e031c5984f61809a03ea6f7c1d100f637bc1134f5f8dfe1cda7aec075050a02ba7adc54d1aad))) (q (q (ReplayFast.packedGroup 6 0x5141c38055179e04645c88eb519aa02fc02b8c731aa218bc81542c58f7201641c3805517223ad466a842d00ae11cc25683e5100a2e343e482e505891f2602c8ca7034e330c18f87c90d6f0c5c35b85cc971b01643dc838717223ad466a83e500ae2e346394b9180b21ee41c38c8516f240ca3dcd03f0f712e2e25c8e7496eb063407f47b9870e01645ba87ff1a8601641c38b750ffe1ee42628e6c96f312fc7b34b7580b22de45ba4b7f89960fb25bcce9917b52dd605380951d391ffe3ff8385070633c23ffccf3070234123a1c18b10290e1e1c38059207e0d3c60c44c386b22ed21c3c05900aa0e1c3a184c302fe2f641c087fe89870514090805900ae01542618c8917b232ec5b3c0d70979130e0a28121017600e402c805707020f940d686710c5a017c2618b671b2e33ac6404b6780b233ac65847438e860f941c08145024202ec5b3817f035a19c432a873896cf016402a87ff804a005c1ac8bd48e870e1c0a2805700b232242c68d0704ee015402c8bd900ae322409080bb0072005c01186c91c2e313c0fc823f04b2094c5b38def19411b2606b8e60897b39846cb4387870e05fc02a805903062f7451b84bd20650e1e0538095070e0fb2261c7ff00b22dd410e8c34870f05141c386710c5a048402c805700aa130c5dd80d71b45130e09080bb1c2e130c264c4711e5d130e02c801700463b7453c43f3802e39da1c3c49f028a048405d81ac863b156477c4145996e016402b8b9d028a31cc5d08b8a828b0c7401e8b9d196e051402c83f30d92130c26584c90e86060c1c38779959a17921c3c0bb093e016402a8ba116f216545c8821f070d1d0e02c8b7f1742303a364c0a720620fce18e8381173a32dc02c8cd517422e8a1c3c11d18350c765ce903f196e051402c8cc717362bbc1c3831d07e63b1c60c43f380b2331c67883bb173604ec02a8bd5023a0fca18ec05919e20eec05f813b00aa2f5418e8bb5094a04743bc431d80b2015c640805517aa028c04a81c9063a05745fb438780b240fc5ce8cc7196e2e6c09d8e97207e2e7402c805517aa32dc2658c19023a0f846638b9b027610b41c385d10d921e04204c7430b990fce0c6842d093e11043c085cd0e7a1b7c20483f307e2040423f86f90cb52e761be8379207e32dc053809500b22e74824813b08860fb482c4b9da0ba2e74819904b8b22130c2f2502d80b201542da842a9d6b132c8194d0986fe0e0c6634cf5869e18963128404996f051465ac4731ecd323e05e821f04d2322e3808da50c52000c02f4c85990a0dfc1be8ce0990b335c1c28cd497b72bfc1c18aee8f732bec2d7c38115dd05162d781450f720df41bc837f17b640fc68084b319f52f6e3dc85af028a2f6a62bc1d10405306e740805e982b15740f682bb0d4614125edc37906fe3cbc25c8af48f73051402c87b917b60e0c1c2903f19e12f6e02c8d05070240fc6794b8784de37323dcc14500aa01645c38bdb0b5e1ee425f8c1f00ae322c2ca872f19792f8610e8eb4970f0e0c2d781450f72009400b8359096601645778e728fff0a3c10f8b748f7301646848383207e33d23cac75b1bc512e601280170b760d720eac15b05b905162d781d5028a0de41c0834b00b212e425b8b868973016401080170f7241620a2c5af03aa051402c8025002e1e5425b84b109722f8409d87ff175a332a5f0d04903a92ed660c837d18351e563ca9049027604e460a4ba799fa132c60e4b87974233623cac0590042005c3ca8cd90f7304ec07d47958f2a0df43dc84c309922e1a5d2c595196d2e1e5c38ccf174304ec8244b87804a005c3ffcf1b06b91ee605d805700aa33f45f08c8f02fe33ac5cf8c568f2b008400b811501f516be0a284ad100a16bc5c3842d0f2a1ffc2df85c70e7a1a7c36f8379085a10242d682b70f711e560a281d50b5e2e1c01280170f2a14a41ae479586f20df402c80570f2a01743bc813b20b231c42ca905a970f05142568805086a16bc1be8b8719d6015c5d04b8786f20df402b8cfb190a16545c68cb48b5f0514256880503aa016402b85af086a2e1c6458cf3070234142ca8b8d19792e1e2568059089204ec5d690548b5f05140ea8ba507c212b402c8023174e16bc5c34ba780b2015c8258c7319d640b43ca4ba5828a12b440281d5086a2e948259054974b015c0119069174332343ca4b858b420ada2d7d0690b5e2e125c3c05900ae322c1c28c88970b31441c28c4e83ab05140ea8059170e2e8c5d08059176a015c5c58ceb0b5e2e125d0c1d500b22e1c5d18385174a02fc5da8ba700aa2de402b8b8b028a12ec5bf817f023a33ac5c28b9f9d02385a5c3c05903aa2e9c5c38059096628647394b87828a075402c8057171616545c68b9083ab05140ea9033170d2e3610f8794970f0de41be8b9d171a33ac5c34b8d80ae2e342d7c21d0f2907561bc837f06fa009400b81d506b22e820eac025002e07541ac8b9c83ab009400b84b706b22e7a0e9c1d503a616ba0a2c49f0289204e3618dd11aa2374c00481008f3b13842aa84fe828b415c3ce84ad209605123cec3e520be0dfc409879c902b09d433f479da0be0dfc1bc905707ca12b402b802320ca205483190670f3a41a62858ee2a0cf33ec2c58d02a0cb015c01185291dc61e763ce8c8da0ca08741108c8d0b2a31aa832cc2b18aa087c2ca8c38a0c7) (ReplayFast.packedGroup 6 0x175c270855520053ce679c85c6a097095c28650478b3e35ca37ec6fd095540fe2ff85f8a06f008c3f347e580461f923e2c0230f8940d601187e0897b00bc25e502b88621732443c88701e210e48155033886a2642818c0f11b1140ae7e18d889de31554778500d975627827fec1491dd53fee16b8a6e9fef07ac4614fe9836602ba7f2c6e50e1d3f56800845697cb1d346b086e917c93bde77b8edc9b5f36bc3b04fc1886210d44ca4fa988623be267ec5c70e7a1a7c36f8cfc9f3f16b42034f8da06e17327c3c5d51ac53e164f489c30baa3d7a7c0c73d0b993dce390861b0e7a35a45c2cb850b913d9e7a4840a9ebf349c76e4f438b72404279ec4e71ac13ce6830873c9dbb0fc47f34ecb87e23f9c2de8f389d8f0fe42db4e9d87e23a747754eb5885a10a274ecd7108093a5e17287949cef0fe40754e6988ea1e52730c9d308ea270a723c01f03fd38ee30684d69c6f0a9413143159cd20c526f7c04d04c51d6e3ad85c69bb3139c2b185409b9b076428645cb8b9610126d7c73f1bc5365e1538b8a9ac71c8439e8de29ac3175c79e47b380461eca6a7c42f0862267a683c42f0862269a682c353183133de2068fc105752eae2eb855519ed2ea65c08ba9094a2eaa67ec4070b5a0ada67bc4e11e7933ce2ea8cf18b7a3be2675cde70b9914f62eb853c99b310bc2188932998717542eb895a996f01447654cb5830e36ba5d0c0bf17412d9e1eb8b668ca302ec3284cb1817e38da05bc069016d32ae1a88fe8994302ec71d4c9987763e1a644c27105dd1d4e05f8752990f15547fb4c85878e3e32640c27f1f01319e3018fa8983b09c4113475181861d423a7c0c10e9d306e1398dd88e9300dc3a444d988de13625cdc05117351d960ce8764983315547b942fd8c0a0bf225cc51b0971302e3048fd4981318047fd42d585aa3e7a603c5451ac530162ff85f697bb2f74040801d003e08f4056839697ef144430a4be58b52115a5efc15b05c12f7604c809b047a00c41cb4bdb87ba0a1c0574bd98baa1c125ebc5d50bb21fea5eac1c31fe52f4e2eb8f4285fb0bf42fb4bcf83d215743d64bbd805a006c0ff4bbb8e022ed60068364974f367c030429784820a5a30acc670c2917ce1ee81a30be612725d2c1d120192e8e21082ca8ed300dc3b44ba1870a129c1f34b9d86aa243a5cdc2531723142c5c6c1d903f92e2e307859896ff147480d4b678a8e0e5a3bac1dd1ac11da60598d4f00bd19460c2811d0ca21d723b2c3d508c21272399c0cd0992072225ec01f01f512ee11a825a897316c42da8d8b04fa086a162c55b09f9082e2df84df1ffa17220e9c55b1a41051626f85c90e7a1c2439985db09f9008e053809500aa0b1401181d306fe0df45ef83ed00aa074c02b8023058a05141bf8bbd06fa2f7c2ca8bc9043e03b465a8be5097e05045d781210ed1074e1058023058a029c04a8025002e0fb41ac81d2896308fc03d420b80460b1410583792096015425c8a3484170b14011903f03a701541bc837d17ad008e162805903a640fc1bc837d097a008c1058bb509762e9c0c68b8a8417008c0e982c506f20df481f84bd0eea015c6418145023205fc5b38b8b196633f42588ea68047074c01185d10416112225ec1d31d6a082c0e980231d2e082c0a281190eca0b141bc903f03a6015c24f84b716fe05fc05d8b8b190e2d9c25e4b8b893e051408c82c506f2082c0e9842d01ae0f145ba865b08821be43c0847f16ee17325bfc057183a30140c683c50b2a323c6054b7987e210125bbc73d16a30fc43c348058c461732257cf5f095d1f262d9842a8ef305fc3bc47b983f214323b7c6010be9130e25b83ec897b05fc06b865116ea2e92105c20b03a6110c819420b858a0df41bc81450072074c011813d022a015c3ba820b098602ec25e8c830d92017c7538ceb0edd12f605d837906fa1dd45b384bd0d92385c3dc44bd86f20df43ba80d719d63a9c25e8cb28f733a9c61b44c386f2016481f8bb484170b1401181d306f204f408a8059004a005c261903f04151e1e36f840484170b141bc837d00ae320c0bf80bb028a00e406b80a7004a11bc1ca8cf700de0efc19b87311b4a194c32d86170d8e082c1b6477589722bca0e9c2c506fa0dfc1bc87b90f92051408c82c506f200e41bf80d701da015c02a880502821d9465a8b51091e12143c3877507e2175420286dd0dd2114422983bf066e061408086530cb6198c30b86c706da17040e98e47180d2d46162837f06f240fc680480596f21f26162837f06f20df481987b9a07e33ea3bcc0c11b4912b60b085e4804705140118119095a0b1402a837f17a512b60a280ed00462ddc162805506fa3ad48234023804602ec05e80b3058a0df41bc84ad195632945a88b8b181112b62ca82c506fa016481f905880470b141be805900ae008c3bc905918ee385c2564779828a008c162837900ae1de46388d970b2a32923bcc1450072008c02f859519d640d2256cceb1881008e81f8022870f035c08040a5830606b2011c2c506f2015c638837d199618c434e86290d7636d405280590046162c2ca8fe5194a0f1c288826d043e0a646e6856b047e3e1464c42c5814e025402c83870f722e441628bad16fe3352162c7b900b20e1c5c882c5099a13143bc42c58f72051402a8059179e046406b82c519b2063408087b900b2)) (q (ReplayFast.packedGroup 6 0x3b2c68386ed1e7e269a4edc9b11186262c1a783e51966087c64149b7938a27a44f289a907e23f047af46699e42010c1c4866911eb0e2447a89b713b6241c4e949db91ea3b2c2ad8f84936f270c483c55b1f0d23d64e289e913aa17641f884310cd7156c1aa8fa28cd317844dc89df213a089e76589ca8087010c30385b91e421794297847107120e641cd83cb07ae0cec29682271cf2175c2ab86691f56420c4e44669935a261c67f89b6844f276c8194043844e010c18ac5bb099107be23885e480873c84113853d00860c540f7453d87960e6218ac60d07120e641cd80ad20d200c411e828f0c1a14f43348bd50aae175c7f981a705b60b9418a897d1ee623d229ec60d1fe6070c842906e83df010c1138f2107120e641cd809b079600bc00f80811a2242a40f788ed2112253a0f7c60d08e23fcc0de84d101f610b40bb8f1d029235ba021c2271e42426c021860d07120e641e583d720d20a3c6cb823f0cd207bc2ab85d70e6e3d4c29e41ef8aae07bc4dd46698c1a155c679842d0c9f11c42684043a136089c790860d1aae0e241cc839b0aae0ed41e583d706620cec6cb847109a210b4021894f127e0fc43344043893e347c1f88f1d0e7a1b7c3758907080e10142288eeb01b2010c23e814b0cca19ac6e8864f0db60db407a811505ae33545d680bf07cd347e306893909c211c47998d1ea137089c790909aa14b01441ae509b8c1a0e641e583d720d2365c1478557210a41f44f050858aae175c39086b50e7a421483e897ea10b173418c842d034e134a4edc5570bae42bc4ed4f53844a1bc47a95033937a39e62aa907c9bb341c41cd49af8ab21cda483c6eb0e323bac73c8dd88bdb175c4819085135d0c767658431063a16f448384e70ac6171c39e873b0e3234542a08f4f0bd93ff621a84311331089e11385d707123ff47e190330aae14a43a6909b13a140ce790839907360f2c1eb833b0a523eac4e0898d19ff158c1a783e519fd3ff611385d71e423ff481989ab138e275c2ab834f085e42461f88fa2a0673c841cd833b069214340f185d7206626642ab84350c4140ce79084310bae0e6c1a4833b0a1a078c2ab86209ffb3c844a0895d12960fc4218852912ae24d47afc34f0c4a361279ec3551e611ca60f48d208cd30d5484886e30809089e1138f21071219a47af87290bae3cf47fe855521613cf61f885d70b7a3b2c819855509c23cf430d8cf30c4e100c38590b2a067243c2ac903319e51ca61c4872912163dcc7fe47298bae16f4852855509c23cf430d8cf307fe1c2c394840321670acc60c50a5920a26b42ac900d886233ca7afd00d214a175c8598f5f129142ce85285d71d9642c44a1500da14a175c49b8fa9127d19a61c490b3216a175c33489e1201a1554857466987e2175c85b855520062eac79e861b0e9a09cc077873f0dd2114477583c90312052c33486f7211e15ba85bc5d71236273c2ac84310e9a3be4374859d1dd639e46b050b58bae26d44e389bd121a10c42aa81ed0c4142ce2eb90a512a22504858cbab215f1d3411286e91ea542a649c908911c541be4f090891241344685488ee844f3c841138d11047e0e247e1855720de07bc4e6506f8aae08fc0f78fab13753f0e2ab8f869a23089c7908d5707120e6c1a38d11129e24fc1f8906f215d34466888943126e0fc48578ef7886a24aa688c4311a22138468fc3551a3d344621885bd1dee24e2113cf212162175c1c48399076a089c4f085570c361c2c7e1879c844f089c2ab907d139d089e11390b28e4703c467e4227847e155421885d71756186c8018d690e7e09cc6c2856f0e461a2411381cf1a2142ce21885d7137a0fc42ab8fa3069e2682858cf21071225444a0895d12960fc421890af8aaa0d5420286e30e1a1b3c38e879d07623bc40f18079044a098273cc2251cf13ff62eb89cd123226ec2ac8f5e9ee707b482b4f3d8bae3dca4edcbab1e7a276a29ecbab0bae155c806897d137614f41f88d2b0bd234b27a9cffd05c139e60a482e08acf089477841ef86aa175c80187051756159c38686cf0f3a0ec41d581ef1ea602e473c50ad902e0bc41688775058d225e0f58896a113175c84450ab85a20b1a854c5d721122542787c1a71e1d429e26f85bf1a4142962aa855911cd428e1728d7e863b175418e50a18d460aea257c1a9095d427e35c8df4a13b3d344ee509b8e2e41fa18ec5bd06393c660ad8f18a133043c2124f738aaa3dca84bc28f1a59425621a8cf2a127158c4a250918e1a3fd2847c5bf0b9142361f085610b31422e2018c18a1130d542ab87370c362eac368870b076209143ce508787de108a842c55921071c1438e907ea10307b415d50718062007c838507f89ce158c29c507d86aa41ee27085d71f6541e606882ac9e333c64233507785e20b7283ac55b0abe245a839c1ed0f3941c61a4833b0f7141ae1ac850c9f8707ac46f42b9a0d60ae267ecfc319f941be2168422a0db155c6b1506b8b5a102a68fc2c51a3e3c7277dcf311df53ea62de8fa8a0d30f2c1eb8598a0cf07ac3d64cab87ca32aa832c3cb072d418e35286a70dca17742d2840aa0c30d54105c55b0415417e18385f89e7b155c79e4f499e92103282ec34107a60e5a19fc33f0ec535be6b78eeaa0b715543905059860a0b6a3ecc0230fb1415e2eb84e10aaa41566a484fea007) (ReplayFast.packedGroup 6 0x420e17b82dc9f9317542eb89e8846f056c11b4fa787aa0e5a11bc23705c13e760788fc89ea3043c7ba4f3f923a0b741728d730b420ad40f388dc9e7310e43914f27859e3cda6f3c4730bf136466c8856309ce3d42634c3f1069e0f946348b7907161b7c83f8f269acf054c0b08d669abf0fc41c58d59885e31a61a783e5080a0eac3eac6cf0dc51dbe1a78b7889d7357c2e3431d863a1dc466c902d09d6376c6ec81490ede11cc634893f1bce1f52634c771205a197e693888a89d70c7466c84eb0ee240b439b87210de21cf432f87d5127d197e3b8865f1b0605241a590a91ab214323eac929069e36147d187d512751dc62ab855f11d5197e3dc8eeb0716256a275c92b126e1dc41a78d82863b0c747d48f3909d6376c6ec81490e6e1bc437f865f0ede11cc445898d07ca10bc254488b87e2114a3b7c76f050e3cfa32fcef7136634644e944eb9f523ce427590771f3a052416790b511161cdc37286f11f4e2634437834f18d113ae79c888b09d61dd48418237993e0074018823706b2197a040c17302ee031c04050839f521cdc378814905b23e9c4b8898d07ca12bc4378fef821e0b32275cf391f521cdc37882e105b605241728fa7131a42c41a7842f09d60fbc7d14fa78f723bac1c589e891173ce47d4874d0e2e26cc4e9838b0a52222a7cec8170eea0bc41634f8d87e2346279fc65f047a3b7600e803106b10c762dd831d1eea3b746ec4f07869e3a724d8c5d90bae26c276ec3070c02417c2fb8cef980e10742db4b51869e257a3eac3ef09d50c7618e834b0fa91f662cf8fa289d716ec27547d5937e1f5479f87d88fab3e1c6f187710faa1cf42188b50938b0e2c76547d98e421f6439e902a937f175c4e247d9933226d42f684351b050c7618e801d193e052429487d8936f3c1c35382b50b4e168477c47d98fb23cfc4db85d70bba1c84353873d0a6a173421889be8fb33e1c6f1873d0dd61dc43dc87d58aae3b723dcc3f11f4d1dc62ab855f122117b61a789988b9701547ce8023027e1dc229acfef05690c7684185290a6a13c42778cef206a1f6401187e70faa0e2c18e45358a5216ec3dc850d1ab6078c0a490b305ca16dc1f7909b0b9a3e3439e85a70b42172c3758ef91e7e1e5439585ed08ea42ec29a831ca1770d3c4c545ed8746115c2f689b0a173125479050b5a16a425285bc431086a10e442e45cb8b5a16842e550b5886610dc4cb50b39c020b6a858c9c71386242c6c889c0a15f0dc429350a989e2327a84ec913085e23fa84dcfc1086210d44c988f91b2226624abc5bf12ad3bde1f889b299b33364499842f1291336666c8ef6a12b21dc2178864a123008c3b850859d3a26ca841c0730052327a1d9c079076541fe4ad8475127941be1cc903387aa0f5c6b7502d8bb2175c49e5029814612748164fab9f560b740ca81729fef01cc03a82de9fa7024c04e81c91f7d33be0198157193d305e60b8ced094a33ba7e7c07300e205da63fcc1719de31fc0c18b9e9f5705cc0bb80c703913ea62ec85d713853c1e3a38f069f0b0a1c2fb4f75860e32cc1664f738e9a1ba468c4f5f8b7641327a9c33b072d3d0e1c589e49e7f155c2af891e895f10f42574f398aae157c48e4f33837e0cb276ec55f121139e60f382b49c7b068c16e49e58bae1d3437487050e3a11d477a8fe7029216a42cf853f0bde08944f249c58baa17644e24df781da069c0b94ddb860e0b726ecc30705b537362178d838bb242426b7c5ff0be935866f18d1f9a421cf42d590288e0716843814d1185ca188a687c91f0aba277a67fc1f703ea00ca448c1ed03d6224267ac1ed03d62252659c77505b5327e17082dd050a08f25eac60f17a9321e1f284a8990707b44474b6385be08946b049e585ca0b7a4edc04f06b526fe48a81e7119d04a60d4812891eb079c46448c386060b6a445c9d720fe27423b0c4750dda1d8477a88879b0621b60a48f288dcf0a5469646dd8b7216da32fc8c30479188e31185c88a7b175c6f4447b8aaa3dd47fa439b86a6321c18ccfd30e1d0b9e0f681eb1115010e0218f211d7a0e62021cf210086081e7a1839a8087081c18a8042841303c420340e181e23ce2021cf210086081c306853d041221b41f88f210a7a18341c4888712b220742388ff317aa13440d381bd130610b444280f1080e1b7437386e90d72197c353845106320c4c09482b708fa11ec17380e11bb5221e790853d0c1a16f444390310a7a18342388ff309a206f4216887d0ab633ca443c3f1129a11c4268842d0b8e1cf436f8fce90db1834104893d1372270c2de84711fe613440de842d10da03c42e3873d0d3e3fdc15d4209938a256c4f48ff3037a221a103c0431e42081c6ec8208918713c46e642098712230c47a89bf123a27744e9855d041126fe76589cb1222157484a899491eb175448489b9138626c42ae8fa89187277c310c9c512b6247c4f489d50bb215740f684310c4119a63538d0e844f0d546a542099d963e12103cf2100860e2411f8669044e0e641cd83cb20d20d2419d8529051e14344db81e304b2094c4f289c31362230c4df898b1bee0d3c1f282070412327c71e8b62844f3c84021838911ea26e44ef822713b919a67908043071219a41cc839b015a0f2c1a4833b0a5214347c98593136e276c4f2c3f113ca274c4ca8fc119ea378a4f2c3f11dba)))) (q (q (q (ReplayFast.packedGroup 6 0x4a44a544af864e07844a44327810210c42578081064e23ae23a85bd110e171a41cc8390b8d221e1f888398e7a1cec3758d15110e114a394c4e10aaa1ca23adc5bd0eb5102620484fe895f0204193883d095e10c42ae8cf28c4316f42ae81ed1ac112be484855520190c9e040812903c20c9c4df86210aaa1fd2193c081025208dc2188327080f247c68784af12b50c9e040843102b60b84112846f0bae155430d8bab0dc20e2423584d907de11cc2034081846e078404089cd025227844ee89190ab220f47a189ba810307840408913129207b44e98839218102060f0812901020c9c47681e1124220f4485907702921ee437686e11f3a20fc17882cf122d20f60ad8c9f02b600c42378f2107ea1d7e249839708d50c9e04081e1107204a47e4875f064e20f44e1874d0dd21ee40a49076907b078441c88eb064f3f244ae89c703da177430d86970dc23e7444481bb102e0bc41678225064e0a3c125475f82b60b8464f846f19f206ec0ba8bdd0d1502060f08839025202043af8921123a3d0c485475f83c220e40948fc90e9a1ba42ee86a70e421d7c040883d13d225644e184750f72052479f483d83c204a441c8081107a23ae7a188e9a18207b449f488ba15e270241ec8391f921c14386895d03da30641a989aa810307840ad846f05c20204112891d17560e24345408183c204a47e488390bba1a5c0ad82e1044a02044ac898321ce2372040c15b193e007416e82e503c220e40948fc90c361b84237883d1e42020423980ed06aa17bc2cf840a90eb010c234483d92ba07b486048398aba155448e45fd88ea21ba094c129046e20f448788391286272c2ac85d7217226b41f883071bb637647a88149044a21cc2fe859d206120f641c8129046e10c441e88e719fa03c47a8883a907b20e411b8129086242e441e894d19fa03c47a8887c907b434c2189044907304a411b81e11232253c4ee85590bae273439b86e5217226ec7ce8f5110fd1976696829511a904a632e90b9025226c441e891111ca1554390861b0e7a35a45c280f11ea220e241ec55d0252197485c89b1060e20f44a381ed136e10e47a88874907b1574390861b0e7a35a438587f9211e36344a247f98aba07b4840908b136d197685c8129136207844d98ef7060e07844e9891309c215546ed8dd9029208942fec9af0e9a1bc438b84530bfa14ea094d0b90252197418390d508621fe467e80f10fea15547a8883c8ff310c447188eb07e215546ed8dd9029208945ce873d1b0a363447447f5886233aa32ec1290862157418384af0aba10c485c902d0e6e1bc432e8ddb0292222c23986010bf119762ae902d0e421cf46c28d8d127512be0f689b6825342e40f08fa9025223b448e890b0aaa186c3708f9d1ea220fa094c30703c242e47d4855d0252186c370908912b23e747a88884825315740f090b91f5224fc25789710e423d447ba865d10de03f40788433025112be85c87f90fea420c30284ae88131c342044c838c0217da5cec6eb0e32114c86d85fd88e615842fe49c9818a09b469244af9f76054c2fb8499095d25ee8628c18895f16046b2831d9e6602ba113ce630e0d0786257823703c2272c48785590bae16e418e89cf0e9a1c5c6c8852d13910786257897b1222251c0f081ed13621574113497b9e1212bc11b855512f62e7483d497b8bae1554382870d211241cc49b491799660b1a469c0771c4912be85684ae8ee307b43b8489783d6320a3b8c89711dd12be865823703c226fc83a877112f612bc7cf8f43129a245c3a686e921be089446981e7052a34727cfd07513be357c4d044afa0ea181c4c383e5095e373622282d31a7125ee4bd897f1e8625ba3b8c23720ea432c0f089bf20fa37343a687050dd21c347ed8f430ee23e7c47e889306a207ac2824f9f88ea42c444581491f3e427a7edd0cb03c226fc11b90750e0a1c34874895b123e26a41a88fdaa1d3432c11b907520fa43a46af8900a1d341f4844c38b2111373611b907d20ea3732873c1ed21cb0a54125507d846e41d40f090e520fa2422872c1e1219626fc11b90750e0a1c34871893d03da262c1a88504a1c708dc83a907ca1c30f944c750df88ea0b6c17082e5029217bc86ec59f08a53e7e1698d870eea0b826a3c43301e2186c6a386e11f3d436e270853aa1b317bc2d08d4683c316e40ad83f503c2327a86bc5c10bdd20960f48824895f21ac4dc85d7095d43562ec85d71211434e2ec85d713713ec638284e11f614346096813102e53f962058fe51fe9433e1c583aaa19b079c45950cb8b720c72864c4a10755373686483551b9a259a864cd5f071642244784fab82b63eaa84fc863213e22da863c38b06aa2de474e86e302921c742b382e0a0eb155c83a50c58dd21c1a861c35516f23f9428250c18bae35243ce50b3884a109c1ec849c99f3007401690b296cb0d3c67d8cf907422d9278fcf1f0ddd42fe02380fa935f175c4d750bd81560fb285dc56108e635ba84fc1a9213e1772634c3d5073127961fb85b68ee31dc463489e5126131a62178c6893cb0e2c1f889e51ab224d2859c0fb010142c61a783e5085e35de6bb8b78a15316b473c4fd7809605da784c46f1e9937de1a78fa2880f101c6fb8fd6846f14bc11b4cef827a3c2218ec5ff060e3dd46ec905f19de301211bc2370639426e390875f0bd5) (ReplayFast.packedGroup 6 0x11e42f48c5d1846325410e8dfe98273a744da46af84f20bac2b686b10d5d2e7e05c8b9e97c702d45cf4bb197c612945d84bf389da15342a8857517cf41c41ca4baf854e098a5ccc11902422eba4b9c34f132d06960d285bb1dde059c83b48df93d226ac4c089c6911715842b18e9511151d7e29b82288b970d1c1ca41f993563c1c4e341a5834a07e429488df0b7613242e58b77085a06940fc8c9f00fe14a4038850d0b6a13bc27890810ebe25cc16e815b02ae3cfa4b9c2e50f2a11cc26c8d3d02223cfa46fcc9f00fe01c42dd90888b9706942dd84c90a52172c46f84491a8625cc28684f1213125ce0d281f912e6172a46fc1a503f216ec0b685e50b12164c739815f02d208fc264852911be33847bc8cad19d22fcc05f83bd04da01ac4b98c4304420b7445d8d25117222c417284790f2925ce0af825705c1237e64f807f00e20b5c868811505c2095c118850d17ce16d427780eb006640dc81a80232159172e0d281f900fa16ec26485cb07da3dc47458e730796059c46f8d0f05c216d482548df82ce05bc26c88df199a304c82c8cd719be2e645f98ce706f2113c090885a91bf0b5c0a082bf05b9172e0d281f9193e01fc2dd84c90a5201c4857850d0b6a13bc27885cb12e609547cd8cc111be41ca660c4490b6a04ec09a8cc105b233bc075846f1e7d25ce822825a8b9701fc03885cb0fca00cc0ab82e104aa3e6c4b98f791c4a22e24b9c2d701ee25ca2e5c07f047e13240388f85199a304c6708f790176172c0b781630bca0b845f985930b123e6c035817d195a33a4712826d077a34922e5cc13028e172c5cc803302420564433885d10b60e7c7654f8580e20b5c7c280ed01ee00cc67e87b29f0b3e140a08055006542be0d281f9193e01fc2dd852900e242260fa825720ff14241fb4ec78e821e54239804309b241fc84443f79d8e0b6c2db82e507ee00cc81b903500461f943a090ad8ac61f7284fccad043e31e2701c2bf05b507e62dd84c9010213b4286804903f2380c6ad854d02ce396a84cc10f1b0e424e164908b8512086a840c7df1f4e108a814c3d906e505460a88173032603aa46ec8dd210223324b9cf8505ad25ae377869504911bfe4b5897289531cf43a286ff0dd63ae42544f3f9a9a40a4019415988de05623afc42d00e21f9485a803302123cfc07b8e7682b30ff40ac875f08de1194233839702b23532844d093128d420e0aa8466a10323144c088b8a0ff41fc23a8563127541f62dd90759cb63cb2839c033004638943c9502f8abe360a0d2c5bb205d042e0a983050366042c0d2505982de05b40a350459d4e059c170502f8096403619e83589fd322e41f288cc9fbb00e403048df8892042407b88df01d5395e06b817f1b493896712902f184933067f7844891f310c447c4bf98096395a5f3cc5d19822fe45f3803b017a088470e4fdb821e42cc21380ab06e53e7e20985b69f0b041c0a04f758132026c2c34f73935e42d2712c2211c493dc61e783ec9ea3008c3c94f438516086a7a0c4390862217279fc15f02c63c4e08781409def167c2024d9185ae236c63c821d188533166708cdf18f2331466b8ce917e609dc28881870ea536265bb8d909abf0e2c4da49818aae357a46fc15f01d204fa46dc8df11b6231c453883101e216fc6c44979930225e25bbcffd16ed10a6087909908520fdc1b94eed8be612740d082cc8be317c47c189c11d2b11d44e84e63869e26aa4b5c34f12d538f65aa8fdd199136466c885cd1356271c85889d69b231cf43a286df0dfe2de4254c9b521c212a2687cf41089125a66878969085e25e2687c435086225825bbc9ab085e275a4c0cd911a1d25ce4c2898112e62ddc6c24e25a05e31926d7c04f01f536464b8847512f1039e07385b69ac3026c05581c89a3b06e47f4446588de119268ccf4d08de0e52687c971216225a267cc475131a33c61f28cf099e701f40ba49578b92378c4ab4c9f846a2f7c27682350a9a15441eb8c9f072933c61a7842f19f532ce6d79052993f009411a905905b60c0c7b8858d183301f412f4b9d85e63a525c2c4711dd926c621b884c935f10d421c883492f731a4021490d848e1da2474c97b1a3120f61f483eb1ee114e627085388ff31324040440791d226c43fc840720ea33ca3fcc9b111d220f43fc90c70aaa33cc48647f991d226c42aa85d7135e360c38285dd06a61c3435387f919e224d24d7c8e9136220f42aa85d719e213842aa89af128126fe2398ff29363245c04049af83da102248fc3071b19245e1838eac91d3020448b891d1f5223a44e1835516f21b8483a861a91d3245c040891d20ea431c474890a868b180c1a2491d890a3c8248bc081107311c47a6448982a638f2193c30b02a60b7211bc60308e23c4c2fa41e186123e1416d41298c0611c42448f1881030c9c11b80811396175c487855903c227340948d63139d020619381e1046e02044ee8431046e0784193808113ba04a44ef85bd107a26e41f8883891d7183c1964081825202041938237107a245c2ac891b120a10c4475483988ea20e248bc5d7086233c44a8891b136e079c46b4911877a09cc72449098a72400422a47038bae3dca257c70309fd0c9e257832721c624440f6855d010204a44ea85bd1ac1215e4b6903110ad12be1938947064e239425789090b7a1ca444f4909864e)) (q (ReplayFast.packedGroup 6 0x38416b81a504c2098c7cd828f0b2a0fe40d984a9a16a12a20d9c58705ca06cc16e45878b7a11bc4bd84710f2a3b1c31188571c7a11d45a843f7802e327c02980e1034a16ec2858d5d1b5e11bc4bd82d704c2098c1178f9b08e206cc0b887331ac226d42c383f687f311245bb8d9087ef3e6c2388449036605c43998d61032a064c0cb8d311d6a33120d9c2d9058d014e00b81a500a6097c0d98f9b01c21adc6c341b3834a005c02982630a16142412f8f9b07ed014e02981b2862f3e940ac803280a7014c2848f99062e0fde6c385bb13ca0fda029c317002e0fe43f281a50a1a13bc02943178a16005c0d28625002e327c0d283f901c216ec283826105520a3c18b804f20190c5e238846f11be25e47cd87e51fde0b9418282d91eba05c40d383170d6634542f886ff1116398237fcd730b8227044d190b113a11ade39587608c4b06cc13143f9802e16ec1fc85e5034a1adc2c9862504bd1ade00b85bb0bca03840d287610b26097c7cd872a8c8b13c45af43f9802e0fe40d286450d6e097c7cc8d868d6f0fe4312464587f2005c0d282610c4b3e6c6c343f98b7625a41fc90370c4a005c0d283f700a50fe62dd89690c8a16f400b8625034a1f141fbc01703ea07dc64f8b7108e217840d285bb173e16d41fc86b71a9a0fdc04a8e4d07da1bfa5cfc10f08e211bc2db8fdb1e7e04ec0ab80ea8f8b098413180531f360a3c02a90510c45191600b80e10c4a06942dd87c50c8a1adc4b4c4ef13c91bfe12985988d6f2dc467f80528c8b055c07b81071ced014e5b882610a1a08c42da80530066055c07b86448c4b18942388017034a16ec19e83590dfe07dc07c8b7704c2098c7cd828f1fde0b9416c8171034e1ada37fc0170c4a0d640fb81a5002e098c14782611f3616f46888fee8c4b0384238846f12d21bfc78e80e108e225a41a585bb0c4a0cf41f78017034a0d640fb80f904c23e6c238846f1fb63fbc09e8b9985b205c23f8c4850fe12e0622182d6802f0c5400b4b738ae215325b8c07300ea0b82029c0f900a523de1f28d59075616946c04869993a32b41218b5a8f0f01dc5c04017802e02023b0c1751bfa05da00bc0170ec241c483e4761802e16ec83a876117ce13b400b81a50b76396c2a687871c0201347a24787802e0694286906b009e3d123b0c52909da026c0558575072215347cd84ed0a9a038400b81a50f0e21a402687608f0f1434835804f0ec305e40bb81c90e570b647f7409f8126027c15645ed858e3fbc16b442987ea16da19fce5908d10c4e0568760836716ec753401788e20c4c5bb80e1002e058423785e10e5602044b481a70bda14a46e585990ac215dc21490b50fca06e40d9833f015e0b947fb4429885a32cc2398429216d0c4e189801702c20384238846f0bc21e1c04081a70bda14a447b8dcb0b3215844bc8f29067f0cfc2f8472b9ada09ec13f82de862711c4040801702c211bc2f080e117e608e46b685ed17ce3cb42b085290b9a1d1c35c81a70e563ca4189472b8dfe3ca439548f79cc623da4dac0972179005e2f0878708e202042f6846f034a2fcc5f382391e5a162c00b8471010214a423784ed0a1a35745f98f9b047626d40d282c705b205c4027909901f5005e4348017009a054c0b849b588e2020423785e10f0e17b45f38f2d0b1617843c38471010214a42378bf31f3608e407082d70bda06942cc8eed021626d400bcbf300ea21a400b80d3015d26d6238808108de14a45f98f9b01c20b5c27681a50b7614347f782d9067a05c407c906a92e702a46d448699c022fca3c3c0e108de11c4040878717e609ec156809b10d2380247bc921205e271a434c01f072a1634796478789da14342c68f2d0a9a0cec13d83950ec3026c15640e18b76132430785bb0bca2dcc07046af90de260443245ed8aea41a479644a996b633841d38ccc83f316342a640e18c1e038415382f1065903863c380e103f2115e85b90b483f310b4040846f17e638040268f1281c32e7c224808109da14cc237878703c6183c18681a51f7e2fcc70081d9002e0144026817102920b641968d670b2a16341da8f7707120f4c3b280e10952115c0fc44a9936a17b474e44578b9a305c254873d031e1bac3578eeb1732340a070c44901c225cc67c8b711a1503862de8f1d0e7a1bac3b080e1210e115a070c93701c221a23b0cf1d0e7e16f42ea876111ed2e7e040846f0f0e183c0d28bf31c0201340b882d9059e0caa5ccc34f131d2dc65b883a71a0125ce4d989731d3923de5cc8cf111ed2e662af8ef88f0f183c2dd87870bc92e0619d80328f0f1e1c5b9c16120ed1e1e0d28baf0c1e1e1c195832f08de02042768bf30a1a08ec16c858d1eee05c4838804f20d5237e46f89d696bf0074018906a8f0f11bc0d28baf0a52183c18685bb010214cc276850d06962fcc7cd82cf20ee0bc40a48165065a16542c68f2d071241c43b28359072a00d41da878716ee42d47b988db8abe3e1a3c3c4490f0e304c2248c1711b636240c786af18ba087464a478796be2dcc2db83ef0f0e1cf46f1908496f72e645c0811d16f52dce5d485b707de2dcc74e80f1127d2dce3128de296bf310c5af8b73031e06046104b7396e617a45b88c5b1842324c5cf8d0a96e731746118c9517c62dca5afcb5f189233b405c8c7e9887305c6218c5b1842324c10e8ece9887) (ReplayFast.packedGroup 6 0xb6455647818a1e290451a87810cfa14843148a271b6a087480f4a2d810a0a8401080271b5a041c0a18115005e006c51c8a2d0c520ed42dd85b906ba2bcc2c68531161e143c6138afb07a60f642908b05161a2a440c682771f1528b6017801b0b7616e46818e1715220d74298852115e60de457d4143817e02ec532813d15a5041e01080270b661cd472181090855021608a810d0b762ef406a8a7f0076041c0a18a3d010a03fc6a8862f145a018405f8595161128b6017801b0b760d742ca8af507022c22042c08b010a062c5f08ae9057a2a52086c021004e16cc153842d02623b540868109145a36b276ac5b905ae284a755c0bf1d55029633980a49da716ec1308e9521493b3e7cd8f9904c13a56018801f1f693a4e26584489c6f012c71b4e8593fa2bbc82e83a115e139366d288131c7b00441b2489987e23c8c228409d893a0274057470391320b9c456424f8abe093a22dc45b19fd0cfe2ab870281430b9484b409d8142027403b8073067d38061388da49bcf3b8c0b84d819ba2305a6a7cdbb029d33c603a8073060e0b8a62dc4950be906c667881b096e70d543ab4a6d86fa29e2516c42507b2109a3c0c8b1146e28d405f8c26895f156c2574145817e02f455f413182622dcc3c08145085a03b42d9878f1c02109c21283d9145a16e42dd85df0a62148428e8599085a033c71e8c5b06063fba516c5e3019a3f3c6408e33059922c651c859514590ffe53e859514d904c60a2878102622dcc2dd85b90806353c458843519b227341ff88cc916316e466c88b107fe39326a7c1310b7616e4217843119b2353c45c83ff83d60ffa5b9c781037a05124d7c89f128607a447248f58b760d5a448c89111ea243a3c0c14501da10b478945ab8b560ad2254c21f17ed05160928144836f056c83b4145828a16e42168de7080642542dc884f0b7621fc41781eb0f02178c2ef84a9036e3a52254c5e30bbe3a4c1ff8d811aca070c26d84d5065a0be477943ff8b762b2c537831d80a23a140ff4145828a10d4421429f853e0c720a2c43507fe100c7678de70b6212a42de81450c4211ec43089af10c608d45b94ecf8b7610d442f44a9885a1e3c7a084a910cd38fe71f8c169b9715746e544a98bc63ab4709834518ce0a3470084a89d97070c26a42b3846a205a0a2c4df0b7e17240a2873d05661c242804ec787060e145794eb58026083a753c0bf0cf907660ec8c929bbf00ac6ef4e9589221352749c5e30bbe12341f484d09d1b155483d4e6788ca384a731c4991d79316e700878f0b66316c0574e5b9a9e2732726c5bb0b7239066a789909c7b024c05083ec9c6f16ec7224e018b66065c0c98424821b16cc0868425032e05026f3c0ed0bc63f3a3c7c5b30f1d377e2dd801906bd373e2f18d1d015e03240bc4d23837a1352484c9090716348c2d48fd49213155c1c58908873b065c7dd4347868e117c1ce4dcb83da12ba6d4cf311e2d369e11882e0989f0dfc627401d803a3a126d1c1eb095d160e2c182fc86030f74180449b893617e26c8c34f0ab63bea6c4c3f50b9536067a382d69acf35bc7498c049a9b11d48294d43807e02d42af807a844f0fc42708355058a0e2c1134d3d89e62dca69cc5711db534962f181729a3f09d41084bf7878e2fda2f5c4751a2a1ba486e85ea97cb175c5f24d1189a2033c26a4d0f91aa22940f688949a17079c0f4894e8fc714dc3f14cef807633ba681c03b00c134061ea8461202933fe1ea901499f307747294cf19bae017a677c22100bd33b613a870099cf00dc0304cc587963d4a660c5d521b127261de8247139132ce0618e8c99630034009820299430cec7d344af994216742574ca19a3e172234dc0bd0d36018a1a4c5b508ce11ac1a48fa6993b0f541ca4575a0d215d42a54c95854e23aa649c0510f0d31fe24a84d898bb156c4ee4c5b9c820f342114335847208bc0404045866a011400a4c498a4234c2621c03901b202ec0a781f500c1308e0c68386984301d414180ae982f0efc19b8364982703640be814e97e7128c0c18ca0820b06340824be789da15325f1c5730a992ea61728de6973f02f40314b5f81761ce401c8ba696b713cc7824b518ab63be24bdc46f1f5525a61c4854a8dfb069c21886fc910f11d444348df85ca3c0a46ec5731e59222e2928f4290af0ee465847f1830e32223e2c60103c114e62aa85388ec3155486d47578aaa3fd2395c0b51ccd16462ff85908c1311b43f844478c120b4c223411b8236368a37fc2790ead1ade2888f8f1b9e084233ec381007a0182312c67d0c5e017c002820e8be30474658837d1aa21cc400880031da90a960358da6853f0a9414f80ae8b2317d414685f8888f111c69c4587809e0d62254c0cf1bbd11962bf8f1086030a047be42ff86020bfc05743f9890a3f021fbc07d1c6d0c5e08882ca80a711bc02941f58cc618aa0d9c46f062d06960e18ed881c30fc4205405388ca11ac769819d015d005e29481b301c2014c00b81a50b7617942648c9f0c4a07dc0fa83f702b605dc7b0802f02b10fde4bd844905ae164428583f9095106ce02984710892038423782d7002e069464f897b07ee06cc12f8f9b07f242d484f88dc87f3112416b90b719be2d6c1d28ccc8367014c00b81b303ee07d464f80e108e23f4c12985bb20fd06ce1fb8017193e014c238844908de))) (q (q (ReplayFast.packedGroup 6 0x45452f8595010a02ec5698a3102fe06b46eb81f0810b015408485e3021a04540728255004a177c54f8a5f039e02ec2ca8ad309ae068404283b507ba0f6456e8acd03f20df43148d02821b042407280270bc6177c15082a7217e297c76a81211a4a043426d84d521223952086c02701ca42fc1538a5f1daa00946928109093e178c2ef859509ae067420b8a3102fe0434011848d0109043609080bb1d02340a084c0e5004e16e41538109217e3b54098844915ad042652f80bb004a039412a8a9f039e0454086821d151a16542c6805715a62b741de81f90c52340c33e837d02122b2a0fcc27300da08fc3438701045205ec0c18537010a2b6c1ea8ace83e316ec33e815186ae2b2a086c11514be02ec01280e504aa2a7c0e7803b047e017c315867503e223d41aa8aca821338dc56640f78b2a2992072c02500760a9c07280f7017e042403086291b7e07e44fd810d02a227bc12c813d026a27d439c89f084b305444f78131140905462dc810d025a37f44f8815113e907e6072810906bd05460bf8102821303dc05f80e5004a00ec2dc82a7047e045416b810d00f618e46e8862d00c60874546858d1d9e148456e850f159a0ef41b540f78b720a9c07b811505ae165456940f781ca08fc07b410787921c0207bc74903f1039601285bb0b7208fc2ca858d0a62143c0728a03161e03dc548852115f60de41ab8af281ef02cc01d821d0cf2407a072c5b90b7614c42c68025004e0a9c11f80bf07020e141be80e501ee041c08a82d702a22b5c5668daf1daa106408c8a30820f16e42dd85311c2e041c290835715dd041e2dc8a8d152a0b5c09d8135027a283c5138edf14b503de1be8385070216ec31486f307ca0f8c1d0835715e22bd457783d31a6a016420a808508962bdc0bd847e81cb143c0868a0913fe045429089f9043a385c6ce901e804b0094072810707c204241c0858d01ed0426083802501ca094c74a82a7021204342dd90a5022a02fc4fe839f0cfa2804314858d1b6616c42a68a0920ba0ef474889fe8213041c01280e504a63a54153823f0b5e0e9c08481518b720962083c02501ca094c7698151020d0d7e11f874882a3039412980250b7616e429885950b1a34f407b8a0306f2054457d4107804a041c0fcc595140504362dc82d713f5041e01280e504a63a542dc82a7047e041c08681f9074a1d2408a825985ae2b2a0fcc1090b720b5c567410d8b7241943a4811505ae2b4a083c2530b6207e2072c025054e08fc4fb80e5020d042608a874881d716e47fd40e58b760a3c1ff80df87020d7a012c0250c7a096412a85bb00fe16347228a770b62153482e810c804b163447a8024814f012c2dd80ea804b096412a8a6b150609cc2d8854d0c7a29e41be83b907c20394036807101be0a841538a77007a0e7c53d8109004a029c1cb410982120f547be4109950204245398c8100860f7a084c5b9031e1c0431481088c7b096414783fe81cb096414780bf07fd037e15082a701be02ec0598a591bda27d206fc59501be03942c6863d04b229dc53e8e3714d918f62dd80f706bf0d5c53b40f78b62094c47a854d15e60df474240e581be009c153823f01ca0d7c31e8a6301ee27f231ec2531d2a16be2dd90a486bf27dc083c1070e9103ae19d835e81cb037c12c88f514ed037e2ca82a1054e00f407280eb04b229f41c0810700c218cc06f810d873e29ea06fc2a704b2041c53e8255004e1b6c3a88a8107aa037c2d881f90731037e225846101be291a083c5b9020d037e0be8061188618a43178a0d0cc219cc02380fb1966053c53f80df025e288a075c2a705421654072803d004e178c0868a0313ee0e0412980eb1d2a018431986db0ea2281c2d783dd073e28041ca846102e916be2d8854d1f4e0e7c500410d804e16ec2dc82a7047e04341c083790a6229f457d82531a7a054682e83a51609043607b83a714f904260308107822a3fea07bc74901d704540908f611da9039652c8a651bda0e9c4fa40858b760aa46d68e3900e23eba013c5b9054e021401380f705ad0116147858d116229041de8ba0804f021401380bb0166297c0b489fa804f008401380451b5a021407285bb177a29bc01d85e305520a9c11f80eb020e05d2075c02f003603dc1da85bb02d207244fd849f07d201ec569863d0db60f9c1c0835d15950116055808501c628c40728a4d030a16ec5de8a6f01aa00bc00d8021004e178c2d982c90346320456d8467149a01ac2f185bb02ea095454f835f072a073c5658acf008a113c6a740858042009c2f185b305520a840428151015d02162d9810901d61d6c15385b9010a0b5c2dd8bbd14de04342ca8ad3017e0354017801b0b5d042607485e302111d6e15385b9010a0b5c76a85e3023228c4074810982ee041e12a82e0810b02142d985e302a1021608485bb177a0a8401080271b5a041c017801b010a29f42dd85b306ba29dc1cf8a7b07aa0f4c21540858b6603ac06a85bb010a0a8401080271b5a041c0a18115021a00bc00d8a2d0b5f0d741da85bb0b720a3c2c685310f0216bc3148d031c2e19f41be8a8f0a422bba2d7c5b90b7614c428783b51b7e1aec5758b0306e2143c07f808b031a062c2b7875b1db60df42d74edb8b7616e44cf88b903d624ca581c50f15f22a64613852116052bae6da8dbf043a3b3480f8b8715d6) (ReplayFast.packedGroup 6 0x3692527c17b0a1e147c2908b37165a0f1c5278b19033e06640d0819316522c6c59a8b1d04f217a403580bb0c8d293e28f8b370a422cb41e38b2d166e143c0bd81030cb61b1c1b5836d00b600340088da504f216bc5944a4d8152394a520c17b03ae2c7c01d8a3d14822ca40ca819f03362c7458c8f5901763682520c1dd05ca290458e819105c529060ee8b2303ae28f458f803b0176017c318869d052f0a5c10b4a3d963e088410b49f78cb61b1c1b547f18fe22ccc7b4812703262c723f8c9f70fe22c724fbc11d16322c9c4fb8a4d023a2c6420c8b2d017605ec0cf8b2904f2066458d806b1ba619ec6e88a3d190a0db402e8eb4947b144452047f1949a064c0c8819516322c6c59487f1164228f43a54a4d8792292459a81a11ed129261e383c9165a291620a8b349483106459647f1823a2c743f88a3d817a02fc5018b248fe306545948279032e2cd42f483c903222c6c035817b1c92192435686b10ade143c7cd87f11645204e05d8b29015227bc51b8b1f04422c942c68b3704f2204c596852104363e6c591814100da2cd41e48dc6902705ec13c83c71026371c036800d16460db42878f9a946f02ec05481d720323e4c596850f0a3e2cdc1e38c271eae2caa519ccef163d28b62c78b24945302fc7114a2784d609e45928b3701a20f447194a238a1e389a510cf9913f22c7a50fc0cd1ca1195e13482168acb195c081452386860dca10bc58d1649084e59b83bd018a143c13280ad042e2c640c5800b16420a0c2918b231f2a1bdc2b5856f0a6e17a45978b351eb610542b2400b8316002c6e98dc30cf6003c109400b8012002c68b421786de085a50dc06d03a2087c81045658842121458c8461163606147ac844b166614b422b81151cf50fe659b83c707920f0c5968b35165e10545998d3d1aae121424a852d16ee15941fc89a7085e274a50ac0ad13de109c1b7875494230c3c380866d0582043458c4a0f82fe060412c437b81a22cc41dc83bb06f62cb2506cd9f1c1d282e4f783b907762cb40a08b3494130eec69b4a07882a2cca502c5951649280e2ca8b3094030df41bf8b31096e2cca4ffc18104d61c024fdc06d04e2374a4fcc21d164e27de1608b2093eb0cf47aa49f180ae27bc677805f163e00d40eb803d00660cf459549118b1a2cda458c26504ce09a41368b23164233e459b478186fa2c9406282210076018c3148db30f022c8424b89108f030df459280c5044200ec03186310d3a18a46d987810a1e22c4488cb3707ae305c59748b1964a0884062826d1f360a641208b228f0338b459783d70c7a2cda3aecf6306fa088401d868e8eb70c6c593472585b22c8a37ac1950e651a3e05f80628cff03141f34679892e2c8406287251ba21bdc1e3863d0a1e3e6c7c98b2305123e54594818b0ca72c64328c2c1164d18f61be8639878e0daa30bc27320110d1e13d82ad046a010c1ea83468b5f0af459344d780da315a24dcb2305b22c6a24bc0c504ee087c1ffc37d17ed0f8e299856a87bf2c641bdc42116690d7e000800b1d850cc658c8f690cfd096659482c3163108a61e3851106ce1b146cd8c1a842f09e41de8373084210642878b35166617a40c7856f19321bd439341f98c0202bc2328e4b1d79073e1bc837d19f5050e20885b68283106c6c540f7892e03da086c0bb1ba904261dd8eaa81ef11bc84140e58c02126a053c4971a6902162dd8e4e808b04c456b40278772129c1bd83e6804b16e4153802501ca095404282d7022a009c15e82bf008a02ec2ca858d014e2f8413782771559029e05d8a87144e029c5488a9900da05fc6a88910814f289c39c875d141e058c5244045810a0a9c2dc8027057a042416b811501ca09540128a5d14b609bc5f080bf01ed009e08480850b720a9c16b8045026a009c510813b1416035c530818b021a04542ca858d14ca050c53483bd03e1009e086806d010a16e415382d7008a04d408a80e5004a00ec14780bb004e28cc0c082710b1a22c452083bd1ba618b4030867d06fa28d471b8a36804f02ec012810d039e0a9c2dc808505ae011409d811501ca08fc0bf8027142a09c403685950b1a287450f83bd0c82374c344862d045219f429b8a17014e286a013c17f0176009408681cf00da0a9c2dc808505ae011409a82cd00ae045407280710076009c2dd80d70e72194c6a886170c5e0cc403085310b2a163410b85210066012c0a08ae5161e2bec1e381f0828319f41be8aee821b0a9c2dc808505ae011409a82cd0276042408a80e504aa009401d85bb1452284452e87390176354431780610a6216542908aa706fa2a92022c109054e16e404282d701ca095401281f904b205040b18045149628a45558a5d0ca2129c2ca8aa6808b03942dc82a7010a0b5c084802504aa07e412c814102c6045411f81cf008a2984510810d1489011607285b9054e021416b8109004a09540fc82590282058c0228a33149e2ba432884a70b2a2b92022c025039e03942dc82a7010a0b5c084814102c6045411f8045147a2954086c10d1b71011601281cf047e0d7c60e868f0db601121afc181004a073c11f810d1f11096608a812d0582282c5088a15141e02ec1388be083f3042415385b9010a0b5c0768f1283e301b4700410d8ca61a2460e410982120392042c0e5010a042612a815f05c10216084849f021a)) (q (ReplayFast.packedGroup 6 0x241ec814104fa29947ff4141882a0f644f78b250842050458c8f69132a18a46df821b0512040c0c58b2885c72c9c1718b2504e201b432980bb058203fc58c8b311b8e034413e8009076a190c7198019166d0b8e138822500da194c50780bb00ae196c14782e304422c9c58f82c11422075c58c83b508fe291403089f1165601443c34a45876a015c32d8035007a2cac3c3c78718922cbc1df8b2c88ff0c3c23f49f186f20e0c37f8b2d148a2cca23fc62f0ce60432171c653141e2c9405e865b0b5e2ca418782e3164e0b0458c89f108fe3842171c07305c5194e08e865294cb033458e80d114c32cc452ecb2701ff0b0415e8b1901fe2ca252dc03b016206440318b1d044203345924a59885a1aac7b44a4f84d218b433d8812947b2cac1cf84a98fbe2cba198cb1903160cc2053c3c7166609b405e837f014e2c8c0368a3309522c82519cb3306fe0af459482c116323da40c58e4c814f09b405e80a71f36087c5904a2d86fe0e0c5968d331655288e276850c814f0dfc5fb80a694430a2c28f8ffe8e630ce45bf42ed83063e2a014cb1d00521cc451640298032002417682811c85006632d8029003200ac03b8b2f077e2cb428e901c8e63015c51042ed963a2c9451183b5001202bc3978b2105da3bcc58e8a23011a0ed4004849d1466112c7ac8731163528ce4f78765165e0efc59685250282086a398ce090e61288e1458a218e5e2c8232dc65b02ae2c6a506cee919620db232dc65b029239da4cac0bd0cfa312459547f18fe2018a409c21f054a1fc6002820c8ebf0f641e98b35089e2cba3a5c9ef0ea918fe31f8e230a1e00f451e473587aa2cba32dc65b0d7b2ca4355c2bf164d196e0748f288cb3063c30ec2bf1651077e70f867e82131284084414393de050459a81df02862ccc0ee803106e62cdc591827300da02fc1e98b2f0aa614dc23ec4a1077a0e144ca8e131d9226a44c583e708fa187232bc1831411190e1de83c707862cc45968b2f00ee1cd2176c5e7163a05fc0588093164a0a2c004811d01a62c9c15e8b29144e0c3c17686ab0a3e18b47c98a3288ff04740bf80031bfd03fe0c5811d01fe283405f89ef00c20df41c28b2d166612e40a140ff831602fc0008007000600ec07f8b1f0cb619547cc86c70a1e1cb45968525166e0dde1de82791ba50a9610f8b9e842f34d4225847e8337066c4098b20833700f419983c706ee143c1b386c70c6610b42ca8b25017a01841608f68832302ec0938060820b04cc6e240ab8156063c0c6818316522c6458e875b06fa0f1c08280bf001227bc39981331666128435e41058a220b0c59040ab86fa02fc1e3827300da392438086491aa218a436380ab032214445908f99163e00ec0318a21163238f4082419180da09cc1e380bf0c8502ae05f86490d8e288a054c2730ebd029e7cd8b208013002432c8b31017e1d2c59680a9164202ac1c2838116662cac69884150a1e147420c8b35166e2c6437f87f104ee002c1528b2903362c6a004c659166200241dd8b350e962cb41db80a7165d00260c88b1d0cb22cc405f821700d600040048b1b0332066c58c8b29023a2e9c766421781522c8452c8b370cae296459b8659166202fc52780a9164205ec31f821f042d296632c8b31017e293c3a58b2d01522c840bd87f104ee374c31f862d043a19f40308b1f165600d452ac50b1c89064632c8b31017e293c0548b2102f6064c0c8819516322c6c7ac8b2900d609d431f8da5043e1fc4488c9111649293e287874b165a196459880ab149b0dcc3ef833914833db45974a3d9a622caa3a5c0a916421d2c58c819f165209d40bd8199163601ac32c8b3103262c7406181a1166a0df45044a0b86ea3a4235ec6bd06d51d2e32c8b310e962c742f8c3b9018617c23a5c65916620ee40548b210322065458d8b29017e1d2a37fc3c5147a2cb232cc6ff165206540cf819b163a2c647ac86591aa21cc232cc6ff1652068c59a819b032a2c7405d8659165a28f458d806b02f6282c7244a3d87920f0451bcb3713ee2cba505c0a9164209a450246598dfe2ca40cd8b1b00d6068c59a819f163219640548b2102f60f146478a048dff1bfc50249f786822dfa37fc6ff1632064c58e80bb03322c6c03581a1166a02a4590821f01522c8413a817b0b161d3c59b81070d311bfe37f87f1102b162c59b46ff81522c8437f8813843e281237fc0a9164205ec40a80bd14091bde20c8b188cb306540cf8b1d023a2c6214bc0bd19dd02a632880a88203148410d40a9852e2cdc58c881302f602a43f88659017604045998f891aa218bc032805f06fe00ec5969019163d0a5e5268297163204745204659963a06545948197166a064458d80a9052e086c526850f166e36e432c86f70dfd0a5e58e8195032207741714101902602ec08e89f7166e29340eb81dd163e2c8c01d805f0c5218c46df869d02020a5c594410182f604024fbc11d149227dc01d8a37163d27de08e8813017605ec4fb805f001238424fbc7f1102605ec05d8e1d1b7a2c6c13c819b1651204e32980a910261fc408e805d166e2c7451e8191032e075c7c98f59166a222c2878b2d020a0f144fb41018202066c7ac49f9878e2cda409c17b0152293c7c9821b1f362c7c51e8b23044227e459b806d04e62c9458c8b27057a16544098b31163a282c05f81911eb2) (ReplayFast.packedGroup 6 0x34fa10ac0a9014e2c8413480bd043e02b41088331165202ac596805900120eec1e483c116622cdc597828d1b9108460558b2d00b200245248b3704222cd41dd83c116622cbc6e4857d0fbd08460558415165902b60558b2d08421bfc59a40ab815a02ac59880a9017a029c5908269043e04042c58b370c2a0de459582110d021ac435b8b2f07c63312080c511102902b61e28b3501562cc41e780ad14020fb2056c0ab166202a40538b2104d2087c05e8bf7102902ae1b180a9014e2c84134821f017a002424b878706fa0ee459b80ab164601d414380af00aa2c6405687671cf902b64f7818502fe2c6c58e8589095902ae0538b2103a20ee41be80a9014e2c84134821f041a1a046da8629054a001c76240a7815202f4055826505162cdc1418b2305122ca40538b31015a2cb414783bd00da00241718b1d164e28cc09e8b8b0b3213340e440ad814e2cc405580ad1892148451e40a793de029c596852106863afa053c10101560a2c59b828316460a2459480a905c62c745938e99014d066e2658d40820302ac1458b37078e0a0c591806d05122ca413280a9017a143c28d821503362cbc1018b2b007a0ccc1bc81011dc1080e69e8cc483372cdc591806d051e0e2429b83370aa6040445b837916563d5c58f825d0482224a080c50f078e02f44f78221163e2c9c7ab8b2b06f2066c1b38b331ba23e7c6e9818b163102ae02b80a9017a00240558b311b922cbc0378203165a04041df83370442162c58f8b27166e3e4c15e82c104da143c5948b190316187a101c0ab1662015c00483cd015e00ac2908ebe820302ac598805700120e240808b35079e30840578b230b162cdc29b858b0a9e1e6a080c0ab166202a4080837f0b162ccc59b825904da0cdc1df806f017a374c6e8836d04da02f477386990c5200242878f93163e33bc08a81430ca62c720a1c26d1bba3712080c3bf00de02ac59880a9017a162c59b826d04b21864711850f00763e4c58f40ff84062c9a055c0a9001227bc0558b2d077203fc287851f0a362cdc13681010286088458f8b270cf20af4160856f0ad62ca458c85330bd216dc0c58b350ea62cbc1ea845f11a5050e05e82eb006a001c01e803b0e5a2cac58f86c50a16075c34e8e1903f904063148db30c7903fe0558b2d0152002410d847f1ffd02ae29081010a4200241ed8ffe81532c940548a05166202ac590827d0a42050a055ca0516622c940548059001203fc05583bd076e2cdc597828100ee02ba055cb25054602ac591826f140a2cc405f822900da374c33d8ba4845303fc0558b2303a22c9c59280a900b20a8c004808d05b609fc18d80af0b1a0ab403b8b37047e2cbc29b861681ff02ac591826f164e281459880bf164a02a415183b507b20f4c1ed8b35165e2cdc07f82038cb2063458c40ff8a6e01b43cb40ab81562c9c10e8b1f140a2cc405f8b25015201640048e3904a62e6c1ec83d307b60c8c18d8b2b166a2cbc59b8b1d16520e04037827703022822055ca05166202fc59280a900b20a8c0048b2701fe38e405583b507b20f4c1ed8b1f166a2cbc59b81cd00de407c13b8d9b068e080a07fcb27140a2cc405f8b25015201641518009164601b41378b871b3608a407f80af076a0f646f08b35068f19648098b1881ff2c8c03b879901fe2cba114c27f05b503fe28c851d0aa62cdc29b879a815728145988b25015201640048e3917360f4c52040a98b2a03fc5968009166202ac59780a9164601d47198b210b1a2cdc7b6827707fe2e6c10e8b1e815302a41128816815308940558b2f165a2cc41be80ff001202a459084b9144238cc2a987e3166d02a611282a31c5a1afc34481d10b1a2cdc16d80a904fe382a055c0ff001201dc7198b2116622cb42c68b3704ee0ffc10e8b1f01560a9c1f98d648157163459b8b310b2627bc2f2827707fe087458f8253164602ac59a837d08b62cac199822884a709ec81e40ff965a0a8c4f780ff0e6a16342ca8b371662094c59084b91d9e14a423e8b2f07aa2cd40558b23068e16da23ec39f06ae2caa129c23f076a09dc1ff821d163e094c59180ab03a211f21ffc0bf07fd1cd615380fe8db3297458e40ff8546163459b859516620c4c36c8b21164e0c8c07f8b1c8db30df41da8277164e0c8c18d8b1d165206043a98b2f07aa2cd43a885e91c5e1b6237bce1b1f3111f630b8b350a6e1cd2175c37d0d1d0a8e50182a30b1a2cdc4f88b210a222cb428787df165e0f0c037805904ee00244f780bf05d609ec71c82ad07b2094c2c98b35163e179410e81cd007611f459986f71ba619ec10646f78306063458e8b19098a405a23ec38509423aa434742eb817e0a8c2c68b3713e22c842888b2d0a1e1f7c59783c300de09dc59181d10a6e0e7c59583391a6240a41898b35047e153c054847d0d1a2ccc80986f6854727c4590850f0b1a16541518b37166209dc2888b2d017e0024321830d141e1f7c1ec8b2f166a01bc3ad8b290bd2063c72486ad05d5284671f8062941f0164057802b06e527c6287800904fa3ffc4f88ecf062527c67cd8816932b362c10d47f184da374a1bac3b906ea39aa3c3cb2d164209a405f8497166e0f5c597837d182e1b143638d9b0c661fc23c0c183163911fe14781d70f022c7a12cc18d031e09620a1c47f07b604060a1810088ff29940048ffe8283))))) (q (q (q (ReplayFast.packedGroup 6 0x406428f89f91659001600980050b5e2c82002c005163e073400c8eb3000a2c7c01d8019001a2c6400580b1013627bc02f8f69023a2c747b1814305d62cac5968065867210443aa40058032003458c800b012a196c032811d163a3d8c053862902862cac00286811b361b1c054806d00de2c8c0ec8b2e8153002c0068b19023a2c747b18f690162404c59a8415165a0df471a82ea800b0064005800d1632019408e8b1d1ec6029c31481431656014410681431656002c04a80930cb6072c002803305d60ce459640a78026003458c8019001602c46da80a70e0206146cc849a80cb0064009800d1632029c0548185163601943148db51b321c92032c00b001a2c640bf8b1d1ec6063459a80b100ca0df41c28a07165902a60548b25001a323c58c40a98032004c053800d1632002c0668b1d02fe02c464540198026003458c800b0162087c10e8b25163e03440668b31163a04740bf80a70e0218a400c80031b49029e036806b0935006600580b10cfa0184595837d0a1601447228b2c80272ca40098b21003201ac58d806f165e01b4591800b013627bc7cd851b0b6e118c2e54019801a2c640c5800b016202643808dd30c5219b46e880a90032029c5928b2b0286088458f90191f262cb428783748153003458c818b00162cc47b180d1163a2c94187810c814f003458c818b001602c4380862901360254049865b13de0f8400c8b2501a602a458f875d18922cb200cc00b019a1b62009c00d040a0b32006c00b0162003406880cd16622c740538db30032004c0938653164e2ccc59082bf08322ca4596818104ea0df45dd40138ca22c8400c80a7001600340668b1d01622c9c15f8b29030209d4380806d00262c8a00cc00b06f60032009c6511642004c10e8b1f001600340668b1d01a22cc4058809900122e6c595867d0b1a18cc59b86db0c8600645d08b3280271944590810f014e36d4354800b001a033458e80d1166202c4009876b1b3218b459186ab1652060468f827506ee0bbc2878701166e179c7ba83b70a8e2cba055c4a50901029e005800d014e299459040a983ae27d2053c6d30c52002c00680cd163a034459880b10026087458f8b2700322ccc093867d16562e6c7014019801600340668b1d01a22cc420c8417165a2cd41be87508027002c00680cd163a034459880b100262ccc20c8417165a2cd41dc8183003209d435e4013870a049c032400d801a2cb420c8b33164a19445908269043e002c05880a7070a2cc47b18013163a28b433981270a1e1892053c00d165a108459a841916662c943288b21001602c452786710daa004c59883bb09420f9a009c00d165a108459a841916662c9400580b1019e2c740938183094606bc593830f0c3900365928651164209a410f80a70c5236cc6da800d01520404107801306d102a605386291b6600345928651164209a410f8db516620ee41b28013041900360538629164a1944590826906fa0dfc5988b330202105c0068b34814f2c943288b21043e002c05880950126196c4f780a7166a107420b8b3306fe296c0318b1f007a35144fa8b2a814f09a410f800b078a00640c18b1d1ec60df41758813000e3b143404019801602c4506810116620df473e800105d500361e28db3001602c41b5836d06fa00347b187810e01002e0558b2d0032002c1ec80ff1669002e0058b3101562cb402c80a9014e2c8410f80bd001202b45948f5d1646080c2878b871b6a18a410884191666296473f4211801202ac59680590406006458c8185031a2c6c59a80730836105450a80ae8407002c59880ab149a2cb2056c019015602b4596401980162cc400c80ab165a02a40538b2104d2087c05e8203165600f41c08e2306be01bc28784a88407080c591807500162cc400c80ab165a016405480a7164209a405e8009067208446e9806f165e0f4c7ae80af16520a1c10980ab165a01bc59783d31a6108461018b2300ea002c59880ab165a0164054800904220dcc7ae80af16520a1c10942118cf602a405e8019014e2c8413480ab165a0f4c597806f0c82198c10f82031646084459482d9041a2c6c007875f029d084605480a7164209a405e801901562cb41e98b2f00de192437c821f07b22cd47c5869900162cc41ed8b37053a0c342f4874f193212045938b1d1666127c09e8d608407002c598801901562cb405480a7164209a410f80bd00da074426b8f951ba6143c346862d02862cac19c87df20362cbc8128b36828700f41c0868e8017162c0558b2d001627bc7458143166a060c2678b1c8287108425f843a8017002c597806f040602a40538b2104d202f40058b2f00de006459b8ee70d3202ac59683cd043e18fc004850f1a6628b45958b33007a10646de8b19022a04740a18b1c8407006405480a7164209a410f80bd1b8102b60c5818f07bd002e0558b2d0fbe143c0568b2901562cb400c80a9017a029c590826900162c6420f8341079a1d2a056c0ab165a0f3400c80590152029c590821f017a00247ae8b230fbe143c1018b8714362cac6da803d0c520a941c18b330832105458c818d166900660558b2d003202b459b83c3095102b600480ab165a016400c83b50152029c5908269017a087c056821106622ca47ae83f88033085459a80a9014e2c8413480bd043e02b41088331165202ac59680590032) (q (ReplayFast.packedGroup 6 0x17644c783f50d891b662a482e08d8b0d5c23685d513420d544f685d9131e3c242648f1513562ddc4cc8473126a17542ec846d131e166c67e80ed0dfa410a28dc6010a3519461aa899e892b008472f446da17217642eb867b1315028e27a8c9c812b12547dd405980422f7c78a82310ca1015e2ec8d2880ab0c7c37a40218042015c02a82f10599008676b80591be20082011c46d1e5d00863628f5100b2008c051809500aa1b640e490410dfe2dec3be8021043a2ff237fc059209d1b662388ed700b23d3416b402180b200847b046c580b24242358c3b906c90d0e2ab8de880b3008c3c987b300b207ac3ed852900ae01548288ed705a6008c3c987dd0f6601640f587db03ce1e9c81c87e7068615842b1860b0fc1016676b82d30046016402b86c50a521f6c82b87e10ae21ac2362c5312072005a35ec5d90c3511462ad84508d6f156c26f8fb28d571aac61f46b189e6149a355c51118891a8e0df8cf28d3308ec170468d809e3f5a152c2f71fee0a92344cf9b058d1a0661885d118710bfe83182b70b4e16b47b340e581ca0bfc641467d810219ee18382288a731d5c78085388cf322444d7465f8bbe0cba30fc61f2139196e4dd847513991966034806f1679117e22f83d50b95194e2db865187fa0fec01941f1877a0f9a0c5c18b03e10d1630183448c9f00a41eb8f048c8f01240ff41f5982607d402f464389ee08cc2a6463f846a097a31ec07517b518960358e208c3f10d447c461d8ee2229c0f481eb11dd0fe62ea83f88c2f0e4430b46198b6a152a30bc46d090e11a202fc0390176048402f461580da099c6e9460b846a2f9a304c55b0abe24622f9cd2b071643222d7c5c108ea35ca2c9c33909320dca2c4c4350b9912ae37d86b5035235e45d484aa8afb0f5c1ca45778ab60d1a2b7cd350b96109a2a9c05114a914de6db82c8868b17e41a2823718cd149613a827118c5146e2b98c5a893312647b2449b82fa126a28cc55b1e7908de067823688ff063c23f42ad82fa0ab2013c0c3004d14060cb8eae803700b400d440789f6101a1bdc61106f5136e1dc8a0a89af095c6bd410583260412268c0b319cd0566153825a8237035c08d405387ea014a00dc01b02b113362ad90c2897311bc78c44ad8a66010a254c04d1af9126e05a81ac892f090c3ac447f84f23832143c2870a8e3bf223ec18f0bd2191a0e7c7ff06fe073a231cbad19a911461aa84311b51103e218827787e21cdc6c186f104ee11420aac15512610ffe703826282ab0ffc4a6846302aa25642ad840e87ff0ffc36f846302aa24c4053876f12790ffe231873d07fe14a44a943ff82aa36144ac41559262118c1ff834f02aa251c2ed85a5205a356420283890dbe1bec643847309b1118e0aa8947085e24c222dc57905f910ee17b8c94881f3fac7c043e39f360b6a07fc61108e2200407f43a388e235aa1bdc4711d9508de1e8800c82ab1ef43df860d06f624c41d18155046e256475e903f0b2235bc297858b09a2134c2368195001a0d5c8378ee5038a26c45b2423782aa0dec1d1860d0f7a1efc1f18d1109aa3ab40ca8e6682ab0554220895882ab24c41a7842d06f60e8c60489530f7a1efc2df85c70e7a1b7c5bc893d0c12055411b43a39262256c2078959087610b41d1443b881e25641f1843b109a0dec3068d228877256c4988437081e0e8c4ac440f9262330c1ffc52f0a5a25344a983f989be156c6a48ff087e7137c7f843e392620dec236893d086a0d3c5bc86e50e8a36144a98c091e3a256a1efc60d0c9d0e8e6c883a286f70f7c1bd8959090a123c816895b0b7a005c5a8894c87bf24c41bd843512b10e8e00b894c86f7228c498844700ba2132056c60f01590dd603480b3081d0da61698fb886cf11c426d428985920b2c144899486bf300c08e8bb886bb0bc479b42a585ee0a947dd434783d60cc638285dd0e1a1a9c2d584fe86533594475428d9cbe15420bcc32902ea056c2f98179051a0cc4264434380461f943a087e686631e3c2219048860305fc0d6428d851a068c194817502b617cc18080731de61634069432988de11c42f9430183460f7469f8f5d1edd0b8e0918cb2855b048462140e585fe039423242a58c0a0cac19483010bed0a8e02784bd06b90a761aa834f11650a2e1678de4850715cc17e428187960e5213bc39f074637ea137c175008e05ca12ec04d1bd5096630d85a309f9094e1aa8fe48483156c2ab89de845315cc64142158abe156c482414383d6050c15d4213846a0982108c5551f61083e2b88b5a840715dc74741d986aa0b120e6c5a31a41050e3518500828314843ef410d80ee0f547bd410197a204645cb40ff8c223caa056c2a7065102a62dc860b0ba642ac164832909723e7a053d0b9002d02361248e5d056900a611a85508033176432f40138776063c380400d851a3dfa005c0c10fe100260618eb0800b00140048b2104d209dc4884009801a2c74002800b012600242d78b2904d6289c5308b24801b001400580cd11622c92002c00500322cb40098b21001a0ef41db8a36801b003458c800b16623d8c0688b1d0e5e2c92009c08d001a2c6400580b100262c7c0148b311ec6034458e8b25023a408c677402980322cb41dd83bd166a2cdc29281408033003458c800b07720f1c1e28b311ec62cdc0148b348027075c00580990436) (ReplayFast.packedGroup 6 0x254439182cf14de2e1439289ce8e4722043ff872291b70e3446d88e71e72183c41d82f1051525ce0f888ce922b07c448a496982b612e42398f290f29259e2e28530914710d41a78404871b14a43f0838d0b8a228c16b8688900b0b9414788048fb315844b44689860e1a246ec4405880a1cf42e3859b0fb1101636f840491470c1c1f145cb8b96152a197c2cf03760cba21dc5b505110e363f0838d0b1a0bf21aec2cf06b90e362e2838d04c616ec307843b002d0e36451838d0101257e20787e0887739c421d438d8b8a13b451185bb0c1e005c81d857312be152c6cb907105ee0e32277c57317cd10162028720836716ec21484ef0365258621a843910cd257e2c58d2f1e5917e616385f90599034e2c680d292b70e2c437442b826a10aa4acc7df2036153a2fdc3d1079e17ea069c58b01a611924a9c9bb071627722fac5f50f3925362ab8c5c8d6f0d5435b405787e2015a328c34f0ca123a61aa88e8928f10cc4e645f9883a0afc2fc42eb80760baa1c6c39519fe0e32498c55b126124f62ce9054926b156c2ee49318abe246a494c5d50bb2271a48bc9a70716263243cc1f110f1067e0cf82dc8e270d5442f451382b611bc1fd839308d513fe26f85130e2613fa200c7051e923e8c38684009223390421a8e5a920b175484d45858ab6157c47d438d8b0a17ea029c0f7071a014a44cc4751131143682e8d3d0fbd1236248848d088513c6278850c871b0e34057490198f2047c5dc48d39a12234a47ecc7306fa31da47ccc5506fa314247bcc8d043a0e0462648f186ae118a475cc3f06fa3102470c039006e00120d7c0bb035d118e2318bad19c5234e666837919ad16a6620821d18ed13f6382870d06a613f42d48fa2916311bc78d4709861e1ce45db41c1838209ba12cc5c90e7a1cfc3848258881716a4205434988de056c1a448a38b8a11c43f348939f7a1d1471480ae9123175c82d436f8862211a173c36f0a610b16173870303d2238202ccfd900b107c621882c4818b03140f844978166125a0e6c59b039902ae1dd80aa874718441d1450188de3d12017c0cf0a01006e017801a909b082c4d0465980d61962168c5d71e1902a616880a8907b02e471842538ab6094a0d8c0bb0361176e1a788f68423175c10841cd8bb60732060c0c113fd00260c180088157060c05548158aba439a409c30f1aa920062ab89ca8fff10e444047bf88721efa23ec3c908f91fc63ea83b0881f0a9c20747e79ebe005a37ec6fd11f615644ce47e58196097a202c5a508091f8e7cd87e2836716ec21484f103651f8e10d827d04b51f862e280168fbb03b43c347db8ac2320a3c3c78703a91efe21888728f7b156c39043e387c63fba0fec031003e07f207bc3f501ed1eee44b889c8f67025c04d849c8f4f04f409982ca860b0c0c18280ae8f37155c2ad899c8f3304745e8464784b6191c12f479787d202ba3c9c02512e513ae2de847509d51e3e0d180ae8f0f3c3c8214345891e0d12195c2f106550d1630183448ec30f7414f472f8baa175c4ef437b88ea17ba196c61103860cb207fc1c30f7603fc1bd46e38b1a35ba2fac7070e2e1d821a2c3450be918f631e86e307420e7c5aa46e399920e9c5ab463d96b233741d28cca89bb2f041108bb288a3226c0f6888c8557091c446420b8416039617b8ff7081e0aac072440f85ee3fdc3028f3301cb398c072420b922e103c4b0820b08a210b42198e1505a6214a228c20b081e258c4548f0906aa257c1138b7912ce1b8c3c3870d185223c2207c9170416398c2dc846d2172103c22885730ab6186c385872f1a32152c26e835509f91146236855b0c7a186c385834708a1103e85c846d130e0fc4459878f081e02023c7c9870f0e267419f81491bb51e1e2b98235014635ba31ec929044e0552207c22911f60b942af86e68417245c105840e8043008431e46538042194a152c02105490d160108344895300842544237804208da07fc02101fd0a36010828c821b0084086432980420ca2101c0210405039601080e48f0300846e4477d804227d23b7c02119250036010800c83f300840fc429f80420a7a04ec02101391dae0108dce8ecf00846b34465804211920d9c02103651d7e0108d1c80a70084029475d80422e723adc02110791d660108fec8ea700847be474f80423d723a5c02119011d160108dac8e6b008477241c1804207022f9c0211a7d110e0108d64815f00840574033804200ca105c20b1c82194423689970ab61cdc36890b9131a0fc42f9867b134d082e720843106aa082c3a2440f881e267c328855b1b0642e44c6440f922e103c85c855b08da186c39f8d850e6a11cc1838ddb1b1a052400c8988881f18044c890b9130e103c2af855711f6110c4ce440f88da103c23987348e8b247c4c947358c02417a0e2c0210389134e30084438ae608d405185f4838b123c7568e1308860c2c23283eb038a134a362c021091e1104362472f89ea2792228cb73116d0b161aa84510b3a167c18c82c48a33146478b472d88721bd2392c431136d1bfe69c85308dfb15742aa88fc8a73373442f40a39d46028c5f1422786aa0e2c11390bb0a711bd628c8f808b97172c22f8ea48d8b0d14709446d8baa11b42ec898f02b6175423686c50bae26a42d3859b0a5e22ec4d585c90e7a1a7c79a89011cf224d2362c46d0baa))) (q (q (ReplayFast.packedGroup 6 0xdc1c181910c5a319404d8a8d01822fb40be83a5016e31d41e3845f18e60d043aa40c18c5618dc31480d118ca032c5a38069019e300c25880c118de125c16c8c6289630f1c1e18c73201e31d20fec0d118ca09b40658b47006e01a40678c0301622a342768c73078e07f463c837f032218a431587010c6e060c0be817f18f62fb45dc84b101d2024c3ff877c8d1701a4320863718ca12c60208c2483fb033c60181fd030605fc63d8417177107f62768c73078e0344632826d01962d1c01b8069019e300c05880b70c8218b431b81fd1b7a017c08a835f17120d6e0888dae83fb032c5a3803701a202c4712850b00a20d6c25881fc89db0344632826d01962d1c01b8069019e300c0588093151a0ce427684150832104463d8bb906be0f240c18dbd0ef2389406a8d450d1513b619c8d3301a2319413680cb168e00dc03480cf18062a3463c812709da10845dc870d078631d4697836b08962fb4805852913b62e22386c17f067202c40498dbd0ef2389406a87f50d1513b60678c0318f2049c0688c6504da032c5a38069016231ec25183c9030636aa23ec15b1e6907860f0801713b223640f089e70baa15dc4aa41e1914e274430081e113b216ec81d89c108fa278c4c089a288fb18040f089d90b7640ec276857308fa16da0f0c67b064e229c300881913c602042eb85550e0a1c3446a802503c207e404d88931346078c68248d5914e278c2aa89d10c02175c30d86e10e0a1b3c81d83551382433c5bc83f1094234aa453c4710fce14c244bc22f04bd102e372840a90fb157c30d478f8b762e12393c0bb1b551ab60788cf68b37142c1ab45118a5e0d5a23fc0391d550dae2308c9c865313241f642e9879e1e3a0bcc5f300e205e2159ce9106d633442888c708477205c43e85470a920acc3ae81fb0506183c11c823b044a2dc483b82f1015214cc18681b702a60ca41da857507a60f541e5828f01ca2f5449486c5112e166c1748c5f18b211fc600459b97f6312c623847f894a2524489859b13990ba613c88a70e4e1ab4174847f03022ffa453c2790ada15ac2f4850f18a61c942888c2c912f3e440b08a6f1ddd0ca619481bf837e02ba43ecd390eba02a4298475d850602a400b46c59a1e1b146858cf511d917f62fe88888d8b235468589188cd3171466c44ab8bba19a46f442b78eba056c351428d81e210cc25581598d3e1b7c0ac420988e21b120acc2b70b5a0822024c235054e056431f8647177a195c02481db1ab60a343279026872b0df41ca487991f21c0e1c28c4e8dff30d41bf8c388a1314bc00b439591c2018219ec06f077e374a17bc0e3067a12a2162c9910352258a140c679035208a61628703124e079c479401f9d1221e40408229003e005c28487e70c0215cc17b854b08de364c140839506263e8200fc22905b221e40408e89171a007c026804904ba14040b885e110fa0a0437f487d90fa3aec2cc487d8ae214c2114c87901023a240fd8229002d21e62388e890fce07ea1cec55b073921063ae82dc88ab0e2422a482583da3a82411c439086220a23ffc41d1a891fd620d8d448af71cf439d86eb1a2a15ea3ecc38506fe087c65d47bfa0220e523ddc0991d3d1d9e2c787668f2f31cc1e28c7a8ee3422c7a18c048ec31cd413147259f36422c16d43178222424c18b47139dfe35d47e345598ac61564482468b80a200ca344c84d08ea261a0ebc1d70e25094e1f882528b4b247c344456788de056c17085670d15168e3dd889703d2238a18cc3530631140e392882303d620ca200c113059102a617880a8863310042d185a50632140a396c3071e051c960f688248e4703443cb42c589f60b12389cf431f321662302c60505ee0c9c0f08fbb0ec217da1b7c43906dd071e0e38afe8caf00c472345fb881e172a282c4fb0b8a039428285308b9707ec072459b8aba07b468d457f83c610fa28cc561051e14622b3c3890acd09060ac8241175d15ee6a687d91fcd146632186468a0b34f411a81fa89d718047d0447d8b6a172a21fcf03214612ea12cc55b06aa0962204c50f0a61096612c859d0b363eca1cec55f121d0bee1a7885e80a70d4c389402b8056014a17cc27908f90a2e0618656838f0de457a40e581ca071a120c60505ee08bc64a839d0e6a15fc2fd8d96838f0a2c28282fb038e0e3417c897303d6090427584e10f3a10243838717036e205c17882251e4e14fc43c843f1abd13ae0f889d485f30bec1458505071a1cbc4e782410fe90a2e145838d0b8a0be217dc90705f50cae2ea87bc85f70a2c0e38723054e183c1c68969097602b43df82fb1bc61cec68a84eb117e16f4195805d2062261a195c86b138a21f217dc5bd135a40c443940298052193c1ca40ad859e0bc405641c78a320e344a881c703e2252a0e3c519071a25440e3872d10a10be60e18611054e325417c82fb112614c42bd83e90b31071e0e38611059e0caa275cd4d211a13aa282c50505151c8e0ac82a7065a0b9414282fb0f2a224c23983e917a914661458f870aae0554282c2a7097507360e6893d1bd10a2e392838d0e461ffc1458dcb12290a2e49887ff0ee218446e583550a0a1c3c37282f10a320a2c21c88408fff229c477835503e230a44a5870f0dca1464216843901fe0b3c428451986aa3bdc28c4725920e1c8e1c688db1262254446b891b03ce) (ReplayFast.packedGroup 6 0x1c6388063012231d2032c00718e200246018119171205745f68185168e0f8403288fd00760d5a032cc6500d21cc42a98c7d184a38944e4403b98ca2d1c2858c251c4a098c1554009834e049c1af8c790832069c1af8065033e01940d3812718f213b40908b8906be038c08a8009217e2d1a004cbed0f2e31cc63d81830176038c03580011b5e00246388e91074a374401d8c7480cb069c0938c7909da1e5c63d818302422e241af80bb022a058c5a38c7301c6019463a8daf074a31c2032c0690332038c0008daf001231c47488dd10077374c1d382650f0231da004c0e31b5e10647f14007874e2d1a001c415042e31ca000c0c118ee00240008a8d077a0ee41db8c7d18e631d420d90068003026c5a3808b18f2031c6018127018231dc2538eab012e31c404d8b47018e300c00480c118ee024c546803900762e24612800118fa000c63985f11772107417b4003812e12c2000c003000e00040458c7901362d1c0638c03024e030463b84a701923194004806504da03143bc86d517723744210836518e5025e0458c7901362d1c0638c03024e00245d180968137024c04d800901320bac601875318ca01a42398065018231dc05883a107520e9c63a8c710676328467f836b0a662fb40558c7d077a09b413384d10c521aec380856d0ad6061c86b4267811631e40498a8d120204945c4804f0852038c24a40ab8012030463b83a118ea0e9c638833b194214cc049809b01320bac601875318ca02ac6318267048608ac343828b10790bae01b808b18f2002403280c118ee129c0c881270c5e19cc24d8bed07ce31c41d082ea87cf03041d38c76856710845dc4091867632da045c0930136002404c808b18e60acc1f38c030ea62d1c0608c7707420e9c63a8c710676107c3168cb70121107e00482b3168e030463b83a118ea0e9c638833b06d62fb4650845f0126026c04c808b18e60f9c601875318ca0ee454684170b6e2ee42a18185016e31f21f3c0c1042e31da1ddcbed05d7340463a42b3818231dc004808b18e6031c6018217882e17c45dc40e98a16389204bcc7300ca02c401e80610c52030463b8db309b5022e20a80098012025c04c809b018231dc63d84a518061cd45a38037019a3194032808b18ea0e9c0748c7118fa0cec13682170d360a2e65b8e24842f31dc1d38c7118ca08fc1238243184a318c0288b908117030463b84a51806025c04c809b0e6a018e1d08b468013030463b8c7b00c631cc0048b470116077e1d08c748117022c074c0c118ee026c54683a7200a31c4214901481570e9c5b3833b18e1022e63e808b18ca03346018065018231dc07487510daa1b4c0ef86f30ad202aa0efc0651ba218e2074cc0300d2030463b80650515022e03480c118ee0eec03280b101362a34147826d018a1b54369862d0e021894048818d17da0acc5dc8c7501d20e9c6388d891a8a1dba004c06318e631ec0048c75018231dc63d839f18e231d419b80c71806060c0648c65018231dc1dd80650162022c6318db10c29022e0258c750192030463b808b0122095c5c840919c4a0bac612408b866e030463b83bb00ca2df2004c0c118ee0eec03280b107ce031c60180c118ee0eec03286d50da637440458bb50011022e0648c6501362a34136826718fa318c2a39011072d018e63d8063012231d41a0808b168e03240ef408b98f6022c03141df83be3192045c09118ea085c63280cd0115085e1a081df84da099c63e8b6718c5022e0488c750116030463b83bb03be18a4379821683bf300c01b8065083d02460608c770776019404886d50c5a077c63280c9019a2d1c6018037083f13440c8841e83bf09b463e80c118ee1cc41cf8c70812301940608c7707422d1c064867f18c9018e0608c7718f60eec0318b47018e024460180c118ee019405881df024e107e1af81fd883231e20efc6d50da618b4004800100c1024603280c118ee02c41f34063818231dc63d83bb016201a40318bb9031a0242031c0c118ee31ec1dd80650162026c04c809303fa300c50f8c65006e0acc63a83410d1618945f6841f03be018a20fcc6500ca030463b80931c4a107c26886330db6190220fc0e9151a106420f8c79095204945c4468b80ca030463b86d30c8303141d38c7d09631cc463842b381820e8463b41fd98f6060c03480c118ee0eec05880918122112c1d081fc80cb030463b8065070a31e20fecd3518e901960fe809b151a0acc0328c70856703041c08c7683fb030447e40d587060dfc638873118e50306060858b18f903060658b47006e033c05881fd096231e406a8c7b05663f8c060806109db105c1af40c1856631cc1e380d518f60344632826d01962d1c03480cf180602c431480c10e0205f45f642b3896231e406a841518f503562588c7903fa0344632826d0ac2032c5a3803700d2033c60180b10792060c05b86410e02374431686370cda0acc7f184ed1b7a03545c48e830e5503560678c030306032c5a38069079202c40688c6504da12c463c81fd18e202dc31685611ba20acc7f184ed0d16024c546804d08322ee420887791a8a03540198341074a31d2276c0cf08320d7a159c4d106be10641598c72896307f463880d118ca09b40658b47006e01a40678c0301620e0c0c88629096231ec1e481830e0112c606880cb168e033c60181fd18e2)) (q (ReplayFast.packedGroup 6 0x9c01c81910c5236fc21080c0804f035463c402180aa31e40258c7d01aa012c63e807118de060402a8c7918f6001c63a806f00062e24000803901760644052862f04d614943398c650042009c0488b47094e095463b840317f231c2013c1810012009c3608036809701c4637818100aa31e40038c7500de000c5c4827900962d1c01f80b5014a000c5c4804b168e02d40388c6f04f2060402a8c7918f6001c63a806f06fe374c639811b0565012e03b8c7100aa31e4055804b00020e141bf8c7718e6018c74540ab80e231bc13c818100aa31e40038c7500de000c5c48039017602966ca819080ef0154062407180aa31e40018b89014a31ec0d1800100ee0f3c3a78c6300aa31e40038c7500de000c5c48009017601c41bf80d518e631f421082731cae2ee2038c003171200e463d81a3000201dc1e7874f18c6015463c81910c5618dc0388b47092e028e2ca8c6480e318a434381a300020f3c3a78c63000e01c45fc85f305d208fc7f08265045501de02a8c7900062e240048c77094e11fa02acc7b082a015447e8c7b00020f3c261405598f61054639800718ea000c5c48417182e01545dc40078166001a02acd530e71001e63b800718e2002402a86291d4d01560038c7100ee36cc6df84db00aa31ca003c0771e96001c5a3408b880631e203bcc7900062e2403b8b4708063d2c63840778006000403c80770172009c63d808b17da06743c0846107960e6411c8ed901461d92045c0771806000c5c4802718f203640be8403016231c43378d2f0cc63a6a03bcc7900ee000c5c4800901d231cc1bf84d1020e2fb4201808b004e02ac638410798f202e463d8003171211840138d2f014903a663c80031712100c0748c70818b31e40018403171102e663c8003171200e400480b9021231da05cc061016f31e400180a51711026e0018b89007200241e583cd18ea3dac63940618b36309400480010b2a162c6328e2518fa02f413682970c621a7433b8299168e08fc7cb4055882a004c63d402780062e2402a8c79014a31dc0ef80e900aa31e463b80b900062e2401f8079001231cc1d08c7500ee0cec0138c0300c20dac67f8bed0896022c1ca406198ee31cc1dc8c79001231ec2508eaa804f0e8463a80b90012129c01386d70ce606b424d81830249015663b83a718e20e840038c748027000c5c480090832026a006cc2500123194712890c800f03a400380b318ed001e05c810718e60ee40018b89007e0cec004885700c236ec3148db306ca004409c8bb9082e31ec0038c03001a2fb40c4814a800f1294003400d867631cc08380b90012000c5c4803f00c20ee43148db306ca004409c8bb90332105c63d841300d201dc000813300aa0f5c057800d04ca004c637405598e60ee40048003171200fc05c80610c5201a463e805518de09e400940558012000c5c4803f0172018431986db0c5a2a3402a85b718ca141c06280b7041611e443341398012215c6a88db916ea04965f6836b18f5041e1f088fc81d31f7c29483568117000c5c480d90c5218ac3308637029e00040c4818718f631bc1ea87590e96022a060c739177102ce1e58001151a0ca2058cc7900062e240be82e318ee02c45f9840318f631c42108d2f18e6112c1bf82ac816305f40018b8901b22ee408d84030cca31c40a780ab889634ba052c40318e1026e6118bb8812f0e841ac804b168d024600481a1032e2ee41808c0280072a342648002800f02cc00484d1000e18bc0528c7a8117318c24b8c6480c711c460587e71c89010663e826d18c900ee13280ae800f0024268862f0ce60e8424d83ba8007000c01d8c71008231dc03180068083000c020806382de3d32020c03b18e22d1c00083a5136a1eec3c08c748007010401d8c7100122a342248d3b025e300c5dc80bb007a022c03086290c6636fc36d8db900062fb463b816502c6165c5a38c6500c61d22045c03b18e200041c08fe31d1631da001c0030ea231ea020cfb718f2361c22b403b808231cc000803b06ae022c09c8445025e300c5dc85f118ee0fb47318016811735746d740658a621654074403b98f20104639837f001200042c3833b18ea00ec60b8b470d8605a40b1867318062fb45f9817d18f632cc7b88c768083013c743403b86fe00be19b83bf16fa1342004c001022a0024601802f18f224040c9803b0392174c22b403b8012300c01d8c77151a133a01bc58f18c900be0208b47006e02cc034803b18ee002460181150b16165463e8c6504da018c03d86350c761a7414d830d1b8a00bc0bd810718f5018e11f8243048e318c00f8c2480830024601816d007631dc5468e728077010463983b900760f840048c03022a0004546816902be05b45c48bed01b223f405f8119024a00e45dc8c790326018c0e4808b00ca31c4199841718f639bc637836500d61afc6e886631ba60ddc0a7826518fa113c39a83d718e9022e0c4841718f5019605f806b151a0c841928c6f18ca32d41358c631452389428584d680c700ec0048c0302d22e240928c7902da2a34736404180760024601804102d22e22020c119024a07f45dc403b8012300c01d8115151a0154163403b822a010463c8125171212f40038c71008231e40928b89070a00ec4ed404187c201945dc8041083223f2020cb47006e31940318c251c4a01046fc868e80c7) (ReplayFast.packedGroup 6 0x1ae421f88a8816f226c45c846d095e02b4255855f193e2232059c8b9113603940f1846d016622dc2ab84aa816702cc3ae80ac816722e407281e309f6082c45d85bd03a608ec27088b6815b02dc4b180ad04761bf405940b7815a23ec426830d08da161439086b50e7a378c4cf88b31bea02dc30382c50a7102de42680ad08da1614390873d1bc6267c30d8d69088e217c49680ad11f603c486682ba8167213423680a91ac6267a056c0ad0166258a056c0ad015224b442f8f39133d02ce42680bb1336170405980b9016e26742b184e7017e0b9416d822505a102fe426846d1b1d02de05980b9109a02ec4cd85c108da08d478182e51a5a14646c740b3933e02dc46f80b2817302ec4cd85b901723d343cd82351e063cd417280bf0ec61ae4188828f02ce18fa05fc84d1f0616bc2b0898708ba153a05dc20f0a5a02da05cc4c9132102de4cf879b01660b9442685bd0b921cfc35e81d5130d02ce426846d0e821e542b080b3132213242d88f050f36358a059c4731e421a22058c40f0a11007e0598847003e02b405840a3814602c2059c92b00ba227a058c01f016225141078155125602cc4a48557114502ce058852d128902c605c80b10aae0552058c50f016602c44a489570e8e1ae44a58925003e02dc3a083110ac20a3c11a801f0c862f9c32340b98a1e02cc058894912ae1d1c35c873d0e32252c49280b902aa02dc3a08561003e182c4a1857f214d02e627385630a763d3c3a040b791be007a059c0b1129624ac29783f9128502c6300801f016215cc62d84d2816302c429781550162250c1138f09126d02c64a485bf0b921cf433d81550bae02ae2ab87208137155c7e2401f81362514040801f1292239429789430cf2157405980ab0a9615842b9894b0b8213fc1b180a9016102ae00f8949113e24ac04084f501560b5402e8038815702cc00f89490a5e250c04d894511ca227c5e787110d2e1a142ae81fb0cf224ac0408925052a092c111822512b202ac2a740b3803e2524297894301362514472889f179e1c4434281fb0cf224ac04087df0166249405882950a86088c355805d05a6211a059c01f1292028e44f892b00ba028a058c01f129214bc4a1809b128a239444f8bcf0e221a5c342855d03f619e44958081124a0a541258223044a1534055c58b0b1a1f6434040a385aa211a04dc01f0a5a252200fc8e50abe026c4a285bf0156007c29e8154803f028c277801f0cd2288c1a584048157250c33c81cc814723942e280ab0136251400b80a3128502ae2ae80171285026e48f85290cf2227c47289430aba17144a585bd1bc61ca439e81550d2634f404d822521ca2492052c4551e59028e33c90a6813725242c1894b120e250a04bc2a1112d022e0f588c4810f07ac4174039812e21240438039109e14b4425808b1085025e297884f071a0c54423852f109e210c689873f012e05542eb85570c35025e04384ef046a007a048c5ff0dba0c1c2fc408790a2025c2978091010e212a04bc84f002e00e44244091909200e4296884e810f21241fc88428073171401c80871066157427d80070399022e2ad83f30e160d4435e8e8d108a146c0aa403980722144045884b0af2384c048873d06de1732048c89102a900e642785bd0071022e42785bf00730d5401c4087841e4184425407790b60e2c431407392b62212038cc97044230ba032ccaf04423112031c4c5096a0f7a030c61d11ae246c0f3895080ab04bc1ad40078a06001a025c4931e41010612f82d902e900ee11782f305bd00e623d8154806f15842fa402f844a3762013c07f04bd004e2f38016801b1eb438886a7056a169c198400987060e146198d33186d001e41d884903ce20aa001cb8304422e3a000c00d000e31d40378003171200240178c71006e31ec1e0800107060e0463c8c7708322ee406b818d004e16546d280bd18c9000601b8c7b005e31c40018b89001a00046018009151a00ec0098d510c5e3a9c7ee84d118ee02f401c8b46807700bc05b4037805e31c4006800317121054045402f80c231dc01d800d951a00046018037005e3f8c73a8b470b2a166c006402f80062e2401b800718ea31cc0008c0300122a340178c17168e1b1c3198fdd017a00e67608c64806f23f463b80bf000e31d46398c170d8e18cc0018b8900123f72010c4bf1ee1000600480210306000463b80c3094a06b43388039000231dc01b8c710077001c63a8339012d00e60008c7311fa001c63a83371ba200043588c76806f000463b8007073e31d2000c001006e31cc7f18038806f00dc013800718ea00841e0818300de004c6a880bb1c9100e601380210306001c63a80bb1b020cf201bc001016d009e2ca858b00810006010818300062e24004800117721ce432a8d510ce218bc01b80870356009c02f4037804200045dc80031712035c0038c750782060c037800901763692000c00718ea00841e0818300de000c5c48009007202ec01b8bed00e606640008c79083231cc19b804b1b7a0cf46e8836d0a1e144403240018176001c63a80210782060c03780090002128c04d803b0e4d012e039800104ca02bc1e88c7d04da028a01bc0bb00062e240038c7500420f040c1806f0012113c0fa8c131b761984724866d0356009e14980a28043001c63a8003171231ec02a8c7900420efc1e18c7318fa)))) (q (q (q (ReplayFast.packedGroup 6 0x20c404809c81070014046881d01121fdc2ec80830f5e206c3788737193e156c406408d800a02243fb85d910361bc42ab87368113001404187af08fa42e440e80890d6a1c6440481d2811300140ea82e52172208404187af035600ec3e887c1100e1e1c6bc80ed0f0603e402c84731981020e00287c1000a201c04187f700761f4411f806b00de01a403680810cf620843cf8ef5052a079c4b54083800a00ec3e890b903aa2084172855f0baa1b9c3cf4005807601bc41c80051e12020c3f587a90abe176c3eb4083800a1764035806f1dd61bc439b855f0ab614bc3d5404184f641e2002c0410112020c03486591e9a0594002806f00d211142978b6b06ae100c5b040899e12022411a82068113020c020806900da0b4c5a440839e1216e4044808320661efa041c08901063c2402085b900d201b40468095016e2d3c3df804100d2001403683cb1ac22d3459f84a50ef603c405140b785b208d40b88d610731025678480891e06081a046c06b00d201b46348765046a2cea044c04100d2020c0028f0900d601bc0368b4b0cb20b6411a8b5d016e045c6b08b43012a02345b680890eee1dfc2ab8018811b01ac037806900da17a45b783d116d212943f5808d1005045e020806900de19640368b4b05b22d740a98f0900ce12745b68f4d0e8a02540b08b5316860c3c3e384750f9502de32c85b900d601bc034806d0bfe40fc60284730ac217940b08b4301121ddc484877e811301bc034811702462ce420b8b6a81070104041865902ca3d32041cf090082020c1038213193e0e3c026819881070e641098189193e3b8a020c041016e17fc2f3807d047e16e4041808900ce01ac037806d21723d3404c84d320de39c45f78be904aa2fc40fc830b10262fd205bc0411e12025429780b70aae156c79a880a816f02dc037806906aa0ec43678bd8816f01ac3fe87ed08ea006204acbd700d601bc3fd8eeb0dd21d342ab855b103e327c408408d8aae2f92020c1671e9900ee01d80b7012a023401d84710386184417a82f3054e01043ad807d1fe605e45c5409d862a203204ac79f0f5e00ec3c7880d011a11c430881e900d601b42f281fb14d60b64523408d8f8200ec0e18c9500760cb414781c30c22019c035806f00d201b43d7879f03ce092404686910b5a1ba416e82db03aa054c13d87f70e4626fc22c403b8076027404a81cd06ba1e0a0e9c0171019073604e803b012a1fdc3e080f108663c9204ac2d5012a07342e9842d00de01ac74e834f0f690736037806b1dd61bb437085d3085a3a747ce834f0ee5025616a85d3085a1edc3bb87d701e201bc0348094813b00ec40387eb0ba610b416a80a30ef603c4792409587ca0d3c20687d5075900ee0e6846f012a01ac037808102b600ec3518eef10ea294424483d50139073628980c982b611bc033806b00de01a4036860f1dde12e45258a5113e60f544208b670192032c5c541ab8aae156c40e8c9f1019068e3e387d302521f2a0d0c1a91dfd04662ae81190862372c00f419f8892115c56b402b8d4600ec01541879cc6061a0cece0504c5062601884f7031106660ff81db031308cc0c441939b4e00ca0c8c1850a1106262a6857d0aa1061e3a28262830b061419387c51cc6142c4498185030e1f142858645047a37620c3ce630a36405446e41858a5e33c43e28529030a19ec2dd83070ff218142f6418584363e4c27841818b2a1f920beca130bc902e623780b91e42124c15b417b854e07ea0b7c4370866264a031c4c700c505b62ad880082d3119405785f704fe16620b1c221187d057624c8522829f17442478e130b160f7a04cc5ff0132164415085810b3212cc7b8414b86a61ab20a1c6a70b5504e60c183c9001504be2388344823742a46fb407783d60aec0a1840b0d49008e03b811b015a005c097807705ae21940838853023602b401188630ae613bc2948c831f36218417280010b7e087c311412f80ee008c431811b015a0a0c00b407780ee046e08d846d007204bc41a855d066104be08d802310c611b4107886109be156c82a411b824a00e203bc52f0159008e011811b025e082c43385630271008e011885d023604bc1058867015a155423682110e9a089417081490bd63c2442d4023823616e409780ad0a66008c03b41398a5a218203bc077200504be297811a824b07ac083411b90ca046c236820b015a219c2aa8d6282372194236852910c216fc1a14107820e20ac3b6855b023610b4092882f104611c41a28f8710610496083882b0b7214b441686b70baa1764418882708de17fc2f2411b820e20ac059811b0baa156c27e411b823620c43b68209016620a4092852d10590496083882b06a20fcc655870f07121b9463f8b79104d046e41781070dea20aa08cc355080904261418080820f0c54297882f104616ec00988310c0214a441685bf0b8e1cf436f903b104e2de41a780b281ef04645af40e98aba209206ac195080100860678020818b10ac22440c3840a23da060c5b1087502fe2ab90ce817710e44a340b981ee3c84249815b00760a7a059c0b308da14bc29680ad0d6e22d205bc441074611c42dc8e728167226c05b81e3016622dc2ab88b908da12aa05bc0b3116e22e41c6820b015a22ec2de829d08f502ce45c80b703c60e340568451117202dc0f1838d041622ec0598de30e8e) (ReplayFast.packedGroup 6 0x308c041806f145e0afc55a406f847e09f4037408395162a4c2c78a9a80f700140c1805f0c5618dc6a186290de600fc6ff862d079204e41ba82791a5a17542ec848280df0af455a907915cd01ae01d818300be18ac31b8d430ed200fc6ff830d047e01ac132829100de09e483c8073956634b2037c23f00be18ac31b8d430c5e19cc5f9829100de02d401f8073156632bc696827504e2000407b8c970eea2f042a3841919522844653407384ca0c3411f907880df2b646568d2d0b1e09e4674406b800a00ec0c180b500be18bc3398bf30c5200fc3b48079034e03b46de82ed07920f140358cd719be33a41a0858f16ce21a2035c06f083201ac669406f827e008a035c41908262b348038cda8077060c05a805f0c5e19cc0d684a319c22b5402f862b0c6e350c3148dbf0ed2060c01f8dff047e01ac148803b1a5901ae00284a319c2017c3148dbf016a00fc0c18dbd078a335439c841917a100ee569827504e209e40008c23193633943ba8bd10a8a3e7a01ac6350c9601ec6a185dd0d4e00d406e8df6806b046c07a4013806a00ec040801310b2183c035803b0f0a02e4039406b80d6089401d88850072041c037887f1de207ac38d870b0f3901be00988590c1e00d443b803b110a22c4357406b8026205c42c4035862a01bc076887f002621640e18471007622141aa803500f205d40a4806b10de03846b88f8c80d7004c42c806f097a00ec2428ec920ca2f5201ac06f097a276c43f835501da004c42c81c300d6127c01d80390106006c85f80fb16822d1401a81eb0361020e01d88850aae21bc03987f101c101be43f801310b211c40e181730292069403c803b110a410c437807300db155c1aa8f1f1f1901ae03587070dd201b4076801310b200ec4428471038605cc82181491f1a21ba036c1e300724284035c31510fe00ec44281e30f3900ee009823b10b1004e01d888500d621fc2708555002621bc35e870b03b101ae009886f062a21dc01d88850bb2155c1c587370de23ae40c285fc8077004c43785d9007200ec69e820f044a20fc2af85dd0d2e14a443f8815105d00ee0f0803b0ab6157c43f8c9f107d00ee009886f0d7a1c2c01d8039020e327c833887e807719ec44485c10072004c43785d90bba1a5c35e8d690a6620fc01d831510ee041c2fe837b03ce39e414a806b05620abc333824a807720fc01c801310de1af4385887f06aa03a2009c01321722222009c01300da20fc01c847d007501b643f85d500720c343c281ed00da0aec076806f02b6410c0ea897b0a02031c30b830480df00ec01c406d8ab61a82035c5c10baa1d342ac89050dd222142b080a480cf400404d403b90fe22140439056800b001401d873d0b9216fc365852900d6019c105406b800a00ec39e809480cf001401d873d0b1100ee01d806b0e5a019a035c69300d6020c036406b83c60224037806b0dd63bac01d86cd011a1eac3f6855f08de056c39089eb209900ee01d8005012b02dc2c487e880db00ec34f80050a6a1e8a034c157092900ee3a386b90d9a1a4c033800500de01a40368095013a00ec1c687ab0abe09341d78721051e0f842ea84eb102100ee037806b0dd63bac34f86930076078c04187a90f461f7415d409d80de01ac3758eeb00ce027423e87ec813b327c033408380d201b412740678106019c39e80958d9a0232033c09d012a019c002409d8106025400281f110050256041806f00da2eaa033cde300ce207a041c0950106142440540958106001404a871b0e7e378c2e488110b7e032204ac0050106025436585d70a5241b4408409580de01b427385570a7d020e0c2891f0d96020c39e871900de01b440584e7060e1f6c2a04083800a17242df891f0d95019e00285cd085a019c097403b822e00140518109012a00ec0418de3013a207a051c03b000a14140518095000a04646f1881082330a0c01d4109812a00ec0028de3022e042404e87c2822f001404a8de3014600ec408809d88b60272084c1e303d607b400280951bc600ec3d082410f11028e04a80a30009032629486ca816f00142de85c90009028e294809da11e1b2a04ac03b012a028c04e408d80de01a404640a38c1e019c035806f00d201b4237815b1dde27cc25c80c914a2292c1ea851303aa2f74182825707ed027639e87190dd60014035806f013a20242828eeb0fe50276035806f1dd61fb204ac09512be001204ac00500b3171418a8109002d00ee3d8803b062a1f343068471000a019c02c80950fa618843d285e50b6200942ba863f1e0601f418240958cf6016601d83150f9a127c002806b00de1f3c404871b0e3e1cfc3788de31dd6068a01dc059012a1f3401d87b0812b078c044c38d000901663e580590f9e020c3e680890e7a1bac002806b00de02041c68eeb03ee06cc3e34089a0560012041c79d1e02202202cc7cb000a01643e681190f4a19ec23e8f030fa61f1c1728e6880b300142e2867b002d00ee0f58790800b01ac037800500761a4437480591dd61fda02cc005010604a4410803b0baa1a5402c83150c121c1201dc00500b21ebc041803b0fa201a418a880d04a21e7a02cc08300d601a4044815b00b227cc26440598112020c033807f00fa0164243848b015e08bc4614089800a01bc03487f710361bbc367871d0112207464f880d011b156c7854089800a)) (q (ReplayFast.packedGroup 6 0x1cfc056846d0ab6186a00ac091062a02b44998015131a11b41f884c90ca2156c335813105fd024600a898d132e24cc236809111fe020433d89ab002e11d4056855d03da1cdc7ef86f10b5a1684229886d06f50246499846d0122327c05685770165024600a898d132e11b44d38191041602b44d5855508ea1cdc3788917002a3ae44c640159266024c47f844b08de029c056855d03da056c48e80810d320244236861b0dc2177435380ad0ca20d5c73282b917d6139427180d901e605346dd8014812711f44d38191015a155c236874d0e2e159a018c18d0061024612e8200811f1d14048408d811e0232048cc1903f1023e1838d8d07c5023602c85c505ae169202cc059016217ea02cc0590bf50226043873d0e423e1c2ec8010810f021c04485cd1bc602344b0808f01220fac1f48b71015e124408540918b9a021c6f1808912c210b430681bd06cd023e18182191fdd02362e485bf0b9a378c21a89a48113021c2e68de31ff9021e2e68185086a082a002c00505f1002e002800a810700146de407b800a1de203bc005191d01ce0028dc6802b001400a406f800a1922035c0051c91017e0028700806300146e1402f86aa01da004c4fb00de07ec29685a3006223040378031111e1574004828f0f5a1c4434b802f049500c600485e700d601bc04f8767007600c447587670ba221e2018c00900de01ac18985e70076017c2ff859306e600c43b880730ba2030c61540739c2a1054371405f801201bc2f3803b09f614b42ca81fb00e61c0a004c06b00de179c01d84fb0a5a017c49188e303f6168c004889c80bf020c2168e1505a6179c01d852d00de168c03d807309f607ec035814f00be021c14a86fe810f209c21e88bc80bf179c02f803a810701bc33d840680f701bc03d80830ba2021c7dc8836810f179c03785a3029600ea041c5e700de01ec2d1803b1c2a0b4c0a5883680f7179c01d842d1c2a0b4c41b843d029e240a039c5ff0b720572004c2951862174434080090dfd01ae03582a480df01bc7a680991cc60c9c27d8fcd0a5a17fc0b48745112601f427581d70cae067427c809080df01cc27d89b500dd01ce247858b1add01be03780cb019e034404981870b1606040ce8c0505b2379a037c3ed1ee23af2035c5d10ba5017e42a8041886e052a01dc011030a082a008c8c70022271c02089bd00762502020c011002d00fe0788158802314bc4de8941118e00444a089c70077156c6d14011918e181c4c7835300ee03c46e68870801f048405a818300be18ac31786370ce6350c0d6800f00220f042ed4011800a01bc020807b030602d402f862f0ce606b4252862b0c6e350c3b4803f1bfe0c34314823f034e0dd413282911a5a020c6768011007616546574011811a023c83c82c11921003e002804100f6060c05a805f0c5e19cc0d6862b0c6e2fcc6a186750c9a18a43b4803f1bfe18b403580f50022003c06e80db0e0a3e8c3358715074a07cc0438d2d04860a445e98dbd078a11dc6da820d00e5021e0c186a91da2025468d407380e6145c2ce851480e713a467585c30c4d01ae0c180b500be18bc33981ad094a01ac037804100f618ac31b8bf31a8618a43548769007e37fc186862d0e0a1b3c0448d2d010601cc043809584e227ec23b82ee810f346c0f2808680e7129411f81a71ff20bb41328275011a023c03990791a19023e83c8bb0811b2f2c1608c6c810f03bc00280868113001438286cf10fa35a405a803f048e0a4415a82ed01de0abc1d58087869a184a037c183016a017c3178673035a18ac31b8d430c521da401f8dff00de0a4417685db016501be0c180b500be18bc33981ad094a01bc2c5803a80df00fc0c18dff00be18ac31b8d43008234b42c6806e81071b2402f4073826a041a037c183016a017c317867317e618a46df862d00de01cc1e283c10e72020c5608cbd197e40142148d348107020c0439005083232e2041cbc50a1a2f0a039c0051b7e33b44fd8c6118460b045df406f800a1da411f8c0700be18bc3398bf3030602d4314806f04ea33b43a182ed078a020c0438cbd00e632fa043cf9f08322ae2041cbc5178601ce1a08b6680df060c05a805f0c5e19cc0d684a517e618a46df8769007e37fc6118073047e301c03782c10b162f1a039cc6b05822f22037c70915123e7a020c07b030602d402f862f0ce606b42528bf30c521bcc3548687007e37fc186862d0ed208fc2ea85d900de3b440208073010e2b0c04480830eea151c55e83c1090502260028ced0e860f1451784191575021e002858f161602245498ced0e860f14043841915f902263ba81dd0ae23d0a039c0730baa322454e40738bae163c554827113f608b41e281cb03a22bf444580828083175c343823f158e0104557824504e22a1411686f703a22a6a020c041162101be2ec81f500f6017c0c180b50c5236fc3b4823f007e37fc037824704860a44176873900e60234047808914ae0b64576408f95460afc515408d94ea0afc5124089850e2b8c16c8a5280e72b7c5388aa1050e2b42037c07b030602d402f862f0ce606b4252862b0c6e350c01f8dff00de00ec039858f15bd01be0c180b500be18bc33981ad0ed200fc6ff83110d6a1a4c03d84a50c5618dc6a186290de636d46df830d00de17642ea8d9904962f840478482810f290c2c78a3a80df) (ReplayFast.packedGroup 6 0x8202cc355008f0494023404f8092005401d88bf0c0e373402e886a809314bc01dc0490022023401d404980923f0c01d4049809200ec043873d0bce175400b82150e410126002819100760124264804f12de07c44b6404f832200ec043873d0baa1ef400284c9007626e44d68189086208d478188050c8d012601d8049010e1cf402c832b0021012601d8059002e00ec2e587ef0076016400880491f8626e2024c00500923bba01dc93f032226ec045803b008a26cc0c889bb0ab610bc18c40478ab617547328143126900ee01d85d5008e270c0c890571375011e02381911376156c11a818904763c0c32380a112e1011e49f81911376156c48581ed008a020433d89290661011600284c8807b0d4c00a40358a5e25ba012c1eb02950086297886a801714bc49c4005800a002c2108021002a0e0c2dd8035004a0d5c51a8005097e298c033858b15f209b408f80bd07b210b4242856f15e20f0c0394025804a177c01e4035804200541bf842d000a00942ef85b3008a109c01a803d8b321cc47634035804210b42dc85b3000a00541bf8045084e04c42dd891119b20e0c1ab8e8b142e032c60a861f006a00f2022c1310b72115c2108a19025a2b3201ec0250b760ffa01ac025008e37ba010c5bb0016003c010835715e9008620a8004801700541a780150b760d5c01a8005004a16e404f8ab715de008425b858b14c6112457c8417022a09b41e38a3500f62b2c06b813b142d00162d9800b000a108a01ac1c707060dfc57740058016011400285df0bc613542dc85b3084a0afc16081c30bd9001601a8093001623d42c58045007a0f3400285bb0b720b9a002c0150b7216cc1b984250a1e00141c18457026204b450b4005817a2c5400282bf15d100d60058015004a16ec560835700cd002e2dd83570126011401e800b001f0d3c00a400b810a298c0128ab7017a27b421680150b7216cc00580c5089210647458115027628d40658a1713fa238439c800f1b7e00d2005c49f0016013c1e483c115f227dc578404f810a298c24f800b009e162c57c404f883228d408e849f0306009455b80bd0b7209b402f866d012a0c345c0400b810a298c0c18025156e02f4577858b078a2be4005826d0caa01bc37c804f146a01f408e813b070e285a027ca63030612042f482bf15c100f600a8045012616ec01e8a3f009e2c4c20c80a51601013e00a85bb0706028a01ec5b301fa109407e8025158a16ec2dc803d043e14c454b85210f9100f60428a67023a05fc0128ac50b162c5c13680bd002a23d457b803d06f2020c58083c3160e1f7c0a0850f0aca2a5a022c061008a00542dd8419159a0de40a84045802a01142f185bb0bbe16e456b84d507060dfc0cf8acb159a013c0a340458126018402285bb020a2b5c00a838302a10116012865f0b7616e400a8045033e132c1ab809d15ad0116012865f0bc6177c04c8133008a05f2030c5b3084a024c56d80250b7228c4558818d0b162b7413683c900c20454749809080c3009455880bd00be18a40358d510bc6177c14b838700ee29bc0be8061000102961bc80a386ae2bda04ec3831595024e04e8093004a177c2cc85bb0146029c00a838106ae0292053cb0908322bec58683c515a6009455f81450b7616e416082bf15222b9410f8269031e102450640a595ea106404f40a394721f2400a8731070228d204fcaef06fa2bca04ec0fd004a177c2cc85bb0b721f2428e8530812716cc216809301fa1092049c093147202740988a1c813b038c04e812d15a5027601285bb0b723d8485f8ad314fa098c16b80e50d890266012812d0256197a04ac183035d024e1c28014810b16e40cd407d8b72112425b87c880cf00941c18ab680c30134042402580ce16c4030807d012a018403385b1012600940308099058e0c8c03e8113021e019c2f185bb0bbe16e41b88421002a0a9c26a81fb0886115c53f878d0f16377c0618a9481330bc401240958832024e2c6852680fb018401282cb06360b32030c0670a42018403e81150b66109c3e480250bc616e47e8848d089102460498a3080fb00942dd82c100fa05ec537407d8582018408a802500ce147c17e85b903c60a9c0cf807d01fd01861028025051e16ec2dc8061021e024404a4061804a0264102828f0b72018404a82cf027e37cc53740958026041c341808680c3009404c806101290266191831f0591025601285bb012a297a030c0250b7601845188095859e0246153800680c3019c29087c908e616cc21380250a3e0bf418685bb0b7205fc08186550ce206bc24f82a708921b140308e971e4d00963c985b9004a09fc13e85ec804b009483c8d6d0122043c04a80150b7607ec83c809901be29f204cc5b3002a41e404f83130b7616e436284350ed603e409d8b09084e0e047228af4812b00542dd8ad307020542048c5bb03f6178c2dc82d701d6297c1148091000d024e08e8a5e8123047409381a914622b5c33c84171c75013e0278e4480fb16ec16082c3082e29bc56e8ac915b617a403040678b7616e4298402380ce1ee200ac0151072024c03e802306d2005203ec07d041602444d28095131224bc4c9801502de03c438981a90152259204acf090029024e29680148123005429780ad08da1ada03ec52f002901a603e807f1e060c1479a80690c9d005600a8191010e))) (q (q (ReplayFast.packedGroup 6 0x6411a800b05bd00660098191003600642ad800b071613845b140138292002c00980411e060062020c1910036156c2ea8d271f19004e0c8801b0026156c005820f00321384011838b16c6052400c83f1067d004e0098023806a002c16e40138026010400c40138322006c0058555012a17640118d4707c6004a031c035009a018a021c04305f501be5ca801586f20052036c37d0029016e02d801480d710dc00a4069885e0052004c4670011018e234800880c311ac004405f8722002202ec3930011015e243800880a70fec004405187fa0022026c46f0011012e1fa8008808713ec0294023804601060058f028047002c16d822500160754004803b008a007c00c81910036138404982dd0292008a01dc03b008214bc7e68f4d0c02376c183905f091205840b380d318090106300891f0186064400d807d0012176435b403b808a19f201bca7120a900c660785d1183d00a600a852d188223ac05c85211c49002e00580291f7a017a005c00b0052098403c80190322006c5ef800905c205241c5806c8053002c014830b061206447e68e63011d00ae1f280148053002c01481910062006c2ad802a806311f4059402b803634f406184df03c64152014c00b17be078c00c819100360024014814907e223a2014c2e1001700a412a823500320b640058191003605d40b8846f01da094c00440298052002416c800b08de00ac0ba4029846a064400a82310016006c00c8225004a098c03c8028805708d41188075069201fc03d402989c215541c5809b06a20d82012c25703fe013401d400b832a002c15082a916e202bc183802500c20a3c172804500522dc411a82031a7a190c79a805f0a9e1c940ab83cb0ede0f4c3d380828053064400d8025003202942aa8d2d0132012c053400b8016009416b800b0052098c12f82d90c7e00641818fcb0322006c09b813d0ebe14040bb8e0700121784028803107c202d401540318b320f6c04140299f9606440348019003602d4746400b80823f2c0188029032a009400581c91ac2031c02b825f0c7e078c1128019008618040c88599006e006a021c63f0322010c04487b28087010c18e863c80173f2c00580311f9606e40c8875f0032017403184d90012006c00a80b506ae332c6648ccf070a11341cd406387b223c400a405d821a12b2020c191008100c60c8803100830a1404b825b004e057c75b4031832a00a4067802503223f2c11b82e9015e0ed40678e8b002a02d41ab8ca519a2333c469826d020a34ec05e8bcd1726035c01840298c1a018c0244025804a00a2015c7570e1e1b4405f4029854e183c1978013002a02c400d82a7036e002402e8087013e01044c081e30976006600c808900110066022802900d6022c22580ab02aa00640a48f290056028c035808b015602840528e2b1982069c076806f02e2129c20183b28053021405b401b8052006a009c0290025030e01481e0817700a436240b980523fa205bc029129902d60148650816700a449440ad80521822055c0291cc1029e0148978814b00a47e440a38052260a050c02913a5027e01488cc813b00a449040998052261204ac02913ad024e014895c812300a4476408d80522252045c02913d1021e01488a4805700a40db800900d627a401289d31cc200aa042c06b0a1101be014806b13a627a47e480091cc209da035c045005242e400489d31f52064400d894d06aa0fc46838fa2805302343f08967011613cc035804f07de01140148529011a0024043808b09e602141ce857b126100a604584f300d601bc04584f3005100b60168316811702342848045011a022c043873b1a2a0244443800903aa11bc0ad82e51e7621d2048c259010e1cf439780ab13bd022e046816d04b2273c6f1873d0e5e1c82044c34900d50216046808880af06543a5876080772e6412f401b810a00ec4be802500ae27344a7801b0026002401d897d13c202ec07888990476254a00dc08b007625f402b804500360202045c03b047625f201dc03b00af19ec4a68085001217640458013129e015c6a389cc80af19ec04280090c06254c02b847320bd022e04280090116273433d89dd13020052045c80f038902160db897d00fa180401dc9e1008a00ea00dc9e1139a021400d8009005742c400a401b8376203c23790430036056c07c802b032500ee04889cd0baa203c0428093011600ec4a68e2a812702442ea89190c12197201dc9cd129e069c0428091101e022c4ee894d0bde33042cf80ed1a5600ea045c47d1e6a01a400481490c7e022c6bf409185ca0b740a481d50012273404280190c12237c4a6408b8d6a1acc3758d15208e114a042c49f08e63c8432d4083839e0052002c005132901f6002903a80f700143294077800a0a22037c00513c901ae002842880cf00140734061800a1cca02cc0051a89013e00285b68077410c004403582b60022012c0051709008602e80148023118c00a4009807602a401d8009115600540088855124610dc012803480230da401d400b80d218fa004c0210076002c010803b001200442ea852d0d6e24ea010c03b06d20082024c0050bc900860108059009e012400a88bd086e0092024c021009217542ad8d4680bf01a41094059907200ea024c005007600442ff8009004201240f7828d135900860108059009d008601d80110012) (ReplayFast.packedGroup 5 0x1400180610002041c035819100aa00a401f86fb008a06844644005800600140f5855b0019001601d800500a1000e0228003003e01a401d80510322228401e8029000f11d401540058baa1ada001c001004200e2000c009006e010400c8013002e0084001800b00da064400d8011063a007461f821d000e1f8c0004003802e00b400c81910b2a000c02f8413000a07ec32b8fad00b200cc3238f9b0049001600c84131c4a1eec00240038b2a162c0c880190026012c02e806f00c6000c00a82a3004e00d2001c05b004200640328e2509ba000c7cd80d700e209cc03183c7031601cc0118031003a422a025c0c1003210440274017802e006e00c8419082201da00bc019002601d400a806d0016019c03c811d0242006c5e6801702223d8485f8c3d03221654131804a80f3017400c801b0061019e033801880eb06441ab829d198d017600c801301aa0172013c221194900960fd8027004a0b1a037c5371f260b2a033c013020d018e0b18ca680c300ec028404b80960a0202fc04b020901760258dc480130b4c0044057809625da02ac04b1159014e0258974809b012c4574049809625fa014c009009a3d32009c4450011002e0048fb900260024005859b188200a41ab8edd0a56041c3f185a880530024297800b000d004e6658009001614bc021400b801200a4608800b0202004c0b585cf0091002e005806b19c1002e20c801b001500a609381210f3233845cb8055005100c6004842d0ba200c400a8c0c80a300247a68009008a233c02685d907e201a43358050805700ac6bb40518a5e235a025c0a9001101062968008806f302c0044035987e005461e402988320042011cc3b0442328a00dc511001100667db8008802f01bc5c9401397a2047c670400b9996005466a40098076005c00485d90016004c00d855d007a02ec6a54013801600ec009808d002e006c04e85d5068e0242009c00b002e02b2004c03516e20134011801300121a6400c802900a20b741708033050a0702014c04d009e16d436c806080130134004804b00c10026011804d0092002c0148009098205d45ee82e08053008c0098053072d004e02680570025008e026803b00160204014802300be018c03083dd0c3100a619a82e080470134005808100321a64011817304de00cc170805100c215240334023809a008c03181971cb1008e005808100461d7c02680190d32010406680cf005200cc17080510a92013a014c00b01021a3412e8a23003602b401480c309be0b5c05d803680530b5c05d8028808302bc0ca82dc804706d40df401980a60174030400b80760114005401380960022005c0230026)) (q (ReplayFast.packedGroup 2 0x11c44140078052000c078806b0012001c002802f007e014437d80450342232a004c001000a21ec01088d0800f011400280070082015a003c069000e00140018041009a07ac2668028800f00ec0148049008a014c0078069000d001600080090042064401d8005110201144398069005211d4021802a8013) (ReplayFast.packedGroup 0 0x322010401d8003000a0004004803d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27588 : (runProg 6 (evenMask 217) (s27588,get4 s27588 0) p27588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h38 h42 h64 h78 h84 h90 h91 h93 h100 h102 h106 h107 h116 h118 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u46 := (R u62 (R u42 (R u38 Z2365 38) 42) 62)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27588 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4655,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),Z6078,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u42 Z2145 42),Z7410,(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R Z296 u102 102),Z4893,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1165 71),Z6390,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2426 u43 43),Z7605,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3506⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z5257 u100 100),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1589,Z6642,Z1589,Z1589⟩,⟨(R (R Z2584 u52 52) u58 58),Z7812,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3763⟩,⟨⟨(R u7 Z713 7),Z5646,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u4 Z1831 4),Z7078,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u120 Z2860 120),Z4042⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4731,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z6174,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u107 Z2233 107),Z7483,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3331⟩,⟨⟨(R u71 Z326 71),(R (R Z5082 u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1212 120),(R Z6455 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2459,Z7668,Z2459,Z2459⟩,Z3566⟩,⟨⟨(R u4 Z557 4),Z5312,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1642,Z6888,Z1642,Z1642⟩,(R u116 Z2649 116),Z3818⟩,⟨⟨(R u71 Z749 71),(R Z5697 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u38 Z1928 38),Z7149,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u57 Z2941 57),(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4783,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,Z6230,Z1077,Z1077⟩,⟨(R u107 Z2274 107),(R Z7526 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3384⟩,⟨⟨(R u7 Z342 7),(R Z5167 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1375 91),Z6518,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2490,Z7729,Z2490,Z2490⟩,Z3645⟩,⟨⟨(R Z594 u68 68),(R Z5396 u90 90),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨(R u65 Z1698 65),Z6938,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2745,Z3861⟩,⟨⟨(R u78 Z799 78),Z5830,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u7 Z1992 7),(R Z7238 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3029 57),(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z4844 u100 100),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6314,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2336,Z7567,Z2336,Z2336⟩,Z3441⟩,⟨⟨(R u1 Z401 1),(R Z5195 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z6570,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R Z7759 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩,⟨⟨(R u78 Z682 78),(R Z5591 u100 100),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),Z7010,(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,Z2825,Z3883⟩,⟨⟨(R u65 Z856 65),Z5862,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2030,Z7284,Z2030,Z2030⟩,(R u126 Z3202 126),(R Z4498 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z924,Z6098,Z924,Z924⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z7434 u28 28),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z308 7),Z4903,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),Z6406,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2430,Z7613,Z2430,Z2430⟩,Z3519⟩,⟨⟨(R u107 Z523 107),Z5288,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u93 Z1594 93),Z6674,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u116 Z2590 116),Z7827,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3776⟩,⟨⟨(R u7 Z720 7),(R Z5682 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,(R Z7097 u28 28),Z1871,Z1871⟩,(R u120 (R u116 Z2909 116) 120),(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4761 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,Z6186,Z1046,Z1046⟩,⟨(R (R u107 Z2240 107) u123 123),Z7496,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,Z3351⟩,⟨⟨(R u71 Z330 71),(R (R Z5115 u84 84) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1224 120),Z6475,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7691 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3606⟩,⟨⟨(R Z569 u28 28),(R (R Z5355 u90 90) u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1654 u94 94),Z6892,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u120 (R u116 Z2693 116) 120),Z3823⟩,⟨⟨Z777,(R Z5704 u100 100),Z777,Z777⟩,⟨(R u38 Z1940 38),Z7163,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u57 Z2945 57),Z4223⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4793 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1097 u30 30),Z6242,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2294 u100 100) u106 106),Z7535,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,Z3390⟩,⟨⟨(R u71 Z363 71),(R Z5172 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z6534 u28 28),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨Z2497,(R Z7742 u28 28),Z2497,Z2497⟩,Z3656⟩,⟨⟨Z599,(R Z5401 u90 90),Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z6972 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2764,Z3866⟩,⟨⟨Z809,Z5838,Z809,Z809⟩,⟨(R u7 Z1997 7),Z7244,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4442⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4876,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z6346,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2345 u125 125),Z7583,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3447⟩,⟨⟨(R u65 Z424 65),(R Z5203 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1574 u27 27) u29 29),Z6586,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨Z2530,(R Z7765 u28 28),Z2530,Z2530⟩,Z3733⟩,⟨⟨(R u78 Z689 78),(R Z5596 u100 100),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1789 u3 3) u43 43),Z7022,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,Z2843,(R Z3978 u84 84)⟩,⟨⟨Z877,Z5871,Z877,Z877⟩,⟨(R u120 Z2064 120),Z7301,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3231,(R Z4511 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z942 u3 3) u27 27),Z6122,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R u107 Z2217 107),(R Z7448 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z5066 u84 84),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1184,Z6430,Z1184,Z1184⟩,⟨(R u107 Z2434 107),Z7626,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3527⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z5294,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6687,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2632,Z3783⟩,⟨⟨(R u71 Z733 71),(R Z5687 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1911,Z7121,Z1911,Z1911⟩,(R u120 (R u116 Z2921 116) 120),(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4767 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1054 93),(R Z6194 u28 28),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u42 Z2254 42),(R Z7512 u28 28),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3357⟩,⟨⟨Z334,(R (R Z5131 u84 84) u100 100),Z334,Z334⟩,⟨(R u57 Z1245 57),(R Z6494 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2481,Z7705,Z2481,Z2481⟩,Z3613⟩,⟨⟨Z578,(R (R Z5359 u90 90) u100 100),Z578,Z578⟩,⟨Z1659,Z6896,Z1659,Z1659⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),Z3833⟩,⟨⟨(R Z784 u14 14),Z5819,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R (R u38 Z1949 38) u46 46),Z7201,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,(R u121 Z2951 121),(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4798 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1102 u30 30),Z6270,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2316 u46 46),Z7548,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3422⟩,⟨⟨(R u71 Z370 71),(R Z5178 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1427 91),(R Z6547 u28 28),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2501,(R Z7747 u28 28),Z2501,Z2501⟩,Z3677⟩,⟨⟨(R u78 Z626 78),(R Z5407 u90 90),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u38 Z1724 38),(R Z6982 u28 28),(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R (R Z2770 u118 118) u125 125),Z3875⟩,⟨⟨(R u1 Z823 1),Z5845,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2013 71),(R Z7252 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u116 Z3117 116),Z4463⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4882,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z6363 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7589 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3471⟩,⟨⟨(R u42 Z456 42),(R Z5235 u100 100),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6606,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u121 Z2542 121),Z7798,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5630,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u107 Z1808 107),Z7031,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u120 Z2852 120),(R Z4002 u100 100)⟩,⟨⟨Z887,Z6034,Z887,Z887⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7347,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R Z3235 u64 64),Z4631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4704,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z961 91),Z6142,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u107 Z2224 107),Z7461,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3322⟩,⟨⟨(R u71 Z321 71),(R (R Z5075 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u56 56),Z6446,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2444 107),(R Z7644 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3545⟩,⟨⟨(R u4 Z548 4),Z5301,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6884,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u116 Z2642 116),Z3803⟩,⟨⟨(R u71 Z742 71),(R Z5692 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1921 u102 102),(R Z7133 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u120 (R Z2928 u118 118) 120),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4777,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u93 Z1064 93),Z6214,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u42 Z2258 42),Z7518,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3375⟩,⟨⟨(R u7 Z338 7),(R (R Z5136 u84 84) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6506,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2486,Z7712,Z2486,Z2486⟩,Z3619⟩,⟨⟨Z585,(R Z5391 u90 90),Z585,Z585⟩,⟨(R u65 Z1689 65),Z6911,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2740,Z3854⟩,⟨⟨(R u78 Z795 78),Z5824,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u7 Z1984 7),(R Z7217 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4836,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,Z6294,Z1114,Z1114⟩,⟨Z2321,Z7560,Z2321,Z2321⟩,Z3428⟩,⟨⟨(R u1 Z392 1),(R Z5185 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 Z1487 93),(R Z6555 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2505,(R Z7751 u28 28),Z2505,Z2505⟩,Z3694⟩,⟨⟨(R u78 Z632 78),(R Z5413 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z6996 u28 28),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,(R u62 Z2781 62),Z3879⟩,⟨⟨(R u65 Z843 65),Z5855,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2021 71),Z7273,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4486 u100 100)⟩⟩,⟨⟨⟨Z247,Z4888,Z247,Z247⟩,⟨(R u7 Z1149 7),Z6374,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2411,(R Z7593 u28 28),Z2411,Z2411⟩,Z3500⟩,⟨⟨(R u78 Z477 78),(R Z5251 u100 100),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u91 Z1584 91),Z6626,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2556,Z7804,Z2556,Z2556⟩,Z3757⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5636,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u4 Z1822 4),Z7046,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 Z2856 120),Z4022⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6050,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7394,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R Z3260 u123 123) u125 125),Z4644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4659,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z6082,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u42 Z2151 42),(R Z7413 u28 28),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z302 7),Z4897,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),Z6398,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2427 u43 43),Z7607,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3512⟩,⟨⟨(R (R (R Z518 u3 3) u27 27) u43 43),Z5285,(R (R (R Z518 u3 3) u27 27) u43 43),(R (R (R Z518 u3 3) u27 27) u43 43)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6650,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R Z2585 u58 58),Z7814,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3764⟩,⟨⟨(R u7 Z714 7),Z5648,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u4 Z1833 4),(R Z7085 u28 28),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2862,Z4043⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4751 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z6178,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R u107 Z2236 107) u123 123),Z7485,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,Z3333⟩,⟨⟨(R u71 Z327 71),(R (R Z5084 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1217 120),Z6459,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2461,(R Z7688 u28 28),Z2461,Z2461⟩,Z3568⟩,⟨⟨Z559,(R Z5344 u90 90),Z559,Z559⟩,⟨Z1649,Z6889,Z1649,Z1649⟩,Z2655,Z3820⟩,⟨⟨(R u71 Z751 71),(R Z5700 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u38 Z1930 38),Z7153,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u57 Z2942 57),(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4787 u90 90) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,Z6231,Z1079,Z1079⟩,⟨(R u107 Z2275 107),(R Z7527 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3385⟩,⟨⟨(R u7 Z343 7),(R Z5168 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1384 91),Z6519,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2491,(R Z7734 u28 28),Z2491,Z2491⟩,Z3647⟩,⟨⟨(R Z596 u68 68),(R Z5397 u90 90),(R Z596 u68 68),(R Z596 u68 68)⟩,⟨(R u65 Z1700 65),Z6940,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2757,Z3862⟩,⟨⟨(R u78 Z800 78),Z5833,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u7 Z1993 7),Z7241,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3043 u27 27) u43 43),(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4845 u100 100),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6318,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2339,(R Z7568 u28 28),Z2339,Z2339⟩,Z3443⟩,⟨⟨(R u65 Z415 65),(R Z5200 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z6579,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u57 Z2515 57),(R Z7760 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3712⟩,⟨⟨(R u78 Z683 78),(R Z5592 u100 100),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1765,Z7011,Z1765,Z1765⟩,Z2836,Z3886⟩,⟨⟨Z864,Z5864,Z864,Z864⟩,⟨(R u38 Z2031 38),Z7286,(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R u126 Z3205 126),(R Z4500 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4679,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z930,Z6110,Z930,Z930⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z7436,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z314 7),(R Z5060 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),Z6407,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2431,Z7614,Z2431,Z2431⟩,Z3522⟩,⟨⟨(R u91 Z525 91),Z5290,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u93 Z1595 93),Z6675,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u116 Z2602 116),Z7843,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3778⟩,⟨⟨(R u7 Z722 7),(R Z5683 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u38 Z1879 38),Z7100,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u120 (R u116 Z2910 116) 120),(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4762 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1047 u29 29),Z6187,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R (R u107 Z2241 107) u123 123),Z7497,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3352⟩,⟨⟨(R u71 Z331 71),(R Z5119 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1228 120),Z6478,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7692 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3609⟩,⟨⟨Z573,(R (R Z5356 u90 90) u100 100),Z573,Z573⟩,⟨(R Z1655 u94 94),Z6893,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u116 Z2694 116),Z3824⟩,⟨⟨(R Z779 u14 14),(R Z5707 u100 100),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R u38 Z1945 38) u46 46),Z7167,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,(R u57 Z2946 57),Z4231⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4794 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1098 u30 30),Z6246,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2295,Z7536,Z2295,Z2295⟩,Z3412⟩,⟨⟨(R u71 Z364 71),(R Z5173 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z6538 u28 28),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨Z2498,(R Z7743 u28 28),Z2498,Z2498⟩,Z3671⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5402 u90 90),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1712,Z6976,Z1712,Z1712⟩,(R (R Z2766 u118 118) u125 125),Z3868⟩,⟨⟨Z811,Z5839,Z811,Z811⟩,⟨(R u71 Z2007 71),Z7247,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4443⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4877,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z6354,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2346 u125 125),Z7584,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3449⟩,⟨⟨(R Z436 u89 89),(R Z5204 u90 90),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1577 u29 29),Z6598,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u121 Z2535 121),Z7769,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨(R u78 Z691 78),(R Z5597 u100 100),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1790 u3 3) u43 43),Z7023,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R Z2848 u56 56),(R Z3979 u84 84)⟩,⟨⟨Z879,Z5891,Z879,Z879⟩,⟨(R u120 Z2076 120),Z7312,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R Z3232 u64 64),Z4623⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4695,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z943 u3 3) u27 27),(R Z6130 u28 28),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u107 Z2219 107),(R Z7449 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3317⟩,⟨⟨(R u71 Z318 71),(R Z5069 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1187,Z6431,Z1187,Z1187⟩,⟨(R u107 Z2438 107),Z7627,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3528⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z5296,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6690,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2634 u52 52),Z3784⟩,⟨⟨(R u71 Z736 71),(R Z5688 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1914,(R Z7129 u28 28),Z1914,Z1914⟩,(R u120 (R u116 Z2922 116) 120),(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4768 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1056,Z6198,Z1056,Z1056⟩,⟨(R u42 Z2255 42),Z7514,(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3359⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z5132 u84 84) u100 100),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1296,(R Z6495 u28 28),Z1296,Z1296⟩,⟨Z2482,Z7707,Z2482,Z2482⟩,Z3614⟩,⟨⟨Z579,(R (R Z5361 u90 90) u100 100),Z579,Z579⟩,⟨(R u1 Z1663 1),Z6897,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2719,Z3835⟩,⟨⟨(R u78 Z785 78),Z5821,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z7205 u28 28),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,(R u121 Z2952 121),(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4826 u100 100),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1103,Z6271,Z1103,Z1103⟩,⟨(R Z2318 u46 46),Z7549,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3424⟩,⟨⟨(R Z386 u68 68),(R Z5179 u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 Z1430 91),(R Z6550 u28 28),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2502,(R Z7748 u28 28),Z2502,Z2502⟩,Z3689⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z5408 u90 90),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u42 Z1726 42),Z6986,(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R Z2771 u125 125),Z3876⟩,⟨⟨(R u1 Z825 1),Z5848,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2016 71),(R Z7253 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3120 u123 123),Z4467⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4883,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z6366,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2401,(R Z7590 u28 28),Z2401,Z2401⟩,Z3472⟩,⟨⟨(R u42 Z460 42),Z5241,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u93 Z1581 93),Z6610,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2544 121),Z7799,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3750⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5631,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1814 u100 100),Z7033,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u120 Z2853 120),(R Z4003 u100 100)⟩,⟨⟨Z888,Z6038,Z888,Z888⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z7358 u28 28),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,Z3257,Z4635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z6146,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u107 Z2226 107),Z7463,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3323⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1206 u56 56),Z6447,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2446 107),(R Z7647 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3547⟩,⟨⟨Z550,Z5302,Z550,Z550⟩,⟨Z1637,Z6885,Z1637,Z1637⟩,(R u116 Z2643 116),Z3805⟩,⟨⟨(R u71 Z745 71),(R Z5693 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1922 u102 102),Z7145,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u57 Z2938 57),(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4778,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u93 Z1067 93),Z6215,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2259,(R Z7522 u28 28),Z2259,Z2259⟩,Z3378⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z5137 u84 84) u100 100),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6507,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2487,Z7713,Z2487,Z2487⟩,Z3620⟩,⟨⟨Z588,(R Z5392 u90 90),Z588,Z588⟩,⟨(R u65 Z1692 65),Z6920,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2741,Z3858⟩,⟨⟨(R u78 Z796 78),Z5826,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u7 Z1986 7),Z7220,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z4841 u100 100),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6298,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2323,Z7561,Z2323,Z2323⟩,Z3430⟩,⟨⟨(R u1 Z395 1),(R Z5186 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z6558 u28 28),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2506,(R Z7753 u28 28),Z2506,Z2506⟩,Z3696⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z5414 u90 90),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6997 u28 28),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u62 (R u38 Z2789 38) 62),Z3880⟩,⟨⟨(R u65 Z847 65),Z5856,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2022 71),Z7274,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 Z3181 62),(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4889,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1158 71),Z6378,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2415,(R Z7594 u28 28),Z2415,Z2415⟩,Z3501⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5252 u100 100),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u91 Z1585 91),Z6634,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2560,Z7808,Z2560,Z2560⟩,Z3759⟩,⟨⟨Z705,Z5639,Z705,Z705⟩,⟨Z1823,Z7049,Z1823,Z1823⟩,(R u120 Z2857 120),Z4023⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6062 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),Z7402,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3261 u125 125),Z4647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4666,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z6086,Z917,Z917⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z7415,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z304 7),Z4899,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z6399,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2428 107),Z7608,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3515⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),Z5286,(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6654,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R (R Z2586 u52 52) u58 58),Z7823,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3765⟩,⟨⟨(R u7 Z716 7),Z5652,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u4 Z1836 4),Z7088,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2865,Z4044⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4752 u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z6179,Z1023,Z1023⟩,⟨(R (R u107 Z2238 107) u123 123),(R Z7491 u28 28),(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,Z3337⟩,⟨⟨(R u71 Z328 71),(R (R Z5086 u84 84) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,Z6466,Z1222,Z1222⟩,⟨Z2463,(R Z7689 u28 28),Z2463,Z2463⟩,Z3569⟩,⟨⟨(R u4 Z561 4),(R Z5345 u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1652,Z6890,Z1652,Z1652⟩,Z2658,Z3821⟩,⟨⟨Z754,(R Z5701 u100 100),Z754,Z754⟩,⟨(R u38 Z1931 38),Z7154,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u57 Z2943 57),Z4203⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4791 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,Z6234,Z1082,Z1082⟩,⟨(R u107 Z2278 107),(R Z7530 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3386⟩,⟨⟨(R u7 Z344 7),(R Z5170 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z6522,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2493,(R Z7737 u28 28),Z2493,Z2493⟩,Z3649⟩,⟨⟨(R Z597 u68 68),(R Z5398 u90 90),(R Z597 u68 68),(R Z597 u68 68)⟩,⟨(R u65 Z1701 65),Z6951,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2758,Z3863⟩,⟨⟨Z802,Z5834,Z802,Z802⟩,⟨(R u7 Z1995 7),Z7242,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3071,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R Z4847 u100 100),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨Z1129,Z6330,Z1129,Z1129⟩,⟨(R Z2342 u125 125),(R Z7578 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3445⟩,⟨⟨(R u65 Z418 65),(R Z5201 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,Z6582,Z1553,Z1553⟩,⟨(R u57 Z2516 57),(R Z7762 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3713⟩,⟨⟨(R u78 Z685 78),(R Z5593 u100 100),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1787 u3 3) u43 43),Z7012,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,Z2839,Z3895⟩,⟨⟨Z869,Z5865,Z869,Z869⟩,⟨(R u38 Z2041 38),Z7287,(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4687,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z938 u3 3) u27 27),Z6114,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R Z7445 u28 28),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u7 Z315 7),(R (R Z5061 u84 84) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R Z6410 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2432 107),Z7623,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3524⟩,⟨⟨(R u107 Z526 107),Z5291,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1606,Z6678,Z1606,Z1606⟩,⟨(R Z2611 u118 118),Z7845,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3780⟩,⟨⟨(R u7 Z723 7),(R Z5685 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1908,Z7102,Z1908,Z1908⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4763 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1049 u29 29),Z6190,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2242,Z7498,Z2242,Z2242⟩,Z3353⟩,⟨⟨(R u71 Z332 71),(R Z5121 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),Z6490,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2479 u64 64),(R Z7693 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3610⟩,⟨⟨Z575,(R (R Z5357 u90 90) u100 100),Z575,Z575⟩,⟨(R Z1656 u94 94),Z6894,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u120 (R u116 Z2697 116) 120),Z3825⟩,⟨⟨(R Z780 u14 14),Z5817,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z7192 u28 28),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,(R u57 Z2947 57),Z4235⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4795 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1100 u30 30),(R Z6254 u28 28),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2306,Z7542,Z2306,Z2306⟩,Z3413⟩,⟨⟨(R u71 Z368 71),(R Z5176 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z6542 u28 28),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2499,(R Z7744 u28 28),Z2499,Z2499⟩,Z3672⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R Z5404 u90 90),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R u42 (R u38 Z1717 38) 42),Z6977,(R u42 (R u38 Z1717 38) 42),(R u42 (R u38 Z1717 38) 42)⟩,(R (R Z2767 u118 118) u125 125),Z3873⟩,⟨⟨(R u1 Z814 1),Z5841,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2010 71),(R Z7249 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4447⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4879,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z6358,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2377 126),Z7587,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3469⟩,⟨⟨Z440,(R Z5206 u90 90),Z440,Z440⟩,⟨(R Z1578 u27 27),Z6599,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u121 Z2538 121),Z7787,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3737⟩,⟨⟨(R u78 Z693 78),Z5625,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1791 u3 3) u43 43),Z7024,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R Z2849 u56 56),(R Z3980 u84 84)⟩,⟨⟨Z882,Z5923,Z882,Z882⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z7322 u28 28),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R Z3233 u64 64),Z4627⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4702,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z956,Z6134,Z956,Z956⟩,⟨(R u107 Z2220 107),(R Z7450 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3318⟩,⟨⟨(R u71 Z319 71),(R Z5071 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,Z6434,Z1193,Z1193⟩,⟨(R u107 Z2439 107),Z7629,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3531⟩,⟨⟨Z546,Z5297,Z546,Z546⟩,⟨(R (R Z1630 u30 30) u64 64),Z6698,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R Z2636 u52 52),Z3789⟩,⟨⟨(R u71 Z739 71),(R Z5689 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1919 u102 102),(R Z7130 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u120 (R u116 Z2923 116) 120),(R Z4162 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4772 u100 100),Z35,Z35⟩,⟨(R u93 Z1058 93),Z6202,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u42 Z2256 42),Z7515,(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3372⟩,⟨⟨(R u7 Z336 7),(R (R Z5133 u84 84) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6499,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2484,Z7708,Z2484,Z2484⟩,Z3615⟩,⟨⟨Z582,(R (R Z5362 u90 90) u100 100),Z582,Z582⟩,⟨(R u1 Z1666 1),Z6898,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2722,Z3837⟩,⟨⟨(R u78 Z787 78),Z5822,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1977,Z7211,Z1977,Z1977⟩,(R u121 Z2961 121),(R (R Z4267 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z6278,Z1105,Z1105⟩,⟨(R Z2319 u46 46),Z7557,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3425⟩,⟨⟨Z387,(R Z5181 u84 84),Z387,Z387⟩,⟨Z1439,(R Z6551 u28 28),Z1439,Z1439⟩,⟨Z2503,(R Z7749 u28 28),Z2503,Z2503⟩,Z3691⟩,⟨⟨(R u78 Z629 78),(R Z5410 u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u42 (R u38 Z1729 38) 42),(R Z6993 u28 28),(R u42 (R u38 Z1729 38) 42),(R u42 (R u38 Z1729 38) 42)⟩,(R u62 Z2777 62),Z3877⟩,⟨⟨(R u1 Z827 1),Z5849,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2018 71),Z7265,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4885,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z6367,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2404,(R Z7591 u28 28),Z2404,Z2404⟩,Z3489⟩,⟨⟨(R Z461 u14 14),Z5245,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u93 Z1582 93),Z6614,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2550 121),Z7800,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3754⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5632,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1819,Z7040,Z1819,Z1819⟩,(R u120 Z2854 120),Z4018⟩,⟨⟨Z897,Z6042,Z897,Z897⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7364,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R Z3258 u123 123) u125 125),Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),Z6150,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u107 Z2228 107),Z7465,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3326⟩,⟨⟨(R u71 Z324 71),(R (R Z5080 u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1207 u56 56),Z6451,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2451,(R Z7648 u28 28),Z2451,Z2451⟩,Z3550⟩,⟨⟨(R u4 Z551 4),Z5308,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1638,Z6886,Z1638,Z1638⟩,(R u116 Z2645 116),Z3806⟩,⟨⟨(R u71 Z746 71),(R Z5694 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1923,Z7147,Z1923,Z1923⟩,(R u57 Z2939 57),(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4780,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1072,Z6218,Z1072,Z1072⟩,⟨Z2260,(R Z7523 u28 28),Z2260,Z2260⟩,Z3380⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z5165 u84 84),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u91 Z1372 91),Z6511,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2488,Z7714,Z2488,Z2488⟩,Z3642⟩,⟨⟨Z591,(R Z5393 u90 90),Z591,Z591⟩,⟨(R u65 Z1694 65),Z6926,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2743,Z3859⟩,⟨⟨(R u78 Z797 78),Z5827,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u7 Z1987 7),Z7223,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3019 57),(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4842 u100 100),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R Z1125 u118 118),Z6302,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2330,Z7563,Z2330,Z2330⟩,Z3433⟩,⟨⟨(R u1 Z396 1),(R Z5188 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z6566 u28 28),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2507,(R Z7754 u28 28),Z2507,Z2507⟩,Z3707⟩,⟨⟨(R u78 Z679 78),(R Z5417 u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1762 u100 100) u106 106),Z7003,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u62 Z2790 62),Z3881⟩,⟨⟨(R u65 Z849 65),Z5858,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2023 71),Z7275,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4890,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1161 71),Z6382,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2417,(R Z7596 u28 28),Z2417,Z2417⟩,Z3503⟩,⟨⟨Z493,(R Z5254 u100 100),Z493,Z493⟩,⟨(R u91 Z1586 91),Z6635,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2581 u52 52) u58 58),Z7809,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3760⟩,⟨⟨(R u7 Z707 7),Z5641,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u4 Z1825 4),(R Z7072 u28 28),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 Z2858 120),Z4026⟩,⟨⟨(R Z913 u84 84),Z6070,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2128 121),Z7407,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3263 u123 123) u125 125),Z4651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4667,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z921,Z6090,Z921,Z921⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z7419,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u7 Z305 7),Z4900,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),Z6402,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2429,Z7609,Z2429,Z2429⟩,Z3517⟩,⟨⟨(R u91 Z522 91),Z5287,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z6662,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u116 Z2589 116),Z7826,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3775⟩,⟨⟨(R u7 Z719 7),(R Z5681 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1839 u52 52),Z7090,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2877,Z4046⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4760 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1044 u29 29),Z6182,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R u107 Z2239 107) u123 123),Z7494,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,Z3341⟩,⟨⟨(R u71 Z329 71),(R (R Z5087 u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1223 120),Z6474,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2472,(R Z7690 u28 28),Z2472,Z2472⟩,Z3570⟩,⟨⟨(R u4 Z564 4),(R Z5346 u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1653 u94 94),(R Z6891 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R Z2665 u123 123),Z3822⟩,⟨⟨Z758,(R Z5703 u100 100),Z758,Z758⟩,⟨(R u38 Z1937 38),Z7155,(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u57 Z2944 57),(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4792 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,Z6238,Z1088,Z1088⟩,⟨Z2287,Z7534,Z2287,Z2287⟩,Z3388⟩,⟨⟨(R u71 Z362 71),(R Z5171 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z6531,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨Z2495,(R Z7741 u28 28),Z2495,Z2495⟩,Z3651⟩,⟨⟨(R Z598 u68 68),(R Z5399 u90 90),(R Z598 u68 68),(R Z598 u68 68)⟩,⟨(R u65 Z1703 65),(R Z6961 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2761,Z3864⟩,⟨⟨Z803,Z5837,Z803,Z803⟩,⟨(R u7 Z1996 7),Z7243,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4439⟩⟩,⟨⟨⟨Z194,(R Z4848 u100 100),Z194,Z194⟩,⟨(R u7 Z1132 7),Z6338,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2344 u125 125),Z7581,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3446⟩,⟨⟨(R u65 Z422 65),(R Z5202 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1562,Z6583,Z1562,Z1562⟩,⟨(R u57 Z2518 57),(R Z7763 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3715⟩,⟨⟨(R u78 Z687 78),(R Z5594 u100 100),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1788 u3 3),Z7017,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2840,(R Z3903 u84 84)⟩,⟨⟨Z875,Z5868,Z875,Z875⟩,⟨(R Z2055 u56 56),Z7289,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3211,(R Z4510 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4688,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u3 3),Z6118,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u107 Z2216 107),(R Z7446 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u7 Z316 7),(R Z5065 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z6418,Z1182,Z1182⟩,⟨(R u107 Z2433 107),Z7624,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3525⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z5292,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1614,Z6686,Z1614,Z1614⟩,Z2613,Z3782⟩,⟨⟨(R u7 Z725 7),(R Z5686 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1909,(R Z7118 u28 28),Z1909,Z1909⟩,(R u120 Z2914 120),(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4766 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1051 93),Z6191,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u42 Z2253 42),(R Z7502 u28 28),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3355⟩,⟨⟨(R u71 Z333 71),(R Z5122 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1244 57),Z6491,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7696 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3612⟩,⟨⟨Z576,(R (R Z5358 u90 90) u100 100),Z576,Z576⟩,⟨(R Z1658 u94 94),Z6895,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u120 (R u116 Z2703 116) 120),Z3830⟩,⟨⟨Z783,Z5818,Z783,Z783⟩,⟨(R (R u38 Z1948 38) u46 46),Z7198,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,(R (R u57 Z2948 57) u58 58),Z4247⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4797 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1101 u30 30),Z6258,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2310,Z7547,Z2310,Z2310⟩,Z3415⟩,⟨⟨(R u71 Z369 71),(R Z5177 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1426 91),(R Z6546 u28 28),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2500,(R Z7745 u28 28),Z2500,Z2500⟩,Z3675⟩,⟨⟨(R Z625 u29 29),(R Z5406 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u42 (R u38 Z1723 38) 42),Z6979,(R u42 (R u38 Z1723 38) 42),(R u42 (R u38 Z1723 38) 42)⟩,(R (R Z2769 u118 118) u125 125),Z3874⟩,⟨⟨(R u1 Z817 1),Z5842,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2012 71),(R Z7250 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u116 Z3114 116),Z4455⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4881,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z6362 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7588 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3470⟩,⟨⟨(R u42 Z450 42),(R Z5207 u90 90),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R (R Z1579 u27 27) u29 29),Z6602,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R u121 Z2541 121),Z7791,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3738⟩,⟨⟨(R u78 Z696 78),Z5626,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u107 Z1805 107),Z7026,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R Z2850 u56 56),(R Z3986 u90 90)⟩,⟨⟨Z884,Z6030,Z884,Z884⟩,⟨Z2083,Z7337,Z2083,Z2083⟩,(R Z3234 u64 64),Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4703,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z958 91),Z6138,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u107 Z2222 107),Z7457,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3319⟩,⟨⟨(R u71 Z320 71),(R Z5072 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1203,Z6438,Z1203,Z1203⟩,⟨(R u107 Z2440 107),(R Z7633 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3534⟩,⟨⟨Z547,Z5299,Z547,Z547⟩,⟨(R (R Z1631 u28 28) u64 64),Z6706,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R Z2638 u52 52),Z3801⟩,⟨⟨(R u71 Z740 71),(R Z5691 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1920 u102 102),(R Z7132 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u120 Z2924 120),(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4776,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u93 Z1060 93),Z6206,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u42 Z2257 42),Z7517,(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3373⟩,⟨⟨(R u7 Z337 7),(R (R Z5134 u84 84) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6502,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2485,Z7709,Z2485,Z2485⟩,Z3616⟩,⟨⟨Z584,(R Z5390 u90 90),Z584,Z584⟩,⟨(R u1 Z1672 1),Z6900,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2735,Z3850⟩,⟨⟨(R u78 Z788 78),Z5823,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u7 Z1981 7),Z7216,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4831,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,Z6291,Z1108,Z1108⟩,⟨(R Z2320 u46 46),Z7558,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3427⟩,⟨⟨(R u1 Z389 1),(R Z5182 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6554 u28 28),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2504,(R Z7750 u28 28),Z2504,Z2504⟩,Z3692⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z5411 u90 90),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z6995 u28 28),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,(R u62 (R u38 Z2780 38) 62),Z3878⟩,⟨⟨(R u65 Z840 65),Z5852,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2019 71),Z7267,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4483 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4887,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z6370,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2409,(R Z7592 u28 28),Z2409,Z2409⟩,Z3498⟩,⟨⟨(R u78 Z467 78),(R Z5250 u100 100),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u93 Z1583 93),Z6618,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 Z2551 121),Z7803,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3756⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5633,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1820,(R Z7043 u28 28),Z1820,Z1820⟩,(R u120 Z2855 120),Z4019⟩,⟨⟨Z909,Z6046,Z909,Z909⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7370,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R Z3259 u123 123) u125 125),Z4643⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),Z6166,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u107 Z2230 107),Z7470,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3328⟩,⟨⟨(R u71 Z325 71),(R (R Z5081 u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z6454 u28 28),Z1210,Z1210⟩,⟨Z2454,Z7662,Z2454,Z2454⟩,Z3564⟩,⟨⟨(R u4 Z555 4),Z5309,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1640,Z6887,Z1640,Z1640⟩,(R u116 Z2646 116),Z3808⟩,⟨⟨(R u71 Z748 71),(R Z5696 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u38 Z1925 38),Z7148,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u57 Z2940 57),(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4782,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,Z6222,Z1076,Z1076⟩,⟨Z2261,(R Z7524 u28 28),Z2261,Z2261⟩,Z3382⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z5166 u84 84),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u91 Z1373 91),Z6514,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2489,Z7719,Z2489,Z2489⟩,Z3644⟩,⟨⟨(R Z593 u68 68),(R Z5395 u90 90),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R u65 Z1695 65),Z6934,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2744,Z3860⟩,⟨⟨(R u78 Z798 78),Z5828,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u7 Z1990 7),Z7227,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3020 57),(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z4843 u100 100),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z6310 u28 28),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2332,Z7565,Z2332,Z2332⟩,Z3439⟩,⟨⟨(R u1 Z398 1),(R Z5192 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6567 u28 28),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u57 Z2509 57),(R Z7755 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨(R u78 Z680 78),(R Z5590 u100 100),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1763 u102 102) u106 106),Z7005,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u62 (R u38 Z2792 38) 62),Z3882⟩,⟨⟨(R u65 Z853 65),Z5859,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2024,Z7283,Z2024,Z2024⟩,(R u126 Z3200 126),(R Z4495 u100 100)⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4892,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1163 71),Z6386,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2423 u43 43),Z7601,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3505⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R Z5256 u100 100),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨Z1588,Z6638,Z1588,Z1588⟩,⟨(R (R Z2582 u52 52) u58 58),Z7811,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3762⟩,⟨⟨(R u7 Z710 7),Z5642,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u4 Z1827 4),Z7075,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u120 Z2859 120),Z4035⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6074,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u42 Z2140 42),Z7408,(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u126 Z3291 126),Z4654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27588 ok27588)
