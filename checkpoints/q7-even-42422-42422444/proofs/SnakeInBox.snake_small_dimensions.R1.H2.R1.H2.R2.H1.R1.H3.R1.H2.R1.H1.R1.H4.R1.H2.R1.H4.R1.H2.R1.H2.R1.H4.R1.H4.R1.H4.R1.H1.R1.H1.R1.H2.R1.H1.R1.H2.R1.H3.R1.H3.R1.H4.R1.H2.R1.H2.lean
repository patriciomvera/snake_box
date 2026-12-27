import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s32762 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060220952) (lf 90117) (lf 90117)) (node (lf 30239724216359) (lf 8412670146501176623132) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 693629116385280008) (lf 44535388872717) (lf 44535388872717)) (lf 1941739)) (node (node (lf 900799099506311300) (lf 1053936877918584843) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 819749694476828716) (lf 11879702699) (lf 11879702699)) (node (lf 1794259) (lf 7453160222693544607756) (lf 1794259) (lf 1794259)) (lf 2039929)) (node (node (lf 11879456909) (lf 1117021359509012586) (lf 11879456909) (lf 11879456909)) (node (lf 4362592317) (lf 8486457137089800208438) (lf 4362592317) (lf 4362592317)) (node (lf 12765570287955624935450) (lf 747680008495218710) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3277089)) (node (node (lf 14698143899) (lf 1035944469373550616) (lf 14698143899) (lf 14698143899)) (node (lf 15503794375) (lf 8634058123372137234508) (lf 15503794375) (lf 15503794375)) (node (lf 13134604255219359170628) (lf 891809490222497840) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3490139))) (node (node (node (lf 1138823) (lf 128652189450264) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 900814488306286632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132676) (lf 891813890416492552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13503516619794991923246)) (node (node (lf 81000834017446539126980612) (lf 112155286831115) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 7527172396562072010796) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330671253) (lf 891813890684928012) (lf 121510330671253) (lf 121510330671253)) (lf 2105581)) (node (node (lf 14161240211) (lf 109955994943512) (lf 14161240211) (lf 14161240211)) (node (lf 14161633475) (lf 954875276826345536) (lf 14161633475) (lf 14161633475)) (node (lf 6241869901) (lf 999881587628425238) (lf 6241869901) (lf 6241869901)) (lf 3457325)) (node (node (lf 120956816359564) (lf 900805692213231644) (lf 120956816359564) (lf 120956816359564)) (node (lf 57729796874309) (lf 9150639019429028773972) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726941383) (lf 114361558171728) (lf 135805726941383) (lf 135805726941383)) (lf 3309929))) (node (node (node (lf 4630618117) (lf 954848892238331932) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 109955995140136) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 7674737322161552801800) (lf 7449862223) (lf 7449862223)) (lf 140753462198448)) (node (node (lf 385035) (lf 136347495432203) (lf 385035) (lf 385035)) (node (lf 105015777091751) (lf 8634031084182186917932) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967005335) (lf 6493929535256949604372) (lf 14967005335) (lf 14967005335)) (lf 3514795)) (node (node (lf 1237015) (lf 1053936877918584856) (lf 1237015) (lf 1237015)) (node (lf 125907571876035) (lf 1053967664244621376) (lf 125907571876035) (lf 125907571876035)) (node (lf 778331) (lf 909828290939273254) (lf 778331) (lf 778331)) (lf 3195205)) (node (node (lf 14966579351) (lf 8633850931400998748188) (lf 14966579351) (lf 14966579351)) (node (lf 119310502125705) (lf 5682227753418909384712) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500738633) (lf 8781541999571487998020) (lf 66527500738633) (lf 66527500738633)) (lf 3424633))) (node (node (node (lf 581639) (lf 125351036780551) (lf 581639) (lf 581639)) (node (lf 11611234445) (lf 1035940071326973992) (lf 11611234445) (lf 11611234445)) (node (lf 12396576851988690042896) (lf 5682263784414951669772) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 991349)) (node (node (lf 1695879) (lf 1117004866834595916) (lf 1695879) (lf 1695879)) (node (lf 1556650) (lf 1026920777310011446) (lf 1556650) (lf 1556650)) (node (lf 66526426865737) (lf 855765300040679444) (lf 66526426865737) (lf 66526426865737)) (lf 3260687)) (node (node (lf 1677893641) (lf 136347495432216) (lf 1677893641) (lf 1677893641)) (node (lf 8412634141899923931268) (lf 8412697192288196706376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181492323) (lf 7305703380186586021930) (lf 7181492323) (lf 7181492323)) (lf 3342667)) (node (node (lf 1368227) (lf 1035913683047809052) (lf 1368227) (lf 1368227)) (node (lf 120410416455883) (lf 7305577260705321746440) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962059) (lf 972891875701358672) (lf 131407411962059) (lf 131407411962059)) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 112159246352408) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 8412697168098940895260) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939107644646129676) (lf 7969741112153366380552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1941733)) (node (node (lf 106507) (lf 100064618348598) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 8043600165833586163756) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 7305604284502109274124) (lf 14698569875) (lf 14698569875)) (lf 1693419988130267224)) (node (node (lf 14027202705) (lf 85766202163224) (lf 14027202705) (lf 14027202705)) (node (lf 4765294659) (lf 8486484158687564480566) (lf 4765294659) (lf 4765294659)) (node (lf 121510733373595) (lf 101165136936982) (lf 121510733373595) (lf 121510733373595)) (lf 3260711)) (node (node (lf 1946378261) (lf 1035947767908483096) (lf 1946378261) (lf 1946378261)) (node (lf 1646665) (lf 8634112166567665778764) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 972881985465417790) (lf 15906676933) (lf 15906676933)) (lf 3440993))) (node (node (node (lf 1204363) (lf 136348770959384) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 1035922479140667432) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854107422429315212) (lf 999900281473581064) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040911055)) (node (node (lf 112711552868493) (lf 116557561364544) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 8486403088396713525292) (lf 11879686289) (lf 11879686289)) (node (lf 990909030104334484) (lf 7453376395475658784780) (lf 990909030104334484) (lf 990909030104334484)) (lf 7449862207)) (node (node (lf 10182728842672787832836) (lf 125351036780568) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 46734143692867) (lf 1053954470104891456) (lf 46734143692867) (lf 46734143692867)) (node (lf 761885) (lf 101165405372442) (lf 761885) (lf 761885)) (lf 3309873)) (node (node (lf 516127) (lf 1026906483658653724) (lf 516127) (lf 516127)) (node (lf 57729259970569) (lf 8634112174264247173210) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720846534) (lf 7305793463174249873470) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3441003))) (node (node (node (lf 1122437) (lf 1035913685262712860) (lf 1122437) (lf 1122437)) (node (lf 15771984035) (lf 125351036977192) (lf 15771984035) (lf 15771984035)) (node (lf 16040730831) (lf 8781541966586139164680) (lf 16040730831) (lf 16040730831)) (lf 140753327751344)) (node (node (lf 647215) (lf 981894678989979720) (lf 647215) (lf 647215)) (node (lf 135802102669479) (lf 8634058105779951190060) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716375) (lf 8191029990041315360788) (lf 16577716375) (lf 16577716375)) (lf 3227913)) (node (node (lf 10256632915856673923078) (lf 918834384642424856) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 117111747322053) (lf 1117021358502264896) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 101166210678822) (lf 14967070927) (lf 14967070927)) (lf 3227975)) (node (node (lf 253977) (lf 7527091322972686172188) (lf 253977) (lf 253977)) (node (lf 119311039013001) (lf 7231754255613330292744) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282128667113555558440) (lf 1071964470836527172) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539321))) (node (node (node (lf 1630343) (lf 136348770959400) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907596) (lf 1026937269984591912) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027432137) (lf 828743704692031500) (lf 14027432137) (lf 14027432137)) (lf 991351)) (node (node (lf 7600842271574581133446) (lf 1035944471588290644) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12752076954) (lf 7527172402059630149686) (lf 12752076954) (lf 12752076954)) (node (lf 5973286937) (lf 882786897804951572) (lf 5973286937) (lf 5973286937)) (lf 3195157)) (node (node (lf 1269787) (lf 1026930672914726936) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 8634103157169387765832) (lf 1630279) (lf 1630279)) (node (lf 15772459235) (lf 909820590197129258) (lf 15772459235) (lf 15772459235)) (lf 3490125)) (node (node (lf 15235080355) (lf 7822320292945868685340) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 8191020976244990836744) (lf 129207314784459) (lf 129207314784459)) (lf 1071986469458690250) (lf 3539327)))) (node (node (node (node (lf 548883) (lf 116553869885451) (lf 548883) (lf 548883)) (node (lf 88859811120685952419553286) (lf 8486529180390187106332) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082829) (lf 7305676339897124077576) (lf 114912724082829) (lf 114912724082829)) (lf 15906676909)) (node (node (lf 1155211) (lf 1026920777309929483) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 900814488306450476) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632900) (lf 7305658327697637818380) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140754200477880)) (node (node (lf 1812111379) (lf 981870486713761816) (lf 1812111379) (lf 1812111379)) (node (lf 6644359235) (lf 9150611981338590085174) (lf 6644359235) (lf 6644359235)) (node (lf 999920078253867210) (lf 882787997316579350) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522857)) (node (node (lf 86322065875085) (lf 1053967664244621336) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 8486484175180238897236) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616103) (lf 972885284000301124) (lf 61029942616103) (lf 61029942616103)) (lf 3391845))) (node (node (node (lf 1597587) (lf 819740897712504843) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 900819985864507432) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 855758702970912776) (lf 5436465223) (lf 5436465223)) (lf 1076488969238724782)) (node (node (lf 112711552966797) (lf 125351036977163) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 8043699245025388494892) (lf 1499191) (lf 1499191)) (node (lf 14564352151) (lf 7674755338759085572108) (lf 14564352151) (lf 14564352151)) (lf 210014103650366)) (node (node (lf 10537312403) (lf 819749693805658136) (lf 10537312403) (lf 10537312403)) (node (lf 55531042054213) (lf 1035944469373550656) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832853205) (lf 828755801064947750) (lf 14832853205) (lf 14832853205)) (lf 3277119)) (node (node (lf 6375596059) (lf 6715389547731715719196) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745161) (lf 9150639028225121796196) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720617126) (lf 891817186803892286) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 100059182333963) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350157) (lf 954873077803057192) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966972615) (lf 7969930263337716285448) (lf 14966972615) (lf 14966972615)) (lf 811091)) (node (node (lf 1302673) (lf 954875280248963148) (lf 1302673) (lf 1302673)) (node (lf 855785096552431766) (lf 9150611975841031946284) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1108007568621060246) (lf 7305658332095684329492) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3178765)) (node (node (lf 12282224791) (lf 1053942375476805656) (lf 12282224791) (lf 12282224791)) (node (lf 117111478853765) (lf 8486421118188385828936) (lf 117111478853765) (lf 117111478853765)) (node (lf 778329) (lf 7453376409769309945894) (lf 778329) (lf 778329)) (lf 3408201)) (node (node (lf 4362313745) (lf 8486322014807327686684) (lf 4362313745) (lf 4362313745)) (node (lf 972888033719779464) (lf 7969624018563054534664) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61030076801099) (lf 936857581124190278) (lf 61030076801099) (lf 61030076801099)) (lf 3391869))) (node (node (node (lf 40134926082057) (lf 918828891043889196) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228259887) (lf 1035947767908483112) (lf 4228259887) (lf 4228259887)) (node (lf 941365585509941392) (lf 7453151215494289850380) (lf 941365585509941392) (lf 941365585509941392)) (lf 974903)) (node (node (lf 3288473613) (lf 1026940570868416602) (lf 3288473613) (lf 3288473613)) (node (lf 1564735) (lf 8486403093894271664182) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 7674755343157132083220) (lf 16711885013) (lf 16711885013)) (lf 3277079)) (node (node (lf 10404368998033204142090) (lf 954875276826345496) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12027736542807803314182) (lf 9150639012831959007304) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15504007363) (lf 936849889374634032) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 1876131) (lf 9150485866255372320796) (lf 1876131) (lf 1876131)) (node (lf 8634004080183119200394) (lf 828744803935240200) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1071985919098699946) (lf 126452897726475)))) (node (node (node (node (lf 1138821) (lf 126452897726488) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 9150620974244193681436) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724033677) (lf 7969786148149640167432) (lf 114912724033677) (lf 114912724033677)) (lf 7449960527)) (node (node (lf 1155085) (lf 109955995140107) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 1026915279751872556) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530437) (lf 7305703363693911605260) (lf 119311307530437) (lf 119311307530437)) (lf 893021)) (node (node (lf 10403094675) (lf 1116978477548142616) (lf 10403094675) (lf 10403094675)) (node (lf 15235326147) (lf 1026930672914726976) (lf 15235326147) (lf 15235326147)) (node (lf 999919527894007962) (lf 891795196571336726) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309867)) (node (node (lf 86321998758028) (lf 1117021358502264856) (lf 86321998758028) (lf 86321998758028)) (node (lf 57730333745223) (lf 8634103163766457532500) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563847118798886) (lf 108864000032838) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539301))) (node (node (node (lf 872488965) (lf 918820090991050763) (lf 872488965) (lf 872488965)) (node (lf 10994736874783047434250) (lf 1026920777309929512) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6375989323) (lf 7969876220142187741192) (lf 6375989323) (lf 6375989323)) (lf 16040730801)) (node (node (lf 7527046286980775231620) (lf 128649974513675) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11437260579116744491030) (lf 9150503889449974857772) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16577667271) (lf 8781559983183671934988) (lf 16577667271) (lf 16577667271)) (lf 3227907)) (node (node (lf 117108525670533) (lf 954857684640038936) (lf 117108525670533) (lf 117108525670533)) (node (lf 97926090784102505085681668) (lf 1035947767908483136) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832803997) (lf 8191147093527231856678) (lf 14832803997) (lf 14832803997)) (lf 3440961)) (node (node (lf 10671579287) (lf 7822194192156302082076) (lf 10671579287) (lf 10671579287)) (node (lf 119310502125765) (lf 107759992111172) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731273498665) (lf 7674737355146901635140) (lf 57731273498665) (lf 57731273498665)) (lf 3359091))) (node (node (node (lf 1105927) (lf 112155286634507) (lf 1105927) (lf 1105927)) (node (lf 11068532865973856059404) (lf 1117002666804314152) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436465229) (lf 972852293282758664) (lf 5436465229) (lf 5436465229)) (lf 2023651)) (node (node (lf 1433739) (lf 1026932871938015243) (lf 1433739) (lf 1433739)) (node (lf 1107989974220062870) (lf 900819985864589366) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777753) (lf 792714905257377812) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 48929945346069) (lf 119852807749656) (lf 48929945346069) (lf 48929945346069)) (node (lf 125907840311429) (lf 8412670170690432434248) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585318752055656528) (lf 8781559997477323096102) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3162443)) (node (node (lf 532497) (lf 918820090991345692) (lf 532497) (lf 532497)) (node (lf 58829979623499) (lf 6124985639985762959368) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164705535279146) (lf 1071965570348154950) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3506557))) (node (node (node (lf 79791760605869319544422404) (lf 981879285827190828) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449468971) (lf 1117018059967332392) (lf 7449468971) (lf 7449468971)) (node (lf 1745107) (lf 666609717644263436) (lf 1745107) (lf 1745107)) (lf 16712130743)) (node (node (lf 401425) (lf 1117012563415990362) (lf 401425) (lf 401425)) (node (lf 11732417495893667069982) (lf 8043699250522946633782) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1794139) (lf 999880488116797460) (lf 1794139) (lf 1794139)) (lf 3195163)) (node (node (lf 10537361555) (lf 1053954470104891416) (lf 10537361555) (lf 10537361555)) (node (lf 13490512067) (lf 8634031101774372962380) (lf 13490512067) (lf 13490512067)) (node (lf 8634112179769926238370) (lf 882802290967740464) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359067)) (node (node (lf 1876101) (lf 8486421093999130017820) (lf 1876101) (lf 1876101)) (node (lf 1679437) (lf 7969669054559328321544) (lf 1679437) (lf 1679437)) (lf 7315742765) (lf 9328459800))))) (node (node (node (node (node (lf 155653) (lf 4295163915) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 8486457122796149047324) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132458639373) (lf 828753600028393480) (lf 51132458639373) (lf 51132458639373)) (lf 15906726117)) (node (node (lf 900799099506311300) (lf 1053936880133685292) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 7379517379178834346028) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 7674521151578461880332) (lf 1728707) (lf 1728707)) (lf 13872496543863466164312)) (node (node (lf 14026940557) (lf 85764591550488) (lf 14026940557) (lf 14026940557)) (node (lf 4362592305) (lf 8634031089679745056822) (lf 4362592305) (lf 4362592305)) (node (lf 12765561280206010400794) (lf 828759098526138390) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3162407)) (node (node (lf 14698111123) (lf 1053958868151468056) (lf 14698111123) (lf 14698111123)) (node (lf 15503777987) (lf 8486529206778466173004) (lf 15503777987) (lf 15503777987)) (node (lf 13134604257418382426180) (lf 7969930285327948841008) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3318163))) (node (node (node (lf 1204359) (lf 136347495104519) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 918828887084204072) (lf 26940786663433) (lf 26940786663433)) (node (lf 8117504253868195217548) (lf 909828288926007304) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040943847)) (node (node (lf 112709673787525) (lf 116553870213127) (lf 112709673787525) (lf 112709673787525)) (node (lf 11215908654132681342992) (lf 7822320301741961707564) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990910679573217476) (lf 101164465848332) (lf 990910679573217476) (lf 990910679573217476)) (lf 2105565)) (node (node (lf 945840594210685075) (lf 112155286634520) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 15235375299) (lf 981896874993221696) (lf 15235375299) (lf 15235375299)) (node (lf 6241869853) (lf 1071939182069088278) (lf 6241869853) (lf 6241869853)) (lf 3522861)) (node (node (lf 1302559) (lf 918820090991149084) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 8486529214475047567450) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941351) (lf 999917876880851032) (lf 135805726941351) (lf 135805726941351)) (lf 3342697))) (node (node (node (lf 4630683653) (lf 981870486713761803) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 112155286831144) (lf 15772000427) (lf 15772000427)) (node (lf 14027448523) (lf 7969885227341442498568) (lf 14027448523) (lf 14027448523)) (lf 130857723101360)) (node (node (lf 647179) (lf 954873077803057159) (lf 647179) (lf 647179)) (node (lf 105015777091735) (lf 9150539918246993887276) (lf 105015777091735) (lf 105015777091735)) (node (lf 14161600663) (lf 828744804740546580) (lf 14161600663) (lf 14161600663)) (lf 3383707)) (node (node (lf 84022336846697872777953286) (lf 1116987273641295896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 117111747289283) (lf 1117018059967332416) (lf 117111747289283) (lf 117111747289283)) (node (lf 778319) (lf 936849888703545382) (lf 778319) (lf 778319)) (lf 3342661)) (node (node (lf 14966841503) (lf 9150359765465805717532) (lf 14966841503) (lf 14966841503)) (node (lf 119311039013061) (lf 6124949611188743929864) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500738601) (lf 7969930296323065118788) (lf 66527500738601) (lf 66527500738601)) (lf 3449251))) (node (node (node (lf 1122439) (lf 125351036780555) (lf 1122439) (lf 1122439)) (node (lf 15906218155) (lf 1053954470104891432) (lf 15906218155) (lf 15906218155)) (node (lf 114912858317001) (lf 6124985642184786214924) (lf 114912858317001) (lf 114912858317001)) (lf 958565)) (node (node (lf 1433759) (lf 981901276059746388) (lf 1433759) (lf 1433759)) (node (lf 1556634) (lf 1035927976698970166) (lf 1556634) (lf 1556634)) (node (lf 48933972287513) (lf 7305793440084505690132) (lf 48933972287513) (lf 48933972287513)) (lf 3293455)) (node (node (lf 5972893717) (lf 918844280247222296) (lf 5972893717) (lf 5972893717)) (node (lf 8412670170696942895236) (lf 8634058121173113978952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6913024067) (lf 101166479114282) (lf 6913024067) (lf 6913024067)) (lf 3375437)) (node (node (lf 1400995) (lf 1053928081825726492) (lf 1400995) (lf 1400995)) (node (lf 129206509478091) (lf 7453151213295266594824) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962027) (lf 999917871512141912) (lf 131407411962027) (lf 131407411962027)) (lf 3441023)))) (node (node (node (node (lf 286731) (lf 112155286503435) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 8486484144393913319452) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114897932) (lf 8191102041038283653128) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1941709)) (node (node (lf 221195) (lf 100059853537291) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 8412535047308448284716) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 7453178237092054122508) (lf 1744981) (lf 1744981)) (lf 136905775325369)) (node (node (lf 936845489248239752) (lf 900805692213133336) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 5033730115) (lf 8634058111277509328950) (lf 5033730115) (lf 5033730115)) (node (lf 122610245066955) (lf 7305793441184017317910) (lf 122610245066955) (lf 122610245066955)) (lf 3309863)) (node (node (lf 1946378253) (lf 1053962166686400536) (lf 1946378253) (lf 1946378253)) (node (lf 44535120453701) (lf 9150621000632472748108) (lf 44535120453701) (lf 44535120453701)) (node (lf 129757741859012) (lf 104465953521726) (lf 129757741859012) (lf 129757741859012)) (lf 3490145))) (node (node (node (lf 1335435) (lf 85764591550471) (lf 1335435) (lf 1335435)) (node (lf 1333122667527872550) (lf 1053936877918584872) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 8707854109071898083468) (lf 101164197412872) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040911023)) (node (node (lf 95118293049477) (lf 119855827861568) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318457409680) (lf 8633977040986658373676) (lf 97318457409680) (lf 97318457409680)) (node (lf 990910679573102740) (lf 7674737324360576057356) (lf 990910679573102740) (lf 990910679573102740)) (lf 210014640652382)) (node (node (lf 83418980732527781374738436) (lf 126450682626072) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 55530505150531) (lf 1117004865827602496) (lf 55530505150531) (lf 55530505150531)) (node (lf 6241820749) (lf 7305793443383040573466) (lf 6241820749) (lf 6241820749)) (lf 3359031)) (node (node (lf 778271) (lf 1035913683047612444) (lf 778271) (lf 778271)) (node (lf 57730333810761) (lf 9150639022727563657306) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108016365720846502) (lf 882809987549134910) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457387))) (node (node (node (lf 13221568645) (lf 1053928081825431563) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 126450682822696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 7674755336560062316552) (lf 13893198023) (lf 13893198023)) (lf 974947)) (node (node (lf 81605370723245044590002182) (lf 1035937874518523976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802102669463) (lf 9150566939844758159404) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577519767) (lf 675621314945531924) (lf 16577519767) (lf 16577519767)) (lf 3260681)) (node (node (lf 10256632915856606773254) (lf 954863182198259736) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125907840344261) (lf 7822338331533634011208) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070879) (lf 1071957877524906022) (lf 14967070879) (lf 14967070879)) (lf 3260743)) (node (node (lf 532511) (lf 7822239228152575868956) (lf 532511) (lf 532511)) (node (lf 972891882211819716) (lf 7305541231908302716936) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13282196222757367775272) (lf 909835983359918150) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3187075))) (node (node (node (lf 1122313) (lf 94562295316491) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1035944469373550632) (lf 1433647) (lf 1433647)) (node (lf 114912724066449) (lf 7010429357724455305228) (lf 114912724066449) (lf 114912724066449)) (lf 8121147495)) (node (node (lf 1187857) (lf 1053958870097805396) (lf 1187857) (lf 1187857)) (node (lf 4362575917) (lf 7822320307239519846454) (lf 4362575917) (lf 4362575917)) (node (lf 8120901657) (lf 7674737328758622568468) (lf 8120901657) (lf 8120901657)) (lf 3162391)) (node (node (lf 50029859676187) (lf 1035937872303685656) (lf 50029859676187) (lf 50029859676187)) (node (lf 56630151028807) (lf 9150611991234194735176) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789635) (lf 855785096081817648) (lf 15369789635) (lf 15369789635)) (lf 3178833)) (node (node (lf 15235113123) (lf 8412616103305648078876) (lf 15235113123) (lf 15235113123)) (node (lf 129207314800843) (lf 666607518621007880) (lf 129207314800843) (lf 129207314800843)) (lf 1071986469458690218) (lf 9059893259)))) (node (node (node (node (lf 548899) (lf 119855827861528) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 8634103132980131954716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849541) (lf 828759097586614280) (lf 121509793849541) (lf 121509793849541)) (lf 15906480301)) (node (node (lf 1269899) (lf 1053942377691824182) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 918828887084367916) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632852) (lf 747674510937079820) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153058410315055288)) (node (node (lf 1812127763) (lf 1026906483658555416) (lf 1812127763) (lf 1812127763)) (node (lf 13356277955) (lf 918844280247222336) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253867162) (lf 7674737329858134196246) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162411)) (node (node (lf 121506572230805) (lf 1117018059967332376) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933703852103) (lf 8634058127770183745620) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273252903) (lf 107764488405060) (lf 57731273252903) (lf 57731273252903)) (lf 3424613))) (node (node (node (lf 1597603) (lf 85766202163211) (lf 1597603) (lf 1597603)) (node (lf 58827026571307) (lf 918834384642424872) (lf 58827026571307) (lf 58827026571307)) (node (lf 6376005711) (lf 7305793433487435923464) (lf 6376005711) (lf 6376005711)) (lf 16040960177)) (node (node (lf 6346382602072256233604) (lf 126452897726528) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 30239992635415) (lf 8412634126500250615852) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967054535) (lf 7969903243938975268876) (lf 14967054535) (lf 14967054535)) (lf 2105593)) (node (node (lf 117108525670547) (lf 94562295316504) (lf 117108525670547) (lf 117108525670547)) (node (lf 46734143692805) (lf 1053958868151468096) (lf 46734143692805) (lf 46734143692805)) (node (lf 14832853197) (lf 828759099599880230) (lf 14832853197) (lf 14832853197)) (lf 3309887)) (node (node (lf 4228112407) (lf 774704902110019612) (lf 4228112407) (lf 4228112407)) (node (lf 99135164195684672269221896) (lf 666609718516678668) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870067985174806694) (lf 8191291221909447508030) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309935))) (node (node (node (lf 1220741) (lf 9060220968) (lf 1220741) (lf 1220741)) (node (lf 59926672416781) (lf 1026930672914726952) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714439) (lf 8191291192222633558024) (lf 16040714439) (lf 16040714439)) (lf 811059)) (node (node (lf 1433745) (lf 954875276826345483) (lf 1433745) (lf 1433745)) (node (lf 1107989974287311014) (lf 8634112148975479734316) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108004269683425430) (lf 747678908983590932) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3195149)) (node (node (lf 819742003734659206) (lf 109955995140120) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125907571875973) (lf 8633995070778330677320) (lf 125907571875973) (lf 125907571875973)) (node (lf 778321) (lf 7674737338654227218470) (lf 778321) (lf 778321)) (lf 3424585)) (node (node (lf 532509) (lf 8633895967397272535068) (lf 532509) (lf 532509)) (node (lf 972891882211819656) (lf 630578721601978376) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 61030076604459) (lf 8191327255104513048646) (lf 61030076604459) (lf 61030076604459)) (lf 3416479))) (node (node (node (lf 79790579942186610048679940) (lf 918828887084204043) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449485359) (lf 1117012562409111592) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 7674512144379207122956) (lf 1728595) (lf 1728595)) (lf 7986798647)) (node (node (lf 139273) (lf 1026940568519524363) (lf 139273) (lf 139273)) (node (lf 4362592311) (lf 8633977046484216512566) (lf 4362592311) (lf 4362592311)) (node (lf 16711885001) (lf 909808495569223700) (lf 16711885001) (lf 16711885001)) (lf 3293463)) (node (node (lf 10404368998033136959498) (lf 981896874993221656) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027736546106405347334) (lf 8043735291414593568844) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504007331) (lf 999900284157935664) (lf 15504007331) (lf 15504007331)) (lf 3424597)) (node (node (lf 1417349) (lf 7822338307344378200092) (lf 1417349) (lf 1417349)) (node (lf 8634058124478226456714) (lf 7231799291609604079624) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1941613) (lf 85770966892568)))) (node (node (node (node (lf 1204357) (lf 126450682494987) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 9150638988642703196188) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301325) (lf 8191147077034557440008) (lf 121510062301325) (lf 121510062301325)) (lf 7449960495)) (node (node (lf 42334217805837) (lf 109960491499584) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622121) (lf 1035922479140831276) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510599237829) (lf 7453277316283856453644) (lf 121510599237829) (lf 121510599237829)) (lf 892989)) (node (node (lf 14161191059) (lf 94560953106456) (lf 14161191059) (lf 14161191059)) (node (lf 13624729795) (lf 1035937872303685696) (lf 13624729795) (lf 13624729795)) (node (lf 1810525) (lf 7674755344256643710998) (lf 1810525) (lf 1810525)) (lf 3375405)) (node (node (lf 120956816408724) (lf 774704900767809564) (lf 120956816408724) (lf 120956816408724)) (node (lf 48933166964745) (lf 9150611997831264501844) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526599) (lf 1071965575314260038) (lf 131407143526599) (lf 131407143526599)) (lf 3359079))) (node (node (node (lf 1409359877) (lf 918820095219302428) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 1035927976698888232) (lf 11745468587) (lf 11745468587)) (node (lf 7449731147) (lf 882780300735184904) (lf 7449731147) (lf 7449731147)) (lf 15906513073)) (node (node (lf 253969) (lf 128652189450304) (lf 253969) (lf 253969)) (node (lf 11437512784544503578662) (lf 8043735273822407524396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564253847) (lf 936825695286984716) (lf 14564253847) (lf 14564253847)) (lf 3252619)) (node (node (lf 14295474325) (lf 981879282806915096) (lf 14295474325) (lf 14295474325)) (node (lf 97926681079912863791333380) (lf 1053962166686400576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832738461) (lf 855785095410728998) (lf 14832738461) (lf 14832738461)) (lf 3522881)) (node (node (lf 12819095707) (lf 8043555121041219354652) (lf 12819095707) (lf 12819095707)) (node (lf 110514274869385) (lf 108859503738950) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755017) (lf 7969885260326791331908) (lf 66527500755017) (lf 66527500755017)) (lf 3252619))) (node (node (node (lf 73735) (lf 116553870016519) (lf 73735) (lf 73735)) (node (lf 11068532865974057410572) (lf 954875276826345512) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436465225) (lf 999873891047030792) (lf 5436465225) (lf 5436465225)) (lf 2023635)) (node (node (lf 1695883) (lf 1026932874555457612) (lf 1695883) (lf 1695883)) (node (lf 16711622839) (lf 918834384642506806) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 891813891221798932) (lf 5973385289) (lf 5973385289)) (lf 3162383)) (node (node (lf 1677910025) (lf 125351036977176) (lf 1677910025) (lf 1677910025)) (node (lf 125908377182341) (lf 8486457146985404858440) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 936839988938145830) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 10625612833327407104016) (lf 954848888547180572) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 99739700883462732043010058) (lf 6493920521460625080328) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355929156955920744490) (lf 8191291228506517274698) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3539325))) (node (node (node (lf 79791760605869320014209030) (lf 981879282806915083) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4228243495) (lf 1053968763756265512) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 8781316788803793485836) (lf 14698586323) (lf 14698586323)) (lf 2023655)) (node (node (lf 663569) (lf 1035953267681312868) (lf 663569) (lf 663569)) (node (lf 12819292335) (lf 8486421108292781178934) (lf 12819292335) (lf 12819292335)) (node (lf 52232909840411) (lf 1071938082557460500) (lf 52232909840411) (lf 52232909840411)) (lf 3244315)) (node (node (lf 120407060603027) (lf 1117004865827602456) (lf 120407060603027) (lf 120407060603027)) (node (lf 127007083520195) (lf 9150539935839179931724) (lf 127007083520195) (lf 127007083520195)) (node (lf 1876069) (lf 7453376415266868084784) (lf 1876069) (lf 1876069)) (lf 3391835)) (node (node (lf 125355869618308) (lf 8633995046589074866204) (lf 125355869618308) (lf 125355869618308)) (node (lf 44535388921925) (lf 8191029983444245594120) (lf 44535388921925) (lf 44535388921925)) (lf 7315693645) (lf 100064618266648))))) (node (node (node (node (node (lf 286725) (lf 109960223064088) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 8634031075386093895708) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939109294114947140) (lf 7231871349203642138632) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906726093)) (node (node (lf 109960357789828) (lf 1116987274648551468) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819243183) (lf 7527091331768779194412) (lf 12819243183) (lf 12819243183)) (node (lf 1728659) (lf 675616916899020812) (lf 1728659) (lf 1728659)) (lf 1693419988264583272)) (node (node (lf 11879456905) (lf 774704900767711256) (lf 11879456905) (lf 11879456905)) (node (lf 1441187619047702576) (lf 9150539923744552026166) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122610379350219) (lf 792716004769005590) (lf 122610379350219) (lf 122610379350219)) (lf 3211559)) (node (node (lf 8043492070650799079562) (lf 1117009263874179096) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15503843527) (lf 8634103159368411021388) (lf 15503843527) (lf 15503843527)) (node (lf 13134604257418583777348) (lf 972874283515314224) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3375457))) (node (node (node (lf 1335431) (lf 136348502523928) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 981879282806915112) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707800064226900869260) (lf 936849886690279432) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040943823)) (node (node (lf 95118293082253) (lf 116557292929088) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681310224) (lf 8043681230626878980140) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 990910679573217428) (lf 7453340366678639755276) (lf 990910679573217428) (lf 990910679573217428)) (lf 1941725)) (node (node (lf 1220629) (lf 116553870016536) (lf 1220629) (lf 1220629)) (node (lf 8338874188302428700867) (lf 1026932871938015296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 761941) (lf 828753601236353050) (lf 761941) (lf 761941)) (lf 3178801)) (node (node (lf 253979) (lf 954848888546983964) (lf 253979) (lf 253979)) (node (lf 57730333745221) (lf 8634103167064992415834) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143297191) (lf 118759604682840) (lf 131407143297191) (lf 131407143297191)) (lf 3359083))) (node (node (node (lf 9463472261) (lf 981870490002604060) (lf 9463472261) (lf 9463472261)) (node (lf 11745452195) (lf 116553870213160) (lf 11745452195) (lf 11745452195)) (node (lf 14027448519) (lf 8191246156226359771144) (lf 14027448519) (lf 14027448519)) (lf 1153052362329948336)) (node (node (lf 385055) (lf 954873081225707592) (lf 385055) (lf 385055)) (node (lf 135802505339063) (lf 8412697176895033917484) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716423) (lf 7305586274501646270484) (lf 16577716423) (lf 16577716423)) (lf 3178761)) (node (node (lf 10256524826167014998022) (lf 100059853537304) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125907840311491) (lf 1053968763756265536) (lf 125907840311491) (lf 125907840311491)) (node (lf 778271) (lf 972878685722574886) (lf 778271) (lf 778271)) (lf 3162439)) (node (node (lf 999903581552459926) (lf 819740898383806492) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 114912455598217) (lf 6493884492663606050824) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731139051561) (lf 936856481612562500) (lf 57731139051561) (lf 57731139051561)) (lf 3473785))) (node (node (node (lf 1237127) (lf 126452897726504) (lf 1237127) (lf 1237127)) (node (lf 11879686285) (lf 1117004865827602472) (lf 11879686285) (lf 11879686285)) (node (lf 14027448525) (lf 6272559594774731063308) (lf 14027448525) (lf 14027448525)) (lf 958549)) (node (node (lf 1695903) (lf 981901273039798283) (lf 1695903) (lf 1695903)) (node (lf 12752076954) (lf 1053942375476887606) (lf 12752076954) (lf 12752076954)) (node (lf 66526426865689) (lf 7453367392674450538516) (lf 66526426865689) (lf 66526426865689)) (lf 3326223)) (node (node (lf 48929945329673) (lf 954873077803057176) (lf 48929945329673) (lf 48929945329673)) (node (lf 8412670172895966150788) (lf 9150566955237920948296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913024035) (lf 7453376411968333201450) (lf 6913024035) (lf 6913024035)) (lf 3391821)) (node (node (lf 1859747) (lf 1116978477548437532) (lf 1859747) (lf 1859747)) (node (lf 120410282221763) (lf 7674512142180183867400) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411765419) (lf 1071975465952804952) (lf 131407411765419) (lf 131407411765419)) (lf 3473791)))) (node (node (node (node (lf 548875) (lf 112159514787864) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 8634058096983858167836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082885) (lf 747672311913824264) (lf 114912724082885) (lf 114912724082885)) (lf 1941677)) (node (node (lf 352267) (lf 900819990092513334) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 8486322023603420708908) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 6494001588452941152268) (lf 46734814781461) (lf 46734814781461)) (lf 141303956054201)) (node (node (lf 1204243) (lf 918820090991050776) (lf 1204243) (lf 1204243)) (node (lf 5033746499) (lf 9150566945342316298294) (lf 5033746499) (lf 5033746499)) (node (lf 122610245001371) (lf 7453367393773962166294) (lf 122610245001371) (lf 122610245001371)) (lf 3326247)) (node (node (lf 1946329101) (lf 1117012562409111576) (lf 1946329101) (lf 1946329101)) (node (lf 48933166964805) (lf 9150639015030982262860) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 891820490707484740) (lf 1892455) (lf 1892455)) (lf 3514795))) (node (node (node (lf 1597579) (lf 85764591550475) (lf 1597579) (lf 1597579)) (node (lf 1333122667058085896) (lf 1116987273641295912) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1695823) (lf 7231979435594699227144) (lf 1695823) (lf 1695823)) (lf 131407411994831)) (node (node (lf 112710479093893) (lf 119852807749643) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515669) (lf 9150485875051465343020) (lf 1515669) (lf 1515669)) (node (lf 14967054547) (lf 891789699013197836) (lf 14967054547) (lf 14967054547)) (lf 210014640652350)) (node (node (lf 10182981046451145187346) (lf 128649974317080) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 46734412161093) (lf 981901273039798336) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 7674737332057157451802) (lf 6241820701) (lf 6241820701)) (lf 3408183)) (node (node (lf 2080595991) (lf 1053928081825529884) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852041) (lf 8634112179761805312100) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071983720075411622) (lf 7453376422963449479230) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506539))) (node (node (node (lf 10000375941) (lf 1116978478555529244) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 136347495432232) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 7969903241739952013320) (lf 14966972619) (lf 14966972619)) (lf 974931)) (node (node (lf 1187979) (lf 1053952273028038728) (lf 1187979) (lf 1187979)) (node (lf 105015642742935) (lf 8486529189186280128556) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568621060294) (lf 6494001592850987663380) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3293449)) (node (node (lf 10671546515) (lf 981884780365135896) (lf 10671546515) (lf 10671546515)) (node (lf 112713432342661) (lf 8043699260418551283784) (lf 112713432342661) (lf 112713432342661)) (node (lf 122610177917086) (lf 7305793449980110340134) (lf 122610177917086) (lf 122610177917086)) (lf 3293511)) (node (node (lf 4362313753) (lf 8043600157037493141532) (lf 4362313753) (lf 4362313753)) (node (lf 7969930299079227113608) (lf 7453115184498247565320) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 8781560015069509140550) (lf 1925227) (lf 1925227)) (lf 3219847))) (node (node (node (lf 40134925950981) (lf 900814492534374444) (lf 40134925950981) (lf 40134925950981)) (node (lf 3288719403) (lf 1117009263874179112) (lf 3288719403) (lf 3288719403)) (node (lf 14027432081) (lf 7231790286609372577804) (lf 14027432081) (lf 14027432081)) (lf 8121147447)) (node (node (lf 1140957193) (lf 1053958868151468043) (lf 1140957193) (lf 1140957193)) (node (lf 4362575901) (lf 8043681236124437119030) (lf 4362575901) (lf 4362575901)) (node (lf 66526426767385) (lf 891794097059708948) (lf 66526426767385) (lf 66526426767385)) (lf 3211543)) (node (node (lf 10404098780955983101962) (lf 1053952271081603096) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12027628456416746422278) (lf 8634112164368642523208) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789603) (lf 882806693846089776) (lf 15369789603) (lf 15369789603)) (lf 3244369)) (node (node (lf 1417379) (lf 8486403079600620503068) (lf 1417379) (lf 1417379)) (node (lf 129207314768067) (lf 6124994647185017716744) (lf 129207314768067) (lf 129207314768067)) (lf 1071986469458493610) (lf 85770966892555)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807421963) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 9150611967044938924060) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 7231916385199915925512) (lf 112713566560397) (lf 112713566560397)) (lf 1957999)) (node (node (lf 1400971) (lf 1116992772206690358) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651750) (lf 954857684640202796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726246480931749908) (lf 828755799320117260) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 136905708208312)) (node (node (lf 3422740499) (lf 1035913683047514136) (lf 3422740499) (lf 3422740499)) (node (lf 13624713411) (lf 954873077803057216) (lf 13624713411) (lf 13624713411)) (node (lf 999920078253801626) (lf 7969885235038023893014) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195179)) (node (node (lf 121506572230797) (lf 1053968763756265496) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729796874311) (lf 9150566961834990714964) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 936857586492899398) (lf 61029808136231) (lf 61029808136231)) (lf 3457381))) (node (node (node (lf 7158066364012550996100) (lf 900805696441352220) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58826892337187) (lf 954863182198259752) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449747535) (lf 7453367386077380771848) (lf 7449747535) (lf 7449747535)) (lf 17248936145)) (node (node (lf 7526974222789667537028) (lf 126450682822667) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638307581975) (lf 8486421102795223040044) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716441) (lf 8191264172823892541452) (lf 16577716441) (lf 16577716441)) (lf 3187075)) (node (node (lf 14295408787) (lf 900814488306286616) (lf 14295408787) (lf 14295408787)) (node (lf 55531042086981) (lf 1117009263874179136) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832853149) (lf 7305703377987562766374) (lf 14832853149) (lf 14832853149)) (lf 3350935)) (node (node (lf 6375596055) (lf 7379472334386467536924) (lf 6375596055) (lf 6375596055)) (node (lf 99135754527527676485861384) (lf 101166210785318) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500755045) (lf 972881980096708670) (lf 66527500755045) (lf 66527500755045)) (lf 3342703))) (node (node (node (lf 13221666949) (lf 109960223064104) (lf 13221666949) (lf 13221666949)) (node (lf 11068316686594672508940) (lf 1035937872303685672) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16040845519) (lf 936823496263729160) (lf 16040845519) (lf 16040845519)) (lf 679987)) (node (node (lf 1695889) (lf 981896874993221643) (lf 1695889) (lf 1695889)) (node (lf 1107989974287310998) (lf 9150620983040286703660) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1108007568620961942) (lf 7453250299084138692628) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3244301)) (node (node (lf 1677910037) (lf 112155286831128) (lf 1677910037) (lf 1677910037)) (node (lf 125908377247941) (lf 9150503904843137646664) (lf 125908377247941) (lf 125908377247941)) (node (lf 761945) (lf 891803992664358950) (lf 761945) (lf 761945)) (lf 3457353)) (node (node (lf 204817) (lf 9150404801462079504412) (lf 204817) (lf 204817)) (node (lf 972891882211803272) (lf 5534689829625983565832) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13355938164705535475786) (lf 972886378143219782) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3441021))) (node (node (node (lf 79791760533807327459983364) (lf 918828891312324652) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 1035953265466703912) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 7969660049559096819724) (lf 6107603027) (lf 6107603027)) (lf 16712130791)) (node (node (lf 3288473609) (lf 1053962168632688730) (lf 3288473609) (lf 3288473609)) (node (lf 4362592287) (lf 9150485880549023481910) (lf 4362592287) (lf 4362592287)) (node (lf 136903762026697) (lf 936830093333495828) (lf 136903762026697) (lf 136903762026697)) (lf 3326231)) (node (node (lf 87421711769747) (lf 1026932871938015256) (lf 87421711769747) (lf 87421711769747)) (node (lf 12027736546106338197510) (lf 8412670172889455689804) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772442819) (lf 101166881767472) (lf 15772442819) (lf 15772442819)) (lf 3473749)) (node (node (lf 1876141) (lf 8043699236229295472668) (lf 1876141) (lf 1876141)) (node (lf 8634058123378647646346) (lf 7305586267904576503816) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7315742821) (lf 9060024344)))) (node (node (node (node (lf 1335429) (lf 128651921014808) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 819749693805658152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323533) (lf 855785093397463048) (lf 130306155323533) (lf 130306155323533)) (lf 7449927759)) (node (node (lf 80999653353768227677749252) (lf 112155286831111) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 1053936877918748716) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237781) (lf 792710507210866700) (lf 121510599237781) (lf 121510599237781)) (lf 761917)) (node (node (lf 10403111059) (lf 100059182333976) (lf 10403111059) (lf 10403111059)) (node (lf 14161600707) (lf 1053952271081603136) (lf 14161600707) (lf 14161600707)) (node (lf 761947) (lf 936831192845123606) (lf 761947) (lf 761947)) (lf 3391789)) (node (node (lf 120956816408716) (lf 819740897712603164) (lf 120956816408716) (lf 120956816408716)) (node (lf 57729259986953) (lf 8634112170965712289876) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526567) (lf 111063023288394) (lf 131407143526567) (lf 131407143526567)) (lf 3408231))) (node (node (node (lf 4630585349) (lf 954848891969896476) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 1053942375476805672) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 8781532959386884407304) (lf 6375989319) (lf 6375989319)) (lf 17248690353)) (node (node (lf 647185) (lf 136347495432199) (lf 647185) (lf 647185)) (node (lf 11437512780695877238806) (lf 8412670155297269645356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577667223) (lf 972854492306014220) (lf 16577667223) (lf 16577667223)) (lf 3318163)) (node (node (lf 14295408773) (lf 1026915279751708696) (lf 14295408773) (lf 14295408773)) (node (lf 112713432342723) (lf 1117012562409111616) (lf 112713432342723) (lf 112713432342723)) (node (lf 995415378645057692) (lf 882806693175001126) (lf 995415378645057692) (lf 995415378645057692)) (lf 3547567)) (node (node (lf 14966579355) (lf 8412490002516081475612) (lf 14966579355) (lf 14966579355)) (node (lf 119311039013063) (lf 5460866824533992112136) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500754985) (lf 8191246189211708604484) (lf 66527500754985) (lf 66527500754985)) (lf 3375481))) (node (node (node (lf 188423) (lf 116553870016523) (lf 188423) (lf 188423)) (node (lf 11879686315) (lf 981896874993221672) (lf 11879686315) (lf 11879686315)) (node (lf 5436448841) (lf 1071931485487693832) (lf 5436448841) (lf 5436448841)) (lf 1859795)) (node (node (lf 1302663) (lf 1053954470104891403) (lf 1302663) (lf 1302663)) (node (lf 16644513974) (lf 954863182198341686) (lf 16644513974) (lf 16644513974)) (node (lf 8120901717) (lf 101165002719252) (lf 8120901717) (lf 8120901717)) (lf 3211535)) (node (node (lf 5972893719) (lf 126450682822680) (lf 5972893719) (lf 5972893719)) (node (lf 8412670172896167502018) (lf 8634031099575349706824) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913040483) (lf 8191327237512327004198) (lf 6913040483) (lf 6913040483)) (lf 3260747)) (node (node (lf 1335331) (lf 981870486714056732) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 828743704423596040) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164155175485482) (lf 972888577166475338) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3359103))) (node (node (node (lf 110510650499205) (lf 1026915279751708683) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449468967) (lf 1117019159478976552) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 7231799293808627335180) (lf 14295916739) (lf 14295916739)) (lf 16577781943)) (node (node (lf 5436219409) (lf 1053967664244621323) (lf 5436219409) (lf 5436219409)) (node (lf 12819292319) (lf 8043735279319965663286) (lf 12819292319) (lf 12819292319)) (node (lf 12765570287955625001034) (lf 828753600967917590) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3277083)) (node (node (lf 14698127515) (lf 981901273039798296) (lf 14698127515) (lf 14698127515)) (node (lf 13893181639) (lf 8412697194487219961932) (lf 13893181639) (lf 13893181639)) (node (lf 107598678076773038304280644) (lf 7674737344151785357360) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440987)) (node (node (lf 1368103) (lf 9150503880653881835548) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 675614717875765256) (lf 44535388921869) (lf 44535388921869)) (lf 7315693613) (lf 100059182202891))))) (node (node (node (node (node (lf 548869) (lf 109960491499544) (lf 548869) (lf 548869)) (node (lf 30239724199971) (lf 9150539909450900865052) (lf 30239724199971) (lf 30239724199971)) (node (lf 100344827939109294114947084) (lf 7305658325498614562824) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726061)) (node (node (lf 1138699) (lf 1116987274916986924) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 7822239236948668891180) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 828747003226963980) (lf 14698569923) (lf 14698569923)) (lf 1693419988264583256)) (node (node (lf 14026940553) (lf 819740897712504856) (lf 14026940553) (lf 14026940553)) (node (lf 1597507) (lf 8412697182392592056374) (lf 1597507) (lf 1597507)) (node (lf 122610379350171) (lf 972878684648833046) (lf 122610379350171) (lf 122610379350171)) (lf 3227943)) (node (node (lf 1286173) (lf 1026940568519524376) (lf 1286173) (lf 1286173)) (node (lf 8486430125394151096454) (lf 9150611993433217990732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789637) (lf 891817192172601406) (lf 15369789637) (lf 15369789637)) (lf 3408225))) (node (node (node (lf 1597575) (lf 136347495104523) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 1026915279751708712) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132620) (lf 972878683709308936) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040943791)) (node (node (lf 112710479126669) (lf 116553870213131) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702701) (lf 8412616112101741101100) (lf 11879702701) (lf 11879702701)) (node (lf 972894631594852500) (lf 7305793435686459179020) (lf 972894631594852500) (lf 972894631594852500)) (lf 17181802716)) (node (node (lf 46731190542357) (lf 119852807553048) (lf 46731190542357) (lf 46731190542357)) (node (lf 1613893) (lf 1035940071326974016) (lf 1613893) (lf 1613893)) (node (lf 761933) (lf 909828290133966874) (lf 761933) (lf 761933)) (lf 3244337)) (node (node (lf 253975) (lf 981870486713860124) (lf 253975) (lf 253975)) (node (lf 48933166948361) (lf 9150612001129799385178) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805189808295) (lf 130854232637544) (lf 135805189808295) (lf 135805189808295)) (lf 3391851))) (node (node (node (lf 10000343173) (lf 1026906483658555403) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 119852807749672) (lf 15772016811) (lf 15772016811)) (node (lf 14966989007) (lf 891787499989942280) (lf 14966989007) (lf 14966989007)) (lf 140753461969072)) (node (node (lf 647199) (lf 954873077803057163) (lf 647199) (lf 647199)) (node (lf 101717107859607) (lf 8486484153190006341676) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966907031) (lf 7969669061156398088212) (lf 14966907031) (lf 14966907031)) (lf 3211529)) (node (node (lf 10256632912558071889926) (lf 900819985864507416) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 125908377182403) (lf 1117019159478976576) (lf 125908377182403) (lf 125908377182403)) (node (lf 6376087631) (lf 999900283486847014) (lf 6376087631) (lf 6376087631)) (lf 3211591)) (node (node (lf 4362330141) (lf 7379517370382741323804) (lf 4362330141) (lf 4362330141)) (node (lf 119310502109321) (lf 828739306377019400) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 972885278631592004) (lf 66527500509225) (lf 66527500509225)) (lf 3506553))) (node (node (node (lf 1368199) (lf 136348502523944) (lf 1368199) (lf 1368199)) (node (lf 15906218125) (lf 981901273039798312) (lf 15906218125) (lf 15906218125)) (node (lf 14027448521) (lf 6493920523659648335884) (lf 14027448521) (lf 14027448521)) (lf 2023543)) (node (node (lf 1695919) (lf 1026937269984591883) (lf 1695919) (lf 1695919)) (node (lf 1392794) (lf 1116992771199598646) (lf 1392794) (lf 1392794)) (node (lf 8120901705) (lf 7674728321559367811092) (lf 8120901705) (lf 8120901705)) (lf 3178773)) (node (node (lf 5972893705) (lf 981894675969933336) (lf 5972893705) (lf 5972893705)) (node (lf 8412670172896167501956) (lf 8486529204579442917448) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504023779) (lf 7674737340853250474026) (lf 15504023779) (lf 15504023779)) (lf 3457357)) (node (node (lf 11476983971) (lf 7527172387765978988572) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 7969660047360073564168) (lf 129206375243971) (lf 129206375243971)) (lf 129207851638955) (lf 3506559)))) (node (node (node (node (lf 286739) (lf 116557292929048) (lf 286739) (lf 286739)) (node (lf 88859811120682653817520134) (lf 9150566931048665137180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301387) (lf 828755799051681800) (lf 121510062301387) (lf 121510062301387)) (lf 15906676941)) (node (node (lf 614411) (lf 954863182198259723) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 8633895976193365557292) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 828753600296828940) (lf 48933972254741) (lf 48933972254741)) (lf 140754200477912)) (node (node (lf 1543675923) (lf 954848888546885656) (lf 1543675923) (lf 1543675923)) (node (lf 5570617411) (lf 8634103147273783115830) (lf 5570617411) (lf 5570617411)) (node (lf 120410684874907) (lf 7674728322658879438870) (lf 120410684874907) (lf 120410684874907)) (lf 3457321)) (node (node (lf 6241361933) (lf 1035953265466703896) (lf 6241361933) (lf 6241361933)) (node (lf 57729259987013) (lf 8412697198885266473044) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616135) (lf 936856486981271620) (lf 61029942616135) (lf 61029942616135)) (lf 3375461))) (node (node (node (lf 1335443) (lf 774704900767711243) (lf 1335443) (lf 1335443)) (node (lf 1333122667527872520) (lf 100059853537320) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 5436465227) (lf 7305766411889671651336) (lf 5436465227) (lf 5436465227)) (lf 131407411994799)) (node (node (lf 112711552835717) (lf 125353386082368) (lf 112711552835717) (lf 112711552835717)) (node (lf 1507476) (lf 7822338316140471222316) (lf 1507476) (lf 1507476)) (node (lf 14564352199) (lf 8781541968785162420236) (lf 14564352199) (lf 14564352199)) (lf 210014640521278)) (node (node (lf 10182981044251920580612) (lf 136347495235608) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 55530505183301) (lf 1026937269984591936) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241755165) (lf 891797395594592282) (lf 6241755165) (lf 6241755165)) (lf 3244351)) (node (node (lf 4228112411) (lf 1116978477548240924) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874249) (lf 9150621013826612281444) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108012517094375590) (lf 7674737351848366751806) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3244399))) (node (node (node (lf 1155205) (lf 94560953106443) (lf 1155205) (lf 1155205)) (node (lf 26941055131661) (lf 918844280247222312) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 909801898499457032) (lf 16040714443) (lf 16040714443)) (lf 974899)) (node (node (lf 1187975) (lf 1117002667811340360) (lf 1187975) (lf 1187975)) (node (lf 135802505322647) (lf 8634103141776224976940) (lf 135802505322647) (lf 135802505322647)) (node (lf 999917878626533526) (lf 828753600833699860) (lf 999917878626533526) (lf 999917878626533526)) (lf 3326217)) (node (node (lf 12282159251) (lf 1026920777309929496) (lf 12282159251) (lf 12282159251)) (node (lf 125908377215173) (lf 8412634141893413404744) (lf 125908377215173) (lf 125908377215173)) (node (lf 778333) (lf 882796793409601574) (lf 778333) (lf 778333)) (lf 3342663)) (node (node (lf 237593) (lf 8412535038512355262492) (lf 237593) (lf 237593)) (node (lf 936859236700815496) (lf 7674476113383164837896) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 61030211084363) (lf 7969930297422576746566) (lf 61030211084363) (lf 61030211084363)) (lf 3375485))) (node (node (node (lf 40134926016521) (lf 900814488306286603) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719399) (lf 1026940568519524392) (lf 3288719399) (lf 3288719399)) (node (lf 14027399313) (lf 7305577262904345001996) (lf 14027399313) (lf 14027399313)) (lf 974951)) (node (node (lf 139277) (lf 1117009264881107028) (lf 139277) (lf 139277)) (node (lf 4094009373) (lf 8412616117599299239990) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 8781541973183208931348) (lf 14564368585) (lf 14564368585)) (lf 3227927)) (node (node (lf 85232590831888008332066826) (lf 1117002666804314136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217785703672605851654) (lf 9150620998433449492552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772475619) (lf 891813893100847152) (lf 15772475619) (lf 15772475619)) (lf 3375445)) (node (node (lf 15369347235) (lf 8633977032190565351452) (lf 15369347235) (lf 15369347235)) (node (lf 8043708269824413548682) (lf 6493929528659879837704) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1062978719843958954) (lf 100064618266635)))) (node (node (node (node (lf 1106053) (lf 125353386082328) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 8634112140179386712092) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510062301381) (lf 7305703361494888349704) (lf 121510062301381) (lf 121510062301381)) (lf 7449960551)) (node (node (lf 1663115) (lf 109960223064128) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 981879282807078956) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400518164) (lf 7453250294686092181516) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140754200232120)) (node (node (lf 10134659219) (lf 1053928081825431576) (lf 10134659219) (lf 10134659219)) (node (lf 14161584323) (lf 981894675969933376) (lf 14161584323) (lf 14161584323)) (node (lf 990912328639266970) (lf 8191246163922941165590) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244331)) (node (node (lf 121506572181645) (lf 1117019159478976536) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120453641) (lf 8486529211176512684116) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798918) (lf 972886383511928902) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506533))) (node (node (node (lf 1089541) (lf 900805692213133323) (lf 1089541) (lf 1089541)) (node (lf 10994466657705893576714) (lf 981884780365135912) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 7674728314962298044424) (lf 5302214727) (lf 5302214727)) (lf 17248936113)) (node (node (lf 7527046280383705464964) (lf 128651921014848) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 8633995055385167888428) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967054487) (lf 909804097522712588) (lf 14967054487) (lf 14967054487)) (lf 3195139)) (node (node (lf 10537312389) (lf 918828887084204056) (lf 10537312389) (lf 10537312389)) (node (lf 55530505150469) (lf 1026940568519524416) (lf 55530505150469) (lf 55530505150469)) (node (lf 14832804045) (lf 7969786164642314584102) (lf 14832804045) (lf 14832804045)) (lf 3408193)) (node (node (lf 6375858207) (lf 7527046286976412385308) (lf 6375858207) (lf 6375858207)) (node (lf 114912455614661) (lf 91267317694502) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731273498697) (lf 7453376426261984362564) (lf 57731273498697) (lf 57731273498697)) (lf 3482023))) (node (node (node (lf 1613957) (lf 112155286634503) (lf 1613957) (lf 1613957)) (node (lf 11068532865974057410602) (lf 1053952271081603112) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1712209) (lf 8191327221019652587528) (lf 1712209) (lf 1712209)) (lf 13651122103079349665842)) (node (node (lf 1302667) (lf 981896878281670732) (lf 1302667) (lf 1302667)) (node (lf 1107986675685179542) (lf 9150638997438796218412) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1108007568218308758) (lf 765693307493105684) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3260685)) (node (node (lf 13745439023113) (lf 116553870213144) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111747289221) (lf 8043735289215570313288) (lf 117111747289221) (lf 117111747289221)) (node (lf 729169) (lf 909818391173873702) (lf 729169) (lf 729169)) (lf 3490121)) (node (node (lf 532505) (lf 900805692213428252) (lf 532505) (lf 532505)) (node (lf 1663051) (lf 5682263782215928414216) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475754) (lf 999907975907491910) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3473789))) (node (node (node (lf 79791760605864921497911300) (lf 954857684640038923) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243499) (lf 1053967664244621352) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 8191020978444014092300) (lf 6107586579) (lf 6107586579)) (lf 2040055)) (node (node (lf 5435957257) (lf 1053962166686400523) (lf 5435957257) (lf 5435957257)) (node (lf 4228309039) (lf 7822338321638029361206) (lf 4228309039) (lf 4228309039)) (node (lf 136354006204616) (lf 972858890352525332) (lf 136354006204616) (lf 136354006204616)) (lf 3162395)) (node (node (lf 10671595675) (lf 1035940071326973976) (lf 10671595675) (lf 10671595675)) (node (lf 113812943986883) (lf 8486457149184428113996) (lf 113812943986883) (lf 113812943986883)) (node (lf 15772442787) (lf 7305766433879904206896) (lf 15772442787) (lf 15772442787)) (lf 3490133)) (node (node (lf 15369347205) (lf 8412634117704157593628) (lf 15369347205) (lf 15369347205)) (node (lf 8634058124478159274122) (lf 7674521149379438624776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7315742797) (lf 2684551179)))) (node (node (node (node (lf 1597573) (lf 128649974185995) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 94562295316520) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793800333) (lf 882806691161735176) (lf 121509793800333) (lf 121509793800333)) (lf 7449927727)) (node (node (lf 81000833945388945089052676) (lf 112159246352448) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416572945) (lf 1116987273641459756) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307415701) (lf 882806691430170636) (lf 119311307415701) (lf 119311307415701)) (lf 1711431637323710524)) (node (node (lf 14161207443) (lf 4295295000) (lf 14161207443) (lf 14161207443)) (node (lf 15235342531) (lf 1117002666804314176) (lf 15235342531) (lf 15235342531)) (node (lf 6241869909) (lf 972859989864153110) (lf 6241869909) (lf 6241869909)) (lf 3440941)) (node (node (lf 990878240020267148) (lf 85766202261532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933703852101) (lf 9150621005030519259220) (lf 48933703852101) (lf 48933703852101)) (node (lf 127008828350631) (lf 999913478834339920) (lf 127008828350631) (lf 127008828350631)) (lf 3457383))) (node (node (node (lf 1409392645) (lf 954848888546885643) (lf 1409392645) (lf 1409392645)) (node (lf 11611234467) (lf 1116992771199516712) (lf 11611234467) (lf 11611234467)) (node (lf 7449731143) (lf 7453376393276635529224) (lf 7449731143) (lf 7449731143)) (lf 140753462198480)) (node (node (lf 253963) (lf 136348502523968) (lf 253963) (lf 253963)) (node (lf 11437512784544503480342) (lf 8486457131592242069548) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14967005383) (lf 6124994653782087483412) (lf 14967005383) (lf 14967005383)) (lf 3350935)) (node (node (lf 954848892909928580) (lf 1035922479140667416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 117111478853827) (lf 1035953265466703936) (lf 117111478853827) (lf 117111478853827)) (node (lf 1826911) (lf 891813892429758502) (lf 1826911) (lf 1826911)) (lf 3178821)) (node (node (lf 12819095703) (lf 8486276978811053899804) (lf 12819095703) (lf 12819095703)) (node (lf 114912455614601) (lf 5534653800828964536328) (lf 114912455614601) (lf 114912455614601)) (node (lf 57731273269289) (lf 891820485338775620) (lf 57731273269289) (lf 57731273269289)) (lf 3408249))) (node (node (node (lf 319495) (lf 119852807553035) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1026932871938015272) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448785) (lf 5534689831825006821388) (lf 5436448785) (lf 5436448785)) (lf 16510632146)) (node (node (lf 1433735) (lf 1053954472319729740) (lf 1433735) (lf 1433735)) (node (lf 12819194011) (lf 981884780365217846) (lf 12819194011) (lf 12819194011)) (node (lf 5973385241) (lf 7231979442191768993812) (lf 5973385241) (lf 5973385241)) (lf 3244303)) (node (node (lf 48929945346057) (lf 128649974513688) (lf 48929945346057) (lf 48929945346057)) (node (lf 7822338331541218279556) (lf 9150539933640156676168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181475939) (lf 972868785957175334) (lf 7181475939) (lf 7181475939)) (lf 3293515)) (node (node (lf 2886000675) (lf 1026906483658850332) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 7231790284410349322248) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307900137643) (lf 1071967769371410506) (lf 130307900137643) (lf 130307900137643)) (lf 3383707))) (node (node (node (lf 79174032212100) (lf 1026915282369413164) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449600047) (lf 1117021358502264872) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 7305586270103599759372) (lf 14295916691) (lf 14295916691)) (lf 2023607)) (node (node (lf 9731940489) (lf 1117019160485757030) (lf 9731940489) (lf 9731940489)) (node (lf 105015575691422) (lf 8412670160794827784246) (lf 105015575691422) (lf 105015575691422)) (node (lf 12765570287955625000986) (lf 7305658333195195957270) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326235)) (node (node (lf 10671579283) (lf 1026937269984591896) (lf 10671579283) (lf 10671579283)) (node (lf 127007486189767) (lf 8486484170782192386124) (lf 127007486189767) (lf 127007486189767)) (node (lf 13134604257418583777378) (lf 7969885249331675054128) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3473755)) (node (node (lf 30239321546787) (lf 8043735265026314502172) (lf 30239321546787) (lf 30239321546787)) (node (lf 42336231399437) (lf 7305604282303086018568) (lf 42336231399437) (lf 42336231399437)) (lf 7315497005) (lf 100064886702104))))))
set_option maxRecDepth 524288 in
private def p32762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a927a8c08b022206240b64f4f8aea00d2769c0f51da53d362798e289e9715347a4c4810a2d3d1e30382688e671e0c39947078e0e1eec39747618e6a1d827a2c46908411bde3e586f69e87043c0aa81429e8300c41b24f3f812606f47844f3d83c207ea79dc38109a53ce614686309e6f018c02480828dc30b6416e40cb8dc2032a03fc04500c601fa79ac0491c8d3cce084844501d13c2608486ef888e03a236fc05b0196016c36f87bb0dde3c240a14f31811a3b523b5c7450d891b6e065876b0db53c2e1868f0a9e5f19846fc4eb59d6a032a747c2751d1d3cb60848f289e571d1c3adc7cd0eb53ca604a828101d10fce04b83f29e4f016c06586db0f961b1403b80051d253c9615480e89d7b032c75e81448e93032c36d86df0f961eec362874900ea001c1b643f7812e0fda791c067050603a278ec1af01163c723d3c7a70fa63c863f086aa9e3f0ad43854f1d82263c6e15a8ed49e3300e40504f0781ea10dc7834f15885e016c1868f149e2f016c78ac39706dd3c4e07a843d0b263c1a788cf1101951dae3e5876b08c13c4636f86c900ed1b9637280ca9e1f127c27b4f0d80b6056c0a24f0b8ba60f7a784c2b104313c1e114839d0d77016c35d4f058d7a0dca781c6db01953a4e749820c8e631cc40654f01827612a277fc6c90e4d3bf60ad80f3044609bc3854ec780b600f41d480749d470c0c152470b80b61b343c1870b0416003c0028ea28d9b016c36686f31d8d3ad675a82108e631b843d887309df73afc37d4ea9802a032c75486b68e331e0c38c474f8e6a1d3a36ec6dd01953be6143863e9def04041554ef58682384a759c1e11d653bce02d80ed013a01d4778c6c90da93a1e0338e86846f023411b4eef9dc208ac38787c49dc319847704eed820209941554ebb812204041328eba9dd71f0439c4ee985060862773c6851dcb1a7c3df87d30fa11c3e3db870e9dc7034406e8ec48d0f198423a84e50a3e1a1a360c6c10eed3a1e1418e869dc319a43424edf8fc21dee3e9877a8f831f0c3e046e38dc6032a3b8c7d30ee13b762da8e068dd31ba43e686c69db711240744ed988aa153274ac065037e3a52389c7cb0e253b5e3dd87068d931eec3644ed380be088c769407f81fe01fa76ac05d01963af40a54ed3807601ca369c7cd0da53a3674682a09d971f743574e098cc239dc3eec69f1c121f7275dc04f01651c563e687149d6b3aec383470380be3b2a35fc1a50316032c04f86db0f961b4235ec74f01961afc37246b58e061c2c35a86bd0d8a1d3475a4ed18dbe032a35dc0cb0db61b7c35a86bb0d8a1d2475aceb500ed3b3e3dd87489d9b1c2c3c1874c9d97077c1064ec9861a0dd2763c0730006050a762c04700fd3b0e04b844301d13b0675e80ca9d733ae40654ebf8f761bba75ec6ef1d771eec36f4eb98dc238dc0a14eb781ea032c37182a30e531af43944eb5800e0dba375c7cb0dd53a2e03980cb1d161b12759c28f00ce0b0410c46fd8f621bf274fce9f0e053ac60d681429d5f0a3c16b4ead8f961c0a37cc7cd0df11d163e587449d57032c37c8ea98f9a1b723aec6fd0f621d72753c0d105553a9608b81528de31bc43d887089d47050c0398ea18dd63a7e3e586c49d3b1f343744e2b812e38aa74dc6bd0e153a663f08e978fa61e9a74ac2c302a53a4e38580cb0d7a1b8a748c3c701093a3e0ef820a9d1b032c3928e8b8f961b6a744c067051e3a1e0f08218810b018c0424e8585b61a42741c067051e078410d4e818cd21ab46fa86828103012c0404df98cd237e273fc3491cfb14dc2514e7b83d2197a343c4930eee1a1c360c6c10f8d39e633585bb0d051b0e3de86c30fba39de33486ae9ceb1acc3474e739c5a00d2738c6c30fba39b2737c1e3009e07ea734c47909e239a2736c6710d5d39ae23c85391cd304ec252472b8fbe1caa733c5590ee21f4c3c34e658cc21a1a731c60b1cc314cc3534e5f8a76182c3534e5d85b60aba3b9c7c30ee5396e3b787798fbe1de272cc02f006215e272bc1eb051a092a72ac2890495394e29b860f06aa1082728c6050a660fa42104e4f8ab21f043e18788857719c417982ba9c9b006c018835e9c970b8c173809503c60a2c1254e49898e12fc0914e4780c6041403f44d586361352722c09708960c6c1fb4e439c8631441ca8c429c8738f462a83991881390615087030f961c9271fc0d101aa153271ec3ab0726311a71dc0690cf60e1a71cc74b1c6f1ec43784e35812a0b9a719c0db01c200d2718c6630b0a38be34f87930f861f52716c1e50cbd38ae22683f69c5319dc3474e2788aa03a2712c6590cba1342711c06300fd388608b813e9c3f018c082808289ab025c22583ee899f135432d84ce9c2f025c18a8e169c3b111403483b706260e1a70dc4470a9938660318445077e0e1a040c063020e0f140404e17881a110c1f74e158d3e0c143e887d30e6d384e0fc81f10069384633684eb0d0d383e29d86a69c1b14841ec85f709fa382e34f87791c131f7c3e74e078cc21a142bf8e058f7e1e463e987909c07095c390c69f0e421edc3eb4e018a420f642814dff826e0aba6fec5a51bd137ee28e84fe9bf31a146fbc6ad1beb1ef46f9c7df0fb937c609081849bdf197432d85af0b520a4410c4ded8cc219b43434deb88fa11fc01a4de983ce0a241104de7840a08aa341c6610d05) (ReplayFast.packedGroup 6 0x15643c387890ee21f0424b8493071e193434150738bae41c6178906f84620b82836c64b0d5541ae08080b68a8f151c30c86aaa0d314ec05881a0a0cf0fec2ac50659be61aaa831c2051a7541862ae857ea0bf1e6c3c7505d8f161f9a82dc7730fc541663598690a0af1204289505585160bfa829c47b0945414630086a6a09f0c6c1c346938cee1a4a826c60d0d4d412e3c987a8a09340f424b43678c1219221aec35d003e0d9a823c609208b1acc3535043820602da820c051082a40fe18a835ea07b1ddc3ea503b8a6211ec2524fe78bea3f9a81cc243206f05f417350358ee21e442be8651092140ce2958335081140c630486a6a05f11ec254502d82fa067a80fc5330cd215a41f48511203e17a2815c355095140a63b28786a04f19fc26b50258cfe0b52811c34f204311e4253501f8c2a14fc355501d8f721eac2ed501b8cba162c02b831706bd406623c84a4a02f090c17350158ad217a2809c2f1202305f4171500f8a660fa4288500d880e176c3d28762916b1e1c2ac481b9036075c45a500b8a821402804c7770f8e3992803c77d0ee6124a802c2f105c5400e3348e64a00314d47ffc17d0a253ff609c84a89ff715b42b580349ff31e943e74ff788ae15627fac4dd092604940d04ff388f61442792c2a71e493f7628f8fdc9fe3090c2f54fef9dca1a0a7f6c24305c13fae27a8e749fd3078c1254fe7811e02347ef4fe58f821ea27f1c77d1fc31f047324fdf8abe176a7eec4750a053f6e02f874d1d9e3a6c768800b04193f66047843b0eb13f5e29985169fab014405a4fd386de1dac03b4e3980ba1f5c71c814a9fa3063404e4fcf84e20c0c17c4fcd807a03d411483a900ed3f2e2b785e89f9309c418186e30e660be27e3c0f107fe01040504fc5807a0e441b78fc38ed601d27e0c549090214427dfc61308513ef62c786209f77141c2a64fb98372054a7dbc1b3056a050a319c6330d4d3d3e2bb8f4e9f6b166c2d0865e9f6715e432f4fb18122067a7d7c5390d4d3eb618f831d0cbd3a7e74f820c9f573c1c1af4fa9888a0e1a7d3c47509f93e961e080829f4701940df80e89f4301d47cfcef1013d3e760e081529f3718142f74f998c0a383a7bac6011ee93e5e31285ec9f2b3a547c9c01b1c453e462b4858a9f1f0a1c155463b8c7a18ec3534f8d81ce11c27c5c4f902e53e2629b86a69f0f0ac417f4f85850a070c7844f838386389a7c0c56f0bdd39fe27784791cfd3dfe184836c9efb18940744f53837e01947a94f7b9e0e0d8a7bcc2cf0cbd3dde13785910c41389e1498e269eeb15a42f74f739d3a04aa7b8c6010bdd1b9e37381289edf11142384f6d8d8a3b4a7b5c103032e106c05a4f69808604a27b3c31306bd3d9671681fa9c8309bc2c88e4104191b9e37586e69ec71c343a783709ec3051477d816e9ebf114c18983869ebb01247114f5b8b263d66184836e9eaf0a4c7a1c45301d13cce23486489e3b0efc79b4f199dae1db278bce2f0b053c4e3078e0e9d631bac7584f0b8226069478586d09e1b040c20c80b69e171bdc0b64f0786320c5c32f4f0385260bfa34bc6b30d2d3bf60238e229de71f543c585589d9b1ca41524ec982b63ac2762c67f05a53ad6766836e8dbf019c36f4e9380be3a4a751c05f1d691afe07786be9c7b023c7834e3584de3c4a35ac0610d691f7e1388ea28fb7023c78547d984f63c723ebc4391d911f4e0448ef28fa3024c71a47cd834e3d0a3e5c0691e651f0e0d38f0c8f77069c77e47b788623c5a3dac0891e311ece1d68e3c80ef016c03b407380b601ca03cc05b00f101d602d807480f7016c03d45818cc616022c1c6630b0505b6045816c8417017c10540a1811202820b7c08b02dd05ce045817286e301841b8436f80c20dba04ec08901390f7604783dc86db01841b6437580c20dd21b9c06106e505c60458170841f017c107421380be084a106c05f0419084602f8210829701740a5414580ba05120a3c05d028d052602e8148828701740a143db811e0f6a04fc089013d125e3328496892b199424a44938cca124a11cc08d04710f7e04783de8d0b198434246898cc21a22248c6650921161633185848afb198c2be457f8cc615fa3d8c0651d891d4e3e187528f271f0c3c9478d8fa61f423b2c7d30ec91c763e9871c802b1eec00a47598f963c0a39ec7cb0eb11cee39e873a8e471cf439147118e7a1c423c5c78d0f151e063c687808eef1e343bb47698f1a1da23abc78d0ead1eae3db87aa8f3f1edc3cf47678f6e1d9a3aac7b70ea91e563db87948caf1f7c32b47a58fbe1e923cdc7df0f351cd639a87b48f471cd43d147438e6a1d0a3c1c7830f651e863c187a08e031ec438046b78f9a1ada3a0c7cd0e811a7e3ed869e8fab1f6434f47d18fa21a7a3e7c7cf0d3d1ee63eb869e8d731f5434f46578f72195a00ac6b900291ade35b80149d1f017c7474eb1822601747584f51834a3d42774c0671dd139a629c8e689caf025472b4e55812a39521f7c09707dd02e604880b8816f024405b4dfd80ce37f210cc06704310fc604b83f087eb025c1fa422180ce088210ec0670439086e033821a843f019c10f424b812a092a1c3c069070d054e0328152816b024405a40b3812202ca041c063010537c60498df0830b024c0c24f558cea39d270fc0491c3d37a60338de89ea70a4c76d4ea580ca)) (q (ReplayFast.packedGroup 6 0x15340aa8c00989f009c00b860b0c120d82600c395072e018c6298389072631641c58c3b1e1e2fac8b18c45034e13e40878f61028a3004376850d0eb645a4627516d9e560f6a8b5c5391e0145a618683daa2c303740118e0f0309452629886a68fdf016415a827b0fde3b025e0c18d03122f028a3c60b0c020fc262bcdd71841314e62b8c53228e13cc8a4916122c605548b282ad22cf01a40318c21072a30aa8b2c06900c62fac1ca8be09fa7004c0028fd2a2c701a4032806317fa0e545fa516180d201941d7839722bb056c68c514798ae343c3468c5322ba311407080dd0a9a451c22e8e611011343e3598d0ea2bb315c2798804a2b718242c5433b86761d0436351518bfa16128a3c45d22a1330e0328063198544fe28e8eca9baf0e5c1d18d8c98b71b143a2836c988b01a40318c5b1bae0ebc6224c5b872e0e5462d4d5d8c221a9a62bd16118a6115c034806322ba44fc62b915b00ce451c6ae4c57a2b6018c89f8c56a2c3456c629913f00d2018c62b83971ba5457e0348065072e056c68a515d87a6215289cc67905b644e28adc55718a53f161848fc49dff3bfc1505157a2b645648ab515b900a456426d880e9b3f038406e806900ca367c2a6515980d2019423c84d2a2af137c27488c4a28f089c6f14c5398a60afc89fc0e101ba01a4032854d0cee367e24084d29a2f309c0ae8bf098a744fc2798d1718a5330e6618bdd00ca018c0aa8bf09987056c0b08cc29a43084c378814a9a2f038406e854d09e212d482c868d1a2e398c013801706be3484034806502b6451c8a44d2180d2018c62a8c41186e0e3c8a44d1781c2033c23891531cc1314e89f84f31a42367c34680631a2e314c5fd915322ab12743534d9f9a4213cc07080cf1b3e11c48a986b31f11454e07080cf0c1611c2690c67720b213cc89f806301c2033c01180170d1a345c6298bfb08e2397c09f4d1782b601a40328d211a2e0e748a44bfb80ca018c5fd815517d144fe8a991550ff6136440082f31cda1f9c278878b227e203a8aac06700ca19e416b515389b21a348a982db0ff5454e40082f31cda1f9c3c585590a36149c35391518c1620228a7c2f31cda1fa6182873b0fd1453629a914b82fa066a65fc06900ce01940ad8161197e33142c98ccaa29320140eb8896a28f344c1ce8d1ca28b01a4033839d044e354a8a1d137102d450612e82aaa27f14942ac513d8a6a1a9a89dccd917b6089c666513980ce019416b513780d2019c89ac5670b5d44ce365874b072e0db40038074a26317942f385a89f9f06a47e7512f84de3f6a896c26f1d251ad635a820ca22309f41064045808a4442748c04b1d2144ae2298386a25318b42b785a8a24f03540698630a24b0c541f7512384e603c476851219cf608623afc3dd0c421e0c3af511f8166383c05b511d89f605ca88dc05d036a1b8a88cc4830646197a88bc50d09a9191e13a82128c87190c3508646a22b06cc0a551138a660f847e04f61835a044c0c481551ec1444607f8082a1ab4354310510f8f561dfa886c067043600ac074510b8f7e1e442be51098cd61a0a883c5ff0809441623c91038cfe197a87ec5fb21f9440619890ff8abe15f287ec32f0b8215f23d3c7a70ba943ee1989034891b19442468582a1f30fa421450f78ace162a87ac5b70aba17ec2be840521e71da43cb503f8b16015c81f50f18f721d9c20550ef8cfe1332876c51d0a8213f2875c613016209a2874c34106a600d27a0c01b1e813e0604b80951f01439e6018d3d072234fa872c6170b313a7e1028d489ad73a7c03b4d039a0634cc15a8d6aa1c71984273852921a5343e33b86908d2713cc3494c83812e024c29a851498fb343c64183fb18f9343e1fe83ff1a1d43863bb8490a1bf14ec21348db8bfe236a86ec6150d59436e3c688838f7e1a2243fc097012a17ec2fb887f1eea220a86cc6a504d1435e04880930a7204ec0cf4f3b8cf63cea86ac7830dc5434e7f086b8a1a3157c2bf50cf8d721f0480148db812e02542fc85fd11b5433623a8492a193025c04985312191432e1ec85daa19311ec28b50c7807201ca862c7b90f2a15f27fcc7ab0bad237e7fc85d68fbb1f7435648db91be3dd446d50c38a8213fa7a4c09701263d22860c03900ea3bc43da503da07a12427f7c6611fdd42fe14481e7043542f676390bb9d42050a85cc283215942de02880b6a16b29a452d832f14a142ce2fc86170f1a1f8485050b18cbe07ac17350af811a09b437150ad83c2086a855c437061a0dd479583dea15310ec186859506e9415e1f883f70a66415a853c08f08721d62852c2291a91428e13d81b71da1428633786aca13f157c703509d9c0a1a1284dc483098a0c7c32f42bf80ca0afa7ffc4811ffd42662af8582a12f015c7bd509587fa0fec6364fc38cc23b966f682eb1dc9193e7e1836c82bf31d40af8c5e857f01a426742b98572193c15f5093872e0dca848c4fb07b51b5e37e86d7013d423e278835ea11b0a1417f508b9de20272844c095051603a2843ce4509aa421630285ea891f385c638412b874e123c09580748dd3043c0898c6082571ba4095441d883a183405b4ebd80ba3af2841c1ad02da3bec0a2508183be08da83fc057006941f62b8907b8cfa197a83cc43f0b1e0dba83bc0e701aa086c00e8082a09f112c8274ec1834e3b040a450758a4a) (ReplayFast.packedGroup 6 0xdd48548cfb0c723364111826f197d1ed6076808f00ce334c06f8059004a1d1c767875b0da63b441ee87b504ea1734126824b19ad0f6e03183f9087a0374033805900462f945ec8417081a10645f1830d17d6164c3eb87470eb60f6c27c84fb17ae06840c24867856e018c1cb839517d50ade0348063179e219c15b8cea90cf21348848389004e005c24f886706bd1b06360868897bb01a4032865d0cb2135a5e7c389109a442424e853f01c2033c2388417081a219c5e784990a2201a40328cc500c62f840ad88138a82204a5e7c0e1019e11c420b8c4f0d4e1a3427b48679e1e1a345e7484d871201a40338063109a336c6278bdd18423d8435386b30c6a366443385ad18952f7666d838917ba213424e8cdd00c6009c00b835f081a308c615806300ca2fc40da8067180610f402c85930fae18ec60980f9044a44ba66ec389004e005c5ee835f221233745e786b309ed2f76031910900d2127c8be8bdc99b7018c66d916d22b230928b6ccdb072e459a66dc06300d230846ca83af1b3121361c4910900d21a8c24d917122da213466d517180c6126c351884d17b945b61c48027002e442424d835f082e0e5c8acc39d1b4136368ac8c21074e36328acc39b071a307a8a1c7591d7a1b140018072a213127429f82be85670acc740507587320e946194dbb80d2018c6fc8e431d820e4c62a45b18b6236ec1d88dbe8b630e9c2d8506587220e741cd8dc69bf30e6c6fc4ec180d2018c7218c589bf30e5c1ce8de09bab077c749470384ea1c0a6e7c6c31dc1213601380171099312e2dd886497d3311c1c68c3a979f127c671849f112923fe62583ff179d23ee28f90cc912b009c00b83630c1e0d7a426c36306be183c671481d98560e3c60f46578d0641943de45b187523752188c67f05b10c3e18783ad075e3752187cdcf0762374215bcbe1075e33b2159c59504fa3b44767837500220c441878ed5056e0acc34186570f79127603185b30b62314c44a849d17ca2fa45f3838901c2033c23883f900c613dc29b902b08f212a42068be300c6019c5ec806917c22fac668859311f623fa24ec89518a616c42d9838900d2019c031881d1882310c8a984f7093a21348c28cf98b5a20640eb88b2909b018c0348389188613dc0318069027621342dd8c46912b314c2d880e101ba01a4033806500c6136427384db19f223bc47f84cf22b2153433f903b112a2074603820510cd20766299171055a20726e9c61500d2019c2c785ad11fe171c4324c5d871e30da61ecc5d071e30f240ec5b100c6207461548e98abe17d42bf481d8712018c2d885b3184e019c6018c53004e005c1c78593183e127c1b1881d11fe41d44744d15904a399473c86890cce20642e0914291f716ec2e088fa99df197432c84d299c7008c00b8e0f027d213642681d3117d1afe04586be97733f64362475f8aba15f22e8c27b1e3d16c62d885b318a61d7c67785d11772338c67cc4e709b623bc5ddc67b22b12ee61c480e1019e0e441cd8dc71bc2378c23883f9081a33446ee45d199de019c03485ad0c2a0e24629806509b23c3c5dd83910ba2353c6e28bb90c7233e46bc4bbb98a6019c03485ad0c2a01946e88bbb1aaa346431c8d8119f303d4111826f02b6069c78f8df9104933be034838918a601941d883a9073a338c7878dbd1a1612d40ad91372305338e0348dd30cf6367a3afc5b10ebe338c1d4838918a601a40328cf91e1e33bc6854cf98762314c03480651a2a33be0ad88250b762062671cc5322e201a40328d1900ce3554629805901e6056c40c88250fd6442433587bd1be639dc355861d1d811d7e2d8838918a6019c032805907220e741cd85d10ebe353c5dc80f302b6206441287eb0b2a0dac7608df88ebf0e6c62983890b623c3c1ce80e1019e16cc6f08471082e454c0338d5f00ca0e442e8815b103216548c28de48ba3347c7878d108b6316cc1c48c5301c2033c03385b107220e741cd8cf519a633e4674847122a6103420b83f919e610dc1868cd1230a33ec13e85950ebe23fc2e785d120ea1a2447487bf06aa1e442be88fa997f016465f81a71d153346186843701c203742c6854d09f245b41ba45b18b660e2407080cf00d2019c6758cd119da11c48a983a9044e338c20b85b119de461631a86a6a30720942e088168b6301a4676806719a218542c888650b5b16c432c85aca30314dc80c517f834e317a8beccdb19bb0e7466e5179a2f20ea41c88d98a2f336341ce8d92a2bf0e446c74f6180d2019c69f82271b3132260c681891911300637581428b673d841d183ad18020e24629806900ca16cc8bc915f1e1e45ee0ad8d0aa2f316cc7b083af180201a4032917902ae34628bccc011ec20ebc0348cec8b673d841d183af075a300422e838918a601a441288090d121efc3de87911be616cc8bc8816a05711e429b902aa2f337546df835509ed207633d91368b67207440c85b30c2a45de33486aa903b15742c045b380d2019c33d85b30ab615bc2be85f5103945d61f485e8a2e704ec3f94ec1856a09ec7604f6198a63d848b8c4e709d220928b7c50d0a993d861c48c5300d230040318c4309ee01945fa845d188e0e846198f0f17c2055441288090b820d5440b4c458c2602c42154c0188b611741ca839700c6314c1c4839318b20e2c61d8f0f17d631148b180e101ba))) (q (q (ReplayFast.packedGroup 6 0x1fca021c2b7021e07fc092838900c60f740d387cd08620dac21b8c51103205146268bbb0dda219c40786d318720cb40218809093a10445e847cd87ba018c15b812500ce30240ff838901c2033c02c8ec118b20e3c61c8867040231345e8830d002a0fe423843dd82aa0ada037c06f056e0494661406f80c601bc1ee916718491ade1788dce87bb07fc03183dd00de20721eec2b700c601940378bf1021e019c60181ff071208045e3803f0f9a0fe42068417184610dc18683dd0dda1fd40da8c290c7630ac6688c130b26089443243dd80ce018c60180df00b200943ad86d30d6e0f7460785cd0496093412e80a101e2304a3fac06f00c60adc0328bf1040f043c0a24015807e022408781a7093a03bc36a86d11d7e00543ac820702851f361c480e1019e11c2100c0e1019e1064238406f840201bc3fa441f804e005c20f8be0840307fc1ce83971b4201a48bc838903fe0e7407080cf040236742068470840307fc1ce8c11056e019c6a48ed31aea0194684810f007601cc02c808f086e0c3461e86ed0f9a069c62482011da130f60338d4901be033c02c86b72282358a608c1ff073a0e5c15b803b0712038406f80cf00d2019c0328059004a1b14363873d0da645e46a48d091b42043c23883f9081a10646ce8ca3086e0c341ee80a10d6e1734126824b1ac52ee60da814490cf009c00b840d1c2e40ec1af47f190ce0e8c1d48dd08653037c06782aa83ff0ca40ff87f1056e0584034806700ca16cc6a98d131afa20f60878ed30d8a1bac3e141ff8b6620f40ff83290fe20adc092806500d2344c087816101e600ec1c480df019e009c00b82ab20d237441d491451b7201cc1af86c709163dca41ec1ff0fe20adc0b087f283ff0ca43f882b702c203cc067806900ca005c0c3818d031207fc6898cab1a5a069c059824d1d7601940348d1300ce354c6be8bb91da6088c78f86c51b5e1c4c16f90811acd07fe3f8806900ca0ebc68c87f1075e01a40338d55056e061c3f883af107a063403481ff19592f8624d835e97bf14cc21341ff8fe20adc75d81a7075e0584079806917722f845ef81ff085e372a5f0c0cf002e02d406e8023030a0e8c03484150a1a154c6de4bdf811a023c6b28d7b05be088c78f8dac977301a4137827b04ea35dc16f8d6083ff033c00b80b3049a069c087816101e600ec03480590eb21b7475c86c50e2a01cc76981ff17be08dc6b0483d831201a469747ed8da60272194c329034e1fc415b806500d2019c67f816101e600ec1c480e1019e11c41fc8d190752089c685807308321b1c63f86d309390ca63f882b700760e2407080dd019e01a4011847122a60fe46088bb917c214dc29d8533082e061464487ed107a30f41d48329189e1b5424e8cac989f0584079803b00d2019402c86c900e63464624cebf021e1f340ff8014987b01a40328ca71a1634ac785849c97c30fe40b080f3007601a402c86a70c7618d45f083a9044e01cc36286c70da6127464c8caf194e09bc2068fd919512f860b0803b195a360424e8ef11da52ee607080cf0712454c23884190822106c0b080f3007601a402c86a70c7618d45f0827d187a0ea41138db7177201ca61ec27d02c203cc03480591b9636047ec8f6c98230384067838908e21fc403482b700ce304464884191a9a0ea46aa4c1180ca01a40338cff021e0384067847107f200ec24e86d51d7e1f0a5f0cdc1075237623f8c06300d201945fa82b7034e043c0aa81450dda0e243f88c410b67154c2d947f180c601a407080cf08e21fc45f0803f00862f2c20c8c3297c30fe4369806300d201945fa810f00ce301c02c849d17961064619841117be30fc608830b0d6d12760c6849c97bf033c00b826101651fc61fc8e9d0da6018c034806517ea055408781870fe22f2c20c8f6918651ade04681df0d6d1fc601f849d81de027a1edc3ff013d0ade1c480e1019e01a4031849d22120adc1ed8cbf08e2454c3f88be100c601a46238067180e313c31a8c490b2201a40338cf88fe30e248a980e1019e11c4033806500c610f43f88bdf180a2fcc61d81b519b2305431e863919c630f42788dd299b3164c112826f01f23f6c1ba800d002644b23f8c389087a0384067847122a6019c032806306120e3c5f58bfd036a30343f88635189d1fc6034806700c616b461e805904fa165440c87f106ea3b3c0ea8ed099af13dc662c53708f212a265fc2b707b6312e034806318ba312c6194c5d979e30ec1c58c54989731041d08c4697cb01a4033867b0b5d2f3e1ca8c5c909b2fcc1c78bfc87b72f941c48bcf109a0ea41ed82b7221201a48bc806919da0384067847100d2019468c815b18961a34627d15519c5312e27b88011843074c8b94be5909a0e8c1ed80691b2a0ab46754be3856a1eea5ebc67b09ad2f3e42683a907460f6c1c4806922a63742433cdb9075e36fa426c069056e0f6c0338d4d00ca342c6df82270fdf056c3fa47d78c1243da1edc39d07220adc1ed82ad19d11ed60ad8d1087b701a48bc42b380b203cc0ad87eb104a1fbc15942b7a2120e2407080cf004e005c15b83db06be127c3da8397073a11c467a47b580c60e24013801706be127c07080cf22ca11c45f243db909a0ab4433849d056e0f6c1ce83db07f210f4033806519ea334c665840d083206d46798c79011e0c3401c80ed0f6a) (ReplayFast.packedGroup 6 0x2ade5c285fd0bf62ada5c2cacf0bfe2e128acc5f90bee2aca8abc2ab223945563908258a2a7026c3ea87690811451629285290a4e27ca899c04f016944be2fb85f5170d448e3bb8496a23b110c2278644a22312240c185129a3b117468e510b891a1242884c44307e144062da8684a1f30c841f850f58636112c1f843cb8796012c1e950a385e62bf284cc2fd05c1422e334866f175d420e2af85f5210338bc2bf4fff81a23ffa53ac5c70b7629d2832c0971bd6128c2528315026600d26bbcd7713bd407e27384eb12d1405607282fe922f074c48b4fff830a035401883f69ffb14dc1ab8ffc9feb00544674fe3802a225a466c015119922d63bd88b49fbf041c0414fd38c2e2e8a7e8c34b18893ef623580e881c3009c0704fbb890600d27dcc5f51fbd3dce33882f30d593db6325868281c303841fb4f6b8a761efc3b88ff49ed31ddc3cb4e0b9c163f727b0c323062a162a799c66909ba3f8c74a4db99b721f8a785c34b21ed3bee0dc811d03093bc63df86849da705a41714d738ace35ca760d10f1d2935ce33a85a89ae335c42a98d729d3f19dc88c4e9588ea43b272bc0350f67121432f430f861e1eca72ac4751fba396c2484e43890a053c8134e418a82373a71cc6a30c911e163bc87849c4f049c3434e1189ba125a6fcc6c31cc9374e2b086170bb9372602b842a9b830d342154dbf8f561f943564dbb9bea37b26dcc7c11dc136de3c687bf1dc136b62af8d7a9b3b136c26e8b6a9afb136c26e8b709af719a47034d77839e256a6b3c28d0c8520d600a8834918b00544624d65851a19026b1c2051ddd3586302901e9033113c40c42018b6a08026a6c0f7226534ae04491229a4716f474f4d1d865e43d268ac0fd0549344602f90a29a1706f47dd4cff836a38e267dc43f1f7933e61128e4097e317d45f84bc188ae2f02432c09110c933d626c9156979f0e745e745b1a0ca16c2679c1b1223933b62fa910099d314cc87c441d82061072671c1132105337601f8fd099b714748054cd98c163cca3efc0f90fbd1f6e21b87da8fa700e43e94c918a6a3242642c53119091fce0de87f28f9b06f43e6449d807e1272622c53b188933462fa9098998b0bcc7364cc383863c0a65fc5351ffd32ee08e8fb8995f19847084cad8c06405243fc5ff10fd32a60268f6a994f178c72b4c998b2a1ad2648c17d0a29322622a828d01d132160be884898ff078410c4c5d89de128a627c5b90bfa4182626c283043d1d263a48001001a193a624d18106c130f60f0821c98531d64006836c841f3f4c1074c2382b61742608c0f50d6b3f4c35a4c0f88aa070c2a6464783be191a5fbcd9d1b4e174c6b14bf1866a42625f0c97d0a46243a5e8c77d0f021e4c3f3857f0c961aba5e0c3970fe12efe33e85670b510c3e1878e4297770b9c12e8e4a8f670c3c62a87b318b10c3e6fc830e912b19fc26382d690cf0cd41988a4e901300e4404486580c603fc713484d83c607ea424c47b0a2520f632f8f07103b15cc01a46578cd2195a40cc5e520ad205e0f38e54901303b484580728fe711348b747eb823a3a523aac6050aea0f9c2f445b38cf616a22bec1bf05fd107e77d817286d7014405942b78bf615f2100c66b0aba442c34241ff8aba1e1c3c287911be615f42c786aa80b317ec70340178b2a444200ac065002a07fc15b81250712005c1c88397073a016410082b306d63474032806900ce454c3538635190a340469185ad031a1654424436b80ca0dac20b8d1084030e241c8839d00ca107c1008d10883f0e741cb836b80ca347202cc389073a0e5c03280e1019e11c468e4017802a0e2407080cf00ca018c00b847100b1005e15b801500ca018c00b8bbf031a07fc0928389056616cc5fb915306d6105c426436b80c601940338bed00d21a9c31a8bfd0b5a164c42442b38a76068200bc063002a01940ff801700b3458c5fb401780c601941c48201109900560ff801707220e5c1ce80591b8a0adc00b81570fd607fc1ce839100b20054087812507120384067806708e2331427b8c531a9e06d421e80f3107a3af46bc827d0c723722097c5370951005e15b815500b200540ff82b70712005c27b8c53025e14fc5ee4017824a037406780630046005c23c84a90a7214dc29887f3030a02d45e0412f8712018c2788c5d17ca203c8a988190b16205c19885b7187501be28f8475092101662d98327002a136415b810f024a0e240aa81a700b213dc4128d1509161f140a287550dda3a74037902b102e17041da803b025d01be15b8155002a136402c8d150f8e1e2c3e28755104a19841c484f70932069c2d9832703fe0384067806900ce019423888090a4e156429f843d17ba135c5f2867f103216ec1da82b31ab5016615b815507120054037806900ca009c00b868b0d1a314c29f84f109ae0d7c44a848122c21a9c20b841f00b20daa3fac6ab1bea39923e6c50d03090f760d380f91d7901660ff839d072e005415b810f0712016424d841f0f86009c00b835f07f200ec37686d3093a32ea02cc1ff073a0e5c021c3911b8900561c480e1019e0f7423883f903fe010c1cd82b702ae0e74092806700b241946af88670402377465e8437061a00521eecdbb03fd05660328069099e038406e903b0a99010e15b804302b201a403284cf0a7e314c273882486d704940318bc10332)) (q (ReplayFast.packedGroup 6 0x480c17082f111a247c447184dd10f219848c988aa91a315045cf8e7711a21f841ec877b19b523e63309192910b22143c28e811202312a442c8850f0a3a0447c8c4a9d031e1472dc6b31e9935f64b981d71645238633282eb11c123be175829d11c31f3c70a877905e23b4c91248b58a3a22d2442c785110a038629d834b0c1e11a421080e1189522163c291ff1afa22144778c4a910b35f42a087850cca11d462588e1117e49244424d7d8a821e146298c4ba41207e490d8e4b22b605e477a4bab8906197a5bcc44307e51e165bc878523fe23145c54b79a48a1e145bc8c4b17562d8a625cb9f12022e2a5bcd2450f0a2de462585f910f22e2a625cb790a4a46545d5c0151717183c725817903f2482490d858b068a384a5bcc60f173e2de42fc8b8b15592e7e2a085250cd213747f0877d0fc646d490e4b798c1e2de45c5c4db0a8214940fc92091c9605a490e877d0ef61dcc3c3806f0ab20c9c1d184570b16312c90d4b798a4a199458f8aad05d61f3c3bc88cda45248723c2d1ff244249149048e4b02d205e4466922b16961e142a08b7915822d745998ba108ba0bac33084e71de52d2e91f8b2c8f0b2d2c3c28b2116f62abc33084e723251e162a083d908ba458c3c284e7249e2e7a5a5cb1516962a8c5af83d905d619848e748cda3fe49147258169244207e490486650c12406c5c58d7d119a2eac8f88b3b159223d4772921b22062c2a466c4751cb607e49048491064e162c466921a971749148ff9221171647c48ca84db1c9605e4304901b0cca48249278e81167a2ce473c87bf0f7a3a5c6f991f29d033a043e781d71be61e948f989889d0307e41758ac71596481c2dd86170cbe3a0433f82f3151146563328b65154a465458b4b8ba3fe4914725817902d2482423a86092442150490e877d0f021dec3e087730fce1e1c8cf925109b6491c2488559064e0e843eb86891715494680d925116aa2d4426e8ded243e2ba2928c3d9249e3ccc5b7524f8ace19ec5f2865f249b120c709524b8ef213fa924c2eb1c1949160fc8e4b02ee05e490492451c26009489c9248a48b120c9225249a41200d490180df05fe0b82923c5411ccd491633b92070cbd399e196845d09b6399c03752438efa1dcc037524180a2067a91fc1d712f94156173905505c5453e14e914e9e431e34790523d889a0fc291dc53f197d48e622b853f0ab148de2b39230a45f19ec917523585220862919c1e323f948c61c085b2a45f0e042d7522d83ae25c2910c525244122d645a90ec880b11d41ec84db065a117424884050ece1dd2804c66d201201ba727ce4f1cc948ae91585ff0bee2b02915cb790bf22aba914c1691c95489e23a8dfaa44b11d47005223803a00cc1af52218a4e14745b94e5b9cb6487290fc56720f547c68f885f70bf22ac290ec4752185485e90b85bb0b7a294290dc56d0ad6480290cc4df241d485e5ad85c714d51c1e38382f8a42b136c57a520782f205dc0be80930ada15ac71992072401484e14e8304a423139c58a520f92de136c4c2520d802a2012708c5251c21395628f8e54a41737842a98de2972b14745ca5203a4064802904c093005647628ffcf0106b60d1c1aa8539027607c48ff50d38cc2434a3c2c51d0ab21e142804ddb87b2376a903c54d17b948161ec91cea407037c1254f018a7218242c5865d1e010b96049809505c9480601a817923b147fe7d881a1033642dc0bc80cf006936ce2a885571b653ec60498fb0a3fb0a0412551fb85c2329c32f51f9862a0fc28fbce3301ae15328fac56d0cbd47ce2b0861720e64282814d0290ab14636118918c9bb711746ed51f1959217fc5c047e98fd21ab28f7c47909e2128a8f6c1c305c53c2e3078f0aa39f14743e787790f721eac2a08cdb21da05a4328864d0bb63b2c11891cea3d705a428151e98646162a8f3c5411d95479630a8640a3c7149c28e8b7ca3c31acc31585ad05061902586cb0d05e62cf28efc67d0ae6197a8eec81705c1476e29b80ad06ae10aa8ecc2e705c60a2c12551d788ba15628eac51d0a4e2c8a8e9c5c11481474628e89dca39f0bc417251cd864e12a28e5c4a3064e42728e4c52913c9433e33090cea38f19ec32f51c58bea17e44de518b8bea462a8e1c2fb05c139c622786428aab15542a7c2f31bda1ef42a78e70a383149c29489f6a37f149c29489d8a37b19f441e51bb8a6211ec8dcc05700a612a28dbc5410efa1f8c66d91b59cee05a480251b385e638528d8c29d1c2945963049164a35f19e432f4afd8a3a2bf28d6c51d157546ae2fa919893ff147429489fea13b17d484e90fea2c7458c74c919ea35317f43c651a78662438687f90e10f2d46963c1874ca347136c1988490a343015c1b1519f8c2e19bc355519d88ea40f28cdc335206946662af91978d121efc3c8857ea32b13748c9c66905d6434a3eac2eb0fa946462348c44a31f19fc88c518d82d20b928c5c5f91531462633b865ea30f113c31f518584623ee2891d1230f2d460e3cd87bc9dbb15743358edc9ae30a746b8517d8bf2438a8bcc5f90cd2438a8b3c61522cd3be677c8648a2e719f416b51718cee39d281ec665207945be0808642a2db0bc417050f3881243cc2c151018cd644028b3c2970c854596359863ea2b317d48ac515781ce03548ab51638ac2185c2ea516182120aaa5c2c79317e1) (q (ReplayFast.packedGroup 6 0x72401280e1239e2d022a3cb9f12fd038607081c9004a482455d86990a3a434447a847923c62cdc47889871ffa19a4275854f1cca2c1c3df87bd1d2e37cc8f98547174543460e4802511ea2e3a55dd0d108f214e4012813b0952015c55d910503ca07ea55dd0d102762aea868c0e10392009447a90d121c217e4867914f89ba13ac4bf50e1957a2e7c56250d1a1a23ef41758b9f157943465978b9f166d03860e480e1004a428e5a181d713253d1633d865f103b15c440e4ee58c160d247a24df9a3be00d26fbc66d14cd36ee1a184a89b5b015c1b0803303f520f633d883c962311d43df87bd0ef637cc8da84fe94cf157c2fa8b1091f319a46fc48a38a4a299a2a3d07d23be48020e4c8f90392228c2a34ba785d6453a5a5c5f521a123e609d82af0a72038401288f905b92b062fa921a91f311e447c4abb855e038416e4a8799a20f643c787790a0128d6277901891f312a433f88e180ae3d92451c4dd11ea2e7c47c8ac9167617f417588e10b86228a47cc4dd0cd217d486885f511ea2e7c2e18a251147149426e88f5173e19848c98a468e630f648db45479bee23d456081c9146a151c28e8b4a8a8f2b04330854709d6139c49c895712fa259417587d50a821e343e787810fc21e948d691f322ee205c4c0861523e1151e1588ac10cd2198447c868321b61efc3de87c71d2e37cc3c58fe7169615042a386571cee156430d8301035203ec17c88a30e6123e656085c3148a23e40eb8938946b2a1c6d684eb0b86291451a82f312720bac55d851d14cd2aee334866123ce2aea543cee5157615045438ba723552a1e54a8a871b763312772c51d15fa153c5964ba78b862e9a55dc661165a428c55d4ba78cc2299c5228a350a3a3b92588c5c31c0d175e17f8293051e16b20e4c02501c207245a18b9b0cca2ec456885f90a4a0bac3ea878d0f9e1e043f087a523e62ebc8708ba70a82175c8d6921d198a185440b81691622476433e81eb0b5543860be84810cf642c2466c60b085522f638e87368d63120c2b891c68393489407081c9153e075c4a141c981c223d40e48b4903ae26620e4c52501c2198c0e487d50f0223340eb898c83ab120c83e41c98a4a038456b88c1117a2cf44b0854109be46340ea82e305c205a4118921d21c21dfc3bd83310f561e1c0e4918483ab038459e8961231a137c2a088bd118214941788e4b02d2487487087810ef60cc43f387870d6207262ac861b0c3207240ea86da95af17f42fa8ad6a48f14942a0921d1dbe39b2922c541131948fe0be905523da32fa912c0e1244a2cd27b4cf6900dd1cf639e86d0a453170c51a522781fa09cc7464abb95762cb41758e15053a299a912c1d71309486e2e190d0970b198c5c24ac18bfa17d456050d18d063814868520785ba0aba870cb3d21c225825f8cf6917e1481616d8d7ca4070bcc18251ff85b641628f8c3810b5947568ee82d2a2c702b41594e9982d2066a567c4f1203123be8c28e990d61038601288f520da03845678ab711de3954734916323aa19940eb897ea3ab48148e7c1d71321458e0eb89749cab075c4c348ef91de2cda567d1e3156e3ef447782eb15662b3c7348abd080a396c55348ef9cd22cbc72d8e548eeb0a7412b40e18cc600948368ab701c223bc7348541239e075c8ea83d9240a458c175893f12723d5426c8774a3ab14744c18e5b1cce25b28e7c51d03ae24dc4b882eb1cb611d44b184db066240f26bec13b055d23be070802520da2adc47a8e69244235f4477902983ae262a477ce690cc6396c0eb893b12fa259c175833522b2171449340e1a0da23d401291d511de39a42a080e116522ccc72d8e67163903862a08677156e03841ec916320521dd426c8e74a0532a545988e5b1eaa2c5426c845d065e40a2070c9551642137c72d80e091df23d48368025156e2c8c59d855f0d663d344778b169d0b1acc33c8e84a35b150428e82e105ce0bc40b48ecb234f19346fd518d89be1dd2836c53b2329175e2a086650f1a175c3f0906c8d2b13cc34a45d78a8214743c687cf0fc21de43d286b1243a175c178918c8b070c9c2c14afd8a4a2bf28cec525235936fe6df9184a32b182c82251858abe175a858d0b123b1456671790fe971f149428e8b8e96af149428e8b569ff31ee42af8ff8a1c3137c870510f840a1662883c13b03413ef659b82eb1589118e2318fbc8bab443c2ea4f4380d23d0a870d243244d40a681491069cab14945928b19080a2d025c2cb850d7123be22e832f12b2291c274858300e217143abc7970eae0ed2070c51d156e23bc870840501c21dd61ec833500de39543ba81690f56461417350e18a3a45648ca83310b8a467452182eb14453a06783836091df147455b88ef232a1014070cb19154e038452948ef88ea199428e90e122b23a0426f8935124223bc4a9519592ea075c59251599626075c4b150e189b6469a55bd159156d420e3248f35079d3f8633190829deb0cd40378f690b093a0619a90e09bef2ccc625c1d71305240626884d308a215323eac5f90fa9009601288f582fa392a475cdf71cc9238e2748b5e91c3199429290da91a303942384885853a1a7c70a872310f30bc483782568f0b075c49d40e1853a2382012c78501c222143c291ff004a312c4758b9f11e900968ff9221110a07e490487851896392c012802702d2) (ReplayFast.packedGroup 6 0x4ec2528fb10cb644dc6f540a7804e238c56a80a7100a009c3eb88c520320d147c08b8a862f06840ce8131062d3e063048f812411406633d860903e21f5c02b856706be406c1c185b30b5e18ac83e821895ab009c26c880515aa04ec80c4ad5804e238c56a8027100a029c01288c50ad2456c1a292730fa2384a462c4dd11892b5601388e3004e2014053802524023b843e4873b24b215a488e84811e92440c38f919305e618548208ad4a23b488433084ed09ba0bac6db85ff09d625c27fac5bd16353bb628f8521164120f623c883c804f009c40280a7220d360e1a3847d095135fe31185ea9a6f37943214acb8bfe17e45944027804e00923d9c67b0f650c5e0498034804f009c7fa8316910f08c47764317900a029c93981f9062e1f5c31181f117f232b218bc7d1014e201444384f703f249cc30486a70ad2384c2c58345223a2dec1af831506260c5c7ba8cad231a42fc31a924b15960a7452c8a6514e6150492a4acb9b0a360c6bf8d370b260e545b7488783f249cc4438b051c260d14561852506be2b2c1f6831723192dee292852716f5009e013802497f3025c5fc4027a426201405386090ad2162c0fc90030f7e1dc4353927324e23dd46568095051a1854312863511d6109c178835f05c6009c0bb80e9010a042a938c5690b160c9c04b903f062a0fa49388e1295ab493456a8e12a4e705e4098819e9ce311947385271918a005403788c8a4db14942938b20a427484c0125267819a0364155524d826205ec0cf524982f6492290bc481220537960738de4a427201405386090ad2447490582ab019a033c236842707ce48260ce92090341482e14082870bd5482608c8e12a23b15a430486a70c6e40fc6564cc780960212468c0d111a12efe69c91270c81201688e853b0d4600942b48cc7100a0abc0c982e305ce02545df836708e2033c8774bbf8c12438469c48058d4644740128cc70ad214e429a80a705ba07e404282ad0332024c0bb854d21de13dc0328069002a2efc402520189ba485a8c9d2010e3d3a9e0718ea69f1f449c7c7511d804a15a488e82850556033406790ef21c14476012856905c2025414082ab019e0b8c0c982af21de0b72733c0570b15379606a82aa998f1824312911d195920165f3880497f30c5401a4be797f22f9c0ad8cc697f305540b08bf895972ae45658ac31bca399a86dc32107dd029e05390da8e3f139c38f50efa16e440a86dc6090b1607d42b48024a16f498c9264e679cce2ab2820d19324ce3f8c786c2eb24253bb630a85ea9b670a3c10d4d71852618c268fc451070d33d662c8d851a3e1eec6af4c0ba24e190a5dfc4d9099d2c3633090da960b18247c84ad587da32b2467c4f721dd225e2a08ade90db0e3c621471b8a6a1c6a42ac48502451c6e244817b0e3648f428b471b8a6a494c28983f102f638ca053c0a7068e0d5429c809103ea42dc067813b0e36384a3b9c1330e3705e40cd40a7a082029c38d8261004a188c656471b8c1241040288f75004a02c405281ef04ca0d7c80d8bbf20fa4822053d0410c12011404881f5004a3c342b48cad0c4a189c2f792711dda1a8c05382af0262064427b82e30e3644ac709830f01ba21b442a88971e9635c238dc3451e0e42dc33f90e0814f3bb401290bf208232b42b48f0d00a20244156871b06be029c8a58cf52256011427b830f05ba024492e819b02ee03a4467920a8e3742fc1189041004a32b430a8f0d064e01141898345062e3c1c85b819b231a199c06882df0a9a13dc18790ef0e36496438f82f31b651c7e57584dd15e91c6e905871b0e3e28c47b98a408e3f1f843f187710f82400c936471b813201146058ad50e36492c2de85c716351c6e175829d04aa1c7c38d87c10ee637cc80186ad1ee62c140378b0c95ab379456a85bd155134e63248d390c8149c67869270977f190c23880e7088a16b45df8218a4e3192477c8ef699eb0b74931867f19ea384a937c5ff04b549b6539806f14d92b5656a85c70b7628a256acad50b7e28b2935c13100693c360288f0ca4d312f4258865e89db13b44714de58a822b2a6dacde51b6a1aa46f14d39889211c260dc44708e1302e60d8d390452302a60dc225044e306a933c01510a94996148821aa4331374275896491d719a447547f58cd21fd2907c64d0921238e90c88e3241d10162fb84049aeb30ac6ba82231a9105d60ba8198a4c719fc3d94a378a8228da467c855119616f446752618a7237ac01a81330949492e910924aa4bf14fc6dc525d981e15340e08310a1bf02c486f5215a42a2c1292cd211163e136c59a521189ba4842925d25924951d260308748a4b7054481352598a822cf292bc11b0cbd491e9238d33044e304a92ace6714d93efe29d8fbea4a714d42885251a0da411429a83eea49f081415d524b96562cf459a8e67163d22d62a088b4a49312242895247844a08a4601522585e6491a90dcedf0a0136e66dc9176a4130b9c17081771e0548061798f2e89db13b427084e5126913b655184ed127147c626e8b5d09da260a8acc33122b1479e23a851f12fd473e33d85aaa36b3fa417051ad89a63e742665193802a21b28c6c17d0a2d438606980d105fd434609d9206969b19a45604abb8cfa16aa4bfd24b0f9d23d619785c522a123c619a83311699072629c84a481c30bac14e91b2804b))))) (q (q (q (ReplayFast.packedGroup 6 0x13c41b1445b82e2374437d8c470c021acc31f86230c9207040e181bd1a3234bc85c8d5501ee068c6d8815b0226022c13d82b508b63ae237dc6010d66387c32441718c021acc3248e1f0c021acc31f86250c92188c18786fb18820e8461981712089141681f835c82e303ec2e6849b0a0a42e461f8c07085e1f6427c85350a66141c5ff81a500ae3aec1af8bcb060e062c1ef875d02e11f662a68c0f038206f46178bf50fb22ffa37dc6010d6618fc31286490c461fc41d780f30d4e126c85c8d53044e1bec2a68c0f034607046d78c231a251bee07984f90a6a14cc2838e4d1a5a069402b8ebb195600e40c581710df61b240398161027e33aa282c4130a0a4b2a18bc67718a614fc0348065002a150426b8481119100ae23c91c680430084048802d003200ac28d930d0a520c5c28e8844a61b024404990c9261a0664420c5290a4a2102987c34f18b9235e293851d11ad4c368648021012200b40148019005604fc29a8316a617024404a8f468bab0f642fb85d509f9464e3519192999b089c1148ccca613184c7075307873a1fc2982c097012a3dc2981cecf06dd160e23986510b064b62307c60f0b154c063069044a5ff17dc297878ca5fb14a44ed52fb8a4a281a500c5290a4a28028e8c52923a14be611f82e0a5ef00d40c182e2a5eb15a401882431fe23dd4173844f03060fba979c095012e3dd2978c2af00a6443a977c2ef0a521e32702ce050b012ad655a83728ed71dac94c52ed8d8a01ca975c76b00f13f5620c8fd4a5d303dc9214d9d9b3a2d624c0c4eb13011c1e13d82b50e0e0842887c243049207ea339c673221d362e2c5805703e2197c783848900691f8e3f18c4d0c8134266a48d09056a362a285c3210a160fda973c23f05cd4b9629b835509454b8e9318034a5c30fa464851ed837a47b296fc48121b545de2a09176807f063401f80ef013a17fc24e52ab8a724aaa821c04f2085402626e9008a5bb01542514d7f8ade35fa96dc411009a410a96cc5390951317623c8c5ca5af188c7e551a79b0e164c69d4ddf84f6084264cc43f19310cee01e830b07fe0cec07680769b9b15046f98779234e1aaa6e5c5370955356619782b69aaf1994296878c9aa335446ab8dcb0b2a377a6a8cdcd1aa2163c6ac4dcd8b2616446e652d5803e020a649c2231925345e114807a9a0f345c0b3815b1a0d4b4e1118d4ca5a3087c10d82c91cf54b3e01c809c950f148454352cd82260512965c44d22490c6618c8360a59309ec3ac52c7807201d28fcc44323f14b1604d89429983006c9624bef8062006c302860306c12f6e6608bef17b54b1601883608db31d0c36c52c3922a075c4f04e1b8382386a960c1e70512086295fc1171dc6054a95ecc7f0092034c71152919fb60dbc8d2c00d00263a4a847c5f90c412ad68d286209567180c948487187d23f5a3f1c291043d1a56217846089cb19dc34a43b3956a19ec55a8a2310e22a141d98ab90b86171c5598aa10ace1f5c1a78327155e24dc2728525195e1efc3b88753892211cc32f43b3956a288c43883b31566171495e43b39eaa136449b8a930d66288c54285670fae18240fc8327257e2a84038908f0c82192430a862b08ae31fc33882f30d5a16bc3f183690ea60eca847ce870b5e0c4c84752bf8c121f5c2b38f550d660f0c1dc86491d0e16ba55aca23156a16f42df8ab9257b396c550487190e23a1455c487190e221d451185bd0b862ad455992bb8ace43ba95cc571070616ba95bc53520894ad609d903aa56713ac26e8938a56314dc21552af8cfa4ab62b785aaa55737ac25152a98f3e1f92953c48509a54a9602b8bf89ff3198c7fc52a380ca0b8c08e8034a54316542c88d98982309bc6084b8d976217ec5c6529f848e08ec012529d81fa118294dc19103093c4602d8f108ddf041c03181c30ddd4a6621b830d06d93e861d383ff1f414a5e08e87cc825700ec0955295836a052a949c1030886104405a801f07dd33060b0815b19814a462b485ea909314c4424528f81ea01da946c6cb00e933262b78ff097f701945fd816102b63322945d28105b14a2633b88bea50f149c3c6528587ae17a2941c5e507e14a0617888f8a4ff18543fa527d869e456a93dc541162149e603380650cb20b5a93bc4f3057d49d62fa879120c149c633e82d8a4ab0bc47f64ff18c0e3fc2926c457079d492e304834f21ed34561398d149a17111c685420782aa081a924c535249935fe3008d7e9f7f02c47df518d8a6a46328c2c5f523093b9629b8ee493ff14944ff50ff8bea43fa432c1c310c933a63028ce899bb03bc66e50538a6a49227e4c53120a507fe33781fe9d73017475c442583523f22211c4250d4a108a75ac5951d6a005a103c1a7040d490e1d1803d00e9353638486cb00e60014106464f82b635341cb8e370f860044001864ea353198c8d4505d8ab2417435752158a421ae2909c04701051b0e3618688a41315047365193812602440ce51378126025c28b486d8b6230e44368c5899df053c6774d1f829e134c68f84d0a23b053c16b5041858a197a80cc6290b653e062b583470b153bb67768b230a562cb25f7c16102aa2fba5d5c5a30cbd2e2e33e85ae8e3f1c7c90a402783ea009a56ac5390ee600d2462c03502f20b8a402c67f1755029e9218e94804f201401384d915aa1f5c02b80a703e2) (ReplayFast.packedGroup 6 0x154c79353319d6631a2997c107265b31cc995c3c1262d4ca62c88c78a64f003c1065325820e3cda991c063020a03a2990c1a904e21d6213bc08d04ee3b42796c26f04ea319c7968c64a63f31a41638c62a0ff3c1c83f531d98d20b1c62f531b81fa0e2c3b68694a63312dc63a53178aae31d2025c38b18da012c1c48084a62b164c63c41e983d212e40838c752627155c63952cb81ee01da913c5e50c613ad61638c688a1711342854dd5a58233e61608c688ddf02346ea42a1820e0a841c48f36854303e463c827d087e165491e92270f5e18842e68727020e018c14b9291054a068c17a8c6b0dde0a8463b8eb5088e0c348448cf918e148f61128c78a44f165421f8ecf1dae0dbc0098016a3f310348fc4cf998ce319413a81df0b2a083476b872718f233e467dc7df18d533e621f8cf918ee172e07c85ca99f3110c67c81a519f6318428683f29d971f447c14cf98b260894046843f01f24b2a5d9c40d18d91e8e16f8c650e061c3439a86210b9a174c638850d1c89172605d8591044a1c0c38687350b9217342e98c71247a3912377c4410b97151498842a18b2208943e8826f00be0774005800503be3194145824b049a0b7c1508c610e4e1b2403b8bbd0b9631dc22081b12595172e14586ef18e610d40d292268b930bc42c882250fa209bc7bb843f086a110421d8c6f18e631dc63881c30b92077c632828b0dde2ef49898f870421172618d8c770b221854112826f03fa2ecc67c820d0e1a3b5c3d187270b96172415286690bfa0bac765851b26262ef41df8e19096612fc8e78c75094a15bc8f853138e1a3ab43d186c50b96345c0b388f8a623164411292cb261b02340458c6505be3182968c5cd0c414b2e137805f1d261b8c74681dd03be1e0c1268c650c420b7c2e691d8992716446b58c92a47b06940d5923ca53b112c0348591044a09bc8448c650e061c3475687350d8a18842e690f5081a31b47e68f1d177948f663b850d18c1423e62f8f27898e31da3f5c7eb18d135ae000800b1ad53c7e047842f1e4d345662f815f1e3d33ee0d381a518be318415992968f4331e4151c27301fa10c4030839525961e8468a822518d2318c7598c6b03520a8c83c8307001a0c3437286db18e21cd42a983f919f631dc2e6923c85474b2c3d08d1518d208946318eb318d606a407e82730546093421880610e9a3b3c3c18ed119f602342e6881718c91e863d0822518d2318c759830318d51e86965858f072a09cc07e843100c22ecc15082eb25a20dbc3a68ecf0f421e0c3b685c90b9633ec847929d0a4e46a43e787e10f4a3f9c76882f50a8a39da968c27301fa4b2c15082eb0b1e0e542188061001a0dcc3a68ecf0f421e0c3b68ed10b96423c94e82f50a8a149c70452cb8b1e0e5421887271d9e0dca923c4b718ea0e6463c5219834a32ec63051ff898e44ee3548c76a1831654184843f06e9238e47184e72431419e48784dd1231416e157901980a604fa803c93d1c5317fc4ba4dfb8bf624da6d7c4dd165d12e625c84af0cbd362e25f84c51cf535d654a84dd153d132e265865e9aa70544697c67f09a134b629d842099cf42546734cf19a5a33c41ff8c729a5b10041fd8c709a33056c0a44d13861241e2675c37f2031333600f83869957015c1b24c9d81da430234ac3fb0d29324e13e82271e4d323626e8a50987f06ec0914bff8cea188c9564bf580220db25e9cc4d258235fa5e2c2e703760b825e1cbd317ea2f141128bc297eb089c1148c8c97a732746498bd296af491c6ba48c996ae1fc2283c65f0bc60b9a0b8c171088e141c8f6854c8a0f1acc0b886010cee47fc22386a70a0e14cc464847097b311d480384fc9797149429489a496af075c0e7899e8fe3247c0e989028fb315347a480e88ebb44ec3ae8beb0446334a3aecccd044a2f6237dc10724251aae359868b8cee13c434744ad8bfe096222dcb270136278218bc6012416189c32041718d6605c471441898bf62a820b8c60108b63e4426c81710d6618fc31186151df214fc33b84f1095a12dc3488317181e4b4434586fb0c021acc31f86230c2a2d5c3ae896b12ce19bc23a86ab0fc21dc43bd84931bf60624836890a8ebb180435981cf03ae383c4eb46fb92ca073c83689e88d171a2c3ec89648d174884345875d066a1bec4b1475d96c22d3c5b3866f0d561f843f3877b0f16419c74a46fb866a075c589468b8d161bec3ae86aa862f1f442a586010d6619dc31f86251df20c5c07487f123fe232687082e2908b0bac17689b48fe31804283904488b71804359863f0c920c9c26c81710c46185429f845b0cee3b6460781c109e242e4345875d0d561bec3ecc1d716291d76337867105b22bc237dc7e10ee201bc0eb8b168d1725ac4b289670cde1aac82d806e88b71804822875d0c020c5c24d853306ba19dc2b48d8a82e347b40b8430f837a0b8a0b8c6b30c0218fc22d81710c920c3c345875d0c4a3be418b84f101d2040433b87d88d171acc22d81710df62f3c1c98dc5072231521c9c397071630ea187c30f020a020c025839307320e3c1ca8dc287270e4c6e2838d1bc10e4e1c583931b8d116e25984c50d1d05c60b883170c021acc31f86251df2192437d830f188e1fc422d8d9909e21d7407481010d161f6602b87d90ad2362c76c47d986ba0d8c18a8bdf0a991d7600c802d25e6)) (q (ReplayFast.packedGroup 6 0x318c6338f35177a42fc2c685a50f6e31ba7abc1b302b61bd47ab80fb0227044c03a46f58366017407d8001000e000c0a186f51d7e42e43a7858d0f6e31bc2d28c7b217b10d413f8ed0a12b088c9474f8b98da31bc184843100c2025c1c480fb01ca11347c58c7b249a018c08293231e463ca41428c6318ca31ac2ca81a9260609da7c5c44d08ae03941439323079d3c7e22980e5050e1f449914edb8526039417f4ecd850e3b6a722c0f302ce01d2611c4b318ea155c40cd32518e51c4e072826b04e64c8c633448f9d36191a072c48f177a03941c48c22891f03943898c7302270ebc63c40e58e2631cc072843318ee20646378113096631d2089c713262503963898c731e3e1c4c63980fb01ca42f40898c630e2631cc07d827b268508260ae8c748347089c63c40e58b1a2064637871318e6068c5de932b103231bc07280d125aa0e1a0d1c58d103231bc3898c730226318c02f81a301ca08242478387209e0c4c638808f212a1b6a104c11318c609ec104820318d64d647228ecc891f16340898c63244e31d42478c79044e4d540008f8aa44f2064637811318c6068c07280e3077231e4636822725da00f463d8f11011a023c632922718e120663898c73103242f662f81c126993d6e1c483c718f23d6c63648198e2631cc40c8f1f98d6070c9a648198e2631cc21880fb0226318c13d931526851c4e40c8c670e263cd45de481998f21c4c5de811318c6068c112826f01f23c7c1c483bf078a31bc636859306124a447b188189e3f1c4c5de8c2381a23cda389cc7901e61c4c0898c63044e068c6118c6f0b260e74948827b18d64d6485e8e459d4201ea611c11318c6089c6118c770e26068c7228c71011e3c7c247935918d6344476b935b0976317a9adc27b056a082c0078ed4a6b306fc9a9c15b18bd3c7e7228c71011e044c6318227184631dc38981a31e3e31ec9aa8c7526a63b1c6368e1d26af19ec257859b0cbd4d4e0898c6300be068c3629353214d4d560898c63044e308c63b83b100f61b1436486eb1a2242f46354e458226318c1138713034639141c483bd076e31b401e92ed18f63e2c9a9c26f02813e2e247811318c6017c0d18e8b011631840dc81bb1f154bb6113827d1925391618d811318c6089c61180e5209e38ec2c6935318da00f41d480770d8a3ab43818c6525da39140c09056a5db15bc2f285aa8e27044c6318227017a308c63b843918e21c4c1c483a926a91c4e9768c7b017a308c63b843d18de1c4c362843918e201ec03b848f007a0ef49aacc6d26a710344684c238226318c0d181c10386317c6118c6aa5db02f4064811318c6068c22081c518ee07040e18f8b9a2a31aa40cc0c90226318c2c9843d042231dc0e081c318be0ad463547139d5a1bdc37580c90226318c389858d0e060834632800f10321f0c62f4819834603940dc81c118c231dc21c8c71063617947c583f68e271bac38980bd0226318c0d192ed18d6206463b81c11846317a976c1bf0376317c37487c2903302f4064811318c6068c072853f087231c4827831b077a34540dc90571032173463281df047142f60d181bf037642f462f42a584e60a92766c1bf03763b3462f529d99f231aa896c15b177942f637481448227044c62f80e318d20b1c63f4113a17a2ef40ad8112a17b03447ae411398f2038c6348c7f058e0b040898c5e8dbf06fc0e184ce8d9b3a840a2448f82ce31d20e2c43f088231bc2598c7682272ef40798c6b0346038c06e80d7022631ec3668c6903c231fc85c86df05920ac42c6859d18de197c1ce81c518ee06f463086e91d9242f437a8e3718da1d3c365907f00ea122400387b706de31cc21b848e9eaf1b143758d189d9b3b2463046cd977a03cc63581a301c6319c1388303045231fc1588ecd0d99044e5de80f318d6044c63081bd22751b7e07185a52159071607981a3073a10f43a4864f04fe09c46398c7b028318e463341139eae2ef40898c6f087e078436f4113828205a40e28d8b02263d5c5de86df086a10ec6398c710346038c06e8bbd18fe0ac485e8c6d00ae38745fc859f24c51b7e089808b0346038c36f4f5784fe09cc6358f5718cd3dde15882189eaf0bf47434f1f80b609f42c88e930eb2001497645c980d21f44074908904d60a3c1428c6518c6319c04681df1eae083407a912d0e1a172439a83af1eee31cc2e9929d18e103de13e822708a211142258c7718e631c41d780f70a8a3c7a9a8ce23177937563e8934f18d64d446ea8c64a69f09c413f934ea6a309b413c934f98ce31ec08484491e45083e1ce82270b26083a9a6c55318ed4d2e63482c71d0d4d2689d8c7aa68f1aa463d4e19877e4b5470c53458d5231aa9a0cf3518cd421e1c483a9070e0c4c6364f578fa2164c2c88c6f1eae31ea07ecc7b086a03f42c6826b070247fc62f805d03664d0c63182890b3e319485787830c42174c3548c7118ee421c2599340a68706cc02e82b51a423b4476a8ed7001e084a690c00900163482782c58d07120e0463780611e094d0681d8c751eaa238a8f8cc7b087e110421d8c6f18ee31c42598c751afe12cc1c090f523023d5430c91f116e2136c5d0533f834e06a499ecc5f059a31aa99dc10918e610c42198f2718dd4ce60ad933782a6317a99ac28f005e4cd432f92630cf6088299ac02f051e167467c8220a667) (ReplayFast.packedGroup 6 0x44e0028c7300621c2c1c380230052039408981091d9a3ca48f8400580621c2c1c3858d002e0f7c07d873318ee12cc63a8c23177a33cc0a3815f075a319c3798e370e5e3a6c3658c6300ea00141094cf38e6631dc2598c75002e051c71b815f075a1b2c42a473381f600c438583870b1a121400b8c5f07be04340da84331daa348438bc5a718c51c2e00b83890e1638dc3658733177a1c5c631872f18ce21540af83b9023f047c636485581f2345c63c47cb877a0edc0af8c791d8e31b2397c02f01ca044c141872e8e2f1ccc5de870b1c6e1b2c3798e9b07120f7c394871718ce02f40894733877e4cb238bc38907be068c38b80768e53088c84a8717800a082a385c01718be069c38541b1836231ea0a3c01718be0434259815f028d1c2e00b8c5f021a052a323c5a50c850f061138d6b1d4508261e082088227005c62f805d07be04340188113050e0a0c142828118f6318c6358c65036602343948ed101f631cc38583bd18f216443238e9b077e1bcc5de815f1f6d1c2e1c3858d222a1bc637886468227005c62f83df021a008c01480e501d21f2c99180eb18e62ef40ad81a702863ae471b80010d96044a11bc08d002e317c1ef810d005200bc07281b3046e319c3858c6305060ba49918bbd02b61c5c75c872fa44e31ec2d2821a8e2f0a0c0178f768e170ba400b8c5f056a077c11b8c670366023402e83df021a00a439487171da208e430c8c7b050e3c7c5de870998f2056c9aa870a85d311442299348846f0b3c6308121005e08dc63185a705d2005c62f810d222a0be637987331f9d08de00b8c5f03660f7c08681df056a1ca438b872f046e0be414e8e8f0e1238dc88a47299d7e052a265c451089631dc27d8c70859f05a41674461821a00bc76a82e985620872167c01710a9047e7e68c78802f0f7c0868031023a047c630808b002e0b3c1748c7b050e0a446338c6301f2017c2308c6f098e31dc2658c7119e610e47554461802e0ba463d829118c611841468c6503be0f7c00d80d3050e319c394931504191ca6111935088c3005c1748c7b0522318c02f811d18c20a3463281df050e319c07c82cf01ce022c1ef810d00621c1476b87150df23b4411c8173086e173439442e9802e1184633811d050a0a04174472989f20fdc6384461823e00bc2308c630e5231bc2d3814f04391ca62308c6301f21ca45de876118d20474630811f07be00bc16392d504391d861148c788e53005c0698f9288c348f423046e3876231d2283d2ed18f11186981805f01f20b3c08e8c6101160f7c371872919f603e49888c78859f04740d28c60842303940d8c5c918f1005e1678c6f042231ec00b84411e4d005e08e8c61034a1d84631821118f64ca43b08c6300be0474630808b07be00a401180e5002e03a407586e30f06032c37e81b118e2084463d810d006205cc27c92d107ed0b3e1088c7b243200a401180e5002e03a4075876118c60474630808b07be165421f81a51fb63a4c00983748363084463d843b0052008c072801701d203ac3b08c6300be0474630808b07be04341678c6f1c9206c463b42cf842231ec3b08c630b2a491a108c11d023e084428380e5200a31ac16782fe84234864014802301ca005c07480eb200a31ac3b08c63023e04741ef80311ae216347da8c6f18f2491c638905707e20fe42368cc318e60ac4218839508c23c641085247a43200a401180e5002e03a4075876118c6047463083df021a10dc9ac8c77034a491c948535980be022c0d852198052005c3b08f9598c62eae9aa8c788f6f0b0c6344017823a1edc00b82e6836306c406586fd19e51ede06a900518d61d84631811d023e03ec9898c73088e110c28c87b718c203ec639844318e2111c63b84fb088a31ec2d68c6301f631cc2228c6f0b2a29c23dbc1a3177a3e546344017a00a31ac00b8c690586486200bc42d0ec2318c02f811d18c2022c1ef801b01961b8c76886fd1d361e0c7678bab18f64d6c225844318de31cc2ca87b70026005c91e8c6725a200bc12e824a8f6f10b406a836f0f6e4d629adc11d18c2022c1ef842d0ec2318c02f80cb0dfa2eac63d8ed11d9e0354086801b18e233cc63b8451088e31bc6398595061a3c541b79359977a0e240414bab821a11542278bab18ed4d560728225044e319c9918bbca0af0fdc1f885330a25132e82b84caa627008c01480e501d603ec074844918e54c0e08e8441087e31dc7248c6ea00b047480247619d6a1d822d3c59f0b4e197a96ac5e318f610fc2c6808b18f20e7490c86baa51f00bc10d4761805e08621efc3df04d600bc3b08218975733cc638476187be1d8463d827f2539012e1cb804b17791d8613583df005e121410d85e38b3a2eaa1efc26b004600a401780e518c609bc13a8c6718ca0f7c2f18f250495178e631827518ca09ec63582df006200a4011801b04fa31ec01785e30ec231dc2428e570992048a3b0cc6300463cb437fc55318e50f7e631827d18f6113c638845318de0c3422a8c7704ea31941378c6704f631ac064810d05be318427d8cf30dfe1d841ef85cd17753cb613e8c7b01ca1124796524d858609ac2be5057889e178482b47eb836a06c40db8c5f18c21fac63540f78b2203da913c435087e10ec6398c6f18e2025c3e5427783661b2402e80fb04ee31943628745001200443ac827b04e2))) (q (q (ReplayFast.packedGroup 6 0x318c08982b1177a005c063842d01ca153405d84f90dd2318420f8d1882272ef400b8c7e81771fcc638843718de16946c5821a80bb1eec5f182b1198631aa011c6e918c2031c60784f9083e1f0a00bc2910526318c5f18c6a800b001463782cf18c2005c21e843718ee1fcc6384017859e318400b8c5f07be0434011802901ca044c63b80bb028e31ec283845501d201746398f3f020e319c5de815b07b9017605d814718f6141c0898c7704120884631800518de005c62f805d07be043400d81a70c9e3af47688bbd02ba3b3c3974147822631dc05d8209059e31840028c6f002e317c00d8023028e319c79f8c730c9e391c5de4147800a31bc1108c630b2a044c63b80bb0412005c62f83df247a069c11b40bb8442318c0028c6f002e317c1ef846101761b8c63d8595268631ac142828b18ce319491e87a10e0631cc386874f215243046388e1718d902ee073822118c6044c63b800518de005c62f810d017603ec07c8c7318ce051c1438281029631ec63286f30b2a123a371c22118c6005c62f83df021a0a4c1468c6b18ca06cc15a8f3088c30884631811318ee0b3c630801718be0f7c086850d18e2023c23086e318f60a4c63581b31e351b8e23082cf18c2044c63b850d18e213e41108c63000a31bc00b8c5f07be16549a190ab18d6174c1458c6488c3039c0898c77002e317c08680bb01f603e46398c67028e0a1c140814b18f63194376875b0dc5088611084610512319404683df0506319c07c801718be01741478c6b03663b4475f810d00361f0c5de8f0501091186110828918ca02341ef828318ce03e400b8c5f051e31ac0d984608dc70b3c630800518de13e428687db18e108860898c77059e3184090801718be0f7c086802f04121b8c63d85e30a0e08841588ed503664cd463546e38dc60014637801718be043401786f1177a0e5c947858d06e61d2c71b82190562445494e46f1800a31bc63c8f350546319a371c11318ee082400b8c5f004600a40728c73088e03a40d38107177a056c0898c77059e31840028c6f002e317c1ef810d1d7a1d24047839118e231b42868e168413008c01480e501d603ec074844718e5044e01786e318c61bc41478f770dc6318c378828f002e317c0da82cf18c20f7c08681131daa02341044113805e044a378c6e318c600bc378870b01f2319c14181138226163410d470b98d6043400b8c5f0de206d41ef8ed50a0e4d1a378c6e318c60ac400b80050a7e0b3c6308121005e2f5c10e46e3802e317c37182b50e6631aa371c6e318ce0014637870b18f61654378801718be06d41ef810d0226348476a47338dc6319c0028c6f0e1631ec2ca86f101ca3e1a378c01718be0434140828518ca31ac15a86f125291c2e3858507859e3184018808d011e31942838c708e171b8c63382872626005c62f81b507be043476a82b1056a3b6c63546e3802e317c0da800518de01741ef810d003603e43718bbd0e163af4372815d0e9e1cbe63a8f5b01091c2e046870b18c91c5e2ca923d046d1c2e1678c61002e317c08682df18d60ad417c92948dc703e400b8c5f036a001463783df04461b3698a82368a0f113c2f2818307ed08de7ed91a506e9044e0028c6f002e317c08680230052039407580fb01d231cc223844318ee33fc63840bd8cba048a002c01718be069c00b8c5f000a08dc63182b518d6141c5de80bd0226163415883df01ca0bfc142828b18ce319407c82230ddd08de00282b1005e3ba4960821918ce319414780f9046e31aa283c1130702006c04240bd8a0e02f4635450782260014158801718be0ad463185a5258247c205ec0bd177a10b408980230052039428380e921120a4c8f84507a65e041c6118c73086631da05ec113002e00c400d8023005200bc28380bd02be071463d85a10b36395a283c42d000a0ac4014802f01ca141c0698c790452089c6338f2318c5141e10c8506817b1b3405e80c70226163400b8c5f07be043403d81451c6e353463185a518f631e40e286e28d9b031c00b8c5f021a1b320a3c01718be008c01480e50e2d044e00b8c5f021a00c40898387042631cc1de83bf177a057c0a380c7017a051475087ca828f00c40898387042631cc1df8bbd076e31b401e83bd002e057c63c838918be0434011802901ca1c2c63b81b5028a051c71b80eb01ea1b2c0748c6700f20a0c1138c628e17084c6398113000a005c62f8023005203943858c670e2f3e140848c6b1e460ad4631470b8062044c1c3821318e60efc5de801718be03e40d381468a0f068c63142138aa631dc2599316828f00c408983870712005c62f83df021a051c0a28ebd1c6e000494641478062044c1c38389090a0014158801718be0f7c0af83b918da31e401e814718c60ad41138c6b1e220234091820985be31920a3c02f0439044e00282b1002e317c1ef810d003600bc07380d5085a1144225844508a6088463b8c7118e631ec63181b5011e03ec75e8113010644b2089cc5f071208242838bbc800b00142288c77002e317c21681b5088a31cc07d810d07be112c638808f1da9001600d870b000a31cc0898fdf1779044e0898c6700621c2c2428387002e317c0868147096631dc0da814b1c6e056c07c858d07be4b4c38b41478226319c07c80310e16121471d801718ea13440af81471c6e1b2c63c83b11a2d) (ReplayFast.packedGroup 6 0x1e01181dd18c609bc0258bbd044603e464c8c7b18f20a342c98c650e061c34756874f0d8a0dc4003909484430874639802303ba318c137804b177a088c07c8c5f0442163411b8c7b18f2084c21e8016846f008c0ee8c6304de03e411b422180460774631826f01f2088463d8237887e1c5a110cc5f043a31cc01181dd18c6012c5de822318f2164c1ce881b182238d400bc01718ed087601181dd18c609bc0258bbd044603e41cb8431262a1ad20eec1dd051e0a2417041dd80ce03940ee8c731d8631c4110821d18dd08860ee8c7300ce03942228220843b0774639806701ca087463b844704431f44074421d83ba31cc0338c790046012c5de80e50fa203a42248c7b0b1e09cc3f58e3c83bb019c07287d101d242b463c802308ae0a5c0ee864718dd077601182a3046e31ea011cc67004631e207bcc6b056a4cda05dc2812281008e011858d043a008c3e880e50b22164c63d8c6f050e3d0a011c04b177a008c0338c63044e019462f804b0fde2ef2011c7d100962ef400280e5004602ec1138c6318d23c8c74381e105923acc21680f320fe31b407b8c6f04123f1207bcc6b18f6114489d40bb804631ec3e8804b177a03940ee822118c616b413e80f71e5203a463280bb050a02343818c6b1dae3ab436282a100f647fc62f815f03660ad40e283c08543012c5de83b118ea12cc0e28d1118ed08860ee87d101ca3c8c216838518de0a846398443088e37546388c771d0e012c5de808f073a088407986ba8543012c5de839d0fa2001474381e10cfa41fc63682cf007a1d3c36792ca83bb077410e42799cf6086a0eec02318f61f440258bbd01ca09f407b8f2901d2319405d82850e0631ac75686c503ba31bc21f821283bb012c5de908700962ef403d8077007a47fc636815f06260ee41c340f784fa012c5de842d03ba084c07b8c6e84270e7435a41dd809602ea011c7d100962ef40728023050e31cc07480fb085a114c227845518de31c463b8f15011e1d347678e9b042642e40ee8c62843b42e4631421381ca1f440118c7300962ef42278c7108a631bc78a874f0d9e1d3474d8ecf011e115463b842d075e03ec14381dd18c6168c109934b26a601d2109c04b177a001401e820f98da07a60f0907e83bb012c5de80e51a22083c7c38c6a80970874025831d18cd012e10e82130b1a07a463781dd18f631e43e8806301ca012c6398449010203a46368291051a0e3c1848c6318ca08947b18702809708740ee8c7b0fa2018c072804b052209e210ec2130b1a07a463781dd18f631e43e88063000a04140838c6718e610c41ca821d18c6168c02481e1006a178c83f8307064231b41b78c711d9e4c6a10ec1e918de31e40838c73072a10c40828c6701d6035406982130b1a1f449aa826f0541084e0f48c6f18f21f441098c630b26087406980d501d60414083935518ce31cc1378431072a0a861ef917f2521087610981dd18f61f4403180e500960a84633404b98c607a40ee8c7b18f21f4403180e5044a08740748449009631ca10ecc79044a07a4637859303ba31ec146829318ca31ac10e8702863b077463d87d100c60394150c023050e31cc13cc23701d1084e0ee8c7b052242b20f4c1e9020e084c63941e983ba31ec78f8c6708a631e43e8806301ca03a41358291051a0a4c6318c6518d608940ef81e90b1a083410eced70e4e1f7a0f4c1dd18f60a4c63581a9051a31940468f1f18ce31e41488c63044a017c13580f9043a31cc3ef87270e4a3b5c3ac8e8f08660ad484741dd98f207742c78c6f0b22318c2c6827901a607a410d427998f207742c6858f18de0874639859118c64cac0419077199908760838e1883bb087463981dd18de09e463182a1268109e6230881b063a0774637843f18f20874639808118da0e3c184836f0e9e041c03087d101ca42fc6328279187a4cfc37280f9083e319a230c1dd0c2a1f4403180050b5a01240f080350ae216ca20fc4671e450c7640c821d83ba31bc63c82a318ce387c2ab8c7503ba31bc63c82a318ce0e5407d83c718da0b3c2a98ecf18ee1db47c5869518e107760ee845118ee111437f41dd98f21f44031800503ba3cd4633822518c601240f08035063a0c7c2d3865f0cfe08720eec7d101ca0774631841f18ce0414791441fa2ce041c78e41dd83ba31dc9a2844118f21f4407285cb18ce0a1499141dd8fa21c4c0ee80c70352069463587a318c1077663c87d10e26107c63380f903ba1f7c6359311086a31cc1df8c2283bb017c3e88063000a1c9c3928ed71fb2083463881dd0636012401a441f8fa21c4c03180e5020a3ca463287030e0a1c540ef82390b9a18642e986ef18e203ec87a8c7308d2308a1efc5530aae4c6463b42cf88620e2c7ac423788aa4d32025cc6f18c609bc07d842d0f4231ec22a8c77009606ac98a9290844306d40db933c8293039422881490506052c8864149896631d41d68c67098e362c62f815f10aa1b14375821d04360ac41478149036631aa104c15b2639052e626810918e6051e63482b1058e0b0462f8f5718d50506111826f01f2001407286c91dae01ec394815f0562054a089cc5f0366345205dc0f3177901760d590a6804704247664017977a005c0118140802f1f440728017050e3c22011c06700d2318c6378be3086e31ac63887f30045005e5de8c6700ba)) (q (ReplayFast.packedGroup 6 0x3462f804b177a056c0118001261a003462f8007034e03ac0258bbd00b6450a011c00701aa034c0668baa8003003462f800701d6012c5de8c6b0366056c000802318c500060008013800e034c63f400580962ef401e800701d6012c5de800501ca4ce4039400198d6001c06780050026318c07b808d011e319463881e700024a94636400181ee002400082b1001a317c0d9800701d6012c5de80fd18ce042463983a302b642ec03a40fd81ee0024158800d18be06cc0258bbd02b60be40a140f78562003462f81b3000e03ac0258bbd00b61d64362811301ee03f408f8c668227001c075804b177a016c6398109084a319a07ec007019e03340028c69059207a207bc04b028e2ef2011c1a30ba1004e00681fd0621003600380eb00962ef402d800501ca00340848c7301ee1d1401180132672059c1048c6918ea318c16184bb18d631bc0d4827b072e30a2011c00726760032009c02318c6012c5de81a30046318c07e82b101ee3ab4003800d021231cc075804b177a016c00987f71d1e1b2463287b718d606a46ef827b217a16343ac8c7b224e10bc2f28c7081fb0034003804b177a044c631814b0cf603f2089c007001a044c6378109266631ca089c0f70e8a001c006810918e6012c5de839708624c541b940fd81ee1d14003800d021231cc069804b177a052c2c69121098631bc99d909281ef001c006804b177a03dc631814b0cf603f463a84b11cf63ba407b931e81fb001c0258bbd001a03dc631814b0cf61b140848c7301d6033c066800502ce490c10740f78d8a012c5de81a30027001c006810918e603ac0258bbd002631d425d84b718de31dc21881ab01ee09ec634924d18d5004e1d6816700f500360068c6f098e31dc25d855118e90036633802318c609bc0258bbd044603f436287451d5a003498a820d00260dc2006c0fd0d8a319c0118c6304de012c5de839b18ea4c5425b800d18ed03f600280e502a6012c5de8c670046318c111800701d6033c06680050cfe03f463b84c1096e31d41cd8077007a38b483f8c6c81fb09bc0258bbd044610f40d580f7800e03ac3664023800a039475a8152801b10f43a2800701d6012c5de805b06ea0034007c1ab0eb1001e0038c6f001e008c22887eb18ed008e07b8c6b001e084c0038c6f00d2012c5de802303ba318c11180e501fa317c0d681b518c231dc0498f83036103f60898c73000e4ccc63740f7801e001c1088c6e801f044c6398213000e31bc034802303ba318c137804b177a088c07c800501ca077c632800f18da00f41d1821d1e221b14047800b1d5a31c4105844b0562422407b400f83be319404a811318e6084c0038c6f00d2008c0ee8c6304de012c5de80f900b60394189800f1da2023c638844b211203a4635828d18f603f40ee8c632652206a007c1df18ca02540898c73000e31bc034802301ca05040078387211203a4635828d01f9003e76b804b177a016c01180f904260774631826f000e31bc2258c71011e1b7437c822301ce077c63280e5044231ac17f82b105be082c630800f099605ca110c00705d231ba0efc11318e6084c0038c6f00460774631826f00962ef411180f900b602340ef86ef215e3b442c687190d92087463683130282413c8958c7118f6174c11c414180962ef401181dd18c6088c0898c730d920874636800718de0e241dc8140843b00f41d192ca8227084c0038c6f00d2008c0ee8c6304de012c5de822301f2016c0728445022631e43e880e9051a3194046821d1da21bbc364858d1f9a3874636421d8226001c6378069088a03943e880e905260872089cc79022631c40478c7b000e31bc222821300460774631826f00962ef411180f900b603942c885c918d608747ec8ea305e61c94152421d98d608460d981b7211d044e63d8213000e31bc01181dd18c609bc0258bbd044603e41088c6b043a413c1c483bd18f2044c64984c7036e31da10ec58d03ba001c637802318f60844635821318c609bc0258bbd044603e49a18c5f0976131c63a8c77036e31e41d88c928423001c63784450426012c5de802303ba318c11182108427001c637806900460774631826f00962ef411180f901ca10b4109821d0226057c635908918ca08846398237054231ec70e8c6d007a01cc3628c791d5a16443814221844231dc01181dd18c609bc07c804b177a088c109821d022631ac0038c6f00d210d42178c7b18e2025c7c142a181ca001c6378069046e10b401181dd18c609bc07c804b177a088c109821d022631ac84491f0846f088463b802303ba318c13780f900962ef41118213043a044c635800718de01a4765422180460774631826f01f2012c5de8223042608740898c6b000e31bc03480e50866110421c8c7318f631c41498ec2843b001c637806901ca071463d821d18ee10cc21c8c7318e20ef4761862b209d087600384b318dd084e0038c6f00d2012c5de802303ba318c111800501ca054c15884c30976131c63a8c770866110421c8c7318f631c463c87d11d860ec41468c651d1e3ab436290951f9a00dc63691bd1c39001e10980c7000d084e0258bbd004603e40ee8c6304de088c98a821318f1001e1108065043a10dc21e8c71000e31da10ec02303ba318c137804b177a088c07c86cc800f0874639844700962ef40728ec3000e0e241c88bb308e1) (q (ReplayFast.packedGroup 6 0x43a21b5c42706d6108255ccab9170e17fc5684ab98bfa17ec55c4ad795ae2b442fc8bb098af19bc2a086ae989b00d42bb910490cf19ac2de86848d8317043608866986b27b42de89a09853113c1f74bd582ba2f52611ceeb1dc12f665ec858a98231974600c14f02452f8e5f185c30b8e2c625f1d1d314912f660fb8ffa97af01a41e98fe2977b19fc7579024976703b48634bab824620725cac665065a117426d83fd031a43c25c2cdf321412d6629292fc94eb075c0e789de93032cc430b8b32922f330425448ef83ae275a379c5fb0de51af633786bc90cf14948d148558a3e2f621c9c3950725206607a8d168e3700bc38d47f7844642923f7c43722d1086e33d821a8fd7098473747df8a6e36ea3edc0ed258d1f2e33d92b88f7713bc81147b78a623fca3d1c3c90df51e8630092d68f13040c7ea476d8bea36fa3b0d14724a11d6e22a925c8eaf17d4477474d8bf62e12399c5fb21e51c6e00d871a8e5f17ec77a47298a724192202c51f08091c9e28f921c8e4b149c68e47218b8229d238cc3b71edd1c5e0298e72835b06b49664715849e4b3a389c50d1c550a3614685e51fd11c3632d82d68e17315c6ca428f827204cc40e421f851e087a384c709039e075c4f14709922e257a382c4e708661e1c3c487910f823db487e47038c1a3eba37cc45d0df11bfe29c8c5c8df335641978756852319d46b99135052231fa37ac0a5021513fe23a90cd09fe049474c46f38a56466a378c3810cf611e426646ef8cc236da374c55d0ce51b8e33185b70aba17ec7178d588dbb0d543eb46d98b7e08146aa46d788f646ec7b246cd8cf6134a361cec502a51af62b090e48d7706ac0d486c28d6b0bbc04d852f0e42096a34ac6630cca2d62327c67725be197a323c5ff25dd18de2b480270c670d2c8ad46198ace471a2e9c4d3022e46b22e8c2d505ae0a3c13c45cb8a3646522e4ccfd02b6300a2d1d2c105c20b9c14781bb05fd16562ae82368a0f2b3c8f780551d01132e29489b8891f1204807446180820ce436c809e88a3156c32590dd0bd50a9603082a4802f005c2d544399e9e3dc2219c52723ad10b6216819d02fa303a217c4310c9d10b629a8c0e884b18dc319441f8bea4562072c56901ee33a40f1804f04c203921fec66520910fde61b83fd18690f0663e8d0c86eb0dd41e08a5e87bf0074017813e878342d41ba832d14a50e0e09b813110390dd643390b486e7483c7324371885614cc1fb842286df110c1f7412b822204aa18ec43921210c66029804f033d0c4608d8fba85f33ce46b882e085d341f46fc42cf8232061205ac04d01690b2624484871c250ade2ff85fb15890ad63029174855713747f742a59a2610fc35e416f808203bc0c586d702dd0a8e017801b03f50216024808485430c8c1fa42838a6e465213dc5fb0bea2e0213bc5f51ff109d67e98ba484df180496b8d7f09aa44c211cc6271ef908de19a82b684431a8c215421da04a07cc0a78034843715c41c185a884270e0489a421189ba2602107c601195a0c642f441e980ce07a2105c47925c9082617785ff22a507f617785ff013614bc8aa41e78692372a0efc17905ce09840cc41dd8c0609248748f90838b03e474641b585e63c320d8c65b02764b640d1c3270b0905ce193919082bf090c6bf414b8a7212941e192d8829317042c2414781023cd432441438262066a0a0c607048617ba08fc2c505fd044e01a80fd8aee092407bc3e91f35039605980d30206394412540cf8a524bea064c0351bd60d0c96c40c78c0a184c01240c58a4a2e5203dc6a30d4210842148073820602ca025c66523cd008e30990de802f1964169401382324a6a006c0471f49001e35181a0800b06ec0cc400385060aaa000c0010562008c0098c628003003462f804b177a056c000800701d60014633826d04e2000c6328c6b18de31e41ce8d1705be1b147588c60800b005c63580230009005e003810918e6008c6318017001a317c0258bbd02b6000406480c501d609fc37a8c7b00e61b1413b8c008047000413d8c6b04ea319400380cf1e5a31cc00b800d18be012c5de815b01d6034c07282df18c231e417f83af056201ec7508ec8802f001c06a80d3019a3e540008007019a012c5de80e5266231ac138934f18ce31cc0a38e86800b4cc46314003800209c4635826d18ca09cc63d826f18c633e46fe40018002031c633804b177a088c0118c628003000402580c7000e042c0028c7101ee31bc0068c5f177a044c63180030d8a1bac756846f209e163499387c2800b003462f804b087610e400b40038226318c0068c5f00962ef40ad80c7000e042c63380fd000203dc63780eb00e600140018c6d1c3a16349698e370f85044e07e80128047008c00040c781fa0004063800d18be001c07580d501a603340258bbd01ca04249138c7318f610cc089815b18ee318c6618c6b1756174207ec001018e003462f800701d6035406980cd00962ef415880fd0e12318a089c0f718de012c5de8433086a31dc63d85a5029103f600380d301ee31bc63c802303c200340258bbd0436169463d8435038a31cc63a815f076211bc49040f7801a317c0258431087e10f46398017802e31ea011c1e1000e034c0258bbd0436008c3b08c668047001c06980e50212489c6398c7b0862169463740018046318c99880008047) (ReplayFast.packedGroup 6 0x15046428aa49bbf046409f4dd587ce01ea228c2f108a13746292852913d1372e4f682ef155136fe1118bfc9b770fb40a04db785d61bba6d3c1f3202e05e44574d9f82fa404427f81c320a936560f980349b1702c429d819c9b0f150489f4d73a582473a446c53b111918b6316912908963f2a6acc7031ab135c62948c6e9ad7146c8284d598a720b425b3c5bd16cd35363c787a52309348623c8d149a3b232c2524b6ba03e2daa68dc529138d2f36254847f08fa23fe0f983f783da00d20cfc3f711fe0fec2008bcc819314e4058819f02f23ec40f981ed019134660dd819a99f70a8c0c24c7f989e0a743cc871119f5005600a8c7e98cf00546334d0d802a343263ec01518f931ee00a8c7a975700545d54805802a2012679c01519e5313600a8c4c8e2f005438b4611802a1842147c015051d10e600a843883bb00540ee4d17802a4aea164c0150591087600a821c86230054188481d802a207268ac0151e890e0e00a838285d300541744239802a08e2689c0151d85344600a907e9a13005495240c9802a032267cc01525ed314e00a8ffa8fb300543ec4c21802a395a60ec0152555231600a88c4907b005441e4ad5802a2b525fcc01517f12fee00a90b697cb00548774bdd802a4982231c01508c52f5e00a91bc8e5300543944bc9802a43a25e1c0151e512b0600a9088957700547924a55802a3e0a4f3c0151c2503a600a80e8806b005401a48cb802a37aa45fc0151bdd22de3ce867291670cd44b148af8e1a3fc2422c84513ae0bbc54848ab866a279a0c4c5fd031122962fd85f516a5227e0eb89688c9b40f432690d2911b02c47df819f07ae47aa444c5fd0bea2aaa441c66d18dd21c62e185b514a90dce26e837290a71bcc4414835802a15a41f48f9b049220d463d8359160920d600a83e90ad23e6c12480a3104a0d641a292f682270d5c0894825802a21c40c0900f07d214cc3008e5108da343411c82470bd9028e00a88710306403c1f4860105be10e42f68f8308da028c5ef481384920b82407c4551e951fee29a801502fa452c80081371a211db629983e901ee0b7c28a4113802a0d84438818302251d7e32f870d802a3d3a370c357094513fe0f984fe8d6f0cd458a4691814a31c232ac6051cc113fe00a9037200208fc63d44e5802a04dc9354493842a2aea1fbc3f71791117e184833887a714fc35b432988be3aa2168d05100490afe33482bb8a5e31ba13ec5b90ebd072e30b876c82b314c481740678e763c32032c18d178500561e98015241a056416e882500ce019433f82d905e2072c29f8d9f09b223e20e5c015241a056416e806700ca19fc16c82f1104a0afc5ee84d9242e204c47c415998a614fc93b40df89f20fba06ec13b19f1018e75081ac802b0f4c00a880f06520b442778c2102b100561e9801500c62092034c51f09fd018e38684dd05a20f4c0ec81cb0ff637b43df87bd0ee237cc39584e507a61fec292832907120b4406f80dd00d2018c249865505fe33147b9854305e60aec60e827d0e92361a272c125055d0f4e0eb82d08653005416883291afa20d40e6920c86534834032806309ee341a00ad13909ca037c06e82ff05a201a40338015111a0bcc35988a50d2219d48d388ca85a3214c16888b300ce01a47f185ad0c4622dc44f86690dc2018c5ab83290c7207d41e988af09b22b02168c0650dc2019c45582f105a2222444f8d2310a522ae45588890dc21c3693c806500ce1c3488148ab8562037c06e82ff0dc2019c8318852914b019c0328d08913f22fc35986e125121a42400c2b50cba403a370cfe300d2019472d86e10a7e150445584811a251b867f18e5b117e227c5eb84d911f20bc440084b500ce0194370480190020ab45fd489f9fc611a444f852708ae19a468a88a509ba399472787bf0a7e0afc5ee83c317ca456c45988af0b6a1bca68ac6691fc63454727853f09de0afa68ac4eb1001344e81382dc97af018c5eb4d1198f62f0612482e6975f01549204a7d8a523fba1c9c39314fa2ebc2e28b6e94fb16fc2dc8b6a8727296453c85b714f9010e1c98c55008637421c9cbc10726311a686c46508da1f6267fc205180533ee2dc8de699f314e42554cf3a3ea395a666c63f0c82458406980e708e23be2661c44b25bd3266582910e991702240478c8a9927198c3328b9a98ff37ac2544805900a4b8a63ec65f18f71224243803498ef31ec95e8c770092388c06990ad019a078403182af022e31fa63dc0491c46041c0318f35257a033406990ad18fa078463d812118fd3226190907c98fb4af40248e2301a642b406681e100c631f463fc1d5006931f60248e2301a642b40668063257a31fc1569263175719745d543c198fa0f046448c8098ff012471180d3215a03340f0806318fe178c18882ae9913100468d4c7f8092388c0838f350c8531ee2f186428007099400147ed8fda1d1a63cc049019a388a63bc2c7257931d60a0844f1fe131ce3038577048217aa638c2431e8d31be3308ee698db113c9414c6b830631a6244812298cf02546444c6596a22ddc1988b8298c703d41148eff1f9931867289239201d317e6f68df51ee5286650c89af0b6a26aa50cc5b90b8628625ecc52f0a5627a25d8cda725423522568c39115a12e1e046826d1da12b467bf803d25d51fbe3f78f2b253118463088bd903de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x712740c0031472171c57745ab9d0219ec64682f100061f4447586151d060abc1518e8900a620742d54e838d02000c16e4e818d02000c170884d00a6481a1c2c629070a16b2307c0031462170451c44998b0e12621a2c3450c1d39c60278053034133363048633069615ac6664c69890a31a2737c3550c1d398646584a29caf17e486947bb8f7604d4538435b80360d6c6ff4e49949e16f45a84e2596da17e45544dff9f021f442c5865d0cb2395a6fcc78d25fe17e41d94d6782664b625b3c56924c5227e59085ff1529000e001860916ce227c93e856d0fa23e0408087ba913f000c3e8889f19df15a45f248cf84960a046b3489f800607d401280030c122d9c0fc81f11aa6053c44f867f119e0ab46358cef05e2084447c8541119216f46248b389aa71f445e48c530b15347e3129124842308442de8d0b89ba13ac4924cef85b242fc1704ceb8552190a315c67d0c56085c2d54ccd88460dc46f28e70998702cc75d8c0a98d319fc68f4c4983a64b0a608c9bf0bfe27e224cc4990cbd2d9e44f86810006009c53a8c1103ae2d9a608c5c711912f760e989a097af44cc1344b8b8f12190a5b3cff5148129d653a85bd0b8e25aa53ac9210b7624aa538c9e70ad62f92535c37114a7461c2114a198ada0402467c2d71d060b52452c46d08ca03a244fc0030ace1f445f2489585d60bb44de48718c2a0a5c73948179cb2498a3adc33f17b916762fd92868007000c3ad859d03ae1b323adc0030b6a170c49581d714951c8639085b50b8613ac495472189d61672370c5a914ea16722b8c5710b6a170c26e8a6a8d9b2cfc2de8a488c5b00cc00f81fa8b531a042da85c31432074c525459d925216f44c745718b6a170c7278a70894f08442de85b51bf10dfe39088710e422d9c529407d8c02188c31f400380fa000c3e8813d026a207433e837e800701f433e800306ff11e432f400380fa000c32e837f079713bc253437f80fa000c32e87d106a22f5c1c084ef19dd0c3e23d865e851f1974147814a843b119c23780e880fb000c33e87d100fa119c314837f1c7a18b432185a90cba15c410e82c1055e2eec08c8716843b379412e82e080fb000c1c0821d0cfa01f42d49217181e0c3c2a6407d879601f410e867d0fa219742b8859d0c861b3416081c3055e2aec15187168d9b0f2c03e859d0c8608742b787d123da0b8455d88168797000c03e8217043a1f4423791ed01d101f610e867d00061f441c085ad171618ac3ad8e490ae603a423783cb05ae01f440e8183055a31a203ec7d1003601f468883ce87970e043e8814f096e0f2c40e45b385f63a62166c181050f0bf4171421d800619f43e8828708ce33ac3148e3d0c8615cc2b88e8d1bca0b34163821c850f0e0472187d103aa1b3410a8035050e188c75682c111290a1e1c0867d0b660a1c1638e8c8d9b0e0472187d10b5a2e2c315865d103a496c074846f00fa015c1e74287842e0e0433e87d10b6619742b78e8d24b60b34074846f0c862aec8ea4101827a0a1a00bce8f114a2da2001c0030c2a1b3423c86e10cfa1fd4475853f05e23a4c00b85a51d56135a00bc4790cfa1f4416c814f22060ba40f98ca705c1000e37080170a7e4a04366821b1892005c25985ad042e16cc2b784790fa222541748135182206f4389889f09520d843058d0d0c86109c0808002913f1a943518d0b0c7d22560f991dc802f1b3423c867d002e22541638e8d22052256366821b08f21f448e78573113e04ec29c84a900ae2b5200bc6cd0436005c10a84790cfa1f4444a88cf1c8600d444f85390272015c25448cf8b3e12e244ac5a70999005e23c867d0b5a225473782d71aa6053c00b46cd8dc2233c29f927f0dc2233c66682150cfa330c10d86810fa213dc36682c7113e367627282ae999b19f46664cc38cba12fc2d446cd9b3a1b32467c6e10fa2330c46782150b4a1674402868109ee133c1638dff113d233e30a868111d60bc49388e61119d330e33e87d1043638942b787a10b52124c32f88051986227c27291629c4b1a04740889f042a086c3e884e509ee0abc1638e251d5e2012740c681239e197427b8e811d5e227e5f188c90b86171c44f4eaf83e60092756cdff20b53aae25885e29d471c5c1574ea18546416a74dc4e503413a6617e80e89d1b19742cf84d69cdf19f42d684bb05ad333673785ac8dc31f4426c8c8d199a11e47498e8d0eb614c481d92170dc204d440e4e9388f219f47da84cc999b323426c8c4984361f446668c49026a20742498034989311e462484a69d0319f43e88d2f099a053c40e8e810b55333623c813d03e61b848c086a50d463332747c8a50bee2d3a746c5a50b3a1b340a892171db1225644a85ac9d0319f46cec59f0cbd005e1c284790fa2473c40e801701d21b8435286a31ce60aa429b8ccc8dc34b74252401781a6005c3218e730dc23dba646c6811d0236742e18c8c9d03171c2e084e114d1393e334851d0a82393a739c6a50d461902737c53f098e4a2a730c65d09862e2a467cfb5119d395e38b84a89c93152c3ad4e3d8c520dfc2d6462d8c0218b235ac5ff0d690a1e09a8034802f19f41428287002d38d610a8b8a9c5f04cc01a4e2b8266005270cc5270a4a2dd2709c81d18f937f663d82e89bf313ac4944b6185e648240e98b61197e27aa6fac2ed1aad37be2418d149bd7) (ReplayFast.packedGroup 6 0x2a5417789da93c7278c4ec82ef1525278e17582ed136d27064e08a9d05de278a4e0c2eb05da2702587cdb118620e446d54b0986620cbc4b84aff9e92120468a4a5b8a522812501c2ad239a16124a5c14b0ddd22361c0867b08f2174c81047cb864e2232378c69d24f51b8647d8f510e4d1b3629c86cc8c5314a448945a98a4a149c52d4571842648d491b44ab8c2e317a23fc26520d50dee27786f0851f1374275894a843314942948a028423244c297897483d3253c179895a8297000c340821921a2052c10881f50dc107162779020829707141088219029607a431487d1117e000c10881c5043218340a586490d462c3a0f4c0030d021f440f68aff06f616a20ddc1bb1e05052e10c8211038a1f442558539051e04ec5e6814b076e196c23f81e90b5d12ae10881c508ce11bc234860d00061f4445f8bd70476286410e43df86a2014c255427583da1f2a10cc3df0422086413a81f5094e000c30787d10cd2367c73287bd1be615c430a864315a70a9c12e8a7585c22f1417f457198be2b4a13ac1c5042207d4233846f08ae08641ef87d116020bc425380030fa2367c2b888eb1c9e09d210cc1c5000629d410c47cb85ba367210cc21107be071400187d103e62c2406990e103da08643e588c496d71a0416e4b0980061f440f981ed16022c242eb905506f605e401a4b0980062862580c2e305c205dc94f80e894330e0450c4ad3800645dc58485b5160d29d623386291c7a3a1c3214181830247b428a48bf957609745e2417f85c20b8c11d817f01d108660f6821887bf08440fa86e10422071400186810cf60e0416e82af07be07cc45f813f0232045c26b8a57a3da41520a6c485029a05fc0914a198cf647b45e2823f117e135c0df8a1399760b8a44ac4d10772135a1b8c60908d20d2c3198cd91d7615ac1b8435b8a7249f41a7835b0cba359c62947219792456a366c13b1469084601282108adb43d48fc83d08a9f225464689de8423084452b81c50a9e13642b687208c1f1b342da85c3149515b63e8860924fa3e0450c90228a9f084400181c50d021f442a7860924fa3e042b685a98202481a2a7ca570cd207142d486cd112a153c2348ad31425153e44a80031516183c53a42118422153a2d5c5ab133e0bac4cd454f94ae19a42a791451cca284c3df87bd0d363a5c6f98a630b7a47cc2d589ac94c7298c4df82eb13c1298e17682ef1535153e52b81c5000611a45b5854f0b521b3444a8a74946313745804a2b83064762509d0cf142616f45b68a3114c617fc5154b6d934617dc4d64b6b999a2da60278cc28423295c1084a139822284c5188b8896c314e4587c67b070213bc23c85d314692bde293852515ed05d60f889e709ca05d257fc6431d0e16b252bc02514ad211629488448a9f1a745ac8a8b0a4a153a569d1c10b86149c29489a294af000c52b81c50fae0d4c30481f11aa61a047258119240d29d65458a75219d2a2e6f687c90e76317c8b3920294eb29d454585f5151d29d62fc85fd161d295e001868105ba3a843e882af054628a609e8d209443137486748458a4e272241ec21d0c85084e33d82128c1f000c29489ce8a9f000c9148afe838b0714340883d108a183c0e28ad30cc230d42a78e49145216f451086470f7e32bc53a4a29838a21142a7860f1c9230d456986611552191c3df8caf12d5183e00181c515a621143078a2916c219ac2de8dd1144230d452b920105de395a5b0cdd115e238946e58b5b0cda13748694aef8fc21e948f94845838a2b4c422868110792b4e0fa837e94f728442978b82945314dc3058355205604d46ff4a138bfe17dc56948458b76171c0e2884514520bbc4d54845908a19b40e28a12908b16ec2e381c51089295e0e28a570b7a2db2518c6611cca37e43df4a138b76171c53d8a2922fa26aa422c003147520f6013837e8c1f07141bf454f800628c42de8af0838b1f440e2854f03ea07cc3078539027603245e68cc11079183e2a78a1303ea183c0fa88448c1f183c5f182f317ba37b447c85c30f7a14fc6f98b60894b14e409d8d83094a11fc4f3454f838a29dc2a748898f9e37cc2a88cc48c1f000c307454f8a9e284c422c68116d6170c27589208c1f2bbc2e1860e8a9f284c001802511122114620866d1cca434c3df854f1522198497789d69113222455385f916d12f765ee8a40988300944228aef1a3622248674a13942607d46204b8b84ca2e2a620ca130b82171c0e287d103e607b44658e8117c60bcc27388f90a7e150468a8a6f0a6244425e7d307179e30cc1d08c409d07040c8994a139426071453bc5670055284e00181c51426294634090d09427139c00185c114a2284c74185c100062944509866d03a629da528ca8b139e0bbc5284a13937a284c4ef91c50a9e3f0a741c895191b0bbc54c4a779682462c8714a5195162c3c8bc89ce90c319a4356461b8bf23f0a2d5c2ef05da287a0e2c1c50fae19ec02b85670fa207c47838c20838b32340018a51038a2bbc6f68b190f7a0bcc6f988f90a7e2d820e2ca511d02171c2d5824d00061a043e8886110c629dc80187bd1be62f8c16e8c5f198a0abc30a861b03da086c0e284e505da26a2528c0030d0217042d590030f7e1f442e18a3114a2295c5f182dd0bea317c6fa82af0c2a26840f6821b09c907166f687c90e76317c22092030356)) (q (ReplayFast.packedGroup 6 0x29ca410c8211b21049e29681270662448c67648939bae0e2c60f488d8122025c211441f8cc6107a441c2af00a63882410cc270722365a3e5cda1184a0ea46c747098a6a357235bd1830d091a0e27586828c53354c5ee45718a4a296a291c6850f82330a195c18305cd0ca61958328895723ec03781250f950afe19786b6857714c4987428f964201bc59142819e1a29ba108d0c911ad082e1738bc5059d05ce1a289e6817305cc05c8571041613744c1420b82e61a04868870882e702e40b9828f02e615c44a280b909b2052c108820b129217dc528890705da0afa108c1730ae2251405c84d90296253c528890705da19a42fa909d18de0c9c2918d6682e702e40a586810cc219b40b982110ae20a0415d86870d0a1efc95985f918de12ac2969066895717e4977890e857715c410880b9242205cc49985f902963b843df87bd1d2e37cc8f9895d123e12ac6fb895a850305cc012421182e602e426c814b0ae2084414082bb0d0e082c31487ff8aaa220a314c5f90bee24da15dc281042215c40b9866d0172052c499890917c617e426c820b05762552140c2110172136425242118ae205cc33680b909b2052c14086850f7e1e4423c8629042239fc73e832721fe407a108c6870cda052c55b821111051a1e17682eb120918a626c8e6a84231a143e087bf0cc2084484e83271f9218a497f852312e518a6488921512190a062b8862882e707d4140857102e602e40a5868120ce453c2fa868305da14a4441468389ba255a314c95b0abe17d4336814b1c0d0a060fa857102e619b405c84d902961a0c23c82810d0e0bb431488830bea407a314c51b239618a2343c4e712150a063368e7f05021a1c73f82810cda1a143de8df30f7e3a5c489909d064e22348f989148d0f0bb46b8468389b2256c27389530bea19b4342909d0f7e1ef41938e971be622348f9895c8ae313ac05c42818bea17dc4ba41738cda052c34080b921a207d48a785f5213d02e60a5868105ba02e40b98a3d15ca254434487bf0f921dc439d8281151e3c340e682f113a635f458182af2022049447d8b0a850302e4384814b017205cc34487bf0ee2224c34082dd055e35f40928b0311f6367c585417381721a0416e814b0cda1a0c3e4873b02e6257c496857112820a7478682f10b4646d417082e3050232ec68145718d020b7405c81730e1220840a5866d0d061efc3b88d7d13060abc0fa81ed024a36744c888fb0de6262c4bc853502fa121c1f285168557014c426417381721c240eb866d01721a0416e8173055e392c092813b02fa2ccc3438b3a82e702e40b981f5168105ce05c868105ba05cc05c814b0cda1a0c34082dd055617ec59480b121a22ccc66688bb08ea367c59d42ab829635f41558b3282e7052c33686830f7e1a6c34e8d7d16661bcc87d9035165205cc58e40b9829602e42b88945123a1a243df871d0ffe24c417585f9053a2c3453e8907031e096a53ec0250fff052c05c8571128a1ffc48382ed14fa07d44a74a7d920e17d46d847ff817215c43ff868102962bdc8d5894f169629f458685f70c36252257bc0b90ae2052c34d81f52332253a2b8c5710172304457b4571829602e42b88c11138a2f7454085f91b6130462b8802495ef07346204a7d95ee186e01384691fa115c60eb80b9029646ac0fa8ae0895707c42b840b98172074c6fc80b9095607d40a5866d0d061f2439d88c903ae06d448240b9829612ac6fc80b903ea186a35ec2050d79186e34082dd1a2a19b430d81cf14f9186e33686830f7e186c3de8df31d2e26cc2fc8c111bfe0d543eb8d82982324244eb80710d020b7460885a313c2021467f461b8cc2267c68d8a1e817312ac6fc81f50172328c0e981d7121e2414292861a9947232434082dd249630f46918c48817312ac34082dd1bf207d40a588c90172116a53ecbe3126617e453e445b855e392c0fc8dde8173492c73f81f9187a02e46918ca308b62a6a6ffd1bf13b217dc5864df9895637460fa8024969714e40138611069e07bc0fb8e2a89572d2c64680251696052c6e88a510955345627b8da497f331145fc8022895707cc34082dd0fa207b46ce82af0262049433686830f7e1dc42418d15247e37e447d84ab174537e62558b969ba32d2c34082dd029619b434187bf0ee235f459782af024a23ec91f8b369697052c3368b4a9b971efc3c888e89b6314a45864da78bee2a4a6c1d1f313c11bee37d8391185535de2ff852b065a19324dcc2ed05d626e267bccf702c231626b3cfc91299354e17682eb1361346e2fc92ee99f314744fa4c4198822712383c0ed0e0d05fe014817e99071f446d340c982760322429c6591d191fee64187fa89ff320c27f439389ba214a1bfc37f07251c162e087048e2b03b438a442f81e610ba252d0d70949124e2b98492992714d4816471b80621c6a1a2c56b0689322e0458c8a8fbf1984649447d88fa1f7a666c5251ed5330e33186b897f7016c74545078cee141a104c52f04110aae29282aa8e0f01047d041dd8cba2fea0b2c09503b904ae0b2812a8bab03e499045218a421752172c2e519f106ce0d9870699830b94951474d8a561d32657c7090bea323664681d31aed32364ef81d7122531060eb8906986b364c6cc838b1b41304634d802b0ab6159c8cb854e97c72424177893297bb27141778a8096db) (ReplayFast.packedGroup 6 0x4954797861519923b843e2870f0af6071c05c81d124aa3cbc6e78441049a151408a81d3148622744508adb164e081430f822b1d6e08b208acdcf0a8a3b843de872b0f8a1c3c7978441139220e44d189f913b2379c102861f03ae493c14f82b9022a3af20e8c57b038e07442da85c30296254453041d18af6071c4f181d119ca21142aa91be83a315ec45581c7838e16d42e085c303a118be1218cc90c5e29d20e3c1c7118e02e20e3c1c70bf63b7405c852719ca298c6bf884d237636a20e3c0b9038e231e33480590d0a1ef46f98450838f17ec8a28ce51dba02e45318ca3038d11463038fed04861142461c33114bd22ae2fe8bfd136e073428c47dd93f225dc7138b76857f183c17689aa83a302e43ee81d0838f17ec76e80b90b9a3b843df87910b0a0cd419782bf1156230c4dc88c717b2071c5754de18486405c6f08bc5006206126ffc2af25e2082a6fdd061170b2e143c74ccb87ae08c42f746ad8be61a6c3de87c91be61cec3568ccb060937e633f87d10ebd125619a849499ff000c37749a18ade41ea3eec1d31356328c4d041d18c1e328c52041c78cc20bcc70a81c703a21f74704827308824352291c6610a46192c8624b098c02038c1458cfe91672c244594835a5e620d2374c5b90dd133e62938cf898d300c46344b418aea2d02588c51f16212e562958b9482eb035c0ba4d9f8fa2367a152c38f054937de3e888be9bdf00a445f46c189ba1b020b7c1a502dd378e2a08ab09bc3050463a83ee87a713fc1e9901099cb33946374a27866a1612511ca23144d375e04980970a29375630080248a33401c28c8dfa920319fc0a784851201369e0a785d0959718549424a9d9596369c54e4d1f8ad2180c2f78d1f1565371610a82d88fbb198433487dc86a70d4c1a088c49b87092456a4a5f89c201ba511c5fb0bfa288a513ca270bfe297a6d8cc6f094e433a6d4c6231afe1e8496084d50b5936867838d8e9b3b314c63e411b827e220c08d85d080ff01fc79a82689b37178c9324d99931a0f644bd4d97a09e44ac2f648bd85d6095c45e8f0c9b2701746f14d4d9a9a23a26c8c2e7178a33ea6c7ce2d1f6505ee29a817b0285363686b813b179a0d4419f83f6971b149c2928aae88ff013c23f44a5971a292224cc4a509323c025c6ca4307262912322c645161928c68978b8c8c8b28c4637441b8c1a034c153828b17ae09a420d8644916f16e42af9275116d360e32e85e891af07b446b4d7383e21c826b7c51d0a4e29726b6ca1503a62d0a390cc530e41251615189449acf2c140a54d5d914a190a6a9c243041530d629489c28df736646c986fb186928d63318f16922f11e451a891686df0dbc31f4d158bd617b42ba83ee9a07495c01a4347868e040267fc2390bd533c6386880499bf337c9824ced806a0fb421c4c13826a04f401a8f071825339e3cd87ce986343246184ce58c962f3a670c0730841337e32e9136946319ac3368a308be31f4409e81010c0a17c2666c5291209332e14b91e4998717ec34f4ca38c4615bc9184c5583ae30ba620cb4903a6286a61fc2b716f92ff62fd85fd1525236e5fe88db153d0b3e8ec8c1f059d30c6386830e91b72ff446d4c2f92c2073c4f24c2b8c1611a41a492b0984b14a448c4c1f81c6092c5e24a5796e22d541ec8b64947b14fc30a88008ff705f452b87fa878332ec82a81bf837e0b8a0cfcfe914e9055e51e819f02ae0f025f5d04f1ebe17a25f1ccdf02c230b2587cb4905da286a4afcbe31231056e0ad895f17d527ae618816119c127a660f8b0e915727a445589ea983f307c616839d1b51307e1d4838f185d22ce4b288b312d1304e09e8e6098230bac7014b4f82fa14d424383ed0a2d2a9e0739014891b120c8c443258cb6196419243fd8f720ff481e87950919236e17689c290ff0bcc92c418983122d3c2ff8aa690eb236c43f887496db26e45b645198bfa38a2207c5130a321a94207918720ad2ff617782eb13c92fa632e930511952f8e0e9896097c34c1411c893697bb074c4a94bcf8cc64202343c68717c517c61a18dd51f11112e229844b0be12efe5f0852d0a3e24425a5d30510092d061f38f9a96173eb42694b0389620b5a57bc1ed1b392b9614991ce90ab150442a4ab78a82259a547c02505c6064c8284a5188f245aa45dca510049224e7d4912b0c7d026e177809b24dd21b645d8a7e82b705840ad8cca87431924320846d08ca0a4c7a98c3f01d10e7e1cf83a107620e941d58c368b6321b42d8907511250196032875c8b5f12e42d74a7d83f207c42b387b294b71a8c5df4a518c0219224a8c56f12a11ece3d98def006928f66788ce719c90eb62b7802a873f0e841d683a7073e31521d6cc3b075a37123dac03106c513a627484e7125d0ebe3da8c3a87430ebc51e83a10746316251ecc51075237824e9c5390a760d724c8c02706b9257e0aa8bfc92a3188c6b98d7e9283250460149498a6e10a2410cd8d1041163e2c785910b26366a2c7cd3f0b1e352a4a2c84d126d250669f83971a8524de2f585ed012e1c321d7cdc71b860ebc61c493180aa0d8a48ac26105cd116e22d8ea0881f103c88449099ade35b41c88c12920f1f4463e48fb84ba48ca021cbcf0085224e2d88be88f971f2c44983af0742307a449cc2b0746364a385c70b1126457c61248d782020aba45dca6507b2))) (q (q (ReplayFast.packedGroup 6 0xb8a1b7cb6f0c2e2dc2110c6a104410d4e0eb8b1884df073c961420383a62a620e4c2eb236105d60e48175029507260ba80b90cfa05d4012813b21ae07b474081f311960c9c0e484d90cbe156c0cc41ff8fa20ba20ccce050d1106260488097084d05d66bf82430285054e137867d1b51050e0f181530286182c23487ff109a18cc2b488ce82870094300929f02862134029804f0092015c0a98095000e06640bb821d21060f5431f8ca70971050e0a98095004a2c141a0814320864a7c0ba821c8287054c0128b0503c602541a9802502a6182404a81e3160a0d0416f81430d46192423f84e50331050e58281431791055e23a88b482a7055c0a9853b0311055e0ab86a302a606260138e711099055e0a98187004a35644c88b05193218b43f5803700a6324c0ab86010bca0dba0abc08509ee238c58287eb0f420dfc85f8cbd1b8e31646ee8d5f06ea016c076822307fe361404f8c6501761b441018e3f1b25054e35981530c12397c0128faf0ad22c140fc848d06bd054e426804f00a6012402b801f00361acc1188e5d258207fc1fe80d301a203547f487611f3241445ff8d591926146c1c3815302160a5c0cc81690086062434a855902b6055c1d98c11162515665fa895287fb02ec35988ba83ff07fc05d86b3004a397c3008d3883ff115c42680531cba4b04027804900ae007c35981e3012a034c23681091fd2066474d860117fe3ebc649816905be146c7d48a131c7e133c26c81ff0ab2288c1ba83fd14de28e49128a6887fb0ff45ed830317c515665f6851917ea27a40f488b30ab12fd64b28947244a259a2acc9e90b8a0c0471841ff83fe2fb44a98c1d12b507fe5118ca1148e292c52485410ab207fc6de44038cc617fc3c8871d0f1a4544201825a899313042648e2c898b131425f8e2c8aab1efc3de877b1be61552078c0f1170d2f9e683892097731bac3a2843d17ea2ee25eacbe702c6059c5ea45d78bae47ec2d648bd853a22f2743c205137d3a0629c8bcc8f6b006c3da4d4da2320fba142c2e1050a29d2650cd4d14911a3e351868e974f24d44a38ba712a5327e0698f8c97db2f6c0ad875d045208940aa8bec91df073c4774bc799422f1c1c88c9e9cc3006c7bd4e579a7e10f46a34e2b80063cba5f2c2af00a607c47158be49ca30a7435a4e49a17e36cc1704e2b8cba15ac6d3c67f1b4e00d2714c67f2239389616f81229c43013c0594e11914a109a5cac5ff172938264098c4c9c07015c01a4df7914a23326ddcdbb14fe29b452c85f50abe0cc451a4dc99b9236ec7f08a7e9aa715d46a94dbb949a0bb44d74a29826a28a26a9cdbb1aa5379e1eb84388b3b198c2ce4dc98a5226ba6e0c52514d9029e6228023064e0f5c05348a38a3a228a6bac0a9021535365228331148130764ab8c1d12b20cc47b443fd92360bac33189251242149419883fc99f3248c19a892499d312c47bc4ce18c2e1a6c6fd90711a992fc688c83f4975f14e409c8baf25b10d4609c835125b112565f8849499bf3ff456a4cc9829e3132039c04f00e5252629b8ce1129132264d58024899714942654c618a5233e260ec933123e313c4ae44738a4a11ca600cce90fd603da5ecc63b084d2b8e2428c00949f02540488268947b120c01a49458c0e32247e5475b86620cbc59043e78eb6307213ac115128a14ec05c868107ce4c2431d863526161d5413a43e7822a251405c868100460f9c04b827493f325441bf4945822a02e44fc857b0d02181472f863505ba0abc09b894493f302e430281150af61ffc88789450c4e29d24d5c60523b6204c14f489d8c0a0f9c19e8d2c902718141a183e71a59203e2bb90848fff14ec0568dc88f8f14ec0568dc08f1705e4173452387ce00d2239c51d16590afe239865d057d129e19a910b1c2111ce1f4918c857f14ec1f482b525c205f40c0880e853f204c46241c78bfa2f3a08ac1c7022a02e42bd82bf08e602e42b786230d020ad414f42bf8b8616d434081150af6183c1bf82bf147611a45458e7f094d071e05c8115038e11ce3028fed048626e45538df70c4e31c432184110bd9071e0e380b90d0215ec14fcd9105ba4bc20e3c0b9022a14cc1f48cdf0f421ffc23480a3022a02e472883270cd21a143de8df3147a27e408a8e7f0cd21a143e3878b0f7e1dc45ac81c70402298c29141c7822a02e43408e7f16b217f454a8d75092211cc14f81c68fff02e408a853319be028c05c811507d21e8433486850f7e1e44527889d0ffe16ac6278a62913b293c05c81150cd21a143de8df313f2293c05c811507d215ec3d086690d0a1f1c3c587c50f3e2a444d98a9b143e26ac374852909ce18542408755234231823ffc3e90f421a143df87910bfa1ffc2fe889d189e2c6c87189e0913b22744cf4a4f817204541f487a1147b19a434287bf0f2218a451e8a4f14c3074c4d84a4f8cd21a143df87910bfa293c6278a5f83a62742527c89d133928f65718a81189e28ba4fccf73147a33124dcc24314e926ae29b80b91e9211ec73f81c70aea044e089882492ef14fc40048ab8a663d24051489d8a521bba30fc3d7236d15568bb8acb21d9028e1f481411fda1974051429f8cba15d42bb8c6101460d34172422d8a3a14a44dd41c7856a403c30a925e822b15ec0e381150b8216d42e1814b149e328c53041d188a2381a08ac0b903a2) (ReplayFast.packedGroup 6 0x2f9c078c4c706b1017626280f104da350402e812a84db003c6a584c501e20ef49ab904e80bb131407581091a66040c6478107180601dc36587010d8a016c02e827104da34ec698829903b6062c16f8d24853304246998077020e300c0818c8f05360a640e98808807f1b2c38086c70da61b1402d8bb5031a337424e803f03b61c5412682510a4e0a64698828d1de601746a040f19a7e1b143758077001e352c0838c0300b6040c64781091a6603c421b8e571a8212dc67e81ad03d71fcc69240f18d8a1d1436480f11a620db47bf9299060e34f46a0840d18d901de0838c0300b6040c64780390112042469980d1019a059c2e4816101ee35146678117097612dc69f8e571a8e06ac1d380770d8a1b243a285d501e23dfc1b68d3b1a6234f41838ce903d6015401a43a7820e300c0b38d450b9212ec04ecd3f073a352203bc0eb0fee01da007c1071806040c647803901d60f740078d45013a351c1d390e7099601d427fc4b70b91132e1d38d3f087e02746a381091a6609cc0838c0300b6040c647808901d61b142658759034a34921d3c00f1a8a0274095c4b31a8d02761ee8d3d021234cc0838c0300b6040c6478441035634ac3648fcd1a91003e1ee8d3d021234cc13981071806016c0818c8f0072022407583a71c8a1b1404e8d470882003a04ec0eb0212041c0818c8f07ba34f46018039074e391436386d302ce34cc06984cb1a4a062c3838715013a04ac6a08d31049a333c7f480530bce177c2c5884c89971b1c36986c507ba34f40848d3304e6041c601805b0206323c01c808901d6132c2ea87591a76069c67e80a107fe350494b81870e2a13fa050c0a1049e13fe16f8d30899710ec6a0850d1c7d12f692b871687bb04246998273020e300c02d8103191e00e404480eb07ba34fc21f84bd1a8a0e6c72286c50eb206ac0d281a71a8e349467e84c9823a03347ce867f0992344225ec4bd098b06ac0d38d47096e33f225ec3dd1a7e10fc0848d3304e6041c6018103191e00e404480eb01a203342628bfb0b9203dc25884bd029e38b468844c5820e300c08487f71a650f760848d3304e6041c0818c8f0112035406683b7062638ec26284b3097612bc6a38cfd0b9211041ee810d1c5a380a262c3b701aa0c4c71d8e1d021234cc1398615020e300c0818c8f011235140b38473098e33f4262843b1a824ab48fc44c5862603341ee810d098a380a239cd4506b315446a340f7980617240b08ea5199d033e0e9890e818b367c80884ff05e214fc120405180a2033c126802501ee0d6415880cf049a014428d821908e62e3c13a9195018911ce02880f707a741b431b435986b2014407b80cf049a086457e435986b2014407b80cf049a08621acce8511460d640628ee10f921cec3df871d08e6033c34c869d053a21e4786435980063a1406240f7819e49b42d4922100a21a6407b88bd046240da15fc67905b60abc02984810ebd033e02880cf06b20afc2658b7b07a64882265c0cf06b215c42e582750995172e1ac80510a3611963e880b124e607cc23281ed17f11196232846d0b662c022b8c05103ea2e3c0be8d8a857f0afc0fa85710a4a2e6a2b8c051057e2dec05880c50fa215c49248dc10b72265c33e81f303da384a2b8c2bf099703146cf8050857f000c15f922103ea09d45c742bf857e132c0fa8e1889970afc2e185a8857f052c15f805086b301448ce8219171909060018dce84330afc01240f7a0260142072c1ef03ee3672067c51b0d664c040288e5f1719014602880f71402045407280ce81ef01448a289ff01ca033c41a80b881cb172c8a24051a28a146c8ca80cf0cd2000c77087bd1be6014429f86af05e21efc38e80e509961a6434e82e104622f2c3ba8b5880a327fc8a2851b232a033c33480510ae244448a2851b232a033c4208bcb14ce05cc500405193fe451428d860b07d2403c400865d090e1a9c7b8876d0c6a109c210824900a20b92072c9ff228a210405180e5140215c42af91450a36465406786990ec103964ff91450a364654067800310823b843de8df301ca15c456582190fae159c0f7835918f641ea072c0e50ad203dc1208d6106b231ea565d1450a36465406780031dc21efc74b86990ac2185c8398e2a8c3714ec980861a953314e409d8bcc94df18dc68f8b048d23090c30081f3122a320c5e2870d17c21094348491582f224549394997968e075c4cb4a53847609a251cc61308c61f1c5fc4a23830633b21adc35b004d0f2e1a7927d03e219742b581010795284e0c1817293d3150474a8acb1e4126460a182e686e31824234834b06e23884529494593723fb41498c829177050c6bf473d88f23324697431d86160ffc18e873d013d2196432842c916b052c79748b397be38fa424c1c315811f963ce879f1d2e1f948f947ff8c2e17d46fd4761829635ea350c2db0ade19f41578c73128a014c681465b8cb63712284c60907fa3d8428483f507de2c1407380d5089e347c8a086428ab307dc0f780348a130b8c28487f30c123d8404b911113cd0b2e08b82af0596396c16e43fd8d4218242ac8b0507fa07c41db83c31a120b8c08e84ce84531d841148c47044a301a114c229044635523b0cd81182e089c69a46a183e218242ac8569160a110c892850507fa21240c18d088ab344248fc91e887fb110c58291250a1a)) (q (ReplayFast.packedGroup 6 0x11c07883d080ab33f46a080631a8a014c02a4063807234f401f80470712016c3d183bd180634fc21b807525322b44647874b16ae38dc03b8eba80ab33f46a080391a7a00fc023838900b601541df8d3f25321d1c3a586d31c6e06b46928063030e0644647804101de0f6a031c05b008e0e2401f83bf1a7e4a643a58e37035a34940068dde80ab33f46a080391a7a011c1c4800d00b6300c01e805500c61b1437581ad1bbe3492031cc0300b601e43ed8b571d76323a02ac0391a7a00f4023838900b6061c3838c8f032234940318e44807300fc0238389001a016c02a83c3078a0edc6018d3f014233f401c8d4100ea4a64647874b0f1238dc03bc19100ed00e66018d3f1a8a00e46a491f9062a110c1b283fd0dbe03aa050c03f0fa20154006800f022e02848fc840d062a110c386836507fa2c247d140a1808e00fc1db8d3f078a300c1c4805b1a82028408681910209043602d8789020b01d464740a1801e011c01f87d11a4a06941db8d3f1a8210dc1e28c0301e60f0c6a2838900b615446a38447038203a41358748807f350c01f85571a8900fe6a1800f0022154c01f8d46808f343c023409d97ba242a023c047001a13da023cd45001a1a5c471403980b610642068c8f013a3502006c00d1a8a00e4023405d835a33f2006c4ef0019004677e8c02801b00e46a1800d07f20172006c0391a86127c69e800d0916016c0079213180600f497486c50d8e1bac3a0845f067234fc00884b30976351c2a2814519f90036007838b074634fc0068c0280bb127c69e800f0802323c09d80b48073016c007803900ba02840828f6f1836351c3db84730f46439c55b410580ba02846a083891a7a0c2c245805b18ba32a4647804107fe0ce439f87430e8a1b3c94c87db01ef34fc1df8c02814300e4007844308e202842778d44814300e4007844308e2017426c8fc907de436c5bc84d5006600c400f84a30e5232a464783890886016c6a480eb0aa2351c3e681c11a4a33f40c58ce280bb00e4007849f0e32351405083891a92017470b91f9088603ac2a5835881d717343e88d3f001e03a411c826b1a96163c21f8ab480bb02846a483c518060e2401c800f0e3234fc2508d4100b64a643a786cf10320172050c039001e1c6424f805511a2327c2388d130892083c6a486970b5a163c0a58996813b0e6c03a4077835a349203ac76b0fb500e629b83f900ea351403b808108320d242068c03191e350401c809d1a7e38747aa87a10c7635245ab83b10296296204ec39b061a10dc62d8e4480ef11e473e407589161e8c24f8c031a7a0634079803d00b601d436286c70dd61d0422f83391a7e004425d87c319f901ae82284f680bb18ec699405b801e016c601805d19fa055477e8cce80bb016c601806b199e058c6a284b71a8e01dc1e4805c80ef003c79b406b80b6300c00787b080b701ac0b385c91a8a12ec02d405d8aa6350a02dc06b0b9201dc0df807700d6059c6a284ff1cae351c0d58161199e172408b80f300b603dc33f84b124d202746478091009a314c0488d3f1c5a1fac7b282651a2234c46998d3d21ce01745c3409d822e49a4258867f1a4a351c0798039031634943e88e2d0e2e34441918d3d063a350203bc06b02ce351427f8e5702c2333c2e4811701e6003c0dc8cbb0d86027464781cf00ed02760498191002616cc88980b480ef12c465d811700d600e433f80931a7e38b40298a711a223d9469e90e7049a1fb47bf405d9d9e3dfa01fc4b3013a34fa007c03f1a8a003c023c5571a8500fe02e80771a7e0284647812b034e34f400781050c8601840078d430862100401f8d3b008e303a01fc1051a66022401f800f1a8603ac13881a90db5011e0078d4308020c242188061007e13e40238d250a1a1fbc6a040478082003c6a18401020a34cc01f80eb03161afc0b7846104e20434088848b1a76333c4328047027d069e748812b80ee34fc02e8c03001e02746a140a1801e350c02e80771a7e03fc601809d896e10bc67e407789660176007805d1a8500fe0078d43007e35141d58d48807f003c6a1803f096601762a98d46807f0e240078d43128234fc1c58cc71a79003e0848103020e34cc6478c0300ee003c3fb8bb2801f01dc0078d4b020e300c0818c8f021234cc22b80eb019a0174050812b1a8a00fc667809d034e387418985a10b3612bc25e409d813a300a0d3cd3d031b0ea46a4412b87623522050c1ab034e13146a38cfd1a8a0e6c095405d8d8e1b4c0078d4b020e300c0818c8f0072042469980eb00ba06ac0d481a5034e351c69d8d2519fa10b494b80a11a820ffc2648d3c8257131c69f405d8d961c0436386d30d8a1bdc03b81071806040c64781091a6603ac02e8ccf031a076c38a83031a6234ec16f8f511a49017602e8077001e352c0838c030206323c0848d3301d609b4095828d07f20a6c36386d30d92300c02d83d10ada385c2f28d31170e1c5472b818b0a1a349214dc109020e2d5c03b8920851b3274126824f051a34c2095c05d020e042414d8b5702550a6e18d86c70da6003c6a581071806040c64781091a6611ac5ab8c6d1a621c5414cc187119109b636386d3020e300c0818c8f021234cc6a0876b1a7e09b41db8b571a7a3f1c19d824d049e15ec1558d3084db35043b58d3f00ba041c60181091a661fdc083812b9a8a) (q (ReplayFast.packedGroup 6 0x51e304835a828307f46658208827f0a9c529413d82b60b0c4f5412b827617c2089c1d51c910436905916080cb0bbc032403d8f7e0a7401e91a881fb1acc300862317fe2f4c32040f3826a04f46b940f1922a3632059c34f1acd020e1a78b048103185c35e92a91ee501ee4b3896d07b2258a039cd991331019e8b0863e80cb14bc2ff86b8809325ec9628918808b019c04080451cc608642998f4900e6012403d83e907ca044401a89e700ca02cc069819e80cb1acc02880b911b6168c466846908da18d431e808303ca01948e7837f01e235b2032c2ad16ae36ec53c404980e6019c04080451cc608642998f490d6603cc0868825009e2334234863d00a6013c02880b911b6168c0248d6d01e236ec2e2806513e103c66e48fe100ca286a039c0670102011473182190a663d2416680f1003a03cc41291d9021a01cc1eb850d01f9043600d817281fb1acc02788cd1bee11a431a91c305120a2c27b88e3046236d43ef805102960dfc46d8ad7239e156c80e8c4081e700740338081008a08642998f49059201cc1f4850f23b101ce00f860b00e61082078c081008a398c10c807b07d203f40228e630a663d2410c808100f60fa408883e5006a019c095845b03ca3fa482082e080cf020402282190a663d24305847b02b2209408880f100ce46ec16682e912920f841f282f9020204ac4528df71dee190a078c0450a663d24040847b104a0432033ce630a663d24040847b104a1acc05c8045043246ec0fd819f1c5a034c0598c411856019c33d837e80cf02e410c88db1ada019c8e48fe080cf02e446d91bb109a37247f088e905c230d43cc82f100cd020602285331e9203c423d835506860d5c1a481130222020440e82e90b4621340cf8ae505c102062998f4901e20d5c1a1804508f60d541a48113022200d404087b707c247e417c864301e603de0f2910481e72134142408181e20d241aa8e630d660dfc2998f4906ae0d0c022847b0226044401a80f323da03dc31a863d0102229412291c305ba02e42d18b5717ee29fa095c245238503de02282190a66182c1b58511224e03da088c02f145504365098e4a8217163c5d8410790fe1c7a07ec50f1c9503c602b804501e200cc1a281fa81e3011407884810a663d240798fd7030600d407e85331e92182c02280f1090203cc7eb818315fe444c10c82f901ee0dac234810582e60d8a07bc60b08da45bc45940f38902152c1f483e50e2642c433f905481e3123c29991110902444c28891f901e23424240801d15fe0be4321828503ca440a078c48f0a66120428891f9008a078c467405b80b62932057c1e3015d01ce3058469234201cc21440af849647f46b240459156041c07885331e9203dc054818101e604343ec91c3017202bc0828abb030614fc8ca84f907ee07d417085a315fe426c1788a55132e19bc0858051132e02c41fc86431716354422b846906fe011408885b109b24172088c36f0fde3762085cee508fa0d0c1bf8045055a1bec5ab810a821b03c42998fc08217373c52c410781e214cc7a480f701e60604054823b04be319c6ae41059fae4b9c63d40f1820a0f94079850d012e03c2082c3e901e6142c1f283e10a1a025c299802f00360b948f682e715822aec11d80a908da37dc82a92170cfe053c571810b0b0e363c1568c7722e503ce2998dd701e614cc28884871bae03dc057911107ed03de29981810c162f7c5ec8a53114903ce299911107ca23fa078c2e7047e3652077c569028207bc0fb92f507da00d2076c3271acd03ae02b836109ea32aa007c081001d035e6f28ea7178502f623a84aa817719ac35b8598816b3eb426640a18e1a2c2203cc0bb050901de87b829100ae3d9a03ac1791755018e30a82f11c5501767538de502122f0c142404d85d60a7417987e8807b17f43df87c50f221c74201870f22a2096c117803d031e013202dc02500ab074c4d7404781b2036c9798630807f00fc0248c791ae5010671f84ce807f00fc1e383bb0b0e16241a584850092388c0a380d101aa1a8c93190e10a12010426782cb099901062a681831e9500fe63b82130092388c79a8107160a302a01cc0d7037a02f401a400d801a0aba008c6e7040d003e70f8366801b016c0078047071200fc01c8d3d00aa00340c3801107f210446478041009a300c1df87b11a7e33f402e809f0daa1b4475f8bb9035a07ac6a3405d807e004402a841101de323a026c7db01da3e7a008cd49007e01540088c8f001a061c01c8d3d008e0e2402d804d1a7e0c2402e8d450f46300c3ed87d30d8a09343a290791a9618e4699824f028634c202ec039008e00fc02a800d001e0044026818700b613641e887b119fa133c3f98ce31a4901361de84d51a8a14d42a88d47222e0672008c00d007e015401c8d3d008e013465492db0322107412686a70c7634940d28d490c6a34cc0458d4b01f209cc63182a501ed003602a803f001e003420880b4801b003c0088c8f001a046469280470712016c3ed86c50dd6045c02e400d801a406202ac00d00aa045c80c80391a7a003c02a87b1180600f46a080470712016c0c38063191e1f6c07683ff1f3d018e02a80631a8a12dc6a38d41007e011c1de8d3f086e352400787b1180600e469e805b19520644692851501e613ec7e289270b1e18e45ab4063801e01543d8803909b2) (ReplayFast.packedGroup 6 0xa6e242829b243e31a214dc2db1e1d0a362c3880485134be401241ef83de1eca0e3c55d0b72071a13bc37d254e28f4269427180be4b22136c4811be109ae2dc8dfa84bf00bc00d8e591841096e12d890503a624ca12dc1d7039e26ca075c0571e0e096c73a8feb078603ac0fa81f10b0e411c35286490a7a499c63e425b80ae06ac1af424f8c12183467d40cf819e255a122d0d7153106ee0bc870d0c0a0b840dd85ea81fb3a1407e41a789de0f9a0abc5fb0f22289a04ec0030d0901ee03d85f70bea17340a58681004a02744ba880d004e051c0ab89711dc225cc064c541162102762e6802500f617d40a580450c36261c2a08ee11b721f042e791b680fb2444176895880f702743c885cd029623a42e680c9004a027403d80c90cc2333403e41578e121c6c8c98610819303240fa897502ae17340a581f51dc21f040628731130d055e0fa809d0cc203244ba85270f1a055c48940c98cd217340a581f50192244c6b8815785da256a064c1f5008a03242a38986813b19a42e6814b1de101ee3308d1b0bf209342e6802500f601f6343878c80f7173401286610a4e147448680451222346c49d403d807a060403d8027013901ee01f807b12da00f40c081f90ad23a140fa81f1174e15044b38677120d00f64a9807b12da201c01e896f00fa055c4b580fd0c461a820abc07d007e00f44b7807b12da18042ae85b902ae1a6c176857f12161e3c7f692b71be60bc462b896682af00fc2dc855d007a25bc359807d209a146c5e785fb12c641b404e407d807e00f44b786b300f625b449a807d05d617f44b5855d0b7235ac5e7403d807a170c01f403d9dc200fc01e89350f7a37cc3df87910cd201ec4b68fed08a20bc42bf80590d5a258c351827508ca027201ec2eb007901ee0d385cd0d66091430a824f0c1a185c4b58f550c7e13644a9845703a6242c95b93091f5e259c03d815712c909164a9824f0c1a09140c0855f034e1acc12d82ed121639a472f92b712ca258c4b384750a82148212dc24f034e1acc826851b048a254c30681810bea198c13b87cf04620b9c0e981691216373495b8966849f1734012809c848b069c01f81f5126a254c0268e85128d069e04e85cd034e25ba10dc5f50abe1d820d1c5f5129504be52285c3118d0476334845100b100fe10d812f034624bc01f892904ea063c3e087bf119214ec08e86630ff2147435c91a90bea246c348892c8437068c497811d007e24a433189230bf6149c2ce87bf031e247448f88891bd9068e10d89230a4e068a10dc6b31cbe23220d1c91f1192047401f89290cc6248c0d185fb0b3a24ac3f08e8501fa247433882f3236633147b98d87052e14fc30a89270c86086c8848c90834700fc4948923023a1b8c72d81a4823b00fc494869b023a093c49284ef048a24bc12d8ee10f7e1e440d1890305da247a0d1c1a301b9093e08e824f04b6396c497425b807e24a43fc868104b6052c00185b5022a09d416e892b15ee1e841f68152849f122c34d803f12520914497824f19f23b8409587be84b7246c175891e849f0914497803f125209d40c780450de2249a122ce5b023b091448f82ed12060474734892505d6246c0d2803f125216dc495906d0c1a4adc0af8923124e10144964245807e24a40d2891f05da240c08e8e69124a0cc4175891b0d3a1a6c09587e10b0a1e5c3bb82451cba24746cf82f32412249a122c03f12520cc409284db092d04ae3c88584823b247c175891b05da240c0d2869b007e24a449785c1018a3b8449387bf0f221dc446189250a7235f423c8a02807f00fc12d88c8807f047401f86b3048a3d340d2812b09b201444928491065a248c78988c8823b00fc3598609049e43dc7a6858b0ad6224c32e8b05125a24ac33b812b124a199402887f90ede1ddc6f9919f0a7e150426b8927081e04742ac891f0faa246a127c3270b0e093a12dc12b124a11d4493803f0d66182489e424f807e091433b84d90256014449287530fe21dc43c3803f0c1209143598f4d034a1364095824f1246406c81f84330a7e15049298926849f41b401f4245a2e200fa095c6ab007f1fe401f812b09d20f2c0d2412b925e400c09587be825f0114493412b807e24bc33087f903ea07c40fc891b1196051c48186471a36248c4968355025604ba01fc92f007e342c491824503ea246a122c92f20061efc33087f9049a191c481802702861e2c0df403f848a00fc01388c8807f0d2c234803f07a909164978d0b20061f143cf866909ee3c2c1a5892b1ace18cc2348b05007e0f3c2ad892d06d2185c2cb4237945e074c4ce421f8a72452a109cd1717c9084623c8e2d182501f6311807c81df4bcc077404d8ce20132107c0d91611082629c8d8c83ef147c7d341ef8ae638d20f5c21100a1079622c832883c700a41d041e1812a370a0edc3890df507562708d768383120c58541bf83f235ca093c4e3024d06e626f8237066a3da2089c2d305aa07840898cc0835b01e469c41ab855a2b3c351868a834f052c05c818f0f7e1e4447480270301069649081d71481063e0018ee0831b4c0435989451fda26e4313841a83173cf45818f6483030d4c4b44173843e00320b7c29718e1059e2d98fec817b1dc43bd80bc821b17dc865407d8ade1acc300807d021a19020b0c3890b7e01c40428c0c82b716e4627905f0d79))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce4014872716610526001802916620e4c0228b26825f265c56680c5174503262bd8681025e04d404cc149031204bc064817515061c14334809882eb045433680990e0a2a440ba82f3155216d46e740998a7e04546f585270bf614e42e0832f08ba1a143df8765081602648834149831204540978275058e052429f8c851bc505260c48275058e2a141d9866d0d0a1ef46f98cc5152504be064812f02920e4c2e185c1034905260648275031205241638aa0829304bc19886c10ca2170426e8198825f09d405c8115031204bc10085c10291080606480b903122a8c100815f16b505262fd84e7065e1a243df8791029104be4a28aae819302e40648201194604ba100c5fb1db904be1638201025e032408a8189157e2a3426e833505e6402447c923b158d08063668114825f03242fd8115031204bc05a86ff16c20c9c1008a9a825f06241088a95019204bc05c421180a203242fd84dd20061efc3c88771094d032613a80b9022a06241088a9300822c8426e9003207203245914211822a1b340c4811504ea0844163c1150557251405c4211950a2abc17984dd11f214fc2a08cbf156106261088115000619a40c485fd220a156c7034211831209342bd86810fa200940e2c6cd1afa294416e8dad06860d5c1518c4c83834a7c45241898382071417586830382071417580030af6062452284a5173e080e0228a468313080c0e081c500061a243df879105d606242fe824d189e465c2ad921704222db437889dc842300946518b310de22ce2101c1c1000601442fe8681040636dc92c42038382000c02885fd0d121efc3c881c505d6080c5a69151232e156c328921704222c5c3788b1484231efc02885fd21f61d6c5998b2d0c0a1552101c1a521f629120e2c0030389070605c89510381071602885fd0ddd070613a81c10cd201442fe857b1b6107062fe82eb1dba15ec5988b270c1e0e4a056c53b0c0a34b421580ad055506260c3811500060bbc2fe852919c9024e0498115000617ec3348527072601646378b6d0ab64412049c6810126080c4de40938bfe0fe48e0854f0cc21a7c3c6873b0f7e070435a81890126071414e8a2114d107166d790ce81271b5c33386850006024a0e0c9df135206d40c789ce831319840fe82311b2104d605a80290125036e4f881d3163d02d609d80290a722b3c86840938596045464640418fa200a40f68041067e0404157809305b901062778e7f005211e462e81c51f921a9435180db149e02d416e88d706f2174c1928041079a32a46388b7880833d7495f804081b7071437f84ef1f92097410540b5855a1a4a049c6771fd500c69738034805306f40fa8029006219fc23c8e2d09de368479d814f1a22432402b833f1c660dec0a8854c806313bc33f8479038a3f240298e2d0062363c1bc80b5038238fc70d8f5d079900c627784791e760dec83e814f02a238cc2a64029805207d40de867f08f2368412281bd03ea0844882855b007100a60f99105005200c4049855b03ea08440de8038812714dc3b940318052184c29b8d21031218ec527402988f241f433f81f5037a0d8401484a9026a18340184039859632346578760805311e483e81bd0cfe1a94014813500631c5c0498bbb149d00a629c86a30d4a11e4018803903fe00a416a90d9070a22fa01cc47f1d061922018c479220a00c429b853100721a8c35285e3055e0b1c4298e3f183618fa01cc053026a07fa018c479006212a43e88a28806319fc23c8e2d03ea46e401885e3037a4414169907d06c2184c01c849f1452134c26690c91c36062201cc4792372085c15782c710a600e46868ceb0fb100c633f84791c5a07d48dc9105037a0b4c83e80db1c6628a472184a9122e41a401842d58cfe053c57182df05b10b4e7d68e7b0b4e15e2108c2d3159e13c433f87d104210b4e278867f0d1d0aae04b8522853717ac61485ee847b006c02b91bb25b206120dec6070cfe11e40f991030aee15a42ba829b047a06f40a78ae300721fcc155910f0bd90aae0c18ed8853711e488185750aee1f44080423d88f2440c2ba8569075a07cc303823d0052390c39e84ef04bf443c6cb423d88f207cc6fc41bd8ebe30c48fb403185362b8c0de8549088e1154226890102fe006c014802f0cfe00c4278828d1cc100c60bf890105362b8c27b849b00620aac67d4031803605fc018823d03ea0d8211ec6131716109a0bfc29b15c612140a78031005219fc44a81bd055608f427783b91e8205fc073844d08aa0b4c30982af05aa0b7c16085ed0b5a097a16ac2e104ba20f20bfc01b02fe0aac33f84851ec905fe0a7802905362b8c33f8485112a06f416a817f01d10b5611e82ab09de3d041e1867f029e0a6c5718485112a0b4c30980a90fe622ca169c2ab090a19fc00d8f6482ff0bec0bf423d829e121414d8ae30cfe22540de823d2076240211ec14f090a3cec14d8ae30556205c00d802f005219fc95383b704ee0b4c44a8f411eca06f455d8605037a35d407485b3047a0b641348d9b082a17b2169c3bb078e4a9a155c01b005200bc146429b8536053c33f82ab090a3cec15685d0859b015452642cb98aa257a155c29b078612140a78119055a2ef471490ad0bc626845dd8642854f0ab4152429b80620a6c09a8930854b12142d38e28853712140a7867f05362ef4714861904f1) (ReplayFast.packedGroup 6 0x1b740ca80510c2a140c83d85d90bf20b240fa887a832f022c047804511e63f7488288e6824b000405c816f1036023c04685dd0c2a065409287bf031d0496045808f0ef6011409241958c16000405c80870ace1f5c7338493051905be047808d1ba5058e40d886710c505560008669031e000434288670296254440d4149831e000209bc08f011217ec819412599b623ca077c17b00972d3c4f34007831e3f947f34005809620cc00080051172052c0038dd11161001e474904b1fcd00160008005116203240c4886b009620cc000808b011e063c3df877b19b60522002c04b10660004340808703ea009c0f881f902861c840bd8a6e800300140258000800b074c000c001000e001441840079d0a001a002c00110660014417882d053a0bac044808d036a1cdc38e825480632a9c68a400580620004045808f01de20cc4218cdb000a1dfc41887ab0062001c00081f505b6211c6ff8fe7109503be0e9804b839e200a018c04b000e00c435986551142181c8a488a7000220cc294808f011203bc0af88b110360cd42ae87328097074c02541138cc6330a025c0010062021c051883901de211c003808f02be206c3928e5b106d00c602580310002044c0e9884a8227000408985f703a620e2089c481000e19dc047808d0226176c2ad865e822700040cc8007011e02243d6876903a6396c41c883708ba101a025c031000e00040478089011a20cc45c88a10bee14bc33b84811cb6197c44c855b08ba4032018c0070a664652009c53502fa40dc0f98915047e31ec018918f2319000600080079182075c413400585e6022c0478cdb1dbe4822000c16f0112023400086791cba0b6c09b811305fa001417380131929001633c82db1cba04dc089808b011e0b7c0b18d26800319dc0cb800502de04940258025000205e41e08087000e0554027870d032a0b847cd90e1016d065612487eb1a222c120aac08f011202346408c9702aa0b7c3fe82f31949001e0438195056606840038d4d0d4a455a0cac1792232279c02787eb053e06ec5538d4c8003065c00281790096009404380890002013c38682012232065401a4201811e02340a18cd4832f00140bc817702de012c0128087011e02240468137002619dc3af8197192e09241884197826e05e4386911909ca065614f8249154e06ec32740058096009404382e305ce41548708249000a04c409b84e50e1a1232002cd19000a1a94351804f223d05be0258025010e0afc3fd412580960094092816f0ff622b20b7c1251116012c045808f19b615043c087e702de39b2092c04b004a023c33c82db032a22b415792051006049445384df10a90656043808b011e14d40be8d2705ce09242f3831918f9058e33c80870116022472e813105b6321c88c89e70fd5012e836804b0402065c0ca8163000a0a841f98d4d18e219e484642a19cba2a9a0b1c19700963fb474f83f48097065404482010002065c045808f011a325c64582df0486329415081a10a720b4c65a8163100620544058811103e0c042fb804a85a7023c04486a9197211242a98cb085430654044808f1916023464b82df194a05dc0cb80870a9a32d455d8c9b060615044564163811e02240aa8163190212dc6594201832a080416b8c8a8403065c0ca820105a60a841fa8321235e2a9c17182d783264c02169c44f19050806044808d07e6090c1568c94832f14d49804195832a02c4045808f0d6618343819301256e065c0fa820111b2235466d877f0f563f9c80b88dc840308042fb85fb202e23f2100c20100a2023c04482d311ca0cd420487630f4a3f9c80b88f685a7022c047808919b61dfc3b387ab08123f9c19a901711d908064588e5d04010afe72e8131057d0806045889111ce48944794195832a4c020ccc5290a4e20e20b2c165206d052606288ac825f04bc7428996825f04bc0a4819902df0bc40b74199825e06640a48e2b0c2a00940a18ab282df050c170414998920522097c0030fa205bc0f681f305a619a4342812f0f7e1e44474820102ea2e22100c00305a619a4097820100b104be169812f02de07cc0f680030fa200a4402855b00b21f745bf42d3825e05bc0f981ed03ea052400186810fa2422c5088a7b17060bb437785f700522eb45cb898f0486405c5118e27174505be09781f50cd205bc4c78a1100522e5c7138045174505be0c787c90e761ef46f986690c26052400187d105a6090c2288fed2132470c1788e2b0c2a17b470383e30d3603a418280a902dd0b4e097866904de285c4ca8029173a389c0228ba884df000c6e5818e825f04bc108c53b08c904be0fa824d0d0208440978029173e2e5a108c003031e1ef46f987bf0f820314014821116fe2e7c5bb421182ae2e4408e8731173908062ad92168333066449f81d7029106660a4818903ae263a0bac2431446405a0a4c17503ea2cfc0cc82db0292265a0ccc17503e61f440f688050cba39240fa8b3f00522cc433f82af1c52369c16b8883024a1d7c6889119168a3efc8c68b271dda2ce423a849482eb2a6c3e88175132e062459f821314e225741568ae302f209ba0bac7d105b6084c72e80530cf23d942408e5d00a6213433c82db1e7a0b5c7b28d91167248142a08b3112ba12c426084df1b4505260c48a9b02ea15040a48b3882eb09041788149031e1efc3bd82e302d2)) (q (ReplayFast.packedGroup 6 0x2fc0f982ad003a03440698fa905b619fc06180c5097212bc2b790b1047a13da062c109264a0ac48108bd5000e000c4718cf481870b0c26182e1220615bc12540c1819a3ea405f82150b3e498c3d99217058207cc06882e105c6050c0c240bf817e03047d487d1054a08542cf803500563ab2060c67f1f521f44152917309863a8a05fc0850f9502f68708078814f1e1454b40a3839e074c4ac409d83a62cf2047c205056230f40b0408d84c62132044c17915c500c63e883ca801b14ec738400982fa2642003c009000e264c01882cb07a60092003c009000e250c006895e800f022401f89610bfa198c00382eb0d3d01ce17581c680632584004800d03a62462011c2ef038d002601189430062264c4bd8009130a14ac01f8961000e0bac08940498b7209f40958aef0f1d008e039860d12f600c44c985fb0012261401f882903da07cc011804913323fb4121901702be0bc45118efb132e26346f085b90e5e19646fd84d904ee185468a4049804624644bd8031132600244c2874d05da2582011c97b0062264c2fd803f00463fb40af8c8305e20122039c009130a25ec0188993066a17ec295803f007a17144b08e3105da2464011925500e500c60fa897b001226143328829128600c44c6808d12320bbc5ca896f011e0b9c0c181be811f08c40fe408d804a05ec0b28026806313e40188919004a022e0a18a6e806300244c2897b12861994018803e801300244af4089984a002402840878fca1af2039c03f03ea008c4c98c8302be012630a826b132d008e0fa8993001a25ec4cc804905e2008c09881de80932664004898505c24044118898d00e63b047dc40238012261419a85fb007e008c4cb827d0c2e2e12011c1f3105220740f687b2801b20a40068469188a008c18a8af704220b72006c009130a01444718045131a491405e80a70f0e3fda004c13b00120abc16e82110276002402489611052051c4c9803f007a17144a180070f3223a462789991176265a004c829028e264c01f897b0bf6002401e832f0b8a00342938e30801b2584414814705d604d44a140099052051c29c84ef00120f7c0a192b5001a0a8c316870d0c020a6a024c4ef03cd00c67288960801b250c00682ef004a2462006c001007e25ec29389931332157c2fa866310461ee43e787950ece1eac3bc874d130a00344a188f5146a25bc193833709de3f2406e898d00e6491448c80491c1a043466d840708ee08cc11a816b03c900364c9899912f61d3409a8984801307cc0f681a6800f17f4175829d0e761c8c43c8304800b150c30e8db88003000401887bf031e021c428808700621f843df800700020014340866d0d0a0bcc7b98615001216342c88089156637a4005c2dd0019002601887bf000237b439680070b9a002c00480c3017e030431087af1d7e3b5c10682b902ba0512044c00100621efc8808862810f00c43df81548063021c0038031128a0222018c03102910226000808703ea00c4003862f022a058a043c08700621c74044809d026e0472044c007000221dc4278867031e400c40d85a309c215bc917886e8063028c01880878ef61c74002808b011e02240468087018a0bac04e8255053a336c07240c5824a0012043c0070c0200043408087018a0712051c03103da05bc1578007037a028a0b7c007010e04ec6a98100818b0004340808706b5028e5b580008063001c0438031018a05bc46980a302de1dec045808f19b623920b7c031018a1dec045808f1fba065c0b78007000a021c0f681f30486405c5a0803502f220540e68842832f023c045877b1fba23540038087032b07b40f9817482df001c04380a2818b1dec045808f023a3f740628137811e022c3bd8fdd0e3a0014044808d05d6095414e80e4823b1c740028089011a21dc1758255053a2172072c859008a217a062c873008a21ea018c7bd1be600c406280e50e3a027443e808f01161dec7ee871d013a21ec002811d024b074c417411d800e021c07740e5811e022c3bd80c51fba001c000808703ea07cc92a88f310c2185445782430655031638e88e7013a07d443b409d800a022404682eb095900c61fc87bd1be61d9438e80050002022404685fb026e027408a888f1ee61854018887705d60962018c0070c0e090c7f690390061027600080030eca04dc2fd8007010e027406286ef0a5e20fc5a7817d229a0b9c12484e4818b001c00282eb05da21dc81c883e813b000400185fb0f7a37cc3e08007000a1984472921505d6047443b4007813a039400388dd0bf60004002814b011e02240c488810726149c06288ed0d121efc3b281d30812212c1938244800f027400080070171039604e80010172001c07240c5800202e426e802911d90276062809d01cb022c00080b9031e1efc3bd808f008a336c47b40c58002001405c809d0116063c3df877b11fa052c043808f19b6074c47b884b02fa404438d80251a520b14072409d800202e404e87a90f82063a04ec001000a02e40b7881b0cfa1984045808f011a027409288d9031e17dc3df85db0ef6156c3288e0111e60c3c4738df50a56211c3c682eb018a21f2092c001017219f40a5808f011202342b3862b024a2fc46b48cb704c23fa2092c0010172021c164921e813b000405c816f1036021c045808f011a04942ad864b0ca202743df877b032e) (q (ReplayFast.packedGroup 6 0x16202ec021008e009c2e38ee10f7e1dc4273805d01722c1419385690cc2182454089c502822b6c737805900de20d456f405d808e008461e82dd1a45003e06580770cc2182402e8569062e019c30a8b05064e003c01087e3008e009c03081a5133e287c525814109ce16ec52186570a82080a030c661160a0c9c2b48047004e0084304806115b22a044e284e702821fd456d8835112d01863348b05064e15a43048beb01ae16f44338d23040a36e479787bd055a02ec7778d55181a334c0db82f70e56194c2b1856500c210f401d80f5057a043c03540d78cc215a402380270c122c6c54d89e10b8e05046dc8b270a82011459c40cb80ee182402e8569062e019c30a8b05064e008406280cb009a0bcc79785bd0b8e2aa2065c021008e009c52f80210b7a36e402380270a82032c0e989c6819718a430481d3139a26c435380450a6227240ea89ca818b19842b48047004e18240d280c5143a28ec4ce81410b76139c5198657008a28da062c4e718bd01de304805d0ad20c5c0338615160a2fac01087e3008e265c03b8047004e00841668047018a074c4e140c5808e01340e989d480ef2c141938569001e182402380270042279454f8b1f149a2b9c2df86d9040a2edc6068141072e1a9c59584171ab5017601080b9008e009c16540479d0a011c0fa8ea7211a1acc304805d160a02bc170405d808e07d402e804703ea3a9c84680c524ce1acc03b81f905c607c454783471bbd03167aa856709720a4203bc04703ea499c75386b322ca42347c7856903f203140f882af00ee032c33b80ea81970d1433b8c20818b1acc2848413206101de0a18f750049011e8b886090d661a9c30486b30c823a1432484f309e219dc0238077082e43da023c449008e031420b8e4d24463442062cb0505f102de12e8142811f1a3462c4059948a035c5968541011e2cd402c80c5019602dc59885bd10ce36e46e787bf0c2a0bc43bd8cad07ae3b4c66d40d7811e2cd402c80c5019615a43048a950cc2014405b804500122c8444f89db16da191c0a087bf064e063c6b386448197016454a808f166a014405b8b331302052c2fc8db9129614fc2a08b6d197e2cb202cc05903ea2cba047ca45016e2cc47428add12ae023c72d8b1480b302dc59880590b72291202cc0b71662016406b855d0d3615fc3c787990e221e6c0658b3301922cd4359905115ba2914102867310e208aa06bc05901922cd40658b33016e2cc42ae8051179e17f40c68a94819717d4331805111d21e4c35c80b719c22cc202cc0591d0a2cd202cc0b7166215742bd866b0b6a03140c780590f7e2c843c88581064e00842348c4513b6073c4ab40c5965e2a542fe80b71dba2cc205bc8a9148a02dc3598f5501fa13645998957018a2c540388a7d165e157c2e286f91642397c0e789da818b396c05bc8a9016e2cbc68b8b3512a202e205bcb35019200840c787bf0f2229142e188e919462cca033c0670c8102462c682f3040a05cc6c44001800209c2035c0011d51014e000911a80870004372402b8002032a010c021005a3a14042802b00423a1401e800303ae2c7a016c8ef007900ae010803d005a00ac73588e2805b13dc33f84790052294424c88e0805736941568cf6804300b40158021010a16c2010c02105b600b401584f70052441427b8085055a335c021847909521a945288c9f22c2031453b856914b500861578053005a00ac042882100422f1c048806b0426035a035c085005a00ac3858821055e00845e3806b03ea02c406c406b80a632a40819133016e04ec133806a80430abc010813b005a00ac04288211d0a13da06bc67f0315008606b802d0056021441084d90e16232406c81f504b645844848251053a094c7428c2f219e008410940d991920abc016802b191a17140ed40d7855e00b4015808510421c2c06b80d900a6327c06e82cb09ee084c01480c081bb182c33c828323c2046a06bc2af005a00ac04288210e1604ec64f906d09ed031616580c184b60624646402d8cfe00b42c3865f005a1f440ee402da12e015c01680bf88f23d92016c029212d00ae01580bf005a15dc0608249089500b605f867f005a498c5f7801b062615bc2b4825e817f19fc05f80c5005a307c8ec8111024205e432f858719f503163e8831301ee00bc00e81052445030600e87d106260e1c8ef84791a2e0d8a05fc7d10cfe07d40f68d1100521ed2016c7d11a2100ae0158033005a007c18f88048057030405f80c505821f4416d867f0056034406a8387095e3ed430c92af09ee29440148a2902b233ec858402b818a1f442d98453018202fc01582db09ee00a469b40cd91760092062c67f018212ec25782d901ae0e1c0738278818300ac042839e805711147d480c1018a033406b802b042e49c4261921f1f6a0a54238823b01c64a7c171804519f5035e25d84b90b3e49c2015c0c1088a00ac3e880e8805702fc7d480c502a249c42cf85a50b4e00ac25f82ad05b64c945ea80070006238c6da40cd8fa20304066916101ae470a066c0c51f52033488192630986196c6ca40cd9f5211142cf927102a22aea062c44501821f442d940c38f66159c0fd40c18212040c0688fa90182030c017801b090a053c90f82a703f60b545718c6b04d2077c12740c3818203347d480bf01860ba425784c305b60ab406240c38182) (ReplayFast.packedGroup 6 0x15608a818f0f7a37cc001807505da0bbc34d8a9700ee015459d40778cd20742035c06b00eb27740eb807c80d73a14176806b00ea18bc59d806705da2cdc03580771eaa13c403e805909e6003c2e2812680d701ac50582ed167101ae03b80670d3a1a6c03589dd141201cc2dc89bb1d0a2734043818d141901ae03b80670d360bb40358b370b723a1456f8087031a2cea03bca4705da269a033c07703ea019a03bc1f500d501d6033806b85de0bb454b406793760bac4ee405f80e21be202dc5cd02961bbc2fb8ab103ea2df202ac5cd0435014e2fa87390f82063c00381cd1429010e02181f30fa217cc0298fed0486405c17882411c5614fc30a85ed115e060c26a8e4280a7063c3df8791000623a42fd89fb03a62ca2021c5fb0bfa26dc0e98bfc807b024c4f1402d987e0adc2fe8ab080170ac405c8601005a002c08a8b2501263fb41218031a1c202f45eb402d808a0ac405c868105ba37fa005c2b10172002c0e9811512a2284200bc7350f06010c029805f0571002e15881150b1a1a040e989a9187a002a002c005147e1834173816905c20bc41428a7521c209a414980172266320c81b8a7310da35bc90485412435005e0028285149a43ac02a400585c20bc400281f5005a29e2002c05b145a0b9c00b8d7f132e0014539817d059900163378a4d05d6361c28e85fd000a29e2016c2e7149a07cc0f6802d14fe21a40e989af02f233c2016c2e702d200841669037042205e45398a65041215045368335150d005e331866514f229b40188020800b16345268005149a0bac3378021006229b4332801714fe180c2b4802d0f9e1de44f4921714e500b62ff863314c9005e5368665149a0bac2fc85610c2e42cc83888de801f008401680170136226c2d183c1001e19d47aa80fd004a16bc0f9838300ea207200bc01701362c6a011c6630bfa072200bc017001e008401e879d008e06040d285b900461af403389c705da2b62011c01700ee008a033c00f008e06040d285b900d63f8201ec01700ee003c0238181007a06942dc927513de0bb458e403d801e011c0c08663002e01dc035878d0bea008e4f78b1d039a00f200bc02100ce003c95b809f15da15040078067256e027c57680230c2e011c0c0855d002e1a6c33787a707b241b4574409f8046185c00781a5008e22dc0c04023801e008c03b81a5008e06042dc855d00ce4adc3598b6320da1c0c5a98b5d037200f200bc1a5002e01dc579806b001e011c0c085b91fc1005e03b8017163a026e0eb803c802f008c0d2807700d6003c30b80b5008e41b40c080170d2a339c3744077801e008c010818c8047003c023803d001e06940358181004601cc35985b90aba019c03b8aa1039a26d47d792b7154606e45524077801e1acc0338e0f039a26d2011c07703021574548806b00ce003c0d280230b72275c95b8e690d66397c58b803d00b206e45894077808e003a035c51b00ce41140074067801e1a9402391950c0206040358e85034a019c03b809b15d22d4c0ad8b5080ef06940078e8500d6011c0c086630be6019c03b8b1b01c22bc203bc067034a003c7428047030201dc0398ad880cf06940078e8500d6183430085f315062aa45558067010d026e30686a5001e4654023852b0a5e026c04f80770a0e2a8a03bc1a5001e011c0c0860118fe01dc58e409f80d6003c5ad8e6913d9026e0078e8515d639a44e34077834a003c742806b008e060456c815b163501ae007860d0c02009474285a30cea3d5430686010d4a465474283850d620fc42d7865d0ae642c460f824f0a2212cc2eb40678d4a003c2dc90470301017605280ab1fda16cc80b8c7502f21c32013c0210171003e0108027017201740138021001d018617182e1135605dc0e0400b840a002a02ec027000307d401089510001009e010805d16ca2bd4013818100c22c7c17985412412036c3f089450f221dec5b88cd1064e019c12281f716bd019e1eb8fbf14ad018657a80270ce20604331805d16ca2ab42fe8b1f05d60bcc6c34027804e036a02ec06113e2017455681a500422bd458f81b50e6e1c7414e804501362d52030c021247d017658f805d03a627c202ec0211b3d003e0648180800b28fc17988690c12265c0fa8a2d000a0bac018805114da19948598a7f0ad22c1431981bf064e29940a089af02f6022a002c0270599000600786a3008e009c01086090cd230f402e806100ce39943df87c50f921c74387873b00d60a741758f0d05e60bd40e989c70b8e07641178eef05e2271c4e882e100da0014118800104aa095c36885ff013d01ae010800b14c208140e989be80cf07e40f880210fa21364033810709da48046118f0c80cf3e040808d1c80c3011c0d284e9008e009c2d5805d004202e4582832703f207c42b486090fa2031430a8ab30bd23d8468480610a0a1424123810117d215f471240618c12008405c85690bd22c140238027081a2a2c11b405d804202e458283270ad218243308047004e01740d2899f143e292c0a084e7148639e473787bf00b21dc40378835148d01760238027004202e458285690c120c9c330805d16362a444eb886702821efc5898771008a39bc58b805924b201ba02ec0470b8e3b843df877b004e008405c8b050ad21824193866100ba2a6c4f080d70282185459382b50bd239bc59c83d71d2a)))) (q (q (ReplayFast.packedGroup 6 0xc0c787bf0f22019403189d9039e255203ac18f0f7e0bb46ab806100850196001818f0f7e1e44032806311d2018403a8b2903ae25e203ac03d00ca2e7c81c802280cb000c0c787bf0f2223a402c80750d360194625407580b2063c03087bf0b3a48b2034c3e31f2d0186030826f04e9018613a803d042201840008e7f008a008c0348b9f039e260a034cb9f14090186000846900c2223401e827500d20f8c03a81ed08d207cc5a585e10c8501d6154816680d300f4000846900c23114309842108463aec3518cd880c3000401e82750fa20cf41a6817f07ed01560c787bd1be6000c7158e771c82185402a403d8192062403d803d00a2149c28e85290046018410f8133027219fc618406180ea26da01ec57b018200f403e802301921f4403d818f000606242bd80690a3215047208b1105e2018449c4069807a01f401180c90fa201ec0c787bf0ef61dc400184eb03ae2ff429d8e4f0a82390422b806905e226ac02c407d8af608645fe81d70a3100f60648003007a1bba03dc57b004a030203ace7f000101c60b4817905be379c7ee403d8132063c3df8791000600f434d857b00e22db40ab812b13c60c9c474857f1382156c6008b9f004501c601280990d3601960008edd194604ba01ec69d0d3615ec0008e7f0192000c0c787bf0f221dec01e813b036214e436b85830046066c0b490c280c717ec51340098012022a02ac9770045014e0228a31032a2ae2009c0131b3d01360228022807307d43098269050a008473f87df052e0b9c0b482e105e2013401c8b43142a2e6c176852d060a014c70a404d96922e8458783050e6e1dec0228727004500e60fa855f0071010674389b080030084000400b8cfe1eec02080be80030004005401783a62722005c0c9009a005c00589cf039a253a00bc68121a2005a026c681002e2b84868800a802f005c00784e720061ef46f980b9009a253c4ad8f7300160bac30a8c831279005e00784e70d02400c3e4873b0f7a1cac6f982dd01721734026894f03d2256c73688eb060a00fc4fc844104e61aec07c801709ee0244310404d83ae003c273868105ba2924042807109ee309a016c2f3009a221c45e4023805a011c02a802300ea003c031845d1645018e01686b300c901560118b37005a1acc523895900c601d400780710b8a008c02a80590662138c1da87510f221dc437990ff051e3e6459d40759cb600b2031c0551cd200b2011c02d008e39540168e850046075c4a6405f8486181c1708a75154e0a4c68a402380c6008c02a805f005a01d4359807b00fa1c0c5c9407d805a017c03a807b00460814158858d1316015461e857b1cb6003c98089d3010a0cc40388c0480f7008c158807c80bf01541588023128a017c0eb898880bf40a42af802d1eaa1364011860d05e60ac42bd805509e24c0429d8e5b001e274c2e2807b12fa017c5b9407b805a1acc4788dab21c206b203ac5b90101008e011851b005a1acc168805480470bcc03180230f09018e0eb803e805b018c02a8075005a02e403d824d0116022203dc07b00ea00b405c807d928a015203dc06300ea00b405c805501162b12031c075019200b60318055005a01d40fa807d0bea2cdc0eb807a810f1834058813f0a761f447088177050d01f603a818f0f7a37cc3df8e97005a47cc09780550fa200840f9838100fa07ba031c087005b018c02a802500aa026c0318075031e1efc33080510116029c0c48fbd0f1a00b4010807500aa18040c48b370fa2063c3e4873b08d21f1c44e829f05e20a0204dc06300ea026c0c480a6813701543e881470113395459b406380aa018c29c80f10041018e031821100a9018e0fa807500aa02245d2809b00c6320a044c075031e1efc001808902a62e040ab8b92811301d400181f50112063c3de8df30f7e1e4403b812f170216545c9408980ea022430a8f2f05e2026c7f6827a81373fb45d2408980aa02246418ba481130154641827a810f01542e6802480fb20741c1808880eb2cf4035c1d7000d019e31b8dd080cb397c02a405b8662003a02ac05b1cb6015202dc05b00c9015602d806500d6019c04380550d5625f403e8075177e003c4ac841f131600844a682f30046063449d408783ae028c4ee407d934e291c0e6803e80eb003c03585c500cd01ae02d804700cb027450740278c1211a43198f0b06960d142b48b69044229aa000c001004d016e33487d100b60454001818f00421ef46f9806500d6181c7f6824308a20bc417e82fb1c5601fc30a8e070bda010c23183e301d20aa46ba406b80b601ac0c4822c80d7016c08a818f0f7e01548d480751375019602d806500d6074c506406b80b609bc08a406580aa2cec8e881a280b7019c032802700aa07d40f882cf1c9601f40358ac900b63c2c2348ac7119e185c17082f1116901f60fa802700aa01ac4a585f90bfe2e04785834b08d22da421182211ffe0dc2035c05120563182032c065004200040058b0680cb019c3e885690c0607d4330915b037e18cc1938d1f02a608c403289a7144a050452e40658cc201942de8ac714162ce47288b7e80cb318433080551dc21bbc3e487c10e762d9c0358065137617fc4fa406580ca01d60e98a9680cb198403281b5164501ae4e68a8903fa2be2033ca09166e07344c3405580ce01d41768b3700aa01ac03a82ed1679) (ReplayFast.packedGroup 6 0x1dfc3d5906f0219020e1ec8cda810300141714023808a00c4011402ba61202c429d86b3000a00ac3e88fed051224540f982e317f205dc452400f872a003a03fc391001d01b6036800e80fb0e74007407b8732003a03bc5c5001d01d61c7800e80df0ea4007406b8666003a034c38d001d019e1d2800e80cb136c007406389f21532011c5150045018628b802280bf0fac011405387da008a024c183004501160be80228083121c01140398912008a018c535004500ae306813e802b182c0f140139fda001600281f50269001601c806105e21f4400282e703ea07cc0f68001002a004c0bc80350056017c01e80310d620132018c5b90ffd00ae03081ed0fa207cc173801502f200d40fa8001000a0bc4306800700fe120c0ff802b009a09a42dc8191006100ae030802103da1f440f982e7002a05e401a8bc505f60874306807f005616cc1bb81ff009a36cc0208193055a1094085404180c207d4000800503e60b9c00a817903fe01342dc860d00fe001c1788031827a0aba00ac06103e607d41738bc5000a1f4401c860d00620bec010821d002a082c0c28efb055e3d0475980411c8e37bc1be83ce8083001c5eb826901fe2fb200ac1f5000207b40f9800505ce1f445118053065600f402080151bfa0cd4024804c8073018430680450fa22f1417381f500c6082c0c28df1055e3acc01c82690152019403385b305b9019e5538021208238f472c406580c2183401c826901522f1402280630fa208e42f692930c8500e60228bc505ce018c0c2860d04ca37bc034803880c743ac108828480c3018412188fa80c30194030800f04860b7c145860d00420bfc55381c311a201ac011806704c2018a035c6490d46145487c851280cf00f427c854107e6376c020c04b03a60102032c2df1b16015200ac05903a60052031ce3903390186121803d05be0a2c04a823105e2183403081f50002018c237821d08ce16cc0328a190099019633781ca80c7190c11886150eae14fc32486a300c61454289832118d9018e2a0802280c307d4022802308d200f400086430c2a15043ab403d80ba00f2000c0012145014e00080528073000401c405d800201aa002c0010009001e000800680ab0004165404d8002265a025c0011655010600089fc807b00045a4402d80022b0a014c001153d009e0008a4c802f000453640158002281a005d0530045000e23d802280031a0400a800b000207d40044001802e000c000801500161f4430087fb0546050c1708a75154e4384149820f014234542bb805708d202b200bc00305560052001c00b0c02000400a800b0006063c3df877b002e050c0c787c90e761efc3bd80030016000400a802905ce0b840b4817902fa0bc40118e2b0c2a17ac2f689370cba0f5c1a88fdd157a3c3402c40178fa240e4121805d202e008c8e1909918e205a40bc8abb0c4a31cc2f68a3907ae478c8054015802a07d40254015802e000c00a809313ee074c5924015802a002c9798cee802f005c0018001004e323200bc0150016495402a4015809607d401e801514c6002c2b48603000200a4330915b004e020c0288327002e0104442802d0bfe2bea016c051007a002c014802d036a17fc39b873916ee1dc43e08372808327840a08b26802f26fc0e98a9a802b005c14b8029007a002c0258c3d03e207e42b492f300021a048ad83410029005e02581f50052013431485bd1dde00f43348001004e211463780170bfe01040e98a80802f005c56d404d8b7a358a01ec00b1946000200ac2dd006a0abc5ab81191dc64152005c03d0c1202e401e81f103f207d40c787bd1be61efc74b800b0d46146c00a80af009a33fc0128060809b02e40c78a9d0cd245b4356401583ea000429d8026801700f40fa8001009a009c02680b9007a07c40fc81f50002063c3de8df30f7e3a5c00a800b0d3601864e087d123e6030c531400b800207e40fa80b919fe21d40df88750002063c3df877b1c9604440b480230e4e002c915401583d60052026cdd1007b00f4025c003191900f605c8025007a063c3e8804b0026008a025c7c1000615048db8b11016a2e641ec8b74807b011405c8023031e021c3e0861e80570aa437a4029807a07d4014804d00520a6401e8681173e00ac273800f1cfe019c4d2402b973e150428e8029053200f48018e4f11f21fd43df8457086a0bc430a827f0ef603ec0d4804b07ae025c27e850108ee05b437e802b10b63224415404b9ca632b401289a48053018426e90030f7e1ef43b8877b1be600a4011854100de1b843938f331c9e45dc47c86fd035e10ec1fd827f01f6215c015402980c21374292803d0532012c4cd89a30bfe16ac014404b804a05ec979804a80c300f43e880610046018c077802480c701840118001007a0a6415d89a480c3000414c803d0a8201844d189a501663b846dc87c10c2a46dc1eb83d9195a26b2030c03d0d02010e0048024807b000c524800303ae24a2014cb0d01da193200ac05101e60d3c00a4003800600f405a8115000600a401e4003807a0b1c0c787bd1be61efc3c887c1000600f433088e900ca018c02c80430bf6014435c82ed00ee2812021c06300b2018403289f305da19a400180431ae1018e032803d03da07cc001818f0f7e1e44474806100c601ec03e807510762e7c0ba802280fb074c4fd407b80c2)) (q (ReplayFast.packedGroup 5 0x39a401083c1010a00fc00180090cee30dc0088c508027000400280071cd200841e08085007e000c004800b186500463468e5f001b0d740fc8faa80170004734906d00160002004c00900020044033807518861a3400640118002311c034808f001b397c0238374801301bc03f915c800f00840048285016e001a005c04706b900260008007010a00841e08e69030e00142d187d116ae08a4156800900163404606806d0eba043c5f680108017000433b807d00ea01ec604800b180900260008007010a00842d18b57055a1d7433b800504520f0473487d117da0024112822700ea01ec60c8c1500171a3484b85891e0e015c72f8587203633ca004c001030e002c08782070dda3a740968129006e01ac01d80651876023c72f8faa800f000433b80010042168c00482af078202140d58047212e00340038c8d00ee016c6bc8c3b0446353a006c001000a008405e8079050a0b8c06888fb04da05c426b400b9b7e3412004c001055a4162003c05903ae033a002c0010cee3eb43e8800511fe001c0048fb5095e39d2004c0010042168c8e7856f033e034c03c86431ce6465464f4007800219dc7d687d1000a23fc1c3912b1f5234da002c021000a0354222845300f2190a002c001000619dc0178fad0fa2006c61082ad029a00841e08485024601241c380631f6a159c06184d10d1a0014321800714ea0b8400a8c9e800f006c0468640800b008456940039a1e000602a80050086005c003800d001211d40058003000a009401180010bfa198c0a188bb05c20b9c02682f102d2004c175854112fd004e01385410e4e16e45e8400d801a013c00f8019003a14e474d400d80160014012884d0fa207ec17380450c0200bc01985770025002e002800d001601340fd80c70052002400380050fa2009401180010bfa198c00e802f00662f041248439053e05a41eb807100561df41758793189e009a014ce5f018e00143e8802508f23ff401686350052204c704802f19bd00b67fe875519be0784407400380a20014012851d03d6000a015c51f1c15004e01a8249126e17bc22780de800701140018baf0a7201140098bc11c5e066a014d1db10262b540f081bb1781008e002805d0051005e0028dd4801300140168017004a00240058051000201340398058801700140664007808a1f440188005004a002c003805f0046018422a8d8280174a7c1734007806200140128013178206740cd8319118a00d4173800b0072045c42481c300c2001c07f85e724ae12d408f8d06802701040298060800b00140228080800b02040b4802b000a01740254005800a004c01e400583ea0004002855f0106) (q (ReplayFast.packedGroup 2 0x24005800f001a0ebc03e917a801f41b4000400d800219dc734800c8017000400280071cd200841e08085007e000c004800f001630ea007c001000a001c73480210782021401f80030012168c009807b001e002c6028c3917e6164c3468e5f193e234417f8c2d03ae06ca007c001002601ec0078005000e) (ReplayFast.packedGroup 0 0x8e5b0006001c46440038002001c00280211cd20f04042803f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32762 : (runProg 6 (evenMask 217) (s32762,get4 s32762 0) p32762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h48 h63 h64 h76 h82 h84 h90 h93 h94 h96 h107 h112 h116 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32762 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3998 u76 76) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,Z5015,Z922,Z922⟩,⟨Z1937,(R Z6777 u116 116),Z1937,Z1937⟩,(R u126 (R u120 Z2800 120) 126)⟩,⟨⟨(R Z189 u76 76),Z4239,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1158 71),(R Z5209 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6911,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3071⟩,⟨⟨(R u71 Z363 71),Z4714,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u16 Z1609 16),Z5468,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R Z2319 u61 61),(R Z7225 u116 116),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3472⟩,⟨⟨(R u93 Z641 93),(R Z4863 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u107 Z1799 107),Z5728,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2584 u18 18),(R Z7716 u116 116),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4036 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,(R Z5061 u84 84),Z969,Z969⟩,⟨Z1971,(R Z6841 u28 28),Z1971,Z1971⟩,(R Z2848 u56 56)⟩,⟨⟨Z270,(R Z4427 u96 96),Z270,Z270⟩,⟨(R Z1205 u56 56),Z5247,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2180,(R Z6994 u28 28),Z2180,Z2180⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z4756 u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1703 65),(R Z5598 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2356 62),(R Z7290 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3531⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4909 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1830,Z5784,Z1830,Z1830⟩,⟨Z2656,(R (R Z7761 u28 28) u116 116),Z2656,Z2656⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4084,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,(R (R Z5115 u84 84) u96 96),Z1056,Z1056⟩,⟨(R u7 Z1997 7),Z6864,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u120 (R Z2926 u116 116) 120)⟩,⟨⟨(R u7 Z309 7),(R Z4463 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1372,Z5273,Z1372,Z1372⟩,⟨(R u107 Z2228 107),Z7042,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3337⟩,⟨⟨Z493,(R Z4780 u76 76),Z493,Z493⟩,⟨Z1741,(R Z5639 u96 96),Z1741,Z1741⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z7591 u28 28),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3633⟩,⟨⟨(R u71 Z749 71),Z4933,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1853,Z6715,Z1853,Z1853⟩,⟨Z2680,Z7802,Z2680,Z2680⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4165 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z1108 82),(R Z5143 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2053 u56 56),Z6885,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z329 71),Z4546,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5437 u96 96),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2256,(R Z7143 u116 116),Z2256,Z2256⟩,Z3386⟩,⟨⟨(R u16 Z557 16),(R (R Z4836 u76 76) u96 96),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1761,Z5681,Z1761,Z1761⟩,⟨(R u57 Z2518 57),Z7636,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3670⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4986 u96 96),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1899,Z6741,Z1899,Z1899⟩,⟨Z2757,(R Z7844 u116 116),Z2757,Z2757⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4006 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,Z5030,Z935,Z935⟩,⟨Z1949,Z6814,Z1949,Z1949⟩,(R u126 (R u120 Z2809 120) 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4318 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z5214,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6925,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R Z4738 u76 76) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1663 1),Z5483,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2330,(R (R Z7255 u28 28) u116 116),Z2330,Z2330⟩,Z3503⟩,⟨⟨(R u16 Z653 16),(R Z4878 u76 76),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1818,Z5743,Z1818,Z1818⟩,⟨(R u82 Z2605 82),(R Z7737 u28 28),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4044 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,(R Z5068 u84 84),Z989,Z989⟩,⟨Z1975,(R Z6845 u28 28),Z1975,Z1975⟩,(R u120 Z2857 120)⟩,⟨⟨Z289,(R Z4432 u96 96),Z289,Z289⟩,⟨(R u120 Z1224 120),Z5253,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2187 u122 122),Z7016,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z461 u26 26),(R (R Z4762 u76 76) u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1714,(R Z5604 u96 96),Z1714,Z1714⟩,⟨(R u62 (R u48 Z2364 48) 62),(R (R Z7360 u28 28) u116 116),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3550⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4915 u84 84),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1834,Z5828,Z1834,Z1834⟩,⟨(R Z2660 u116 116),Z7769,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4102,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u93 Z1067 93),(R (R Z5121 u84 84) u96 96),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2013 71),Z6868,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u120 (R Z2930 u116 116) 120)⟩,⟨⟨(R u7 Z316 7),Z4482,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1376,Z5288,Z1376,Z1376⟩,⟨(R u107 Z2234 107),Z7050,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3353⟩,⟨⟨(R Z518 u43 43),(R Z4802 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1749,(R Z5648 u96 96),Z1749,Z1749⟩,⟨(R u107 Z2438 107),(R (R Z7595 u28 28) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3645⟩,⟨⟨(R u48 (R u16 Z765 16) 48),Z4955,(R u48 (R u16 Z765 16) 48),(R u48 (R u16 Z765 16) 48)⟩,⟨Z1862,Z6723,Z1862,Z1862⟩,⟨(R Z2689 u56 56),(R Z7817 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5151 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u120 Z2068 120),(R Z6891 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z333 71),Z4570,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5443,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u48 Z2260 48),(R Z7150 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3413⟩,⟨⟨Z599,(R Z4843 u76 76),Z599,Z599⟩,⟨Z1765,Z5694,Z1765,Z1765⟩,⟨(R u121 Z2538 121),(R Z7676 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3677⟩,⟨⟨(R u65 Z853 65),Z4992,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,Z6745,Z1905,Z1905⟩,(R Z2766 u125 125),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4011 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,Z5042,Z942,Z942⟩,⟨Z1954,Z6822,Z1954,Z1954⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4347,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5235 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2157,Z6964,Z2157,Z2157⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u1 Z392 1),(R Z4743 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1675 1),Z5497,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2342 u125 125),(R Z7270 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3515⟩,⟨⟨Z683,(R Z4890 u76 76),Z683,Z683⟩,⟨Z1822,Z5763,Z1822,Z1822⟩,⟨Z2620,(R Z7744 u28 28),Z2620,Z2620⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4063,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5090 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R Z6854 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2877 u127 127)⟩,⟨⟨Z293,(R Z4447 u96 96),Z293,Z293⟩,⟨Z1341,Z5260,Z1341,Z1341⟩,⟨(R u107 Z2219 107),Z7022,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u90 Z472 90),(R Z4769 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1726,(R Z5612 u96 96),Z1726,Z1726⟩,⟨(R u126 Z2380 126),(R Z7568 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3610⟩,⟨⟨(R u7 Z720 7),Z4922,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1838,Z5858,Z1838,Z1838⟩,⟨(R Z2664 u116 116),(R Z7780 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4131 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1090,(R Z5128 u84 84),Z1090,Z1090⟩,⟨(R u71 Z2021 71),Z6874,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z320 71),Z4514,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1388 u89 89),Z5301,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u107 Z2238 107),Z7100,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3372⟩,⟨⟨(R u107 Z538 107),(R Z4809 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1753,Z5658,Z1753,Z1753⟩,⟨(R u48 (R u16 Z2461 16) 48),Z7612,(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,Z3653⟩,⟨⟨(R u16 Z772 16),Z4961,(R u16 Z772 16),(R u16 Z772 16)⟩,⟨(R Z1868 u116 116),Z6727,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2731,(R Z7825 u116 116),Z2731,Z2731⟩,Z3874⟩⟩,⟨⟨⟨Z161,Z4210,Z161,Z161⟩,⟨(R u7 Z1137 7),(R Z5167 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u112 112),Z6895,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z337 7),Z4626,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1553,Z5449,Z1553,Z1553⟩,⟨(R u107 Z2271 107),Z7158,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3427⟩,⟨⟨(R Z623 u29 29),(R Z4849 u76 76),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R Z1789 u43 43),Z5703,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2547 121),(R Z7692 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z5000,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1920,(R Z6754 u28 28),Z1920,Z1920⟩,(R Z2771 u125 125),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4030 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),Z5049,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1963,Z6835,Z1963,Z1963⟩,(R u63 Z2839 63)⟩,⟨⟨Z247,(R Z4423 u96 96),Z247,Z247⟩,⟨Z1184,(R Z5241 u96 96),Z1184,Z1184⟩,⟨Z2164,Z6985,Z2164,Z2164⟩,(R u62 Z3191 62)⟩,⟨⟨(R u65 Z418 65),(R Z4749 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1695 65),(R Z5592 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2347 u125 125),(R Z7276 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3524⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4899 u76 76),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1826,Z5775,Z1826,Z1826⟩,⟨Z2635,(R (R Z7752 u28 28) u116 116),Z2635,Z2635⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4079,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1049 u29 29),(R Z5096 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1992 7),Z6859,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u120 Z2914 120)⟩,⟨⟨Z298,(R Z4455 u96 96),Z298,Z298⟩,⟨(R Z1362 u28 28),Z5266,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2223 107),Z7026,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3321⟩,⟨⟨Z484,(R Z4774 u76 76),Z484,Z484⟩,⟨Z1734,(R Z5627 u96 96),Z1734,Z1734⟩,⟨(R u126 Z2393 126),Z7585,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3616⟩,⟨⟨(R u71 Z742 71),Z4927,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1846,(R Z6621 u116 116),Z1846,Z1846⟩,⟨Z2670,Z7798,Z2670,Z2670⟩,Z3833⟩⟩,⟨⟨⟨Z88,(R Z4147 u84 84),Z88,Z88⟩,⟨(R Z1101 u18 18),(R Z5136 u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u48 Z2032 48),(R Z6879 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z325 71),Z4531,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1393 u89 89),(R Z5431 u96 96),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2242,(R Z7126 u116 116),Z2242,Z2242⟩,Z3380⟩,⟨⟨Z550,(R (R Z4830 u76 76) u96 96),Z550,Z550⟩,⟨Z1757,Z5666,Z1757,Z1757⟩,⟨(R (R u48 Z2475 48) u64 64),Z7622,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3661⟩,⟨⟨(R u48 (R u16 Z778 16) 48),(R Z4980 u96 96),(R u48 (R u16 Z778 16) 48),(R u48 (R u16 Z778 16) 48)⟩,⟨Z1879,Z6735,Z1879,Z1879⟩,⟨(R Z2743 u61 61),(R Z7832 u116 116),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3878⟩⟩,⟨⟨⟨Z165,Z4222,Z165,Z165⟩,⟨(R u7 Z1145 7),(R Z5181 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6899 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4642,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1574 u29 29),Z5456,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2295,(R Z7170 u116 116),Z2295,Z2295⟩,Z3443⟩,⟨⟨(R u93 Z631 93),(R Z4855 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u107 Z1793 107),Z5713,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2556,(R Z7710 u116 116),Z2556,Z2556⟩,Z3733⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5007,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1924,Z6760,Z1924,Z1924⟩,(R u62 Z2781 62),(R (R Z3980 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3999 u76 76) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,Z5016,Z924,Z924⟩,⟨Z1942,(R Z6808 u28 28),Z1942,Z1942⟩,(R u126 Z2803 126)⟩,⟨⟨(R Z190 u84 84),Z4240,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1161 71),Z5210,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6912,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z4733 u76 76) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u16 Z1614 16),Z5469,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2320 u61 61),(R Z7238 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3498⟩,⟨⟨(R u93 Z644 93),(R Z4864 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u107 Z1805 107),Z5738,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2585 u18 18),Z7723,(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4041 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,(R Z5062 u84 84),Z976,Z976⟩,⟨Z1972,(R Z6842 u28 28),Z1972,Z1972⟩,(R u120 Z2852 120)⟩,⟨⟨Z286,(R Z4429 u96 96),Z286,Z286⟩,⟨(R Z1206 u56 56),Z5248,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2183 u122 122),(R (R Z6999 u28 28) u116 116),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z436 u89 89),(R (R Z4757 u76 76) u84 84),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u65 Z1704 65),(R Z5600 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2358 62),(R Z7292 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3534⟩,⟨⟨Z705,(R Z4910 u84 84),Z705,Z705⟩,⟨Z1831,Z5823,Z1831,Z1831⟩,⟨Z2657,(R Z7763 u28 28),Z2657,Z2657⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4091,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1058 93),(R (R Z5116 u84 84) u96 96),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2007 71),Z6865,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u120 (R Z2927 u116 116) 120)⟩,⟨⟨(R u7 Z310 7),Z4473,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1373,Z5275,Z1373,Z1373⟩,⟨(R u107 Z2230 107),(R Z7043 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3341⟩,⟨⟨Z514,(R Z4782 u76 76),Z514,Z514⟩,⟨Z1743,(R Z5641 u96 96),Z1743,Z1743⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z7592 u28 28),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3641⟩,⟨⟨(R u71 Z751 71),Z4935,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1855,Z6718,Z1855,Z1855⟩,⟨Z2681,Z7808,Z2681,Z2681⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4167 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z1109 82),(R Z5144 u84 84),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2057,Z6888,Z2057,Z2057⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z330 71),Z4558,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5438 u96 96),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2257,Z7145,Z2257,Z2257⟩,Z3388⟩,⟨⟨(R u16 Z559 16),(R Z4838 u76 76),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1762,Z5683,Z1762,Z1762⟩,⟨(R u57 Z2521 57),(R (R Z7650 u28 28) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3671⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4987 u96 96),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1900,Z6742,Z1900,Z1900⟩,⟨Z2758,(R Z7849 u116 116),Z2758,Z2758⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4007 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,Z5031,Z938,Z938⟩,⟨Z1950,Z6815,Z1950,Z1950⟩,(R u126 (R u120 Z2812 120) 126)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4319 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z5216,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z6926,Z2136,Z2136⟩,Z3107⟩,⟨⟨(R Z386 u80 80),(R Z4739 u76 76),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u1 Z1666 1),Z5484,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2332,Z7265,Z2332,Z2332⟩,Z3505⟩,⟨⟨(R u16 Z654 16),(R Z4879 u76 76),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1819,Z5745,Z1819,Z1819⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z7739 u28 28) u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4049 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z5069 u84 84),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1976,(R (R Z6846 u28 28) u116 116),Z1976,Z1976⟩,(R u120 Z2858 120)⟩,⟨⟨Z290,(R Z4438 u96 96),Z290,Z290⟩,⟨(R (R Z1229 u84 84) u96 96),Z5254,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2188 u122 122),Z7017,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z462,(R (R Z4763 u76 76) u84 84),Z462,Z462⟩,⟨Z1718,(R Z5606 u96 96),Z1718,Z1718⟩,⟨(R u62 Z2365 62),Z7370,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3572⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4916 u84 84),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1835,Z5833,Z1835,Z1835⟩,⟨(R Z2661 u116 116),(R Z7774 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4107,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,(R (R Z5122 u84 84) u96 96),Z1072,Z1072⟩,⟨(R u71 Z2016 71),Z6869,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z317 7),Z4494,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1377,Z5290,Z1377,Z1377⟩,⟨(R u107 Z2235 107),(R Z7051 u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3355⟩,⟨⟨(R Z519 u43 43),(R Z4803 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1750,Z5653,Z1750,Z1750⟩,⟨(R u107 Z2440 107),(R Z7596 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3647⟩,⟨⟨(R u48 (R u16 Z768 16) 48),Z4956,(R u48 (R u16 Z768 16) 48),(R u48 (R u16 Z768 16) 48)⟩,⟨(R Z1865 u116 116),Z6724,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2691 u56 56),(R Z7821 u116 116),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3866⟩⟩,⟨⟨⟨Z141,(R Z4203 u96 96),Z141,Z141⟩,⟨Z1129,(R Z5152 u84 84),Z1129,Z1129⟩,⟨Z2069,Z6892,Z2069,Z2069⟩,(R u57 Z3020 57)⟩,⟨⟨Z334,Z4574,Z334,Z334⟩,⟨(R u62 Z1515 62),Z5444,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u48 Z2261 48),Z7153,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3422⟩,⟨⟨Z603,(R Z4844 u76 76),Z603,Z603⟩,⟨Z1771,Z5696,Z1771,Z1771⟩,⟨(R u121 Z2541 121),(R Z7688 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩,⟨⟨(R u65 Z856 65),Z4996,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1911,(R Z6746 u116 116),Z1911,Z1911⟩,(R Z2767 u125 125),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4018 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z5043,Z943,Z943⟩,⟨Z1955,(R Z6829 u28 28),Z1955,Z1955⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4356,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5236 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2159,(R Z6969 u116 116),Z2159,Z2159⟩,(R Z3120 u122 122)⟩,⟨⟨(R u1 Z398 1),(R Z4745 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1689 65),(R Z5587 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2344 u125 125),Z7273,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3517⟩,⟨⟨Z685,(R Z4892 u76 76),Z685,Z685⟩,⟨Z1823,Z5764,Z1823,Z1823⟩,⟨Z2623,(R (R Z7746 u28 28) u116 116),Z2623,Z2623⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4071 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1027,(R Z5091 u84 84),Z1027,Z1027⟩,⟨(R u7 Z1986 7),Z6856,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u120 Z2908 120)⟩,⟨⟨Z294,(R Z4450 u96 96),Z294,Z294⟩,⟨Z1355,Z5262,Z1355,Z1355⟩,⟨(R u107 Z2220 107),Z7023,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z473,(R (R Z4771 u76 76) u96 96),Z473,Z473⟩,⟨Z1727,(R Z5613 u96 96),Z1727,Z1727⟩,⟨(R u126 Z2382 126),(R Z7578 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3611⟩,⟨⟨(R u7 Z722 7),(R Z4924 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1840,Z6029,Z1840,Z1840⟩,⟨Z2665,Z7788,Z2665,Z2665⟩,Z3824⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4138 u84 84) u96 96),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1092,(R Z5132 u84 84),Z1092,Z1092⟩,⟨(R u71 Z2022 71),Z6875,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z321 71),Z4515,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1389 u89 89),Z5303,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u107 Z2239 107),(R Z7105 u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3373⟩,⟨⟨(R Z540 u76 76),(R (R Z4826 u76 76) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1754,Z5659,Z1754,Z1754⟩,⟨(R u48 (R u16 Z2463 16) 48),Z7613,(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,Z3654⟩,⟨⟨(R u48 (R u16 Z774 16) 48),Z4962,(R u48 (R u16 Z774 16) 48),(R u48 (R u16 Z774 16) 48)⟩,⟨(R Z1869 u116 116),(R Z6729 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2735,Z7827,Z2735,Z2735⟩,Z3875⟩⟩,⟨⟨⟨Z162,Z4211,Z162,Z162⟩,⟨(R u7 Z1139 7),(R Z5170 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6896,Z2083,Z2083⟩,(R u57 Z3033 57)⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4627,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u63 Z1560 63),Z5450,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u107 Z2276 107),(R Z7161 u116 116),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3428⟩,⟨⟨(R Z625 u29 29),(R Z4851 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1790 u43 43),Z5709,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2548 121),(R Z7694 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5002,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1921,Z6756,Z1921,Z1921⟩,Z2772,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4031 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z5052,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1965,Z6836,Z1965,Z1965⟩,(R u63 Z2840 63)⟩,⟨⟨Z267,(R Z4424 u96 96),Z267,Z267⟩,⟨Z1187,(R Z5242 u96 96),Z1187,Z1187⟩,⟨Z2173,Z6986,Z2173,Z2173⟩,(R u62 Z3192 62)⟩,⟨⟨(R u65 Z422 65),(R (R Z4751 u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1698 65),(R Z5593 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2348,Z7278,Z2348,Z2348⟩,Z3527⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4904 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1827,Z5777,Z1827,Z1827⟩,⟨Z2651,(R Z7753 u28 28),Z2651,Z2651⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4080,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1051 93),(R Z5097 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1993 7),(R Z6861 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u120 Z2920 120)⟩,⟨⟨(R u7 Z304 7),(R Z4456 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1363 u28 28),Z5269,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2224 107),(R Z7029 u116 116),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3322⟩,⟨⟨(R u90 Z485 90),(R Z4776 u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1735,(R Z5628 u96 96),Z1735,Z1735⟩,⟨(R u126 Z2394 126),(R Z7588 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3619⟩,⟨⟨(R u71 Z745 71),Z4929,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1848,(R Z6645 u116 116),Z1848,Z1848⟩,⟨Z2674,Z7799,Z2674,Z2674⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4149 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u18 18),(R Z5138 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u48 Z2035 48),(R Z6881 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z326 71),Z4532,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1424 90),(R Z5432 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 Z2253 48),(R Z7130 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3382⟩,⟨⟨(R u16 Z551 16),(R (R Z4832 u76 76) u96 96),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1758,Z5667,Z1758,Z1758⟩,⟨Z2507,(R Z7625 u116 116),Z2507,Z2507⟩,Z3663⟩,⟨⟨(R u16 Z779 16),(R Z4981 u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1893,Z6737,Z1893,Z1893⟩,⟨(R Z2744 u61 61),Z7834,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3879⟩⟩,⟨⟨⟨Z166,Z4223,Z166,Z166⟩,⟨(R u7 Z1146 7),(R Z5183 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z6900,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4674,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u93 Z1590 93),Z5459,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2310,(R Z7172 u116 116),Z2310,Z2310⟩,Z3445⟩,⟨⟨Z632,(R Z4857 u76 76),Z632,Z632⟩,⟨Z1794,Z5715,Z1794,Z1794⟩,⟨Z2560,Z7712,Z2560,Z2560⟩,Z3735⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5008,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1925,Z6761,Z1925,Z1925⟩,(R u62 Z2789 62),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4002 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,Z5017,Z926,Z926⟩,⟨Z1945,Z6810,Z1945,Z1945⟩,(R u126 Z2806 126)⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4246,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z5211,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6915 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z4734 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5471,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2323,(R Z7246 u116 116),Z2323,Z2323⟩,Z3500⟩,⟨⟨Z647,(R Z4866 u76 76),Z647,Z647⟩,⟨(R u107 Z1808 107),Z5739,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2586 u18 18),(R Z7728 u116 116),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4042 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,(R Z5065 u84 84),Z977,Z977⟩,⟨Z1973,(R Z6843 u28 28),Z1973,Z1973⟩,(R u120 Z2854 120)⟩,⟨⟨Z287,(R Z4430 u96 96),Z287,Z287⟩,⟨(R Z1207 u56 56),Z5250,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2185 u122 122),Z7003,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u126 Z3207 126)⟩,⟨⟨Z440,(R (R Z4758 u76 76) u84 84),Z440,Z440⟩,⟨Z1706,(R Z5602 u96 96),Z1706,Z1706⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z7322 u28 28),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3545⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4911 u84 84),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1832,Z5824,Z1832,Z1832⟩,⟨Z2658,(R (R Z7764 u28 28) u116 116),Z2658,Z2658⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4092,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1060 93),(R (R Z5117 u84 84) u96 96),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2010 71),Z6866,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u120 Z2928 120)⟩,⟨⟨(R u7 Z314 7),Z4474,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1374,Z5286,Z1374,Z1374⟩,⟨(R u107 Z2232 107),Z7046,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3351⟩,⟨⟨(R Z515 u43 43),(R (R Z4800 u76 76) u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1744,(R Z5643 u96 96),Z1744,Z1744⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z7593 u28 28),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3642⟩,⟨⟨(R Z754 u80 80),(R Z4953 u96 96),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1857,Z6720,Z1857,Z1857⟩,⟨Z2682,(R Z7810 u116 116),Z2682,Z2682⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z1114 82),(R Z5146 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u120 Z2059 120),Z6889,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z331 71),Z4559,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5439 u96 96),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2258,Z7146,Z2258,Z2258⟩,Z3390⟩,⟨⟨Z561,(R Z4839 u76 76),Z561,Z561⟩,⟨Z1763,Z5685,Z1763,Z1763⟩,⟨(R u57 Z2522 57),Z7667,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3672⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4989 u96 96),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1902,Z6743,Z1902,Z1902⟩,⟨Z2761,(R Z7851 u116 116),Z2761,Z2761⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4008 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,Z5032,Z940,Z940⟩,⟨Z1951,(R Z6816 u116 116),Z1951,Z1951⟩,(R u126 (R u120 Z2813 120) 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4322,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z5217,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2145,Z6960,Z2145,Z2145⟩,Z3116⟩,⟨⟨Z387,(R Z4740 u76 76),Z387,Z387⟩,⟨(R u1 Z1672 1),Z5486,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2336,Z7266,Z2336,Z2336⟩,Z3506⟩,⟨⟨(R u16 Z663 16),(R Z4881 u76 76),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1820,Z5748,Z1820,Z1820⟩,⟨Z2613,(R Z7741 u28 28),Z2613,Z2613⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4051 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z994 u18 18) u28 28),(R Z5071 u84 84),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1977,Z6848,Z1977,Z1977⟩,Z2863⟩,⟨⟨Z291,(R Z4439 u96 96),Z291,Z291⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5256,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u107 Z2216 107),(R Z7020 u116 116),(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z463 u26 26),(R (R Z4764 u76 76) u84 84),(R Z463 u26 26),(R Z463 u26 26)⟩,⟨Z1723,(R Z5609 u96 96),Z1723,Z1723⟩,⟨(R u62 Z2367 62),Z7378,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3574⟩,⟨⟨(R u7 Z716 7),(R Z4917 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1836,Z5853,Z1836,Z1836⟩,⟨(R Z2662 u116 116),Z7776,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R (R Z5125 u84 84) u96 96),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z6870,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z318 71),Z4498,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1384,Z5298,Z1384,Z1384⟩,⟨(R u107 Z2236 107),Z7096,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3357⟩,⟨⟨(R u107 Z532 107),(R Z4805 u76 76),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1751,Z5655,Z1751,Z1751⟩,⟨(R (R Z2451 u112 112) u127 127),Z7605,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3649⟩,⟨⟨(R u16 Z770 16),Z4958,(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1866,Z6725,Z1866,Z1866⟩,⟨Z2719,Z7822,Z2719,Z2719⟩,Z3868⟩⟩,⟨⟨⟨Z157,Z4206,Z157,Z157⟩,⟨(R u7 Z1132 7),(R Z5155 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2072 120),Z6893,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z335 7),Z4575,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1516 62),Z5446,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2262,(R Z7156 u116 116),Z2262,Z2262⟩,Z3424⟩,⟨⟨(R Z620 u29 29),(R Z4845 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1787 u43 43),Z5698,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2542 121),(R Z7689 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z4997,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1914,Z6751,Z1914,Z1914⟩,(R Z2769 u125 125),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4019 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z5045,Z958,Z958⟩,⟨Z1957,Z6831,Z1957,Z1957⟩,Z2825⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4362,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,(R Z5237 u96 96),Z1177,Z1177⟩,⟨Z2161,(R Z6972 u28 28),Z2161,Z2161⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u1 Z401 1),(R Z4746 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u65 Z1692 65),(R Z5588 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2345 u125 125),Z7274,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3519⟩,⟨⟨Z687,(R Z4894 u76 76),Z687,Z687⟩,⟨Z1824,Z5766,Z1824,Z1824⟩,⟨Z2632,(R Z7749 u28 28),Z2632,Z2632⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4074,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1030,(R Z5092 u84 84),Z1030,Z1030⟩,⟨(R u7 Z1987 7),Z6857,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u120 Z2912 120)⟩,⟨⟨Z295,(R Z4451 u96 96),Z295,Z295⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨(R u107 Z2221 107),Z7024,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3318⟩,⟨⟨(R u90 Z476 90),(R Z4772 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1729,(R Z5615 u96 96),Z1729,Z1729⟩,⟨(R u126 Z2384 126),Z7581,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3613⟩,⟨⟨(R u7 Z723 7),Z4925,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1844,(R Z6409 u28 28),Z1844,Z1844⟩,⟨Z2668,(R Z7792 u116 116),Z2668,Z2668⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4142 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1097 u18 18),(R Z5133 u84 84),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u71 Z2023 71),(R Z6876 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z322 71),Z4523,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1390 u89 89),Z5305,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u107 Z2240 107),Z7112,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3375⟩,⟨⟨(R u16 Z547 16),(R (R Z4827 u76 76) u96 96),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1755,Z5661,Z1755,Z1755⟩,⟨(R u48 (R u16 Z2467 16) 48),(R Z7616 u116 116),(R u48 (R u16 Z2467 16) 48),(R u48 (R u16 Z2467 16) 48)⟩,Z3656⟩,⟨⟨(R u48 (R u16 Z776 16) 48),Z4964,(R u48 (R u16 Z776 16) 48),(R u48 (R u16 Z776 16) 48)⟩,⟨(R Z1870 u116 116),Z6731,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2740 u61 61),(R Z7828 u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3876⟩⟩,⟨⟨⟨Z163,Z4212,Z163,Z163⟩,⟨(R u7 Z1141 7),(R Z5178 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z6897,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z340 7),Z4634,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u63 Z1563 63),Z5452,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2282,(R Z7165 u116 116),Z2282,Z2282⟩,Z3430⟩,⟨⟨Z626,(R Z4853 u76 76),Z626,Z626⟩,⟨(R Z1791 u43 43),Z5711,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2550 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3712⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5004,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1922,Z6757,Z1922,Z1922⟩,(R u62 Z2777 62),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4034 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R Z5058 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1966,(R Z6839 u28 28),Z1966,Z1966⟩,(R u63 Z2842 63)⟩,⟨⟨Z268,(R Z4425 u96 96),Z268,Z268⟩,⟨Z1193,(R Z5243 u96 96),Z1193,Z1193⟩,⟨Z2175,(R Z6990 u116 116),Z2175,Z2175⟩,(R u62 Z3193 62)⟩,⟨⟨(R u65 Z424 65),(R (R Z4753 u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1700 65),(R Z5594 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z7285 u116 116),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3528⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4906 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1828,Z5779,Z1828,Z1828⟩,⟨Z2652,(R (R Z7757 u28 28) u116 116),Z2652,Z2652⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1053,(R Z5098 u84 84),Z1053,Z1053⟩,⟨(R u7 Z1995 7),Z6862,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u120 Z2924 120)⟩,⟨⟨(R u7 Z306 7),(R Z4461 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1365 u28 28),Z5271,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2225 107),(R Z7032 u116 116),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3326⟩,⟨⟨(R u90 Z486 90),(R Z4778 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1739,(R Z5630 u96 96),Z1739,Z1739⟩,⟨(R Z2396 u112 112),(R Z7589 u28 28),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3620⟩,⟨⟨(R u71 Z746 71),Z4931,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1849,Z6713,Z1849,Z1849⟩,⟨Z2675,Z7800,Z2675,Z2675⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4151 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1103 82),(R Z5140 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u48 Z2041 48),(R Z6883 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z327 71),Z4539,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5433 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u48 Z2254 48),(R (R Z7135 u28 28) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3384⟩,⟨⟨(R u16 Z553 16),(R (R Z4833 u76 76) u96 96),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1759,Z5668,Z1759,Z1759⟩,⟨(R u57 Z2509 57),Z7627,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3666⟩,⟨⟨Z811,(R Z4983 u96 96),Z811,Z811⟩,⟨Z1894,(R Z6738 u28 28),Z1894,Z1894⟩,⟨(R Z2745 u61 61),(R Z7838 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3880⟩⟩,⟨⟨⟨Z180,Z4231,Z180,Z180⟩,⟨(R u7 Z1148 7),(R Z5185 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6909,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z344 7),Z4679,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1591 93),Z5465,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2316 u61 61),(R Z7217 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3446⟩,⟨⟨(R u93 Z635 93),(R Z4860 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u107 Z1796 107),Z5726,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2581,Z7713,Z2581,Z2581⟩,Z3737⟩,⟨⟨Z917,Z5010,Z917,Z917⟩,⟨Z1928,(R Z6762 u116 116),Z1928,Z1928⟩,(R u62 Z2790 62),(R Z3991 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4004 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z928,Z5019,Z928,Z928⟩,⟨Z1948,Z6811,Z1948,Z1948⟩,(R u126 Z2807 126)⟩,⟨⟨Z194,Z4248,Z194,Z194⟩,⟨(R u71 Z1165 71),Z5212,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R Z6922 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z4736 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1659,Z5482,Z1659,Z1659⟩,⟨Z2325,(R Z7253 u28 28),Z2325,Z2325⟩,Z3501⟩,⟨⟨Z652,(R Z4877 u76 76),Z652,Z652⟩,⟨Z1814,Z5741,Z1814,Z1814⟩,⟨(R u82 Z2596 82),(R Z7734 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4043 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R Z5067 u84 84),Z980,Z980⟩,⟨Z1974,(R Z6844 u28 28),Z1974,Z1974⟩,(R u120 Z2855 120)⟩,⟨⟨Z288,(R Z4431 u96 96),Z288,Z288⟩,⟨(R u120 Z1212 120),Z5252,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2186 u122 122),Z7009,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z453,(R (R Z4760 u76 76) u84 84),Z453,Z453⟩,⟨Z1712,(R Z5603 u96 96),Z1712,Z1712⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z7356 u28 28),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3547⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4913 u84 84),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1833,Z5826,Z1833,Z1833⟩,⟨Z2659,(R (R Z7768 u28 28) u116 116),Z2659,Z2659⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4099,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1064 93),(R (R Z5119 u84 84) u96 96),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2012 71),(R Z6867 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u120 (R Z2929 u116 116) 120)⟩,⟨⟨(R u7 Z315 7),Z4475,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1375,Z5287,Z1375,Z1375⟩,⟨(R u107 Z2233 107),Z7049,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3352⟩,⟨⟨(R Z517 u43 43),(R Z4801 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1746,(R Z5645 u96 96),Z1746,Z1746⟩,⟨(R u63 Z2415 63),(R Z7594 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3644⟩,⟨⟨(R u16 Z761 16),Z4954,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1859,(R Z6721 u28 28),Z1859,Z1859⟩,⟨Z2686,(R Z7813 u116 116),Z2686,Z2686⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z1121 82),(R Z5149 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u120 Z2062 120),Z6890,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3018⟩,⟨⟨(R u71 Z332 71),Z4567,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5441 u96 96),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u48 Z2259 48),Z7147,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3412⟩,⟨⟨(R u16 Z564 16),(R Z4841 u76 76),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1764,Z5693,Z1764,Z1764⟩,⟨(R u121 Z2535 121),Z7668,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3675⟩,⟨⟨(R u65 Z849 65),Z4991,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,Z6744,Z1903,Z1903⟩,Z2764,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4010 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z941,Z5034,Z941,Z941⟩,⟨Z1952,(R Z6819 u28 28),Z1952,Z1952⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4331,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5218,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R Z6961 u28 28),Z2151,Z2151⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u1 Z389 1),(R Z4741 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1674 1),Z5495,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2339,Z7267,Z2339,Z2339⟩,Z3512⟩,⟨⟨(R u16 Z667 16),(R Z4889 u76 76),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1821,Z5762,Z1821,Z1821⟩,⟨Z2619,(R Z7743 u28 28),Z2619,Z2619⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z996 u18 18) u28 28),(R (R Z5089 u84 84) u96 96),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u7 Z1981 7),Z6849,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2864⟩,⟨⟨Z292,(R Z4446 u96 96),Z292,Z292⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5258,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u107 Z2217 107),Z7021,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z464 u26 26),(R (R Z4766 u76 76) u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1724,(R Z5611 u96 96),Z1724,Z1724⟩,⟨(R u62 Z2368 62),(R Z7381 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3609⟩,⟨⟨(R u7 Z719 7),(R Z4919 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1837,Z5855,Z1837,Z1837⟩,⟨(R Z2663 u116 116),Z7777,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3821⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4123 u84 84),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1079,(R Z5127 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z6872 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z319 71),Z4506,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1386,Z5299,Z1386,Z1386⟩,⟨(R u107 Z2237 107),(R Z7097 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3359⟩,⟨⟨(R u107 Z535 107),(R Z4807 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1752,Z5657,Z1752,Z1752⟩,⟨(R u48 (R u16 Z2458 16) 48),(R Z7610 u116 116),(R u48 (R u16 Z2458 16) 48),(R u48 (R u16 Z2458 16) 48)⟩,Z3651⟩,⟨⟨(R u48 (R u16 Z771 16) 48),Z4960,(R u48 (R u16 Z771 16) 48),(R u48 (R u16 Z771 16) 48)⟩,⟨(R Z1867 u116 116),Z6726,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2722,Z7823,Z2722,Z2722⟩,Z3873⟩⟩,⟨⟨⟨Z160,Z4207,Z160,Z160⟩,⟨(R u7 Z1135 7),(R Z5166 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2075 120),Z6894,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4582,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u62 Z1520 62),Z5448,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u107 Z2270 107),Z7157,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3425⟩,⟨⟨Z621,(R Z4847 u76 76),Z621,Z621⟩,⟨Z1788,Z5700,Z1788,Z1788⟩,⟨(R u121 Z2544 121),(R Z7690 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3707⟩,⟨⟨(R u82 Z897 82),Z4998,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1919,Z6753,Z1919,Z1919⟩,(R Z2770 u125 125),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4026 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,Z5047,Z961,Z961⟩,⟨Z1961,Z6832,Z1961,Z1961⟩,(R u63 Z2836 63)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4422 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R Z5239 u96 96),Z1182,Z1182⟩,⟨Z2162,Z6976,Z2162,Z2162⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u65 Z415 65),(R Z4747 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1694 65),(R Z5590 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2346 u125 125),Z7275,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3521⟩,⟨⟨Z696,(R Z4896 u76 76),Z696,Z696⟩,⟨Z1825,Z5774,Z1825,Z1825⟩,⟨Z2634,(R Z7750 u28 28),Z2634,Z2634⟩,Z3782⟩⟩,⟨⟨⟨Z35,Z4075,Z35,Z35⟩,⟨(R Z1044 u29 29),(R Z5094 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1990 7),Z6858,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u120 Z2913 120)⟩,⟨⟨Z296,(R Z4454 u96 96),Z296,Z296⟩,⟨Z1361,Z5264,Z1361,Z1361⟩,⟨(R u107 Z2222 107),(R Z7025 u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3319⟩,⟨⟨(R u90 Z483 90),(R Z4773 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1731,(R Z5626 u96 96),Z1731,Z1731⟩,⟨(R u126 Z2391 126),Z7584,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3615⟩,⟨⟨(R u7 Z725 7),Z4926,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1845,(R Z6441 u116 116),Z1845,Z1845⟩,⟨Z2669,Z7797,Z2669,Z2669⟩,Z3830⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4145 u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1098 u18 18),(R Z5134 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2030,Z6878,Z2030,Z2030⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z324 71),Z4524,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1391 u89 89),Z5308,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u107 Z2241 107),(R Z7116 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3376⟩,⟨⟨Z548,(R (R Z4828 u76 76) u96 96),Z548,Z548⟩,⟨Z1756,Z5664,Z1756,Z1756⟩,⟨(R u48 (R u16 Z2472 16) 48),(R Z7621 u116 116),(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,Z3658⟩,⟨⟨(R u48 (R u16 Z777 16) 48),(R Z4979 u96 96),(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨Z1871,Z6732,Z1871,Z1871⟩,⟨(R Z2741 u61 61),(R Z7830 u116 116),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3877⟩⟩,⟨⟨⟨Z164,Z4215,Z164,Z164⟩,⟨(R u7 Z1143 7),(R Z5179 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),Z6898,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u7 Z341 7),Z4635,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u63 Z1571 63),Z5454,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7168 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3441⟩,⟨⟨(R u93 Z628 93),(R Z4854 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1792,Z5712,Z1792,Z1792⟩,⟨(R u121 Z2551 121),Z7698,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3713⟩,⟨⟨(R u82 Z909 82),Z5006,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1923,Z6759,Z1923,Z1923⟩,(R u62 Z2780 62),(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4035 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R (R Z5060 u84 84) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1968,(R Z6840 u28 28),Z1968,Z1968⟩,(R u63 Z2843 63)⟩,⟨⟨Z269,(R Z4426 u96 96),Z269,Z269⟩,⟨Z1199,(R Z5245 u96 96),Z1199,Z1199⟩,⟨Z2177,(R Z6993 u28 28),Z2177,Z2177⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4755 u76 76) u84 84) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1701 65),(R Z5596 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2354 62),(R Z7288 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3530⟩,⟨⟨(R Z703 u94 94),(R (R Z4908 u84 84) u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1829,Z5781,Z1829,Z1829⟩,⟨Z2655,(R Z7760 u28 28),Z2655,Z2655⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4083,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1054 93),(R Z5100 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1996 7),Z6863,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u120 (R Z2925 u116 116) 120)⟩,⟨⟨(R u7 Z308 7),(R Z4462 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1366 u28 28),Z5272,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2226 107),Z7040,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3328⟩,⟨⟨(R Z488 u76 76),(R Z4779 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1740,(R Z5638 u96 96),Z1740,Z1740⟩,⟨Z2401,(R Z7590 u28 28),Z2401,Z2401⟩,Z3632⟩,⟨⟨(R u71 Z748 71),Z4932,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1851,Z6714,Z1851,Z1851⟩,⟨Z2676,(R Z7801 u116 116),Z2676,Z2676⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4159 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R Z5142 u84 84),Z1105,Z1105⟩,⟨(R u48 Z2045 48),Z6884,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z328 71),Z4540,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1487 93),(R Z5435 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u48 Z2255 48),Z7137,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3385⟩,⟨⟨Z555,(R (R Z4834 u76 76) u96 96),Z555,Z555⟩,⟨Z1760,Z5670,Z1760,Z1760⟩,⟨(R u57 Z2512 57),(R Z7628 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3668⟩,⟨⟨(R u1 Z823 1),(R Z4985 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z6740,Z1897,Z1897⟩,⟨Z2755,(R Z7842 u116 116),Z2755,Z2755⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4232,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5188 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6910,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 Z361 71),Z4702,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5467,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2318 u61 61),Z7220,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3449⟩,⟨⟨(R u93 Z637 93),(R Z4862 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1797,Z5727,Z1797,Z1797⟩,⟨(R Z2582 u18 18),Z7714,(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3738⟩,⟨⟨Z919,Z5013,Z919,Z919⟩,⟨Z1931,Z6772,Z1931,Z1931⟩,(R u62 Z2792 62),(R Z3992 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32762 ok32762)
