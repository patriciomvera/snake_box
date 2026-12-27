import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s40770 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342697) (lf 882806691967041556) (lf 90117)) (node (lf 15235063971) (lf 1026919677798285336) (lf 15235063971) (lf 15235063971)) (node (lf 1017928978064244931) (lf 8043735279319965663286) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1908841) (lf 1130496974890811412) (lf 1908841) (lf 1908841))) (node (node (lf 221195) (lf 819740903148535836) (lf 8560289140584953397286) (lf 221195)) (node (lf 1044936279761125512) (lf 1032216) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535388921869) (lf 15301640250) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007221) (lf 134701180829732) (lf 2007221) (lf 2007221))) (node (node (lf 1812127763) (lf 12214255627) (lf 1812127763) (lf 1812127763)) (node (lf 1369121227842879504) (lf 126454307012636) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1531270608053633044) (lf 1008922873220038740) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211529) (lf 134704134553680) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 117656804900950) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614297269) (lf 98964502691892) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364418639) (lf 1117019159881777254) (lf 69825364418639) (lf 69825364418639)) (node (lf 3424567) (lf 828752500516749320) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138823) (lf 3449251) (lf 738672806958759958) (lf 1138823)) (node (lf 125905692565667) (lf 119852807700504) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758931077) (lf 9150593966940080570422) (lf 13758931077) (lf 13758931077)) (node (lf 7449960491) (lf 1103466581167652886) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552868493) (lf 1116978478823964700) (lf 999906881764573252) (lf 112711552868493)) (node (lf 95669055742090) (lf 819740897981153308) (lf 95669055742090) (lf 95669055742090)) (node (lf 1695823) (lf 116561118134336) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 1103489671985922086) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801122323) (lf 1138746) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959840787) (lf 819749698637578284) (lf 3959840787) (lf 3959840787)) (node (lf 16577716439) (lf 1008923971389489238) (lf 16577716439) (lf 16577716439)) (node (lf 3326223) (lf 134703328313412) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 15301959780) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559221) (lf 9150539922645040398388) (lf 12953559221) (lf 12953559221)) (node (lf 15101321437) (lf 1130494775062216712) (lf 15101321437) (lf 15101321437)) (node (lf 3195205) (lf 5682263784414951669772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 85770966892568) (lf 882806692101259286) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 1008922871206674456) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638077637) (lf 963875879145439290) (lf 15638077637) (lf 15638077637)) (node (lf 69826438291503) (lf 137998776188950) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81605370723245044590002182) (lf 94566456066055) (lf 1044957166320730182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 85770363158556) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 1026926275271098432) (lf 16040845519) (lf 16040845519)) (node (lf 2056381) (lf 1130511270018580522) (lf 2056381) (lf 2056381))) (node (node (lf 117110136348821) (lf 112159515033676) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 8412670155297269645356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909905947) (lf 123159932829786) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490077) (lf 1130517869235929162) (lf 3490077) (lf 3490077))) (node (node (lf 6375596059) (lf 16643981323) (lf 6375596059) (lf 6375596059)) (node (lf 96114251522628260181950494) (lf 12080463924) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007331) (lf 1130525561388253192) (lf 15504007331) (lf 15504007331)) (node (lf 3211601) (lf 6272568601973985820684) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 119855827861528) (lf 8560054952304818077732) (lf 188423)) (node (lf 12416508041) (lf 1026943867054456856) (lf 12416508041) (lf 12416508041)) (node (lf 58829979607107) (lf 116556688949306) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007251) (lf 1130511268944838682) (lf 2007251) (lf 2007251))) (node (node (lf 139273) (lf 1116991672963498036) (lf 139273) (lf 139273)) (node (lf 7449600047) (lf 9150539909450900865052) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 119860458373196) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 1130514568956166192) (lf 3162371) (lf 3162371))) (node (node (lf 118209782145171) (lf 14227767307) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 94566456573996) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 126458870415456) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 6124985639985762959368) (lf 3195179) (lf 3195179))) (node (node (lf 6510092313) (lf 1116978477548142616) (lf 6510092313) (lf 6510092313)) (node (lf 869299194305118384) (lf 7527136373262611120182) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1099005867796758692) (lf 134702523580428) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3473755) (lf 6124994653782087483412) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 999900282278887444) (lf 155659)) (node (lf 12013887651) (lf 98964502642712) (lf 12013887651) (lf 12013887651)) (node (lf 11953868503918561476612) (lf 8043744286519220420662) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 197920146923622) (lf 138001058529300) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 1269899) (lf 954848892238331932) (lf 1044936280029069354) (lf 1269899)) (node (lf 32438747504683) (lf 774704904928591900) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388872717) (lf 126452293746746) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 1130517866685792292) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 116557292929082) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 1116978477951549468) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832803989) (lf 1026937271729553492) (lf 14832803989) (lf 14832803989)) (node (lf 3326217) (lf 138004280049768) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 14630469639) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 8412580087702768582708) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424395685918) (lf 16644030584) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440955) (lf 8191102041038283653128) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3219847) (lf 7231871356900223533078) (lf 1204363)) (node (lf 15369347237) (lf 8456192024) (lf 15369347237) (lf 15369347237)) (node (lf 125908377247941) (lf 1035927976967716918) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 1103473178237517846) (lf 876645) (lf 876645))) (node (node (lf 6346382602072256233604) (lf 819749699241558060) (lf 122058139484230) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 8264961085922410414108) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 117660629778496) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 1103496269055787046) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46730922074117) (lf 954868683179196480) (lf 46730922074117) (lf 46730922074117)) (node (lf 12282388643) (lf 1116987273641410604) (lf 12282388643) (lf 12282388643)) (node (lf 15101255893) (lf 125358687682646) (lf 15101255893) (lf 15101255893)) (node (lf 3211543) (lf 1130525565414785092) (lf 3211543) (lf 3211543))) (node (node (lf 846763051944411276) (lf 15436144742) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 117659824472116) (lf 12685058205) (lf 12685058205)) (node (lf 17248821457) (lf 134702523547656) (lf 17248821457) (lf 17248821457)) (node (lf 3211591) (lf 6493920523659648335884) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 98965106622488) (lf 1044936278686892054) (lf 4630814725)) (node (lf 15503515811) (lf 1117009263874179096) (lf 15503515811) (lf 15503515811)) (node (lf 15637979273) (lf 105560230330426) (lf 15637979273) (lf 15637979273)) (node (lf 16040902830) (lf 1130517865746268182) (lf 16040902830) (lf 16040902830))) (node (node (lf 1695889) (lf 98965375107124) (lf 1695889) (lf 1695889)) (node (lf 846771849111306380) (lf 8412580074508629049372) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513254010252525584) (lf 126456722931776) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007261) (lf 1130525563669954602) (lf 2007261) (lf 2007261))) (node (node (lf 954862087519248530) (lf 1117004867103031372) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 30239992635415) (lf 117659287601196) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224209946) (lf 1026940570264436826) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277089) (lf 1130534361910591562) (lf 3277089) (lf 3277089))) (node (node (lf 4362330141) (lf 774704900767711256) (lf 4362330141) (lf 4362330141)) (node (lf 12886466734) (lf 1116991672091082804) (lf 12886466734) (lf 12886466734)) (node (lf 57731139264549) (lf 1130534357481406472) (lf 57731139264549) (lf 57731139264549)) (node (lf 3375445) (lf 8559964867118130970636) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1237127) (lf 125353386082328) (lf 1071957877390688292) (lf 1237127)) (node (lf 11879620745) (lf 123153758814232) (lf 11879620745) (lf 11879620745)) (node (lf 113813212455107) (lf 14362001466) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023635) (lf 1130525562596212762) (lf 2023635) (lf 2023635))) (node (node (lf 663569) (lf 100064886734902) (lf 663569) (lf 663569)) (node (lf 16040468655) (lf 9150548916650155622428) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 125358016593996) (lf 14430150867) (lf 14430150867)) (node (lf 3227907) (lf 1130525564072607792) (lf 3227907) (lf 3227907))) (node (node (lf 117659959222406) (lf 981902375571374166) (lf 117659959222406) (lf 117659959222406)) (node (lf 105015642742935) (lf 819754092120686644) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 15033417824) (lf 14832804045) (lf 14832804045)) (node (lf 3211569) (lf 8191020976244990836744) (lf 3211569) (lf 3211569))) (node (node (lf 10625756967207314882576) (lf 864785690750451736) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 1153027620231119024) (lf 864791191127326774) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731273252903) (lf 1130514566540247052) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277151) (lf 8191029990041315360788) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3391859) (lf 6125012669280108625942) (lf 548883)) (node (lf 55528894275619) (lf 963870381587218456) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758931139) (lf 9150548930943806783542) (lf 13758931139) (lf 13758931139)) (node (lf 16712016103) (lf 134700107087892) (lf 16712016103) (lf 16712016103))) (node (node (lf 42334217805837) (lf 981870490002604060) (lf 936849889374634032) (lf 42334217805837)) (node (lf 58827831894059) (lf 7084360458003596869660) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 136347898544186) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800631) (lf 1130534359360454692) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 119855827861562) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 810742498040643628) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641470487) (lf 14228111444) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260685) (lf 138001460543550) (lf 3260685) (lf 3260685))) (node (node (lf 119857237680266) (lf 1117012563684425818) (lf 119857237680266) (lf 119857237680266)) (node (lf 1116998273120780468) (lf 864790092957876276) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1008928926708973774) (lf 1130484879457419272) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277119) (lf 101164197134344) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 3408255) (lf 8560036930209727168534) (lf 1597603)) (node (lf 99517413499013) (lf 105560230330392) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687883331) (lf 12214681654) (lf 56630687883331) (lf 56630687883331)) (node (lf 827437) (lf 1103478675795738646) (lf 827437) (lf 827437))) (node (node (lf 7527046286980775231620) (lf 954857684640038923) (lf 1071967774337515594) (lf 7527046286980775231620)) (node (lf 3020251173) (lf 864776894657544220) (lf 3020251173) (lf 3020251173)) (node (lf 6375989319) (lf 981890280339488832) (lf 6375989319) (lf 6375989319)) (node (lf 17249018103) (lf 1103509463195516966) (lf 17249018103) (lf 17249018103))) (node (node (lf 46732801122309) (lf 1035933476472012864) (lf 46732801122309) (lf 46732801122309)) (node (lf 169328347856932) (lf 864785693569187884) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711950551) (lf 1035945570495938646) (lf 16711950551) (lf 16711950551)) (node (lf 3326231) (lf 138002265882694) (lf 3326231) (lf 3326231))) (node (node (lf 8117414155484147122316) (lf 126452293746699) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823350956091) (lf 119858847760436) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181475939) (lf 1103489669972656136) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 666609715362562060) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 3892510731) (lf 8191291199919214952470) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 1026938369496236056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1908873) (lf 981896874993221690) (lf 1908873) (lf 1908873)) (node (lf 131407076245678) (lf 1103512760656707606) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695879) (lf 963869285364187188) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 8486421093999130017820) (lf 3288719399) (lf 3288719399)) (node (lf 14027448525) (lf 136352327729216) (lf 14027448525) (lf 14027448525)) (node (lf 69826438225983) (lf 134702523875376) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237015) (lf 981901273039798283) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 981879285223211052) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029675210) (lf 14630600794) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227941) (lf 1103512764549021776) (lf 3227941) (lf 3227941))) (node (node (lf 1946361873) (lf 864776894657298456) (lf 1946361873) (lf 1946361873)) (node (lf 4362592305) (lf 963870381587251254) (lf 4362592305) (lf 4362592305)) (node (lf 7047258149) (lf 1130485979237498892) (lf 7047258149) (lf 7047258149)) (node (lf 3539285) (lf 828753600296828940) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9739988966106397196292) (lf 196619) (lf 882806693175001126) (lf 9739988966106397196292)) (node (lf 15637717129) (lf 1117018059967332376) (lf 15637717129) (lf 15637717129)) (node (lf 8043708269824413548682) (lf 1026940568519524410) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056371) (lf 1130496975964553252) (lf 2056371) (lf 2056371))) (node (node (lf 14026940557) (lf 954863182198259723) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 119857237147676) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 13691076684) (lf 14698602707) (lf 14698602707)) (node (lf 3318163) (lf 1130534360165761072) (lf 3318163) (lf 3318163))) (node (node (lf 1677893641) (lf 1026938371845161046) (lf 1677893641) (lf 1677893641)) (node (lf 7010591510958326464662) (lf 8264961099116549947444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 15301689444) (lf 1826911) (lf 1826911)) (node (lf 3326257) (lf 6493929528659879837704) (lf 3326257) (lf 3326257))) (node (node (lf 2885984291) (lf 1116987273641295896) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 7896125297933001785398) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 1130534357749841932) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440993) (lf 6493947549655459119124) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 6125057705276382412822) (lf 1138821)) (node (lf 11611185315) (lf 12214255640) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311491) (lf 981884782781349942) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908965) (lf 1130525562193559572) (lf 1908965) (lf 1908965))) (node (node (lf 81000834017453136398098442) (lf 85771235967004) (lf 936853188446388286) (lf 81000834017453136398098442)) (node (lf 90068884532267569981440010) (lf 810733701947621404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936861435992506508) (lf 7896161332227578953792) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130791) (lf 134702523793446) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 7114014727) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 7084369473998944649260) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 119861129461846) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211535) (lf 1130525565012131902) (lf 3211535) (lf 3211535))) (node (node (lf 1946378261) (lf 15033171979) (lf 1946378261) (lf 1946378261)) (node (lf 1414164371814629402) (lf 8265096207105371308084) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610177982670) (lf 1130488177992351752) (lf 122610177982670) (lf 122610177982670)) (node (lf 3408193) (lf 1071957875511640072) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 9059893259) (lf 7453250300183650320406) (lf 1409359877)) (node (lf 1368103) (lf 963882476215304216) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 12214845494) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61030076833871) (lf 1103486372377247766) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 253959) (lf 11543830572) (lf 1044957171689521246) (lf 253959)) (node (lf 97318390292621) (lf 1008892084880883740) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 123158187999296) (lf 14966989007) (lf 14966989007)) (node (lf 9445854497302812360888) (lf 1130500274902138922) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 117108525670547) (lf 12885426187) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517816152213) (lf 8412634126500250615852) (lf 99517816152213) (lf 99517816152213)) (node (lf 2040021) (lf 1117010363788755030) (lf 2040021) (lf 2040021)) (node (lf 3244315) (lf 134705744511046) (lf 3244315) (lf 3244315))) (node (node (lf 516127) (lf 136348770959466) (lf 516127) (lf 516127)) (node (lf 69823216705583) (lf 1008905281033994292) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504023779) (lf 1130514566271811592) (lf 15504023779) (lf 15504023779)) (node (lf 3260747) (lf 8559955859918876213260) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221666949) (lf 116557292929048) (lf 8560054946807259938842) (lf 13221666949)) (node (lf 15637733541) (lf 1008926169741606936) (lf 15637733541) (lf 15637733541)) (node (lf 50032947060803) (lf 13690830906) (lf 50032947060803) (lf 50032947060803)) (node (lf 1666396739890462770) (lf 1130496975293464602) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1140957193) (lf 12080021511) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 8265096193911231774748) (lf 4228243499) (lf 4228243499)) (node (lf 15101206673) (lf 116561923440716) (lf 15101206673) (lf 15101206673)) (node (lf 17249018081) (lf 1103489672657010736) (lf 17249018081) (lf 17249018081))) (node (node (lf 84022336846697872777953286) (lf 1035944471588290644) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 9150611975841031946284) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 1117012562812010586) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260711) (lf 1130534363252768862) (lf 3260711) (lf 3260711))) (node (node (lf 6509797393) (lf 1008892084880637976) (lf 6509797393) (lf 6509797393)) (node (lf 141300197744825) (lf 1035927976698921014) (lf 141300197744825) (lf 141300197744825)) (node (lf 1099005867797004484) (lf 1130494775330652172) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3490135) (lf 855785093665898508) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122437) (lf 774704906874748956) (lf 999900283486847014) (lf 1122437)) (node (lf 15637880969) (lf 1117019159478976536) (lf 15637880969) (lf 15637880969)) (node (lf 981897982089117834) (lf 119855223881786) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224480056518695862450) (lf 138001058660388) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 936845489248239752) (lf 1035927978913873974) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1450033) (lf 123155772080156) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 8043744303011894837332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3514795) (lf 16443179078) (lf 3514795) (lf 3514795))) (node (node (lf 50029725442067) (lf 14362402902) (lf 50029725442067) (lf 50029725442067)) (node (lf 9076653869361651826838) (lf 819754096684089396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701911) (lf 15301853284) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506485) (lf 8191029983444245594120) (lf 3506485) (lf 3506485))) (node (node (lf 6644097059) (lf 864790088797028376) (lf 6644097059) (lf 6644097059)) (node (lf 14161584323) (lf 112162400469046) (lf 14161584323) (lf 14161584323)) (node (lf 1071984270166999206) (lf 1103472078591655956) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3178857) (lf 7010510426915794632724) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 101165002440724) (lf 155653)) (node (lf 11476983971) (lf 98963160465432) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 954863183674900534) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 1103478675661520916) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 352267) (lf 819740903416971292) (lf 8781650069469870669862) (lf 352267)) (node (lf 1044936280432230536) (lf 6641602571436743295004) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 42336231399437) (lf 125352782102586) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 137999715713060) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 1116992772206690358) (lf 3422740499) (lf 3422740499)) (node (lf 1369129474381430800) (lf 10469851164) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1531270608053633044) (lf 8486529211176512684116) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 138002669437008) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 1008926169741606923) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 7822284277342989189172) (lf 12953526455) (lf 12953526455)) (node (lf 69825364418591) (lf 16643981418) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522871) (lf 7010501413119470108680) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204359) (lf 3506553) (lf 7674584207470803320854) (lf 1204359)) (node (lf 125906229436579) (lf 7114014744) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369674949) (lf 1026920777712959542) (lf 15369674949) (lf 15369674949)) (node (lf 7181262891) (lf 1130488178931875862) (lf 7181262891) (lf 7181262891))) (node (node (lf 112710479093893) (lf 85770967695388) (lf 1044942878038360132) (lf 112710479093893)) (node (lf 94569476931722) (lf 7084369465202851627036) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465227) (lf 954868682575216704) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 134701315047462) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004497941) (lf 136348502523962) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 864785690750566444) (lf 12282405043) (lf 12282405043)) (node (lf 14967038103) (lf 123159664394326) (lf 14967038103) (lf 14967038103)) (node (lf 3178773) (lf 138001863196740) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186389) (lf 1117018060974129252) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559213) (lf 8043744285419708792884) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 1130496974085505032) (lf 15101321425) (lf 15101321425)) (node (lf 3227973) (lf 6051198665889813790732) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 85771235328024) (lf 101165136658454) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 1026937269984591896) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027366537) (lf 981890277923356730) (lf 14027366537) (lf 14027366537)) (node (lf 13503516619794991923246) (lf 1103492969447112726) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187979) (lf 94567329153068) (lf 1071978764487606342) (lf 1187979)) (node (lf 846773498580123812) (lf 7822284264148849655836) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1071978771065200842) (lf 125357211287616) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2105589) (lf 138000118366250) (lf 2105589) (lf 2105589))) (node (node (lf 117110136283269) (lf 13691314252) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 954857686116761644) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909840411) (lf 9150593986731289870426) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 1130525565817438282) (lf 3178785) (lf 3178785))) (node (node (lf 4228112407) (lf 1032203) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372719) (lf 98964503085108) (lf 106115691372719) (lf 106115691372719)) (node (lf 1035953273856082082) (lf 1103509461182251016) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244369) (lf 6493929530858903093260) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 119852807421963) (lf 828759099465662500) (lf 319495)) (node (lf 15637880999) (lf 123152416636952) (lf 15637880999) (lf 15637880999)) (node (lf 99739700883462732043010058) (lf 981902372551442490) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 137999044624410) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 98965107228724) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 8043744272225569259548) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 981896877409255500) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 1103496269726875696) (lf 3187075) (lf 3187075))) (node (node (lf 100065692762246) (lf 1117009264881107028) (lf 100065692762246) (lf 100065692762246)) (node (lf 135802102669479) (lf 136350985551916) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 1035951068054077536) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 828743704423596040) (lf 3244331) (lf 3244331))) (node (node (lf 6510092305) (lf 85770362912792) (lf 6510092305) (lf 6510092305)) (node (lf 9445602264933595545776) (lf 7822284278442500816950) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 138001058463756) (lf 1892455) (lf 1892455)) (node (lf 3539291) (lf 6493929535256949604372) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286731) (lf 3309935) (lf 1044936278552674324) (lf 286731)) (node (lf 15235113123) (lf 100059450884120) (lf 15235113123) (lf 15235113123)) (node (lf 11953940561512599404548) (lf 8412679167994082541622) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136904835916005) (lf 1103486372243030036) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1400971) (lf 963856091224653852) (lf 1071957877793341482) (lf 1400971)) (node (lf 32438613270563) (lf 94568469331996) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436448781) (lf 868410) (lf 5436448781) (lf 5436448781)) (node (lf 8121147447) (lf 1130525563267301412) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 116553870163979) (lf 12013707411) (lf 12013707411)) (node (lf 12953460911) (lf 7527082324569524437036) (lf 12953460911) (lf 12953460911)) (node (lf 14295802005) (lf 126458065109076) (lf 14295802005) (lf 14295802005)) (node (lf 3178765) (lf 134706147819630) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603027) (lf 14630838362) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184565) (lf 864790091615698996) (lf 136902151184565) (lf 136902151184565)) (node (lf 105785658223678075989245982) (lf 1103458883646619656) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3506491) (lf 828755799051681800) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3416479) (lf 747680006213517334) (lf 1335435)) (node (lf 12148056197) (lf 954868679756480536) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289221) (lf 126456051843126) (lf 117111747289221) (lf 117111747289221)) (node (lf 876621) (lf 1130494776001740822) (lf 876621) (lf 876621))) (node (node (lf 7526974222789667537028) (lf 819749699509993516) (lf 127555697705030) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 100066027552796) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 8265123235300205346880) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161192) (lf 1130517866820010022) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801155093) (lf 954868679756480523) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 94566456180780) (lf 12282388627) (lf 12282388627)) (node (lf 1761493) (lf 1026938371241181270) (lf 1761493) (lf 1761493)) (node (lf 3227927) (lf 1103509465208782916) (lf 3227927) (lf 3227927))) (node (node (lf 990878240020267148) (lf 15435874315) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684992669) (lf 963869284760207412) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 138001058430984) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227975) (lf 828743704692031500) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9463472261) (lf 98965375057944) (lf 1071957876451164182) (lf 9463472261)) (node (lf 12282355879) (lf 116556688949272) (lf 12282355879) (lf 12282355879)) (node (lf 1908945) (lf 12885426234) (lf 1908945) (lf 1908945)) (node (lf 131407076245678) (lf 1130525562327777302) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433739) (lf 954862086109429812) (lf 1433739) (lf 1433739)) (node (lf 846773498580074636) (lf 864776897476165660) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396644407632502292496) (lf 12885770304) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007229) (lf 1103509463463952426) (lf 2007229) (lf 2007229))) (node (node (lf 954862087049461892) (lf 112159246762060) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307581975) (lf 981879283881033772) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 1035947768177016922) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326241) (lf 1130525566220091472) (lf 3326241) (lf 3326241))) (node (node (lf 4362330137) (lf 810733698323546136) (lf 4362330137) (lf 4362330137)) (node (lf 105565935550638) (lf 864791188308705334) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778806341) (lf 1103463281961631756) (lf 6778806341) (lf 6778806341)) (node (lf 3391829) (lf 6272586616372495335436) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1368199) (lf 126452897726488) (lf 828755801064947750) (lf 1368199)) (node (lf 15637815461) (lf 1035953265466703896) (lf 15637815461) (lf 15637815461)) (node (lf 120410416455883) (lf 1117010363385823290) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023603) (lf 1130534358689366042) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 864791193073483830) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 8265123215508996046876) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 9150611993433217990732) (lf 14698586323) (lf 14698586323)) (node (lf 3252619) (lf 1103509463866605616) (lf 3252619) (lf 3252619))) (node (node (lf 1677910037) (lf 981902372551442443) (lf 1677910037) (lf 1677910037)) (node (lf 135802505322663) (lf 7084369478396991160372) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832803997) (lf 1117015861346893920) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 8559955857719852957704) (lf 3244337) (lf 3244337))) (node (node (lf 10625756967207314849808) (lf 954857684640038936) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1153027620096901296) (lf 105565330604086) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 61029808365639) (lf 1130517865075179532) (lf 61029808365639) (lf 61029808365639)) (node (lf 3318163) (lf 8559964871516177481748) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3424627) (lf 6272586621870053474326) (lf 548899)) (node (lf 55528894341157) (lf 1008906378532012056) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295802051) (lf 963870384271835190) (lf 14295802051) (lf 14295802051)) (node (lf 1908967) (lf 137998641971220) (lf 1908967) (lf 1908967))) (node (node (lf 80999653353768227677749252) (lf 1008892084880637959) (lf 999900284157935664) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 8043591149838238384156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849485) (lf 8265060184905422045248) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986798679) (lf 1130496976098770982) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 119852807700491) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 98967589650476) (lf 12953460881) (lf 12953460881)) (node (lf 47834326425623) (lf 8265123247394833252438) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 1130514569895690302) (lf 3293453) (lf 3293453))) (node (node (lf 981870491076804746) (lf 119855828156506) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 34638576115755) (lf 918833287144243252) (lf 34638576115755) (lf 34638576115755)) (node (lf 123160269373654) (lf 1103464381204840456) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309887) (lf 936849886690279432) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 6494019608349008805910) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 12885426200) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 1116992771199942710) (lf 56630687948871) (lf 56630687948871)) (node (lf 630829) (lf 1130500273559961622) (lf 630829) (lf 630829))) (node (node (lf 253969) (lf 981879282806915079) (lf 999913478834339920) (lf 253969)) (node (lf 26941055082509) (lf 918820090991296540) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 8412724209487914467392) (lf 7449731143) (lf 7449731143)) (node (lf 16712130745) (lf 1130531060959739942) (lf 16712130745) (lf 16712130745))) (node (node (lf 83417800140907063963435012) (lf 105562176831552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 169328347856916) (lf 105564659515436) (lf 169328347856916) (lf 169328347856916)) (node (lf 2040023) (lf 14362165334) (lf 2040023) (lf 2040023)) (node (lf 3522841) (lf 134704133701702) (lf 3522841) (lf 3522841))) (node (node (lf 990895282651824268) (lf 1106026) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 35738356211759) (lf 981883683269722164) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181492323) (lf 134699301781512) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 7453151215494289850380) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 9328607256) (lf 8560289131788860375062) (lf 11074117765)) (node (lf 11879637157) (lf 14362001432) (lf 11879637157) (lf 11879637157)) (node (lf 127557309071496) (lf 1008918473160097850) (lf 127557309071496) (lf 127557309071496)) (node (lf 974931) (lf 1130534358420930582) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 981883680853491723) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 112160655638556) (lf 4228259887) (lf 4228259887)) (node (lf 15101206735) (lf 12885934144) (lf 15101206735) (lf 15101206735)) (node (lf 1720444884563640414) (lf 138001058758704) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 30238247673875) (lf 1008922873824018516) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 123156845821996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956933029675162) (lf 119855224012890) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162407) (lf 1130534362313244752) (lf 3162407) (lf 3162407))) (node (node (lf 4362313753) (lf 954848888546885656) (lf 4362313753) (lf 4362313753)) (node (lf 175926223028272) (lf 981884780365168694) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731139018789) (lf 1130488178260787212) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359063) (lf 7453250294686092181516) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188959098322862084) (lf 136348502523928) (lf 101166210400294) (lf 1188959098322862084)) (node (lf 12416589961) (lf 125352782102552) (lf 12416589961) (lf 12416589961)) (node (lf 927853687049044106) (lf 1035947767908483130) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859795) (lf 1103478676735262756) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 963870384875814966) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 981870489130188828) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 1117004865827848268) (lf 14430134419) (lf 14430134419)) (node (lf 3326211) (lf 134702926594110) (lf 3326211) (lf 3326211))) (node (node (lf 1261021641035644936) (lf 1035945571099918422) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651925158) (lf 8412535051706494795828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 1117018059967381604) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375413) (lf 828744803935240200) (lf 3375413) (lf 3375413))) (node (node (lf 6644080675) (lf 94566456066072) (lf 6644080675) (lf 6644080675)) (node (lf 5033746499) (lf 8043699250522946633782) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941351) (lf 1103464382010146836) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490145) (lf 828747003763834900) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 6272631657866327261206) (lf 1204357)) (node (lf 12148056227) (lf 100064014286872) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182403) (lf 8412724203990356328502) (lf 125908377182403) (lf 125908377182403)) (node (lf 2040041) (lf 1103509461987557396) (lf 2040041) (lf 2040041))) (node (node (lf 112709673787525) (lf 10470088732) (lf 999903583229689918) (lf 112709673787525)) (node (lf 96218878664867) (lf 98966515908636) (lf 96218878664867) (lf 96218878664867)) (node (lf 990906280989769868) (lf 8043735284817523802176) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712130775) (lf 138001058676774) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 9329000506) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 8486322023603420708908) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419007622332438) (lf 9150566962934502342742) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244303) (lf 1103509464806129726) (lf 3244303) (lf 3244303))) (node (node (lf 1946378253) (lf 1117015860944044043) (lf 1946378253) (lf 1946378253)) (node (lf 1414164371814563866) (lf 8412670159695316156468) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843297) (lf 1103472077786349576) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 999873890375745544) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 85770966892555) (lf 8191120063133374562326) (lf 2483101701)) (node (lf 56628540203047) (lf 13690830872) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504854511622) (lf 1116992771602710582) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 69826438324303) (lf 1130507970141470742) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385055) (lf 11543863340) (lf 1071978769453793374) (lf 385055)) (node (lf 95119232770189) (lf 85769020981276) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 9150593972437638709312) (lf 16040730831) (lf 16040730831)) (node (lf 2056411) (lf 134702523826218) (lf 2056411) (lf 2056411))) (node (node (lf 117110136283283) (lf 1116998269764829248) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 918828889097732140) (lf 101716973625493) (lf 101716973625493)) (node (lf 2040033) (lf 8412724223781565628506) (lf 2040033) (lf 2040033)) (node (lf 3277083) (lf 138004279394374) (lf 3277083) (lf 3277083))) (node (node (lf 778271) (lf 9329164394) (lf 778271) (lf 778271)) (node (lf 69823216705567) (lf 8486529193584326639668) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789635) (lf 1103496267042521096) (lf 15369789635) (lf 15369789635)) (node (lf 3293515) (lf 8781316788803793485836) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221798021) (lf 116553869885451) (lf 936849887898239002) (lf 13221798021)) (node (lf 12416589991) (lf 1035947767908483096) (lf 12416589991) (lf 12416589991)) (node (lf 58829979623499) (lf 112158642372666) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023669) (lf 1130500273828397082) (lf 2023669) (lf 2023669))) (node (node (lf 139277) (lf 12080701492) (lf 139277) (lf 139277)) (node (lf 7449468971) (lf 8412670146501176623132) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 954875279644983372) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018049) (lf 1130511270421233712) (lf 17249018049) (lf 17249018049))) (node (node (lf 84023517438318590189256710) (lf 116557561544788) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107957911) (lf 126455380754476) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 1026943867457142880) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 1103512766159634536) (lf 3309863) (lf 3309863))) (node (node (lf 6510092317) (lf 1026906483658555416) (lf 6510092317) (lf 6510092317)) (node (lf 141300197744817) (lf 100062672142390) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099005867797004452) (lf 1130496974353940492) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3359067) (lf 936849886958714892) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1187977) (lf 774704907143184412) (lf 1044936279760633894) (lf 1187977)) (node (lf 828759099600830600) (lf 868376) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679437) (lf 15033172026) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 1103486373316771876) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 100064618692662) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 1008892086894460956) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 117661971955796) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 16845832262) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 14362001419) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 864790088797077556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701903) (lf 15435907174) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522869) (lf 8559964864919107715080) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 954862082686615576) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 9150503894947532996662) (lf 15235326147) (lf 15235326147)) (node (lf 1108013067185963174) (lf 1130493676355878932) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3211625) (lf 828755799856988180) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 909828289731313684) (lf 286725)) (node (lf 12013854883) (lf 12080021528) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 116560447045686) (lf 55531042086981) (lf 55531042086981)) (node (lf 197919140266084) (lf 1130500273425743892) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 614411) (lf 85771235573788) (lf 8560081977201117233194) (lf 614411)) (node (lf 1044936280432214152) (lf 7084324429206577840156) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5167996941) (lf 126450951569466) (lf 5167996941) (lf 5167996941)) (node (lf 8523817079) (lf 1130514568150859812) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570224147) (lf 1116992772475125814) (lf 5570224147) (lf 5570224147)) (node (lf 1369129474381414416) (lf 136349911810076) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 186922681532436) (lf 1026937270387376212) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260681) (lf 138003608961118) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 1035947770391609434) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184567) (lf 7896071253637961613364) (lf 136902151184567) (lf 136902151184567)) (node (lf 105784551419033653416149022) (lf 1032298) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359035) (lf 828753600028393480) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335431) (lf 3539321) (lf 8560027923010472411158) (lf 1335431)) (node (lf 12148121765) (lf 475160) (lf 12148121765) (lf 12148121765)) (node (lf 14295801989) (lf 125356540198966) (lf 14295801989) (lf 14295801989)) (node (lf 61030076604459) (lf 1103472078725873686) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 810742499986800684) (lf 1071964475802632260) (lf 112711552835717)) (node (lf 95668988559498) (lf 7527091322972686172188) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436465223) (lf 8412679173491640680512) (lf 5436465223) (lf 5436465223)) (node (lf 1117028512710705334) (lf 137999849930790) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 46731190542357) (lf 136348770959418) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 981879282807029804) (lf 12148170915) (lf 12148170915)) (node (lf 16577650839) (lf 9150593984532266614870) (lf 16577650839) (lf 16577650839)) (node (lf 3195157) (lf 1103496271069052996) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186381) (lf 125353386295396) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559197) (lf 8265105214304626065460) (lf 12953559197) (lf 12953559197)) (node (lf 17248821471) (lf 1103478674856214536) (lf 17248821471) (lf 17248821471)) (node (lf 3342661) (lf 6124985642184786214924) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 94567060045848) (lf 936849887629803542) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 116555346771992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1908933) (lf 1008911876090232890) (lf 1908933) (lf 1908933)) (node (lf 13503584176538181550126) (lf 1130514567211335702) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187975) (lf 819754097288069172) (lf 8781695136252470034526) (lf 1187975)) (node (lf 792728653582860428) (lf 7896071240443822080028) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 1026926276613275712) (lf 1712209) (lf 1712209)) (node (lf 2105565) (lf 1130514568553513002) (lf 2105565) (lf 2105565))) (node (node (lf 810733704834072708) (lf 13691347020) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424645268) (lf 116559775957036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558297154224275530) (lf 1008926171754922074) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211553) (lf 1103509465611436106) (lf 3211553) (lf 3211553))) (node (node (lf 6375596055) (lf 136348502573176) (lf 6375596055) (lf 6375596055)) (node (lf 105565935550638) (lf 136351522422836) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876069) (lf 1130531058946473992) (lf 1876069) (lf 1876069)) (node (lf 3293521) (lf 675616914617319436) (lf 3293521) (lf 3293521)))) (node (node (node (lf 581639) (lf 119856096296984) (lf 8560081973902582349860) (lf 581639)) (node (lf 15637733513) (lf 15033171992) (lf 15637733513) (lf 15637733513)) (node (lf 99740291179273090748661770) (lf 1008923970718318650) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056439) (lf 1130514567479771162) (lf 2056439) (lf 2056439))) (node (node (lf 5435957257) (lf 98964502642699) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 8412679153700431380508) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 123158993305676) (lf 5839151171) (lf 5839151171)) (node (lf 3195139) (lf 1130517867491098672) (lf 3195139) (lf 3195139))) (node (node (lf 117657878806662) (lf 1117009265149542484) (lf 117657878806662) (lf 117657878806662)) (node (lf 105015642841255) (lf 11543756844) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305037) (lf 15033253984) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 7010429355525432049672) (lf 3309867) (lf 3309867))) (node (node (lf 10625612833327407104016) (lf 810742494416699416) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 1153027620231151800) (lf 8043645207327418089526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 61029942616135) (lf 1130507969470382092) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162463) (lf 828744804740546580) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 1071957876316946452) (lf 548875)) (node (lf 8338730055520019054755) (lf 864791188308672536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940565910645915652) (lf 8486466144289054965814) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257893) (lf 1130507970007253012) (lf 15638257893) (lf 15638257893))) (node (node (lf 1663115) (lf 981870486713761799) (lf 8781695107665167712298) (lf 1663115)) (node (lf 58827831877675) (lf 6715425576528734748700) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 8456585274) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800679) (lf 1103509463061299236) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 116557561364538) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 7822230229749414133804) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 14227947604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195149) (lf 138004682702958) (lf 3195149) (lf 3195149))) (node (node (lf 85772310036618) (lf 14630871130) (lf 85772310036618) (lf 85772310036618)) (node (lf 16711622837) (lf 105565196386356) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195735) (lf 1130480481410842632) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522875) (lf 855785093397463048) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3359103) (lf 7674593214670058078230) (lf 1335443)) (node (lf 15369412773) (lf 963875879145439256) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182341) (lf 9150620988537844842550) (lf 125908377182341) (lf 125908377182341)) (node (lf 876589) (lf 1103475377260806166) (lf 876589) (lf 876589))) (node (node (lf 7527046280383705464964) (lf 918828891312324652) (lf 130854232637510) (lf 7527046280383705464964)) (node (lf 3288703019) (lf 9150404801462079504412) (lf 3288703019) (lf 3288703019)) (node (lf 6375989323) (lf 119859653066816) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 1103503965637296166) (lf 25233924214) (lf 25233924214))) (node (node (lf 29139004465157) (lf 963875882433953856) (lf 29139004465157) (lf 29139004465157)) (node (lf 819754100241744018) (lf 8265006130714777223212) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16711868629) (lf 126458199326806) (lf 16711868629) (lf 16711868629)) (node (lf 3277079) (lf 1130531062973005892) (lf 3277079) (lf 3277079))) (node (node (lf 990895282651873428) (lf 1117019160485757030) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 8265123228703135580212) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1103486371437723656) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 7010429357724455305228) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000343173) (lf 100064618266648) (lf 936831191234428950) (lf 10000343173)) (node (lf 15503581351) (lf 981902372551442456) (lf 15503581351) (lf 15503581351)) (node (lf 1712265) (lf 1116998268757737530) (lf 1712265) (lf 1712265)) (node (lf 16040706222) (lf 1103509462121775126) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695883) (lf 954862082686615563) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 105563585773596) (lf 1433647) (lf 1433647)) (node (lf 1513262256791076880) (lf 1116998268758081600) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1810621) (lf 1130531061228175402) (lf 1810621) (lf 1810621))) (node (node (lf 7822230220957683957892) (lf 963886877550231636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65425170161687) (lf 119858310889516) (lf 65425170161687) (lf 65425170161687)) (node (lf 121510733373595) (lf 126458467762266) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178789) (lf 1103509466014089296) (lf 3178789) (lf 3178789))) (node (node (lf 6509813785) (lf 819740897712504856) (lf 6509813785) (lf 6509813785)) (node (lf 12819284142) (lf 918834384642457654) (lf 12819284142) (lf 12819284142)) (node (lf 55531981545509) (lf 1130484879725854732) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424597) (lf 7453178237092054122508) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 9329000472) (lf 828759099599880230) (lf 1122313)) (node (lf 12416491657) (lf 125351439925272) (lf 12416491657) (lf 12416491657)) (node (lf 120410282221763) (lf 117656200593466) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056419) (lf 1103473179177041956) (lf 2056419) (lf 2056419))) (node (node (lf 9731940489) (lf 918834388602028086) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 8412697168098940895260) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 126457528238156) (lf 14295916739) (lf 14295916739)) (node (lf 3285391) (lf 1130531061630828592) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 1008923973335646294) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322647) (lf 7822239241346715402292) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832738461) (lf 126459138850916) (lf 14832738461) (lf 14832738461)) (node (lf 3260721) (lf 6124994647185017716744) (lf 3260721) (lf 3260721))) (node (node (lf 1335331) (lf 963864884028997656) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 9150449851752004452406) (lf 1597507) (lf 1597507)) (node (lf 56631493189671) (lf 1130525561656688652) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342687) (lf 6051225691885624573972) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 828747003898052630) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 1026920777309929496) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369543875) (lf 8486484158687564480566) (lf 15369543875) (lf 15369543875)) (node (lf 16712016101) (lf 1130514567077117972) (lf 16712016101) (lf 16712016101))) (node (node (lf 81000833945388945089052676) (lf 1035913685262712860) (lf 1044936280431722544) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 8264952078723155656732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 8412634137495366893632) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 1103478676869480486) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 119856096297018) (lf 12013756563) (lf 12013756563)) (node (lf 864788446912544912) (lf 810742499382820908) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 8412697199984778100822) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 1103496270666399806) (lf 3326221) (lf 3326221))) (node (node (lf 119857170497674) (lf 119856096591962) (lf 119857170497674) (lf 119857170497674)) (node (lf 34638576050203) (lf 112162266251316) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269373646) (lf 1130485978969063432) (lf 123160269373646) (lf 123160269373646)) (node (lf 3350935) (lf 999900281473581064) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3506559) (lf 828755799991205910) (lf 1089541)) (node (lf 125906229436549) (lf 1116998268757737496) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027664488512300269574) (lf 100064014712886) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1957999) (lf 134702523662358) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 981879286095626284) (lf 1044949475108126800) (lf 385041)) (node (lf 3288703013) (lf 954848888547131420) (lf 3288703013) (lf 3288703013)) (node (lf 7449862223) (lf 8486511185782886891584) (lf 7449862223) (lf 7449862223)) (node (lf 17249018041) (lf 1103512761730449446) (lf 17249018041) (lf 17249018041))) (node (node (lf 83418980732527781374738436) (lf 105560230330379) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387137825643986964) (lf 864785694911365164) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1843413) (lf 136353804124246) (lf 1843413) (lf 1843413)) (node (lf 3162395) (lf 138002668585030) (lf 3162395) (lf 3162395))) (node (node (lf 253979) (lf 1138794) (lf 253979) (lf 253979)) (node (lf 69823350956087) (lf 8412724202890844700724) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913024035) (lf 137997836664840) (lf 6913024035) (lf 6913024035)) (node (lf 3195211) (lf 7674512144379207122956) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 105562176487448) (lf 8781695096670051434518) (lf 13221601413)) (node (lf 12416508069) (lf 1117010363385823256) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 1035940071326974010) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 1130493676758532122) (lf 974899) (lf 974899))) (node (node (lf 927837190414745734) (lf 1026919677798285323) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 7449485359) (lf 918820094346887196) (lf 7449485359) (lf 7449485359)) (node (lf 15101206733) (lf 1116998269160849472) (lf 15101206733) (lf 15101206733)) (node (lf 1720444884563640382) (lf 1103486374122078256) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 47830836387863) (lf 1026937272333533268) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512780695877238806) (lf 1026915280154820652) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029609626) (lf 136354072559706) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211559) (lf 1103509466953613406) (lf 3211559) (lf 3211559))) (node (node (lf 6509797401) (lf 963856087935844376) (lf 6509797401) (lf 6509797401)) (node (lf 106115691421873) (lf 1008906378532044854) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134550210374361710628) (lf 1130493675819008012) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408215) (lf 8560054939110678544396) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1188963496369373188) (lf 136348770959384) (lf 909828290939273254) (lf 1188963496369373188)) (node (lf 15637881009) (lf 126450951569432) (lf 15637881009) (lf 15637881009)) (node (lf 981897982156300426) (lf 119853881704506) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859763) (lf 1130500274499485732) (lf 1859763) (lf 1859763))) (node (node (lf 14026940553) (lf 1008906381149601846) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 8412724189696705167388) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 136353133035596) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 138001461477438) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 1035945568885194763) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 819754095341912116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034767) (lf 125352782151780) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391797) (lf 7010438362724686807048) (lf 3391797) (lf 3391797))) (node (node (lf 2886000675) (lf 819754091852234776) (lf 2886000675) (lf 2886000675)) (node (lf 6644359235) (lf 8486421108292781178934) (lf 6644359235) (lf 6644359235)) (node (lf 1108016365787996386) (lf 1130485979774369812) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3514795) (lf 828752501322055700) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 6493992586751244533782) (lf 1335429)) (node (lf 15369281699) (lf 105557411708952) (lf 15369281699) (lf 15369281699)) (node (lf 14295867589) (lf 1008906379203444790) (lf 14295867589) (lf 14295867589)) (node (lf 7449960547) (lf 1130531059751780372) (lf 7449960547) (lf 7449960547))) (node (node (lf 95118293082253) (lf 10469212171) (lf 1071961177267748926) (lf 95118293082253)) (node (lf 783720904639398026) (lf 9150395794262824747036) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990904631520952460) (lf 8412670166292385923136) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130743) (lf 1103486373450989606) (lf 16712130743) (lf 16712130743))) (node (node (lf 29138736029715) (lf 1105978) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959873587) (lf 819749697295401004) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248573974) (lf 981902374967394390) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3260687) (lf 1130531062570352702) (lf 3260687) (lf 3260687))) (node (node (lf 1946329101) (lf 123154363039840) (lf 1946329101) (lf 1946329101)) (node (lf 1414162721943142426) (lf 954862084163272756) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338129) (lf 1130493675550572552) (lf 6510338129) (lf 6510338129)) (node (lf 3522881) (lf 8781650052977196253192) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 116557292929035) (lf 792716002487304214) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 1117004865827602456) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 918839882200645690) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324271) (lf 1103489670912180246) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 647199) (lf 1116987274648551468) (lf 1071984267011932264) (lf 647199)) (node (lf 103915460059277) (lf 10469457948) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 1008911878103760960) (lf 14966972619) (lf 14966972619)) (node (lf 2105595) (lf 138001058709546) (lf 2105595) (lf 2105595))) (node (node (lf 99516339626117) (lf 105562176995392) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 112161729380396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136354475983060) (lf 8486511200076538052698) (lf 136354475983060) (lf 136354475983060)) (node (lf 3293467) (lf 134706147213382) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 16643981319) (lf 2080595991) (lf 2080595991)) (node (lf 69823216672815) (lf 125356405981236) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789603) (lf 1130517864806744072) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 5682272791614206427148) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 116557561364504) (lf 999900282681540634) (lf 1105927)) (node (lf 11879637129) (lf 14630469656) (lf 11879637129) (lf 11879637129)) (node (lf 58829174300739) (lf 981901273039798330) (lf 58829174300739) (lf 58829174300739)) (node (lf 2056437) (lf 138001058578458) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 12080021515) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 954848890023739420) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 8043744298613848326220) (lf 1728595) (lf 1728595)) (node (lf 17248821441) (lf 134701986136112) (lf 17248821441) (lf 17248821441))) (node (node (lf 84023517546408279848181766) (lf 14227767303) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015777091751) (lf 11543593004) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853205) (lf 125359358771296) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 1130534363923857512) (lf 3326247) (lf 3326247))) (node (node (lf 4362280977) (lf 85769020735512) (lf 4362280977) (lf 4362280977)) (node (lf 106115557171377) (lf 12214288438) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003056068993060733092) (lf 1103478675124649996) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391835) (lf 1044936278015803404) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 810733703893778460) (lf 1071957877524906022) (lf 1138699)) (node (lf 1044936280432230564) (lf 136347495776280) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535388921925) (lf 123153758814266) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007269) (lf 1130507971080994852) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 100064887128118) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 1026906484061798428) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 186922681647172) (lf 119860995244116) (lf 186922681647172) (lf 186922681647172)) (node (lf 3383707) (lf 134703731900490) (lf 3383707) (lf 3383707))) (node (node (lf 50029859659795) (lf 1117010364392734806) (lf 50029859659795) (lf 50029859659795)) (node (lf 106115288719541) (lf 1008905279020417076) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825364451415) (lf 136354877866086) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359031) (lf 8781325793804024987656) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 981883680853491736) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 918834387998048310) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365787996326) (lf 1103473178103300116) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3228009) (lf 828759098391920660) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 936849887495585812) (lf 548869)) (node (lf 15235080355) (lf 1116991671687872536) (lf 15235080355) (lf 15235080355)) (node (lf 46734412128261) (lf 954863185017077814) (lf 46734412128261) (lf 46734412128261)) (node (lf 1621361843598311524) (lf 134702523645972) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1155211) (lf 954848891969896476) (lf 936849888971980842) (lf 1155211)) (node (lf 1400875) (lf 7822194192156302082076) (lf 1400875) (lf 1400875)) (node (lf 5436448837) (lf 15435874362) (lf 5436448837) (lf 5436448837)) (node (lf 8121147495) (lf 1103496268921569316) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 100064618856502) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 10470015004) (lf 11879702701) (lf 11879702701)) (node (lf 14295916693) (lf 125358553464916) (lf 14295916693) (lf 14295916693)) (node (lf 3293449) (lf 134705745166440) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897477251082) (lf 119856096428122) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622839) (lf 8265006135112823734324) (lf 16711622839) (lf 16711622839)) (node (lf 105785658228184424664121374) (lf 136347898544234) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391803) (lf 747672309632122888) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3187075) (lf 828753600967917590) (lf 1597575)) (node (lf 11611185285) (lf 136347495383064) (lf 11611185285) (lf 11611185285)) (node (lf 15369543813) (lf 1026920779055136822) (lf 15369543813) (lf 15369543813)) (node (lf 13355938164155175485482) (lf 1130493676490096662) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552966797) (lf 810742500255236140) (lf 114361557975110) (lf 112711552966797)) (node (lf 1417261) (lf 7822239228152575868956) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 963875880487796800) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 1130514568285077542) (lf 2039929) (lf 2039929))) (node (node (lf 29138736029701) (lf 9060728890) (lf 29138736029701) (lf 29138736029701)) (node (lf 12148170899) (lf 94565114003500) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951382) (lf 8486529212276024311894) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162391) (lf 1130517868833275972) (lf 3162391) (lf 3162391))) (node (node (lf 103914386137229) (lf 15435874311) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 8412679166894570913844) (lf 12685058221) (lf 12685058221)) (node (lf 15101305041) (lf 1130500272620437512) (lf 15101305041) (lf 15101305041)) (node (lf 3162439) (lf 6272559594774731063308) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 94567328481304) (lf 999900282413105174) (lf 4630683653)) (node (lf 12282290339) (lf 14227767320) (lf 12282290339) (lf 12282290339)) (node (lf 1613961) (lf 1026926274868150330) (lf 1613961) (lf 1613961)) (node (lf 16040902862) (lf 1103496267982045206) (lf 16040902862) (lf 16040902862))) (node (node (lf 1433745) (lf 98965106671668) (lf 1433745) (lf 1433745)) (node (lf 846773498580123788) (lf 8043645193033766928412) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396644407632502292496) (lf 1035933474525855808) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105533) (lf 1130517867088445482) (lf 2105533) (lf 2105533))) (node (node (lf 954848892909928580) (lf 1117004866834595916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 963864885371519020) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275482) (lf 125358956118106) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244321) (lf 1130531063375659082) (lf 3244321) (lf 3244321))) (node (node (lf 6375858207) (lf 136348771008632) (lf 6375858207) (lf 6375858207)) (node (lf 12886466742) (lf 12080627764) (lf 12886466742) (lf 12886466742)) (node (lf 7047258211) (lf 1103512759717183496) (lf 7047258211) (lf 7047258211)) (node (lf 3342673) (lf 7674521151578461880332) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122439) (lf 123154631229464) (lf 936849888569327652) (lf 1122439)) (node (lf 12416589989) (lf 1117015860944044056) (lf 12416589989) (lf 12416589989)) (node (lf 99740291233317385788735498) (lf 117654858416186) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 1130517866014703642) (lf 2023651) (lf 2023651))) (node (node (lf 401425) (lf 100064618299446) (lf 401425) (lf 401425)) (node (lf 12819243183) (lf 117658213859356) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 1026932872340865100) (lf 5839151123) (lf 5839151123)) (node (lf 3219847) (lf 1103503966308384816) (lf 3219847) (lf 3219847))) (node (node (lf 963870385950048390) (lf 116557293273172) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642841239) (lf 1116987274044571692) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101304989) (lf 136354475212896) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 666607516339306504) (lf 3178801) (lf 3178801))) (node (node (lf 10625756948515482959888) (lf 819749693805658136) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 1153027620231151792) (lf 8412580088802280210486) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61029942616103) (lf 137998105100300) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211615) (lf 675621312663830548) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 855765297758978068) (lf 286739)) (node (lf 1351717) (lf 954863182198259736) (lf 1351717) (lf 1351717)) (node (lf 11953940565911115702276) (lf 117659958689846) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15638257893) (lf 1103489670777962516) (lf 15638257893) (lf 15638257893))) (node (node (lf 1155085) (lf 981870486713761803) (lf 882806693846089776) (lf 1155085)) (node (lf 32438747488291) (lf 810733698726395932) (lf 32438747488291) (lf 32438747488291)) (node (lf 114912724082829) (lf 1032250) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800663) (lf 1130531060825522212) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 117656804573242) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 8043591158634331406380) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 136353669906516) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 1130511271360757822) (lf 3244301) (lf 3244301))) (node (node (lf 981870491076804746) (lf 1117012563415990362) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 16711688377) (lf 9150449850652492824628) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195727) (lf 1103463281693196296) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244351) (lf 882806691161735176) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 3383707) (lf 8191102048734865047574) (lf 1597587)) (node (lf 15369281669) (lf 1026926274868150296) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172895966150788) (lf 1035927978309894198) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 827469) (lf 1130496975025029142) (lf 827469) (lf 827469))) (node (node (lf 7527046286980976582794) (lf 954857688062918700) (lf 936859785516154954) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 819740902544556060) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 9150566950839874437184) (lf 7449731147) (lf 7449731147)) (node (lf 25233924200) (lf 1130525563401519142) (lf 25233924200) (lf 25233924200))) (node (node (lf 46732801187861) (lf 981890277923356679) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 8412580083304722071596) (lf 1482805) (lf 1482805)) (node (lf 1843415) (lf 9150621006130030886998) (lf 1843415) (lf 1843415)) (node (lf 3293463) (lf 1130534361507938372) (lf 3293463) (lf 3293463))) (node (node (lf 990895282651873420) (lf 126452897923174) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738356244535) (lf 8412697181293080428596) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 1130507969201946632) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 7231790286609372577804) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 9060171800) (lf 999881586957139990) (lf 13221568645)) (node (lf 15503646887) (lf 1008923970718318616) (lf 15503646887) (lf 15503646887)) (node (lf 15638077577) (lf 105561572507706) (lf 15638077577) (lf 15638077577)) (node (lf 131407076245678) (lf 1130531059885998102) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433735) (lf 954862086377865268) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 864776898818342940) (lf 3288719403) (lf 3288719403)) (node (lf 1513262256791060496) (lf 105561572851776) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1153058959936684220) (lf 1130534359763107882) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 954862087519248516) (lf 963886874261880843) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11437260579116744491030) (lf 9150566939844758159404) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245001371) (lf 1035947769519194202) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 1130531063778312272) (lf 3195173) (lf 3195173))) (node (node (lf 6510092319) (lf 85765799510040) (lf 6510092319) (lf 6510092319)) (node (lf 1581121) (lf 954863182198292534) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1103464381473275916) (lf 7047258181) (lf 7047258181)) (node (lf 3490133) (lf 8560027917512914272268) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9739988966106397196292) (lf 1105944) (lf 855785095410728998) (lf 9739988966106397196292)) (node (lf 15637880997) (lf 15301640216) (lf 15637880997) (lf 15637880997)) (node (lf 120410416439491) (lf 1008926169741606970) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056403) (lf 1130494776941264932) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 954863185621057590) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 8486484144393913319452) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1035940072937799756) (lf 14295916691) (lf 14295916691)) (node (lf 3293443) (lf 1103512762401538096) (lf 3293443) (lf 3293443))) (node (node (lf 1677910025) (lf 1008923970718318603) (lf 1677910025) (lf 1677910025)) (node (lf 135801968320663) (lf 7896026217641687826484) (lf 135801968320663) (lf 135801968320663)) (node (lf 8265136760400524181660) (lf 9150621013826612281444) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3309873) (lf 6272568599774962565128) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 11543085080) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 864791192469504054) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 1103509461450686476) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408225) (lf 6272586620770541846548) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3539315) (lf 693636810684973078) (lf 1106053)) (node (lf 10773348923200854310916) (lf 100062672109592) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289283) (lf 119858981978166) (lf 117111747289283) (lf 117111747289283)) (node (lf 16712016101) (lf 1130517865612050452) (lf 16712016101) (lf 16712016101))) (node (node (lf 81000834017446539126980612) (lf 1035913685531148316) (lf 104465953243198) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 8412526031313100505116) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990906280989769924) (lf 112163071557696) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7986667575) (lf 1130500274633703462) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 123154362794042) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 819749694074175532) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 981902373625217110) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162383) (lf 1130517868430622782) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 15033491552) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629418) (lf 8043735278220454035508) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269340878) (lf 1103466580228128776) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375425) (lf 1044936277747367944) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3539327) (lf 765694404723032086) (lf 872488965)) (node (lf 8412526040113556504708) (lf 105561572507672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736546106338197510) (lf 136351656640566) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438324327) (lf 138001058545686) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647185) (lf 94567328989228) (lf 1071971072872398928) (lf 647185)) (node (lf 97318390292645) (lf 981870486714007580) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 1008911876761583680) (lf 14027448523) (lf 14027448523)) (node (lf 16712016057) (lf 1130534359494672422) (lf 16712016057) (lf 16712016057))) (node (node (lf 99516339626131) (lf 12886007872) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347742228) (lf 8265060173910305767468) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711950549) (lf 14362329174) (lf 16711950549) (lf 16711950549)) (node (lf 3195163) (lf 138003608223814) (lf 3195163) (lf 3195163))) (node (node (lf 253975) (lf 136348502524010) (lf 253975) (lf 253975)) (node (lf 69823216705591) (lf 123157382692916) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181459523) (lf 1103492968507588616) (lf 7181459523) (lf 7181459523)) (node (lf 3244363) (lf 8191020978444014092300) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074183301) (lf 112159514787864) (lf 828753601236353050) (lf 11074183301)) (node (lf 11208532105) (lf 117656200593432) (lf 11208532105) (lf 11208532105)) (node (lf 50033081294923) (lf 112157300195386) (lf 50033081294923) (lf 50033081294923)) (node (lf 679987) (lf 1130494776270176282) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 1035926879402246196) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 8043735265026314502172) (lf 3154468903) (lf 3154468903)) (node (lf 14027432081) (lf 8412670172889455689804) (lf 14027432081) (lf 14027432081)) (node (lf 1720444884563509310) (lf 1130507971886301232) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 47832447000599) (lf 1026937269984591883) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503480342) (lf 125355869110316) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9224362949183415074970) (lf 14630764634) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227943) (lf 1130531064717836382) (lf 3227943) (lf 3227943))) (node (node (lf 4362313745) (lf 981870486713761816) (lf 4362313745) (lf 4362313745)) (node (lf 106115691389105) (lf 1026920777309962294) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108474179749) (lf 1103473177566429196) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424599) (lf 8560081960708442816524) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1188963496839159814) (lf 9060728856) (lf 936849888703545382) (lf 1188963496839159814)) (node (lf 15637815433) (lf 15435874328) (lf 15637815433) (lf 15637815433)) (node (lf 981896882577490058) (lf 14630469690) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1728691) (lf 134702523777060) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 1026920779659116598) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 1008892085552283676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 13691240524) (lf 14698569875) (lf 14698569875)) (node (lf 3449251) (lf 134703329247300) (lf 3449251) (lf 3449251))) (node (node (lf 32437539397651) (lf 117657073172566) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076626847213796245654) (lf 100067638165556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 136354743648356) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424565) (lf 675614715594063880) (lf 3424565) (lf 3424565))) (node (node (lf 3422871587) (lf 98959939239960) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 918834386655871030) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 1130488178797658132) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391845) (lf 828753600833699860) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 828752501456273430) (lf 1597573)) (node (lf 99517413499043) (lf 116553870163992) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369609413) (lf 123157516910646) (lf 15369609413) (lf 15369609413)) (node (lf 7449960523) (lf 1130534358286712852) (lf 7449960523) (lf 7449960523))) (node (node (lf 112710479126669) (lf 1116978478555529244) (lf 936856486981271620) (lf 112710479126669)) (node (lf 783720904639398026) (lf 810733703289798684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990906280989720716) (lf 954868681233039424) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577781975) (lf 1130507971215212582) (lf 16577781975) (lf 16577781975))) (node (node (lf 46730922074131) (lf 475147) (lf 46730922074131) (lf 46730922074131)) (node (lf 3959840803) (lf 100067101294636) (lf 3959840803) (lf 3959840803)) (node (lf 14430134423) (lf 8412724221582542372950) (lf 14430134423) (lf 14430134423)) (node (lf 3293455) (lf 1130534361105285182) (lf 3293455) (lf 3293455))) (node (node (lf 1279038238836817932) (lf 15301927012) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11584834533905444192282) (lf 116560312827956) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 193520556818512) (lf 1103473177297993736) (lf 193520556818512) (lf 193520556818512)) (node (lf 3547567) (lf 5534689831825006821388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 117656804573195) (lf 855785094336987158) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 981901273039798296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712325) (lf 954868679756480570) (lf 1712325) (lf 1712325)) (node (lf 69826438291535) (lf 134700241305622) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647215) (lf 1116987274916986924) (lf 999913472794427462) (lf 647215)) (node (lf 97318390243469) (lf 1116978477548388380) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 8486529200181396406336) (lf 16040714443) (lf 16040714443)) (node (lf 2056413) (lf 1130507971483648042) (lf 2056413) (lf 2056413))) (node (node (lf 117108525670533) (lf 963882479503720524) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 9150503889449974857772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 1008926170412744794) (lf 1794139) (lf 1794139)) (node (lf 3440925) (lf 138004682096710) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 16644104312) (lf 4228112411) (lf 4228112411)) (node (lf 96111964126363120197550110) (lf 126455917625396) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 1103503963624030216) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 6051207673089068548108) (lf 3178833) (lf 3178833)))) (node (node (node (lf 73735) (lf 117656804573208) (lf 828753601907441700) (lf 73735)) (node (lf 15637815463) (lf 119855223881752) (lf 15637815463) (lf 15637815463)) (node (lf 58829979639883) (lf 14227767354) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007267) (lf 1130507970409906202) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 1116991672695062580) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 116558702215196) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 8412679180088710447180) (lf 5839167571) (lf 5839167571)) (node (lf 141303889002688) (lf 138000521019440) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 84023517546408279781031942) (lf 14228185172) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 1116987273641803820) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853197) (lf 1026943868799320160) (lf 14832853197) (lf 14832853197)) (node (lf 3162411) (lf 5460866824533992112136) (lf 3162411) (lf 3162411))) (node (node (lf 6509764625) (lf 10469212184) (lf 6509764625) (lf 6509764625)) (node (lf 141300197695665) (lf 1116992771199549494) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099004218327990436) (lf 1130500272888872972) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440987) (lf 6051207677487115059220) (lf 3440987) (lf 3440987)))) (node (node (node (lf 106507) (lf 810733704162213916) (lf 999890383050162214) (lf 106507)) (node (lf 1044931881714614408) (lf 16643981336) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436448843) (lf 125351439925306) (lf 5436448843) (lf 5436448843)) (node (lf 2007253) (lf 1103489671851704356) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 12214919222) (lf 1812111379) (lf 1812111379)) (node (lf 1369129474381430828) (lf 125354795368476) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 186922681647124) (lf 123159530176596) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178761) (lf 138002266783818) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 1117010364661170262) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639157) (lf 12080070708) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451407) (lf 15436071014) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408183) (lf 828747002958528520) (lf 3408183) (lf 3408183))) (node (node (lf 12013838499) (lf 1008905279020367896) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 7896161326730020814902) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 1130494775867523092) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309929) (lf 855785094202769428) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p40770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x464e41387a6a323129403281c101821c5c38d86e30dd61efc3d584c70ae610d28c7c1850182463639b918b90521c6226cc4d91e1946263a181e6a30f0f2406a83cf0942458e0f280c122ce1d0a8afc6bb22ab02240c84b4fa2c6066c0438df0968f19c4332806900d60ddc8af44d989b200840118067018a033c8a88dc9079239ac1eb916322aa3bc226cd1751d9e136477883d7078e0d1c1af835d1ca63adc03081f505ae099c139823d1d2237243a9803b01c205bc37186ff00dd13668ba8ecf09b20aa474882ab1be2014c04382cf169e1aec8b9826d1b9245540cb80a922b606441a3835f06ba39ac7298eb7020207d45a35155879a0f241af835d079e394c75b816f22a92d3e26c91751d9e031c06582f105ce3adc77882a905563a446f880530152065c5a783c7079e46041368dc8a30345540b8816f1c3e394c8abc10702c54556073917300c607943a386eb0e0601da5a7d1751d9e13641738ef105523a441788eb703ea0b341a3835f1ca609b46e48b4b80c608f43a986e30dfe038c8b98b4702de000c0374b4780c605bc0ac8b15847a230e39688090eb123060ac806f116b1c9c3c1c8270dfd1bb6414872489b31bb41e387830d7613645a886ed07920bc41e3917322ea3b3c3388665075a394c1bb9157070e1a3c5a786d51167436486a46ed879e45d476786bb09b22c945a58291116a22cc8b980830dd913668b991751d9e020c5a388c111862cac5b0829109b20f3c376d181018e034c17386ed1de113661e3878322ea3b3c5a383c905e20f1c5b08b2b22e645545ab86710cca394c1bb9157070e0dfc2718b67162a1a2486a831b09b2206c417880ea30b0f5c786517f879a45de1c183eaa2eb022c8ba4b47a2ee0f3c5a39173010645fc7ac9185018e032c06982cd05e20b9c75b8ef100c61bb28c2c083079e01a48b983cd068e0da475b806303ea0b5c11e87530eae1b8c37587670e36461c778918505f9461e8b98313230e035425084b9018203a47a951878d821afc04380891be206bc735819b10f545fe0419177079e2d1c034917322c245fc1e6834706d23adc03181f505ae08f43ab86eb0e36030406b80db01d237c47a9808722de035473584b70a863d228c2c0d7079e01a4778876d01ba038c7a98df11b92021c02580d509a202b28bfd1610d76032c06982cd05e20b9c8b78eb71de239ac031916b0a861db406e917f1e91460e2478474a2ef45dc5a3517f88ea3d4c2478df0968f45cc35d8e53168e3d648c183c901a60bb42cc8ecf0a1e455e8bf80fb0202455a8c1ce5300c245cc1e79181018e032c06982cd05ce0bb47788ecf01061bb28c0c3cd07063c328bfc061078e0f241a382cd05e2057c75b917d8e5e07d411e917b8de21d6a5a3c57d0ae245545ab866f0cca149c3148b46a2f31d6c06086f10e3d45de3c183c6a2df1aec8b7517585da0a828b9c6bb036a06dc7358e5322e302248b740b9817602e48b6c1f5047945963c18e52a2ab45541e3915b22ca032c06982cd05e20b9c1768eb71de23b3c031808322da45c40da8e6aa2e31aec0ca810f036e394a8b7c10f032945b61e786eca2d70bf48b4c0c10ece459e41387168edb03ac17e87670dc61c5c06084a51e7d1bb635d80e705fa1d9c3b686e30dda1c5c3a480c122c23d642ca859b03d2065c8b181911cd545968aa83cca2c7065c0cc819b1c3e37c402880a8a2c312c479f515f819e0f328adc0c7079945568aa86bd0cca197430b83870d7145568aa915b16c545761f583c8a2b70eb430090dd16c9456686c86a8a2ab19b432e85d90d7622ec5ae8b4d083e10548aa8b3ca2af4544735515588ee116c7a45153845a44028a8c6bb225702240ca50dd8d0a43723c1c35f1e191bee37d8782840f44ac3c24205840a081c33c514f89fe1be63e786ad0df2208a8a6c6fd225d452e34291490dfb1bf441651498d0a1b5a891d1230f09451e1999145903a1dd64158774a2832074356479b8d02450237bc81f0dee1e6c1e946fd8dfa206c356514389be13fa8a0c323067d44fe1e4913d81a6165a89dc11b066544e632b8332a26f1a14356513583fe00ca899c6fd0f2d44c63e684fea25f1a4436b477d905e1df2896c82d225720bc3b9512986320cca893c15706a51f3641087cca24b1f243edc82f0fb5448e417881aa2431bdc3c08352902719643ef88211025447e3e487d3905e1f4a88ed11b0cf11dde4108776a23700b401785c2a233082c177829ea22f1a5c0ab8518a22b19b432f90e0a2270bac14f51118ad210a424b510f8d5244362cf881f10421fc2885c67d0bb1442634883b506a1441e26f84fca20b022c0fe910385da0a7a880c68107120e8419e4ced99d233d43018ceca1ff1d4c87ec8270ecd43ee1d186cea1f31eb487bc8090e59080606680d1006507fe0ff82010cf143d626080d489f3043427c47e5904e1f92879c565093d43c621a84c721df1e9c876c8270f7d43ae174864ea1d336e42a18dc0a1cf1a0411685e0a1cb02341fb848d096e11c2871c56d07561b3a870c3a521bf15b4367429d84060a723fbc82b0fed13662d8865889a7134c26c80d4a1bb1aac86dc6d521b3206c86bc82f1059435634486aca1a71a2c35650d189da13bc01950cfa19e18b41168bc0a19f08a41168b12a19b0c741d78396a197080c1758250a19315cc863c4e30a89) (ReplayFast.packedGroup 6 0xd1c1e383cf05fd48ae378817716963a4c2f78ec2a45303c4913c05301514896041806303ea47b4911c2950eaa48864148760a37f46fc3ab521f80c647b28f5d1eb1af548760da819b0182025490dc717104e1c2a90bc0dd05660c02908c087009602a2902c6bb1a9a321c0bd8b00a3eb1b0435f804b009a06c2378cb4b0cca19b42ff91d90d821afc35d86f1232e45d48fa8e591a9a321c0bd81af160147fe01b91b500e608fc37f80130dc61e9c21b51f5a3b21bc48cb8b4b0cca19b42ff817708920b54073920523ea0aac5ad51f5a3f237646f38d8d23da12cc8da46f19696199433685ff23b211240bb91f5242246bc90b86f1235a47fa378c6f122df12dc8b746f185aa486407386f0a43312bc2598f308de347e435d86f11d4a398c79891ed0c4a1d5c6428d4b0dd605fc90946f1a43247b43ad91b50de236e43d791d6a4331aec72b8ea70c4a0fcc6428d4b086e05fc37ac7b101821bd439051b58ea61d6c37186f10dfe1ebc8da52179696484404391f90cca19b42ff91d902ee112416a8e931d86368c25980e3241e03c490b80d322de3b141f984370f4e1ebc37186f10dfe1d6c0398005047d485e8ec8e59235e01a41e680d5068e12e41218ec90eae070490ac6eb24271c6c0605211810e0bb415083cd05760d7c13d520fa35a0b5435d91af1cb23b0c6d184b31a9a321c0bf91f781821c5c38d86e30dd61bfc3d591b5a36a01ca8facb4b23f2199433685ff23b205dc22482d50d7647d490289ab1af635346438d7f0c76111c8fb82ed1cb23b0c760817f07de483606084370e36482e40c87aaa4130bb475e51f7a3b20f241e683cf068e0c0c3b386e30e2e1d4c060824323ed481e15d82a0a40b11348ff52038eb61fac3d751ffa3f2199433685ff05aa47cc8ff91ed0ea61b8c3b392019af6321c1468300a3ff020c16a8eab1cae3abc25481c123fb35ec64380c1051a1c7c8fdc76f060147e603180651d4947ce04182d50d7647cc2548d7b1a9a321c14683010ece1b8c38b8753018247b48fbc17f1cad47ce35d8eab1e6a47b425991f2a3eb039c22451f38eb61bc43d7843708760fcc2878f41097a16628f8c23f23df07b415251ed83ea08fa8ebc3f3086d460e1f9843ca2df021c35d9182889345bc22480e11b4d11265a5817723ae11247698e971d7207d48ed82df00c61b04336866504f209b42fb8eed0586179c11f87570dd6201c5ad864323d70a3464351e78d821af4338866506ee0fac1e351e187e6145421e516fa3ae021c5a58e9702ee479c2248eb903ea0b7c03191e123b60b7c03187570dd61c6c8b780c08893021c8ed8e9705be018c17682a105760f241e682a507060d1c0f6827b04fa08f43ad86f108921ebc76d8edf07de47a62f78436a3cf02040418e5b1d72454417691e5805a0a928f1c063047a45b40f68eb905da0a928ebc17723b62d2c74b82df00c6465c6ef917500fe3ae48eb91df23c603041e680cb22df06d40db8e5b22de38ca8f1c1f505be018c38d86eb0eae478611f85ef1dbd477e06d8ddea3af2d2c0bb8e97232e45d475c81f505be018c1a3823d0eae1bac38d8ddf00fe476c8eb91dd81b603028edc4b31dbd475e8eb91d9036a396a8ecc08922dd475e0db8e32a3a72d6c8e98b5ca3ab29dc540863714f5474e31b8b64a3a303ec08091511cb1473e037800302b1473604982fd23971c343b4c8290ed1472604684b701a9471e5ee8b1f051a30c28ded1bd0181471640c872a99a7334c66586371991470e28a8e36a3831cac8dfc8190e3546f638e91bba1ee05623b7c6f10edd46e68db8e69038a388a8dbc1bd0382392a8dac007086d46ce0328e40a363189472251af8102020c72c51ad81d6038c6de4b4b85e21b0435e8b4a9cf339e41548ebca357209c393519980c200ec070816f230b01bc8b3c0c122ce1bfa8aec51502bd1cee404873a89b31b0435e915c82ef1b0426c9199010e05dc05082f1230a0b0c8d4c203054945ce1eb835d078d02868b980a0a34f0d1c1e7919ea34b43fc17e40a189b2028477891a385ce0c341e440a182ee3a4475b81ef2332021c26c82a70d820be416182ed054a00b48a88e6b010202848d0c0e7230102861769199010e0a9401280a1094203528c0c2d100c603048b5871b079e1bac1e38757068e08f28b2d16d079e0d1c1e34177a332136415f86c10d7a05dc1788b4b879a0f241ae83ea82ef466426c82bf1de246846e480e305763b3c75b81f500c645940cb915f1cd6014c050808701560b3c04182a722e62d2c1e383cf05fa1db43b38f530dc6125424786e10ebe3cbc7a48293007a0fc40bb80148f071e0c3a95177837a05628b2d165234237228b2d19909b245dc1788eb7019e0afc7788b4b078e0f3c8c04b4ba332136415f8ef105763b3c0fa82cf068e2d2c8b251a184da3c328cfc2fd21fe08f28cec8270ea545de8cc84d9057e1b0435e83cd22ee0f228c2c2e7230a0f228cdc8290e6d466626c919705ce0f2426c9185232f1b048cac2c70596022c176915a8143136436080c3018e0f2418880a1058e0b2c8adc1fd0549028626c80c707920c4477883cf22b6032406182a70d821af435d80a101e203b423a8f5307d637247a4917306ba017c0428eb705a21db2878c47b0d7612442478f3f1e5e3d4c03284a507de46447ac84bd0b2a16642cd850f21e1)) (q (ReplayFast.packedGroup 6 0xbd4727524980d24922925c1b71c8949261af8162a3d70c6c8f55247836e06d47115245836a06dc72c91d91c5d46ee8dd80630e3a1d64060863f048948de14a80c123161d828f3d1e7246e376a8c0c08b05da0a8415282a703da4602921c6bb08ea48fc23d8037012948ce0fa85ef048948c6060922ba37e45b2904c8190ead48067178e011b4647f60b68158a3cf0acc1558e70a35b1d1c8cbc8190e0535fe031923296a3189475346eb82de0792373c061018247040af46e38d761baa156cb4b02ee19b43328449055a2d443718ea71c5648c42ff8ea523ce465c3738e928dd7143c28a85991d5d1b9e04184b300c20b540db922b1d6617948fe46e3855a2d2c8f386e716a20ab40bb8449169619b433286e304de09b42fb86eb1c8a36e47a385e702de29da375c26d04de083c03182d50d760eb48d691a10dd62d6c1128d7f135635346438bbf0c7645a418d817f23d70cc41038398a3a720bc3c246eba342465c8d682d50dd546862f385ef1e751bae6bf89ab23d618ec6d191a11c5d1b8e5a88449169605dc360866d0cca1bac2fb86e31d1e465c2f382c31ce247ac5ad46e38cda19742ed827f0d821b8c8cb82c3011a474c15482b31d86376c76685ef01da012c6b680ad0ba61244760519785da393e92183c88dc707bc03182d505fe393c11f87530dc61d9c07383009c9f0a9c15491751d891bae13c86e702ee2d2c33686650bfe1bac74185ef0c3218a46b646eb82ee11245a8806305aa2d2c0f78e4f1b720bfc90c8f3101c61baa727c17708920ab472786e7232e17bc31b8db502de2a028cbc449235a07bc5a586650cda17fc031817705aa08fc3a986e30dfe465c6da803b02de01ba8d6c0e301ba46b48b78d8ca32f05dc25987530dc61d9c8da817708920b541809201054e45d46d14e4f80c60b547138d951c8207bc07184b30bde1bae8da823e8dcf2d2c22482ad1c9e1bac3328671078e0ddc0bb866d0bfe48243739196a4132d2c332866d02ee112472783c70ce20ab41bb86eb0bfe1b9c91d8f3b0bde35ea375d20900c20f1c1a3817705aa0f241768e931d8612cc2f782430eae1bac4038642a41338bc17683c89c9f0ab45a58e4f2412491471752099c9e2d441568449169605dc3368665248e17fc90492451d254826338866524920ddc90483cca4931aec046806105aa0e0c1e680d305da11e4761802f07da12cc2f780e7036e45446148a7502ae10f43d591af2429491e762924585da479c921c3830799393e5a582ad23ce020c1568449169605dc33686650dce17dc8cb8e4f247606dc073924309663cea91fc6bb011a11d46f3848f1e69465e7598ea50bca35ea373c083055a05dc22482d516961b9c715922b22cb12cc75246e78892039c1378083055a05dc16a86e70552389c0db8e830966490a5a8c44901ce05dc8cb923f16a212bc0428449036e490a373c1f500c60a543af87610dc61b9c3b3875522ca0bf2921c06305aa030438b871b0dc61bac3b3875722da0d1c1e383cf060549061989239a28a1aaa8cbd23f24722d440318177095e021422482d5232e45d407381b701821c6c37587572342368c13c826d1d9a39c42f381ef047d468603181b701821c6c37587570e2e1b8c37f919902de39c4037826f000a3b342f3823ea32f48fc91c8b5100c605dc257808508920b5436082a7232e0b0c1368da301c606dc8b45197a32e021c153923f16a205dc257808508920bb415281ed036e468291fd23916a205dc2578085055a11245a5923f1c5e022c17682a1054a0a9c01681ed22a2039c71181b5230148fe04282d50c4a07d4727827904de365471380e305520a5491ec7610ed20c02727c66d0cca17dc727923b8bce35ea91ccb4b055a479a91bc2a91ba92d465a58b511d3548ce01c806ea28f451c3554b5182ee2d2c22482ad16a23a4c3128e2b00c212bc04282d501ce06dc8b482a91cde09b46d0816f14f548ae0db827904de36848cc8e6e96a338ac03084af010a0b5404582ed05420a94153802d22a2395c0de86f181ce45a2156cb4b02ee1bc415682ed079a0d7c77d85ef1d350bfe75385ef1e610ab637891d902ee112416a8b4b235e48ac15687b305fe3a9c8fc8ea5096648c45a886372465472e8e58096a46b20a438652338d76355c647828d02fe45a68b4830096a32d2c224923102ee3a942f28b511d6548c607580dd245f3aac8b78dd896a305dc5a586bb1d4a12cc8fc844905aa2d4418087670dc648c46a84b51855239bc1378e9a85ff05dc5a591d90de20ab43d9922b235e0bfa31cc26f1dfd0bfe0bb85ef03ea018c22482d51e6248bc17f81770bde112435d86390c6e48d48b791971bce2d4459580dd246548d622486bb1e6a355c64780eb246705fc8c0522f82ee17bc2f38f3b08920b5415482ab1d06379c138916f1e6a46b4254922f0c6e0a34647522f83ea018c35d8d51191648bc0bf86e301821d9c38d83030dd60f3c3ab83c7245b0d1c8b642ada3b21bc45a58177055a1ece72b85ef1cc50ab60bb922b0c4a12bc8ec91af0de2112416a8b4b245a47e475285e507e63acc15680e706021d9c37187b308ce48c638b875f052a0a5c0f8817f1cde030413880e31b4148b60bb922b23b246bc22482ad245948be38b875f018205fc14c522d83ea018c31282d505ff0a543af87610dc61b9c3b3875522da) (q (ReplayFast.packedGroup 6 0x396c8808e5f05a60c843388665068e092c72b837300c60e0c72782ef1cd606e41e880e7126a45ac2598e62964f2c9c5b083b11661393e0318e59235e07d4911916c999f44043c283211c9e333c72b4e4f9cbe474436086bd2352393c9368b2716c20ec4598838307c549b6360926c9c9f397c3608e4f24db0b0c12a8e5ca49b30d46244e4f9c9e2c9a667c78522021b0435e823907ce333a8e8c6c10116021c16388b6a267018c8b6823d23de3962667d1011cae018c3c28e5b1cbe0b4c19081b907a2039c6248935199e0bf48b583b70ed6128440c87570486193431f8e6aa2031e141568e55a49e493426c4d7584aa0b0a666c3d71cb91e161908ccd06421e14619d24f07911e1664587851cbe35d41d88d848f0b322c338866523b230cc12d837b0f0a30d41868e4f96c20edc58e4c35986a0ebc1db8cce986b30d41d88be88f0b19b432e8c3304ce09d42ed91d90ce2199412d837b1cfa3c746ba87850ba2308a3c2cc8b05f20c743c283989aeb3334665478587a644cc3c24ccd861a2d72619d1d9191619c4332837518660c345b08ccd163930ce338866506ea322c6198be9199e33361db8ef4986719c4332837519163bd41d883af18692dd61da8bda9377451419843218642322a391c2990ec620643ab8449a3da0e4e2f18646864319c433283210f0a20bc3b98393249e1c8c5ba91d913760ddc12784490c920ab2224c65d0cda094c12f85db08922e2c1098d7096eb1c8c72e47978d1e15e436b47238726493c727439396ea0e4c1908785105e1e5c3918ed71866099c73e83d324ed30ce1c98ef48e472dd41c98e5f23b238ec15387bb1d7e0a241908785105e1dcc15482ab1bca49a470680fd0e462e2e18d833096eb0e4c1908785105e1dcc1538347063a2dd44dd87bb1d7e0a245c58e9f1dea095412d8e7d05523b5a5c5c34713760a9c3dd8ebf01063bd45c582a9055e3b5c6f282731b5e03bc8ec8e3b01121aec0ca8023005e06dc8cc84a101aa11e41748bc39e2612bc78f47bb81121eea5c5cef501120a9c73e833104da099c6d78ed7171637941558ebf03fa0a8a5c5c0e324d6476471d92691c1a03f40b68d7f24be49b25bac3470726397c4ddd24f07990e4e93883928f770a8c392c02d22a10e4e1c983ad06421e14417881b0ee60a9c36086710cca1af45ba872507622e2c3dd808923b20dd45f483e306160a8475e47bb854e39643dd808b17851c961c983ad054e26ec39291d91cb21eec5e1c1ed05452e2e32e866d17860e0c1c3837f199e33345c586850d560cc4300820f0bb635d25e1c65d0cda30d45f491d1071e0cc4619820f04261a143558c230c02176a5bac393075a19c4332831f16e90c86338866506420eb41c9839d063e0c745bac31b0f76476439283b117862dd412a91d106f62fa25bad1d901121b0432e86bb0ce219941ba8b75067e04240ca4bc38ce219945e191d122020dd45ba4bc38d8219743388b8b17d20dfc19e47bb854e1aec72c808b05460a8400e803103fa080c06380d3059a0b8c17784791caa395c72d8e6b1cca0acc031823d010a12bc6e9875b015a1fac23d871f0f7611941f88e61092a399c07580c1077636121c9c28907262f0c6c283b124f23974937825504ce366472b8e5b00be038c8b68753104e1d9c181527b807a01ca93cce550552396c72e92778cba19b413a85db1aea2fa4611821323a135d61c1837f1716084c6604bc387260eb436086bd076e0ebc6678bc31cba099c1f34bc38cba19c43368e5522020aa45e18e5b042635d42ed82751cb90e4e1c99271876e36128e3c77b0f3e20948694393a3b20e4c1d686710cca1c941d89271041e471c12a837b17d247441c78c3306621a1493951c7a3b20a9c3388665238d49c68ec82a70ce2199493891c786ea471a938c67124e20dfc8808be8a4e3476439286c10cba19b435e927116ea2fa41c78c330d0a49d41098c230bb609d41f35275866249ce3bd879f104a1ab2938c65d0ce219b4332837b0706098c2ed863119811c9632e86710cda199461a837506f6095413185db0c6235d2190c39907360c8418e831b05121c8e39287230892366472e926f84e609b472d82a91ca9499e07480c1039a131a391ce5f1b5e476471d92671bca49a4706816b23b238ec0db92691c1a01840ac87270e5a209c40487230eb249b48b680451d3e095c73e5267855e0aac73e82691dad1c969338e5f23b238ec070816f24d6017c03786ff0e02209c41487530e4a45b474f926d1bca0abc1558e7d04a63b5a936c0890d7649a47068133032e0642934c0890d7649a2935c0890d7600dc01c8de51c1a49a608481a10325499e9278449079239748e8c38307122dd2224d24f23a211241e4524f85ea45fe17382ac8893493c360865d0ce211241eb833f1781112636086bd08920bd48bf51d1a3b219c433282f9055a0bd472783cd23a20dda932c31d076e0e62931c2f524c312ec326482d905e20b48a4525f8e4a20a4380525d9cb2189473250e9a1d2366292dc4c10c99496625d80d49d9b0b3c1688e929ce347e47498ec3048608f42f481ef1d9a09c473852578bc619228e8c24f0c9145760308ec91d8647440e2915ca4ab0fcc00a525389623a92928c35f079948460769210a49f04248a84df79bee37340cc8dd29bef06740cd8df69bf737ec0b58e26a49b) (ReplayFast.packedGroup 6 0xb74745803b09b249847a544d980be039425180c10e3220a437292551e6d0a3e0349339051e3c4417a934c851f01a499c8543030205ec0bf808100be1aec25884d9269e131425d926325d23c4c06c8037011a11d423c847b07da0254387870d103220a43748719002a0a3c060534f8a8601a499c86bf0d764d1c04684bf08ea11e423d83ed07ee127c047934d059a0bd499d92e8a69b150c9a3934b897e19329a3cf1305ea4d1a26cc4d909764cfc75f934985ea193226cc0690d7e1aec9a4808d097e11d49a284791d7e0fdc17a9251093e035407784d8a6933b1478982ed268f494477f53398a860e5499c8ec31e624d1604582ef054a00c435d84bf08f14d0e2f19178a6730e540bf921ca66b017c7628f4101162a6417780e52669487625885430102017c35d9339098a12ec99f8ec52652023423a80e1006e11ec90e9341859a193299fc4bb267b0bbc32653398962150c04086bf0d764cdc04684bf08ea11e423d803107da0fdc24f808f26724cec99482ef05494cee040919181ca464299cc2cd05a6035415280ef1d714cde02f8ec501c2022c54c82ef266b0a9475381fd05ba4cce74292cf818200ec96753319eb21454729532f8cde199429386bb1d7e38bc7648ecf0a2a1b4468e532d9bda45bc7a5532b9be245bc7a952e99e323c5c6f2854325d14ca67648ddb1d8e150c8b78ec4a64f394c78f8101264b0e540c45323a2e63af2990c05f000e01c298fd27f1d791c8639080c0a63b0e54232c62525e2119298dce4b0a86391298cd31905b23c4298cd27f1d854c5e40c86e89e1f4a7c75f82db1e3d348623c92fb07ee3c3a2c5d1af0d76162c63c8189020234822c5d28f072a38bc76486d10a2a162a98ac47b08e94c4e0cc8e00a62305b4038530f88f6131a986c16d02b54c2e02f816f02b54bf602f92fca613017c01a8072a60f19bc2b886650a4e1aec63c8c6d0a864c1628a8e44a607064492e8e6aa603189423352ff8d761b442a18af2a53f0b6494f52fd81824bee38b88270dfe017c93d52f988f23b1297bc59d21d94bd68b98f04a5e7465c3e14465852e18cc23252f185b20e5400880130312118414c51f780be47da977c5150dcd4bb60b79100a4e305bc9385219a4323cfc2558f48a5d71c5c06052e9a2de3c4a973c00500e54b961e8839516454b8e95382d31d7d4b860fa9178a5bf12c473152dd872a31ba96dc4b11e214b6696c82df05c23a7a96cceb705ba3c7a96bce9125ab00ec03952d38f5610da968c0c1259f1c5c41386ff00e54b3635d8ebf1d8a1b442a18d4ea59717bc8f652c98da20e543108c8ca2f345e411f52c78cda19942ff8c84a58b189475f52c3800e01ca408c82b10221962960c1f5072a0a9c1494c198d7630641d783b518f12f9635d8be519620edc62152b380be4aca95fc395077d4af68cb876aa2cf459c03b52bb82de4ae607092b780be01da95ac50f0b36164a959c03b00dd4ac60b780e105a22302957c5e30ca14ab676782b71d214aae35f86650d7a19bc041807f010a376c7628ec322de145429385ab1d8e16744b752a980be4612953c2d9059e3b5a952c59d0a2a3192951c037007237649348dfea543017c01e8070a53f0b84767529d87a20c0a94dc59d0999230602f91cf0fd61d6c11e800f000a23028e7c05f0e0e1cbc8e75161896a45828dfd1bf0485306635d8c1907622f4a94cc4ad01814a5e76b834b1c654a5617383cca527471439c518b802a03048c586e4a2b739d475c808b22b54a3e9478e6a856f07f415b529180d2148c0b2528f872a3b3a3d1c8190f454a360fe82c6a5170b8c74952898f2a1ec2943c08705720a82942c2e90c99486e90d80c0a50720a492fc719018146361ca80c1231a060a876c0c1099a43b438b41338072017c070819900e2497c09952819d720e5476b527f81162a6215bc08b056e0a8a93ed1ad03c949e633686650bf549de8cb870ea4e304040ac526f872a0a4a936c4e30ae6151a926c5731abd489e17383c8a447020c14951d187620f4a8d4c82b0f0d440602f80e1036e07940ac90fda38a1d1a6bad151021247640b781711be92e763e387658f2a1c52389c7650fd61c4a56ec08701de0afc9134a9984060bac1524a03948a280c5ce812515312916522812302562b72522ca45025e2772377c7eb0ddd348672586d11ca5064e00d804b0366064a667c8090e3930d6270914e96eb1a1435547dd90561f7240fc821103d2d8638f80c0926b397c8ec8e3a8fb3476472e47cb8fb21fd441a478590561f2a190c31b066506461908785220224d48ec8b611c7606dc0308ed723a21b0435f86bb032a0644016802f021206cc61a8ebf16ea333c78f8d21094212bc23c8f129a430b3c04186f0999f38ec35f86650d7a19bc32684bb09823c5c78c85ab1e22149c2ce85151a412dd676b8ebf059e474435d80d308f23c4c5ba82f31d3e0e4c9124b759dae3afc167808301ce2dd478f4c35a3b238ec0db80e700c21aec3dd82a5014e034c16682ef08ea3c7c789808516eb12bc8b44b61a3b21b0435e8b7516c2474436086710cca0dec1ba824b235209541c182c3164d2dd68e886c10ce219941e78b2716ea0dec1ba824b235235d249ad1011cbe24d46678b75879e30d45ba8c8c9c9f1d7c87e82fc999f1af436087852202397c49a8b6187ce493249acccf0f0a)))) (q (q (ReplayFast.packedGroup 6 0x3afc16f90f126c2485476050f180423b3c74982df1d861c8c04686bb01a611d423c847b07da4cec9a64ec18e560f341a3915d1c5e494475e40998e46023401091610382020402f86bb21e2034c166847907ee026493f82e51d823ae401e80e325a10266391808d0d7643c4069847900620b3497d82e3054602649a7c0e301ca490e9a7916f1dc9026615380210d761c8c046847907ee11d48b081c10102017c0608717104e1bfc93d86d1160e13148b78c8f0102017c0608717104e1c2c04686bb08ea11ec0bd8099248637642f79350960f1afc24f80a726ca2c1a93dc05f24f63cba97dc723011a1aec87880d308f20fb423a847b059a00847618ecf26764d6406c9328a1e31c8c01091610382020402f86bb26c243c493f929f01824da487292fb1d814da693f8ec722c202040e0805f253e030438b88270f7e3b3c3688d8526cf18ac2645361811a035c07180d901ca4ca4152802501aa12dc77292871bd543c601083ad25b21aec391808d22c20704040805f01821c5c413870b21e21b449ac82a1054a00c423b936126cb05ec6475363806e025a9b0c47b054e017c0608717104e1c2c04c935f014e2c1a9afcdd91bce4d762f791f6a6b31b440109161010207041d692d900be030438f87eb10163b0c74992c98bde1912878c08d01021aec76782a1054a0a9c01881fd08ee3a4423d90f10076025c6f847238a861c8c964854326b23b1401080aea6b7143c0b453598042458404081c10e460b3402f854305c63b8407180cb15323d241768f130da20bfc9a8c0c10e3e1fac40586448e4700842a18f490e463b1416d91610382020402f935126af038406053518042150c7a487231d8a0b6c0e0805f0e3620643958757015e3c4c1e6834702fa4d4475353338da2323a794cf490cda199479447238042150c7a491610382020439180e301b23b849438de8a593493c7894f298bfe0bfc6444c7d8b56167463e44d989b20a4a391c05f01162a641528ea703fa0b7c999417d80be45b2057d2c91e910086040805f0d760084057817d011a12fc9a284791e6e3b241fb8f29007a1c8c7a5916f1bda03649a582cd05d20bcc7748eaf055607d41498073268f465c3b147238102017c07284a50c9a0b3417a8f19037e4b420bec0af0042020402f8f4302fa12ec9a382cd05d20bcc17a82ef1dd23abc78c8ec901c607d40df935708be1c8a9abc4bb18cb017c6325347a4c205f2969c0e3095647da0bec0af1e86020402f8f4b01ca128c0be80d3059a0bcc17a82ef1d5e3c6476481f5037e31920bec17d0c99475e251805f23ad495602f843682fb02bc7a18f4b019a3cdc1f993471e3205f476492d324aa46da9a9d16d24ae46d2969c3cd015e3d0c1f984a300be4d4c969535587ae3c129a9c3471e86128c072808100be1eac3d6881910121c6c39680c105ae3abc9a8c36924e24c6a0bec3cd068e0f247a580e50102017c54c82a51d5e07b40fe8e8b007601cc37f88270dc200540be9230a68f02bc79b83f3019a128c072808100be06fc1478ec905b24b9e060871b10321eac969d257086d0a3e02f8a99054a3abc0fe82dd259e3a2a057c28f098a02bc17782f305d20b3406980cb0a86070401080810d764d1c8b7847907da4d349a7805f0c8e178c96992e71d494b4e02f84b1242a4b4a9a7c0e301b2377a969c05f25a54d360e0808100be4ca476180d9006e12c4968534785de0bcc17482cd01a6017c7628ee11d4e038c97352f981c612c42f491f6a5cf07d432385e322f215fc647428f815e0bd416680d30196150c35d828f1e223c4c78b847508f211ec1f6933a851f02bc17982e9059a034c06585430382020435d828f25ce11d423c847b07da0e4c97c53078f7e132297cc1c101024be47728f3501c612c48fb52f98382020402f80e5094e4cec9708ea4a5cf017c7a08ea701ca129c0fa8c65872645e226cc62d053102be930864d004202bc2a186bf0cca1af433784bf1e624d1c293931b260e14542bb85ab18c902be930934b051e0b64973854303820084040805f26363d0408080e5094e030438b8719104e20a437f87bf0e6e1d840c1864d1e82039406680c9232202bc149428f8a86070404086bb051e136404684bf004e11e2973d26125cd4b9615592e4a5cf01a401084d905b24d2c32680810a863d0407281c100be129c060871b10321eac38c88290ec21cdc38b88270f7e1bfc03480cd01923cc48c88293015e060c07d801125b710d490ec50f02c9464602f92e6815f065c35f82a7232202a40578055092d46467a084a70d7e126c6f4809118b615dc26344d98a860704040828f268a4874761428f9e82129c99a402182fe05ec0c0828f0042464417a84d91e31464672584d925f23c62010c17b02fe020402f8021232213149a682cd05d20bd417792e91d7e4b6c76b80d9006e0aac90d8092a673009c06a51918042020435f86bb2672023425f847508f211ec1f683f7093e023c9a682cd05ea4ba48c88f10a69b4d2c99cc0210a860a3c0c0817b26363c4c17a92f9879a0f241a383cf25d900862a186bb072a4ce40128021004e033c06882a525f10a3e0c0817f051e136478c82f524ab494478252319e96020425192551d920b5c91852559e96128c040808b054246041868ee889b302041ca8ec901162a641779345054a3abc7a181ed03fa) (q (ReplayFast.packedGroup 6 0xf020bcc08100be030438c88290dca1c5c413870b1baa00ec9b98ea71bb20fcc0bc537380be4c726eac71910521b9438b88270e16020402f8e851baa0fcc01b817982f2024a9b8c2e1010206fc02f80c10e3620643d58ec51d263b0c9b7c05f0d760fcc2f7843d23ae143c76384b90b314db601093331e924864767808b15320eb496c81bf0102017c06087170e36209c40c86ff0f56481c79f536b8a1e1b9a903c3f3240d4d9625c93618b461652903c08b00be1aec21a80730a1e00dc01d85991be23a440699206a6bf1c6c40c87571d9e022c54c8eb7075a4b6402f92ad05c607bc152823d004a00b41a3834b02c6394a999c4c126664d66179864ca667202c9a6935126654d561a588c0a6a34d3c7988ec309464cfc79a534f89561294762933f1e814d3616982dd1d2d4cce26081bf0102017c060871b10321eac3ab93331d8647c417792aea3e3017c7528ec301160bbc8f853338d7613042cc850f00be4cdc1f98434a61f168c763480b89824a12391c10101330d2c3734021804202643918f3710164c3c97a8f19036a3b067ac8ec105b612cc040805f265b07d498ec5ef22f14bd69878081037e0e5497a530f81b2039499652f59eb20b6c79b84b323ee4ba6647863719154b5e23b92c988f61322405c02101323d643918f37096602340408ec915323abc16f85ef25ae202c78c81bf25914b5e04c8ec90e46038c9b082e31dd14b268fb8f368e47038439152879d5e3d6433686651e6e490e2ff92158bde3212644c2e3250d1c8e04c8f430e46322478c4ec19d5e4bd45a54c89804202641568c7d85ce4d541e4480b8102017c0458a9905da3abc15283cd05be07b41a3823d0eb61fac38f81b501811c8e01080991eb212bc040805f037e0b84060871910521cdc3b087b50e4649fc98e8ec88e47008404c8f59095e02040df805f05c2030438c88290ec23abc3918ec90c4a0e540fa82988e4702640108f59095e02040df805f05c203043918ee901160b848b482a7054607f415a8e8a8e47022c38c88290dca1c5c413870b0132020402f82e3250e0a841528ded054e07b401b83c1a6c6024c22c817982f2005204cc0e101320084391880b07823c7c16d808d22c20704040805f0d76030438b871b104e206438587bf0f5631f45a58ed71e222c1c78b8ec125d1319e1558c6698fb00848b0808103820264391880b07823c7c16d805f01821c6c40c87ab0e2e209c3df82e518da322490a8c6d0d7e1af49a68c7c960f023402f8b06a2ff023402f86bb22fd32261728c6d0102070416d817b1912485678b91731e053226172805f01821c5c4138743242a017c0608717104e1efc38d88190f560234583c6bb099a13242b9847b086a0fb423b43c1838202041ca83c105ca4d3c1e082e5160d0f06035808d0782035c07180d901ca035499584b70da23b9464480e5011a01ac06b80d5096e3cd40718ee50bca097c7a74c898cda1994644922f84be17d21e0c2d907822c1e9998b06a3d3135c06a517fa4aa10ec1f68573261e11da583d16105b2017c060871b10321eac38b88270f7e1c2c79f8ef122fe2c1c647517f811a1aec9958f531d830aac25b8c67a62a4d8a1e0d33318da458402f80c10e3a20243c8871b10321eac38b88270f7e1bfc0358f3f1ea62c1c1e0834723ee178c12881fb25ad202e04c87230042202c6338ec101c6036407292e905ce490a760c0210e4602644058c67011a1aec069847907da0b348b081c10102017c060871b10321eac8bf80211e3e017c78891e91d3d319e04686bb01a611e41f682cd0cca19b42ff828722c20704040805f075a0e5417b8c6701820364072923f26561b4464485ef245d319e999871b10321eac332866d0bfe458402f8eb71e7e319c2be84349017038404c80211d82202c96491610102070478f82db00be030438d88190eae4b2c1568e9ea5930ab4788480b8042458404081c101323b0478f82db00be030438d88190eae1eac38b88270f7e1c8c35f86bd18da4b249a68c7d0102070416d805f018205ec40590f0a69b2c1c99dcf1125f70f241eb8efaa5934bec79a480b8e2e209c3a1880b242b167490a50f19d3e43c41e4480b8e3e1fac40582db25914ce61a383cc98db023435d8c6ca5f70b6c02f8eab1e2e07d42f783cd068e091290acf1107920f3c0f44ec180421c8c04c81c101020e549998ec09e1b0fdc077849e9d833b0406c80e526553b0675b81f505b2199435d866d0bfe02348b0805f01821c5c38c871b104e20a440c86ff0f7e1d843d582931d823bc493d82ab07ee37c424884769d831aec79f808d22c2319c5838f5318db12dc07b933908f12c1e02f8b0698cf32242f48f5d04ea3c32583c08d0d7615f42bb8435098e0fb423d847681331c8c010916103820204332866f01323c7c583927f1d863afc17883cd07924d841a38369079e38bc29381010a2a4bb4373817b18ce18f46364b078042026478f9161038202047608b07059a0bb41718f111d3e3b5c2f7920581c647da583cec10042026478f872326c22c1c96c82d505be0f2474b90f187ae3a6a583c6bb011a0a94018847708f611e425b82a1054e199433685ff22c20704040805f01821c5c413870b0f7e4d8c9af8491014e2c1c2bb920509963aac2f78f349e3f05dc78f4ec181321c8c01091610382020402f8ecf1d26) (ReplayFast.packedGroup 6 0xf241eb8efea1e3008426086650cda17fc14b8f1f01a6189464285ef21e14ba614b802109823c7c0bc82db097a1284069808100be05fc060871b10321eac3ab90f103ea17bc8eb824526723c4a0bcc29702f24ba493f8b4b1d7d4ba601084c1097205e414b8f1f097a128406980cd02ea19b433285ff0e1a0a8415383c102fe4ba464343c1a41e020402f83c122d23b82907c2d505be3a5a386c05f00da3ae474985ef241d05e614b817924fe4c8c75f4179852e00842608f1f097a12e4250808100be19b433285ff0e1a316c62a817919123a4c16f936f248a1bd20bcc1b502f1315635f808f0902126c62a4c5b85fe321a62acc5718b618dc62a470d852e008425080d3010205fc0bd937d0e1a05e46448ebf07920f5c75e4179852e00842608f1f097a12846ed81791bb14df614b802109823c7c25e84a11d8a3a9c0bcc2df02f11c3601b83f309020254387870d103220a43d587c125690a5e0708296a6f70d2c3128bdaa6cf12e479a535b80d60b9406a44d99e823d4c31284d8a48737ac6448ec6a3973b3c6448df085ef1cdc3b087b505ed1366336866524863aaa14bc0210d821aec8e5828705b20e5414b84bd0b2a4d6c9bd84d926fe3b7c3af923f26b24d9c04782ab1e7e18ec1638b2a8ebf12a49be44d9811a1aec01084bd08f20fdc79180811d4a07d401e805f00e61bfc413875f09b14e063168292a6f74d6c0108297097a472c25984a526f64d64793c08d0d7612f423c83f707da00bc01385950b460b64040805f1d563c9c0fa803d00e61bfc41386e10ea600548b68101068e058c724537b811a1aec01084bd0b2a11d426a8f52a6b71aec0108297097a16542cd85990a1e023423c83f707da11d423d91cb05b206fc040805f01821c5c38d882710321c2c3df87ab26b63c8c01e937b1d4a4dfc76f84c7247e0aac04b537f811a1aec23c83f7004e11d41728c6d01aa03bc879537b852e023435d8021097a11e41f685990a1e472c16c8081037e017c060871b10321eac9ad87238e46148c720429780420a5c9848f310042472c14b9309072a117c9bd537da6b23cfa9bdc4a126ce4dd69429218a6cf0eb436086bd1dbe0f9c999c3d118914c2635d84a10b2a12ac2529308852f472c16c81bf0102017c060871910521cdc3b087b5052e4ccc17b8f30a6670a5c01091911e7e4d64999534385ca1932999c0212322472c16c8081037e3a940fa8c651e7d4b8602f93428e4706fc0408722a323130479f4297a3960b6404081bf00be030438d88190f561c64414839500421aec14b91910b32143c9708434a613168c7a052e18ec202040098621053146468e582d9010206fc02f80c10e3220a439b87610f6a0a5c17b8717104e1efc37f8395004212e47a0919126ce0a627a3c05f2585119617f92e085ef0e5416c81bf0102119214bc02105ee0a5c7a4863989824d6214bd1cb05b202040df805f01821c6c40c87ab0e3220a43b0873700421aec9789375052d0bde98491cb05b202040df805f01821c6c40c87570e3220a43b0839505ee3a9c77081f5052647b415485e91d0a18e47a342f7a3960b6404081bf00be030438d88190f561c6441487610e6e1c5c41387bf072a0a1c1d680210d764bc49bd92d52666166417b850f072610f2984c02126fa0b9414b925b1e910a5e8e582d9010206fc02f80c10e3620643d5871910521d8439b8717104e1efc37f839500421aec9789333256a10d423d845b0902143c984891b052e166415380c9098202b46f8537d80424df44058f48a6fb472c16c8081037e017c060871b10321eac38c88290ec21cdc38b88270f7e0e5401086bb25e24dec96a93330b2a0ba4995537b80be1aec95a843508b6143c14c859903ea130475b533380be1aec96a85990b2a143c21e85e30ca24cae2d18f52a5ab12e42608f52a56b017c35d8435256a131a8e5c1bf0042020435d9333011a12f423a847908f600c41fb92d526da4d1415282a305c60a9c9958f3f1dbe3c8c254803d247e472c9bd532b89661294797932b24f600f493b8096a6db023435d84bd0b2a11d476184a509aa3b1a96ac6bb097a1664287808d08f20fdc1f6802700620eb402f92d515324d1415292d905c6030438b871b104e206437f87ab24f64d6c9be8ea4a6b7017c21a52d58d7612f4046847907da017c76192d50f56206438d80c1059a4d2c94f533380424ccc90c936d05c206fc010808100be030438b871b104e20643df87ab26b649fc7628ec326ef49fc02f86bb07e64b5425c8ec726e3133495a8434a5ab017c35d92d4a6b74db417081bf00424dc40bc935b037e020475282e100be03049bb80cf26fb022c38d88190eae1c5c413876705c2017c76f937b054e0a8c01681ed047a0d1c1a581631c814dee170937987a20bf29bbc08b05420a9c38b88270ece0b841808edea6b7022c1708081037e017c060871b10321d5c3d583c11d4e0bfc11f824303da004c1a3834b054a10f472280cf26b50f06040805f01821c6c40c87ab0d760fcc1e08dd526eb034c96ac5990a1e10d2741c5a31d5537560458717104e1bfc02f82a503fa4b5473743c187e6022c02f80c10e3620643d586bb0bde10f4287859901a60a940f6917882f3022c040805f01820b8c15b8c8905420a9415381ed02f23cc438c88290dca1c5c413870b0102017c7418de70076))) (q (ReplayFast.packedGroup 6 0x2bc250928b250a4bc4995c6bb09424d72978c6bb09421654259932aa5174a2c8b08f5909664bc2945c4a1250902be0578181251606fc040805f250a4b64060871b10321eac97f847f0d764d762ca85a31e694bfe35d932b0b294a2e01086bb0cda199425c84c125aa4d9c755828f8bfe47ba057c18100421aec0579285051e3abc7558eb70da203dc63c8993132a03541ca928a851f06fc040805f015e4a1496c828f01814b9e0cd92fe851f4b6401086bb0cda19942ff92f1051e47be2f78d4c851f1c6441487610042020435d935f072a07d49c08c74815f060414792d92712008435d866d0cca17fc0578eaf1d563adc69ec6d11a9e17942258eb2815f06fc040805f01821c6c40c875701a6033401086bb015e17bc6398d4f072a0edc3688ec923de0912057c1bf0102017c06080210d763d647a9935f096e02bc391c3950c4631d2147c0d3037e0604040805f097e12ec7a08eab1e6a0fcc16e92e6830334f43918e9f051e1aec9ae85990b2a4a14287859b1e2206043b2535d8042020426084bd1e223c7c78985ef07e6475c9c592b58f523d1e41487b48e471c8c69ec4a1094a12a49428f3e8e470a3c69e928525b21aec2cc850f250a02040df805f01821c6c40c87ab0eca1c8c7524f23811a11d23b2c05f0ec934f60df828f0042020402f84c1097a4b6406087170e321c6c413882910321efc3da87ab1a7a3a947538eb707e64e1c95a4d3d810206fc02f80c10e3220a43da87610e2e209c37f8665098219b42ff84bd01a200847918f311a7a3d1c2314f23810206fc02f80c10e3620643d5871910521cdc01086bb1e460e540c48c7301f6004408085ef086a48747294f23810206fc02f80c126ba4d7a147c28f1e463c429c7c4a71e6d3c8e791828f00424a14978538d80be030438b88270dfe01cc00291789e470a3c7918f10a7174c042318ebf090232246f24f23851e008402f8f2327130084978c6bb1e6e3cfc960c6d11aad3c8e0df84a101a6033404084bf1e623a9416e80c10e2e1c6441388290e161cdc3b087b51a7a118c00392f11d8632241508de7054e025a69ec2dd01920334040847b08fa12047918de71912015476192c101590a3e010808100be1aec3368665094a0a3c94292d90bfe34f478c8e9f1e3e07042f780c11a9e1c5c38d882710321efc3d584cd0af21d9269ec28f250a4b64252808100be06fc69e80c0a70f4c0424093379d2632246ec53138da2353a69ec05f094a4a1438d88190f561d9438c88290e6e1c5c41387bf0dfe06fc332866d0bfe4b7426286bd0d7e16ac2528d3d24aa17bc94d8eaea5bb131435e86bf0b56008435d8f5926be167496e4d3d8042020402f86bb000e00442188071030a075469e4765886a10ec1f683f321de0bfc7a4428f894a0084040805f0d7619b4332828f1e323a7c0e087651e3e4b642ff85ef0182353c38b871b104e20643df87ab099a15e421d476581a61294010808100be12fc78983f30eca1ec692b91d68ecb1ea43d5882910321ed438d84630182120416b858b9bca322475f428f894a1314040805f037e1d9496c84c301821c6441487370f62143c14780d100424c4a147c081037e017c060871d10121fa438c88290e6e034c066802102ea162c998828f054a14540f693731c551ec638d88190f561c6441487370e2e209c3df86ff037e033425280210102017c35d843507da001c008847700e2061423d81d5098d1d960df80d301a20334252808100be1d94287938701820b6416e8eaf1d2614541528e2b005a05923b2c4bf037e034c06684a50102017c9c480c105b20b7499b8e9307e6322415084351bb20a9c3d884810eca4d8a9c4c05f0e321c6c41488190e6e1eac9c18434a70f12fc06984a50e321c6c41488190e6e1eac9c1925724a94e16068931382ca06fc06980cd010200b407d8107054a06240c2839526254e0e0df8021010200441f98189072a4cda010c0e10041395672a8f1ea6fb1aec2cc86710cca0b9c1e483cd07ae148c1bb5371818247040ad536f81821c5c38d882710321bfc3d58071000e10d2961c0c10e2e1c6c41388190dfe1eac9618434a677129402f864d059a0bd41778ebf1d3e07d499d843507da0fcc8778f12a6771ebc3f5875b072608fa987c369079905e693f86bb261e1652010c17900424ba635d91f38b3214bc2ca42978bc60a5a23fc4b30d761664287805f08fe0fb41f990ef05fe10ea877c6bb1d07023423c447f89661aec2cc850f0b2a017c21e85ef1d050a5e21d8181a1de13320bcc297004213040bc8f11055a034c14b933b02f30a5c01084c1097205e478b82ad01a60a5c01084b902f23c5c1e483d71e0505e614b802109823c7c25e84a10102017c0bc82db030247cc5a58f130c4a322c0bf80c10e2e209c3df847f099147ce01084c10972060414b8f1f02f20b6c25e84a1010205d402f866d0cca17fc8f9862521e203040bf8c8aa3e7017c77082ff23e543c638d88190f561c5c41387bf00be4ba20c0c297004212f487881811e2645cc77f418183020a5c01084c11e3e05e4991c625191506068788021097a034c14b817b03024c8c78983cd07920d1c1b483cf25da3912991c4a101020a5c01084c11e3e05e416d805f02fe030438d88190f561c5c41387bf25d31aec1f99370a1e30a5c0108179097a034c97490f11e26) (q (ReplayFast.packedGroup 6 0x20402f8ec31a260b6c060871b10321cac98f51c380be49c4724499582f2261405782e524fe01ac01091730c9a4a2c98c91c313294a2e78b8f1f01ee31b494580d4a3871aec8e149958d763b3c75f8ec70da203dc4ca80d4a2e74d9c7618d131e223cdc760c6bb072a1b4463c4d139e7e1c8e25d8f3482f3261405782e524fe008404086bb0e460f341a383691a264a140bb9325020245cc760859902f2143c16d86e69a271c8c05782e5079a0da41a3898524fe0084040805f1a2605dc99291731d8212e425e8ec71e820b6c96251738cca19bc2b8852722e54c9639180af05ca0f341b4898524fe0084040805f1c9238bc63682db1c8a4b1606093011e8e1c628b9c0810d76040428a8d171a3a18f43734d1381021afc35d86650d7a19bc26084bb1a4216ac2938ec71c924e1c08085151a2e0a443734723930a02bc172927f0042020402f87230c9a3c3c060871910521ed48b993250102017c057927f05ca2614391864d1e1e030403580210d76344c8e1c39518f2245436880d501ee3d4a391c985015e49fc040805f0e46348478780c123863c5c25c8f18a3871c6441487b5130a3484057927f004202049bb92f5097212f496a93011e81348626084bb1e951c8e4c280af05ca49fc010808100be1c8c78780c10e3220a43da8d2122e73afc78b8f1f18da4c047894d218102017c060871910521d8439b80210d76344c1ca8c750312003c9c04d13930a02bc172927f00421aec9af8ec70da231b46a9861f1d891c8e35d84bf09763d0478b87231d8d26160da8d13015e0b941e68369068e45cc1d6898524fe470c9624d13930a02bc6898d2126b24c64788528ba5163c4a98cd27f00421aec79b85951e7e4dfc761839518ea4b763128f309a43020402f80af1a264c64060934325ba3c42689c985015e49fc010808100be1aec6908d131e1e030438c88290f6a4c9475f8f1f1e324c042ca937f1e254c9638d88190f561c6441487b50e6e02bc93f80210102017c35d92f50b321654287937f086a4da40089324a5eb00840408f591d924bd49808f429a432614057927f0042020402f86bb26863c3c060871910521ed496e8ebf1e3e4c04789808d1a414b7638e88090fd215c401092dd0da216742c35343930a344e9a180ae930b02bc4c291731a263bea98fd2711c81470e040805f1d7a0b6c060871b10321cac9388e36a1fb43f40f54d13930a02bc17283cd06d20d1c1e483cf036a45cc93f80210102017c35d938302ee344c76084bd23860b6c06087170e321c6c413882910321d0c3da87ab0e564bf428785930b364c04722816f03d54c061f99300a5fb10d400883f302be39128e1c0af22e64c7a760cec11d91344e010808100be199433785711a26149c16d80c10e3620643d591c30d764bf29c1c985015e45cc2608f050cde261405782e5079a0da433284c10a4e131435e86bf0b5606d493f80210102017c35d8d13270603049c382911aa634fc2bc8d16a70f1aec63c8c6f0af2318a9c1c4bf130a02bc17283cd06d206d402f871b10321cac9c18e4502de040428a815aa7071c6c40c87ab015e0b943d84d138cde199429384c50d7a1afc2d586bb1c5e167428a8d12a6bb06fc7884985930a3c44057927f130a3cbe01086bb1d860e5463b4985815e26140df935c930b02bc93f89851e1e0084040805f01823cbc38c88290f6a4e0c78c8f1f097a3c4c1f9938aa70702bc93f89851e1e020402f80c10e3220a439b8717104e1bfc797802126ee0e549bec189000601ca9bbd27f1d9212f49b4c71b10321eac38b88270f7e49fc9bb8ec49e5f26140578f2f26bb096c77a52fd9a2e10ec31b8d1c9e5f020402f80c10e3220a439b84c50ae2130c06680210d764d741ca8c7925fa061c0c486d11e5e065c07d80ff07ee387c23b8059083a051a9aec4c526d202ba4c2c0af24fe008435d84c1097e4bc44c292fb9e223b0c3918f30a5e306fc0e08f18930b020402f92f10182261497d82d91de94bee057927f130a3af2978c4bf015e0b9463ed2570301261612d80ae83031c6c40c87ab0e3220a439b91d724aa4e0c78940af815e06042508985250a0b9c0bb84b31e6a31b490c4985894212949be938e830302bc17383c907ae2d1c01086bb030231f44c28eab01ee31b494280d51d4e05dc04589870c4a3a4a4c2c0af05ce0f241eb8efb18fa060405782e707920f5c5a380210d7619b4332928502ee17fc2f78f03130a03dc06a4c7d830202bc01086bf0d761af4262937d0b5631f4757859d1a8131f60da82e7075a31f4962c64d1e3d06060c080af05ce4bea63ec4c505ce0f341a386bf0d7a16ac63e808100be0b7c01086bb0b3a351469f8637237d06060da8181015e05dc17383c907ae3a6c05782e7079a0d1c040805f05be17bc8df4181815e0b9c1e483d70976060478151bfa37e03020c0c0af036a0b9c1e483d71df602bc17383c907ae060474d4de385ae45b20c0c0af097e0b9c1e483d70102060416b92571dfe0fcc8eb82e707920f5c01080810f5220a43da846309023af46448de283030b9c1e6834700be030438d88190f561d5c0c09255002609120c0c2e724ad02be057802103024a141478f10a5171aec04592c5130d0a3e78f8e9f0d7619b4332828e830306040578f171d3e008435d866d0cca12ec78885ff23de3c7a057c1810042) (ReplayFast.packedGroup 6 0x20402f86c10d7619c433286bd1d563c5c0fa81bf072a316c8bc82a90bd23a247a7826f06e60f8c60c8c4287271d7c25d933f26823afc0df83928ebf060403b8eab1d8e3c5c16e808b05de0a9415081bf0e1b07b41538c5a830302bc0c082ad030201dc05792631dc906060578edf015e3b5c0df808100be060477882e101821c6c40c87ab0e3220a43da80771dca008435d875f24fe3ae4386936525e91d7e7788ee50f4e12e423f4181815e3b7c0578ed7037e01dc772933f03023ae203bc077094212943af8c7c9a2f0e541a58bd298fb12942548f3f0942191c336866502f3184c2fd4077815e05e41568076852f0ec4181407780ee0a5c788927f00ee3cba14bc17900ee008414b4c5b8102017c060871b10321d5c010916b047a0d1c60c498d8d764b0214bc66d0cca0a5c79f417980ee05e417a83cd131a0d7477d498d815e3b7c9a482f5079a0d1c040805f09823a9479b82d103824604060922b1d8505e603b80210d7605e493f9359097e4bea0bcc07726ba01dc0bc898d0102316c74f933d05a2028475f4c5b8102017c03b817905a6030438c88290e6e1c5c41386ff18fa01dc4c6864d05de0e4a4c6c08100be034c26092f11d4a3c4416e80c10e3620643ab92571d4a017c8f691f082f302bc76f40a183ea319203bc0af004219b4332807702f22d2c05082978bfe26520bcc07702f2008402f86bb131a06fc9788f1f0b3216544ca850f0b360a5a4c6c07718b649fc787802102f2020402f86bb01821c5c38c882710521efc3da8d171e3e3afc980898d09924c547894d1780ee316c93f8f0f0102017c060871910521cdc38b88270f7e1bfc01081791a2e31f61ca8c7c9a2f1aec7678d57099a1b442cd85951d91316e03b81790042020402f866d0cca4b642ff8d1718b6030268bc6650cda17fc96c86bb0e2e1c6c41388190dfe1eac3ab87650a1e16644ca933100d2143c02f8eb7266201cc002823d068e05a23d3c6650cda17fc35d8ed71d2e3bc4774817d8da217bc6a7407782f24d240bc93590d7601dc0df92f10b32143c99d407782f202bc040805f02fa4a9c06087170e321c6c413882910321bfc39b87ab0eae31f41ca8e9f271a45b403980770bc60d1c0038651086a033c287815702d238ea0c0c08100be02bc95380c10e3620643d5871910521cdc14380210d764a04488818901f600440808435243a38ca0bec0af02fa06049a682d11d3d06060bc808100be03041c9934505de4abc0c0439381023a4c1c9938c82fb02bc76b8eb9268a4a2a0bcc0af00421aec0bc927f02fa2d2c3d381bf25e23c7c75f84bd1e2618946a847a7804202bc0bc927f02fa2d2c787808100be1aec06087170e321c6c413882910321bfc39b87ab0f4e31f41ca8f1f0c42354263ec0210102017c9be47a78d763afc7678d571aa21b4431b8ec923ae12f4762417d82f2034c260817d25e24c3c8db417d897e13040bc927f01a602bc010805f0d761994337817d079a0d1c1ae83690a4e31f43d382cf1d9a345c1488c628f4f020402f80c10e3620643d5872b25fa3c143d393049d9b3ba428a8e3298fb3b247628e2f07e6457428a8731251210d20bec4bf01a602bc040805f238612fc0bc927f01a602bc040805f1d7e3ae41698c7c82f30084336866502f217fc0be8c5b837e3c7c4cac6bb1aae354431b8d4c82fb02bc0bc82ad015e05e41e0817d050e020402f80c10cca19b42ff8ecd132a3abc74f8eb7097a0e548788c5a9d9b0a1c05783c10042265474f8ec11d6d2656040805f01821c6441487370e2e209c37f802102ea4e3403985ef00063c7c94781888e1b3b5c7608ef087834b6490780a082fb02bc06980cd02ea13140bc817d05420a9415380310102017c06087170e36209c40c86ff0f7e1eac38684c30782481c7a4470d8d764b5a0bec6650cda17fc3868ece82f3034c057805f098205e405d81c125e23abc77483c9079a0f3c1a3817d26a63b220bec0d3019a0a9415081ed054e467a0bcc4c101a602bc040805f132a0f341a381791d5e3ba416880c12456478a0bcc0af02f20a1c0be87b19d9a0b5c74b417d82f2034c4ca83cd068e12fc040805f01821c6c40c87570f4e05f475347a78102017c060871b10321eac3d8417981a6265425f80cd015e020402f8179054a00b40fe91e322b60b447538e6f007601cc37f88270f4e1ec28adc0d301a202bc02f8ee122b60fcc01d80730dfe209c3d384350a1e14540b28e32a3c7034c06683c9079e05e415082a700be030438d88190eae45ac06983cd068e03348f18e9682f33ae474982d102f1265625f80d3019a02bc040805f24e2265415281fd25163a7c76b8e7d05a24b3a945c4c5015e0084040805f269a4cd406083f30e3220a43da84670c56118a938c4bf01a602bc040805f23874a9c63ecc7d0181265606980af01023ae475f8e9305a605e692b938c815f02bc1728179094226144ca864d22c244069958f36932b261425082e5095612c44ca8c6d26e9265635d8f4b1e824dfc2ca498589421aec25284a3271e16549bf8f3082f306d44c280af05ca49fc0358021010205d402f86c10d7e1aec0bc899507920f341e7834706d249c4326817722020b6c060871b10321cac8e180f718da03540438987035e1894448819b1bd144067638e2f01ee05bc08080d52202021c0cd8ddaa4e3))))) (q (q (q (ReplayFast.packedGroup 6 0x24540ca802d054a354c16c8dd585ba3a4a6a9c0e105d202ba48ac0210982061c25080e105d2395c16e80ae88c3038417480210d821afc35d89151cbe02248af8195004604246338021126a397c35d8089032a0424706816d24d6064402f84a1097e13047898f1908c23c426a7c08922be0654011810918cf31e406a491585d2038432680210982061c25f84a1019a245416c808317ca0ba402f86bb01821c5c38d882710321bfc3958d3d18ce399c69091d9032a392407d81091a9714549868e169a7b008402f86bb1cc647640ca8e410212384c63ec0392621319e010805f0d7602bc7328f4323b2065472280fb021214549868e14983347640ca8e4501f626161a592ee922b2f9417480210d821afc35d8c19122a49fc7638e59130a02248af81950212319c9ad8c7981de06ca633c0211cb2476471786bb011206540848e0102da00e40c8805f097e13043918ec916a211862308c658a2a01c421a8c5ba3261bfa5f2c4bb25090e4e01086bb1cbe3afc0448392922b4a1460c82e90042033425f84c1122a2d44391818705ba2f9260cc0d901ca490a5f2c08509420ba4010805f01821c6c40c87ab015e399c690925723b247847244b5180421aec73183931d85245601086bb1cae0e4c749472380421aec7328ec5072747940ca41878386071c72591d91cd102be92b80a180be021437a91d68043038401040779d3e3c7c35d866d0cca17fc78885ef1a9500860578021055a008405084a12691008605080af00421b0435d86bd030e1c8c14b8b5101421c8c8b080771e3e0e4c78c472381421c8c17984a10c991c8e48a8f110e46061c05780210d821aec35e8b51872a0f9c592c3d11885245648a8723030e028425086bb09622c949b08f18964b028425884ab00ee02bc0108395164a3c9c9844b25850e1b0435d8f4322de0b1c6f682ab164924560c380771e2e3cd405084a126b201dc25584b11e823c9c7a54723814212849ac80af1dae061c3918ede922330645f24723814201dc05784ab09623b847938ee8830f02842508077030e458439187a7096644023dac3d117c91e9e35d93611eb11c8e050916100ee3d4c7a5839389664caa14bd1db1de1061e05081811d8612c49a7936d1d910606250933c814302bc05082ad01420bd403b83cd0302061c167829724c20d1c0408eab06d24d6472487231a4204040de92ee852f06040c382cf01420bd41e6834700ee020402f916d0eb61fac38f80c1038234843264187830201dc05082f524c60f341a383c9079e017c763808b153245d41528eab054e07b4168919e8143008414b80a107263c42050c297030e01dc0da808100be060405780a124fe4b8c060871910521ed438b88270e16008435d87a71e2e3c7c9808f13011a45bc25b8c671bc91e9e14b802107270e541c9475f8a1e16621c9c6bb18ed0a5e050927f1d7a3b0c14b80a124fe3afc0c381b5030202bc97180210d821af41c9847f98320f9c5f24393a4fe020435d834706c24cbc717859902024daa14bc0a124fe01dc7638ebf030e3b3c0da808100be060405792e301821c6441487b500421aec25c84b725ea3b1436883f308c618ac6a9418780ee06d4040805f030202bc050927f25c6030438c88290ec21cdc1798297030e3c5c25d86510bc647dc788418785e601dc01080810d760e5448a8189030e003c07f819705260a9c15582a924c2385c6f58e8926b2015c06480a8852f0bcc93f8ec7097619442f191f71d8502860da81810102017c05092d901821c5c38c871b104e20a440c87670e6e1d843ab839308fe3c440108077050e45cc96c81b501021aec1ca8c750312003c14982ab247e0a5c386cb511d6d0a5e0da808100420e540c480fb0d76244463c805f22da47b41a3829702c64c9a23fc3931e220e4c7528393036a020402f80a125b2030438b88270ece060401086bb0e1a11fc79f8d57052f1aec31b829718e91c361c98ec288ff022c0608717104e1d9c8df9179068e07b460c82a3054e0bf21c9c077036a020402f80a125b2030438d88190eae1c6441487610e6e1c5c41386ff030200841c9847f0e1a0e5474f92cb1e3d1c36332866d0bfe008404086bb18ea31e448a8189030e31cc00780ff032e18dc1498e1f24f60a9c15580591be203c4054447f81424b640da81810102017c23f8e9f1d7e3c7c04585ef22f207b415182a722d111fe010807701420e4c332866d0bfe06d4040805f25b2030438d88190f561aec3868eb71d261d7c23f8d3d1d5d1d7e0698dd48e1b02840da92d90e1a199433685ff0042265401080770726020402f80c10e2e209c37f818125fe49ec7ac92f908823d72386c02100ee02841c986650cda17fc0da808100be4b64060871910521ed40c080cd01a612e425b875f054a1c34150475f9d9e4bd42f792cc8727199433685ff0d763aac8f78f52814301dc0da80af01021d7c3918393254e1e9c62d80a11d3d316e040805f01821c6441487610e6e01dc391818100421aec1ca89150312061c007819705260a9c15582a918ca316a3d3c077036a02040578393254e1d7c39180a11d551d7e1c9875f015e4a9c0c080210102017c35d80c10e3220a439b87610f4e3a7c1ca89150312061c007819705260a9c15582a918b737649148e6e8f4f1c6c40c87570976017c224475f815e4a9c0c080770042) (ReplayFast.packedGroup 6 0x476402f81f5002a00e46fa834b22d911d635d8089032a04248ec8e011c5e11d474940af8772008402f86bb019a034c25084c101c2061c05791d9032a00b408482a50eca1c347988e411c2602146f5470d8772034c06686bb015e065401682a50eca04248ec80210982061c25d86490bc61c323b2d2a725c63ae2386ce6f1d8e3d04772808325a511d60b68d7e815f008426081870976038425080d31cb639947338e6305a602ba1dcc0210322017c35d83b908ea397c49a8f1f01120654935802f021238340b6870d01060b6c3128f1308f2128425e80e11e3207148c2470d88ea0e4c1718ebe88eb0ee435f86bb0e1a1d9493f82e51a9e31b448a84c5011a11d423c8f0d26b51d9638680210d761d946a9808d08f2398c01781949aa71d941dc92d90e1a00840c886bb1d1202248ec81951a9e03ec08482e31a3a4b748ec8ec51c5e070c4d84d1d80be394c7678eb703860d2c8be8f2693631aec0448195021203ec8ec80210322017c04284af0c4a3a4c7008e2f02da0d2c4d8815898c700840c386bb0112065408480fb23b2017c7678f591e4e020c8b089b18e5a202438e93568ecb1c3435d91f30cca0ee433685ff25b21c34010805f0d76061c3b2808d08f200bc1f691511cd639a43d984b30da210dc4d887ab10321c6c9ab47658cca0ee433685ff25b21c3401081910ce219bc90c87651a3a47646a7837b0a4e0b8c5a880831aa6189417f8f431c8a1b446314d538d7602240ca80fb23b200840c38e5326623adc1a580e10dcd3476332866d0bfe00847338e6b1cae39a448a80f70da217bc04582e3135e03523b2c3b9243200840c392d90e1a064402f86bb0ce219940728d53011247640ca8d4f06f603ec08482e316a2347404180c10e3620643d5872b0eca3c9c28a91b09aa7039490c80211cd6395c73285ef0141353e36086bf0d76353a48ac02126051c36386891501a603441dc927f18da476435d80cd032a00b46a9866d0cca48ba797c0830dcd344e9768e2e98db00840c88e671cd631b492e491580421c3479780d3019a064435d89151a26398c0ca802d054a3b0c3128f3118da3cd2797c0d3019a00840c886bb09724b5425e8e671e820654312802d054a3b1a48ac665077219b42ff870d01a60084337891518da3d4c7338eab1e9617bc8ec86d11c92149c631c5151a612456010818707724b6406980cd0d7624548ec8195005a03ec08482a501c21c8a5a8c6650cda17fc7648c6518c5245625080d3019a00840c88e6b1cae399492e808519120a946e981ed01b24dca386c0d301a203341dc86bb0cda199448a8b511d1247640ca802d0e192d46010891516a2061c1dc92d91e5d2d4606980cd004206448c884bd25ba2d42797c0e50942034c066805f0d763a248ec8195005a03ec08482a51d863a947208e1301060d2c0b691bc8e471284010819100be1c8c04180c10e3620643958f270c4a3a9c7228d3d1c293c9e02f8e531c3e34f475b47238942034c066805f00da1c8c7498e2f010a0d2c06091c124013a260108e629cdf039425080d3019a017c05087231be3391470a80831bd700e40b69184922b19941dc891523b2118406886bb019a0654016866d01a61c369178d5288c3034c06686bb032a00b4152810901f6476401081910ce219941bd8461097a1c346f2c1c31ca63914633c6251c5d1c3694f80e5094200840c8805f18ce319404180c10e362064395870d00be17bc7298e1f1a7b0d2c8fe4c678cca19b42ff80e50942034c066805f01423d2475387231c8a38540fa808318cd11868ec86710cca0dec06980cd0d76065401682a5253e042407d802f01ca1314250802100be061c261847708f63474230932f0106030438b88270f7e16742634d1d8042061c332866d0bfe4a7c02f8f591d923abc7258e19010617bc0fa8c67869605b48dd8c2e88c34a7c072805f08c2319404180c10e2e1c6c41388190f7e1eac5834c659d9e17bc74944618cca19b42ff929f01ca017c631808308c1318e7678e931c5e3066368834b185d245601081911cd6245493f86211cb124560108e6b05c2039425081910d7619b433285ff1cae17bc60c925d097a39a448a93129833008402f8c8923fe374a48ac0211cd6395c2f786650cda17fc17080e5098a128402f8187098639a436889b108c3030438b871b104e20643df87ab22fd0ee601086c10d7e1aec17480e10772397c044915f032a008c0848c67004224d472f86bb011206540848e0d02da49ac02f84a1097e13047898f191e220fcc63243b985d219342308be501c2008435d86650cde033425084bf0982061c69e89151cce34847a091d9032a0214724852701f6145468e8c630772306269ec0210982061c25080cd01c20ba402f8b5101060b640608717104e1bfc69e4915804213040c384bf0942033423080e105d21aec332866f122a1c8c7328f4301060b648ec81951c8a149c07d85151a3a318c60cc3b70dcd245648a927f004213040c384a101a2033407082e900be1aec60c91d9032a00b407d81091aa6178c8eb80a10f5a0b644048ec91c5e380439685152619354e338866504a2096c1ba4c19922a49fc01084c1030e128407082e91cb20b640574915804213040c384bf0942033407082e90d76245475387231cca3d0c16e80831831245601084c1030e128406682e90d76)) (q (ReplayFast.packedGroup 6 0x1b8c1e0c3b9011a1aec1c98465032a00bc23c80d3094212fc1e0846088cb0ee41c980af0042395c72d82d108ca0ab21dcc0e1015e0ee417883cd06d249fc38686bb0e4e02240ca80fb22be065c05783cd068e0f241e78021032235d4689829114491c9e0108191122a396416782911cb62f943268e671c461afc33286bd0cde130473485270b564a94731470d815e0ee417883cd06ba0f2436086bd0e1a0fac391c6bb0112065407d915f032e02bc17883cd06d20d1c1e483cf24fe01ac02f8d4f1aea344c0648083230d1c3605783b90dc70bc41e6835d004239721dcc0e10771132e913929507ae0dda1dcc0af0d7619c433283b9059a0f241e683cf068e132c04491d922be06541bb8197005a03ec1eb82a50f62344a265c0af059a0f240108e5705a2333472d43b9872602bc15683b909424d2405743b9815e0ee492784618d7602240ca80fb005a457c0cb91d9015e017c1e483cd054a0f3c1a38d751a26020c8b143b9872602bc1d680211cb6399472b83b9095e39521dcc0211cca0214057805f0182460438d89151cb2206417a8757245a0f321c9c0af004219c433282e707920f341eb87d906ed02be010805f0d7602bc72f8935011247640ca80e1005a00bc07d810907723c4c23c84771e22034c25084bf096e12f423d8393054a3c3c78c8083038a1cb406043b9804202bc49a8e5f0d7602240ca81091c1a05b41dc80e124d6064404284611d3e49fc75f87650c4a3c7c26592a9038a18e478c44cb89563c42230c021015e24d40db83b9015e3b5c01089351cbe1aec0448195021238340b680e11afe1bfc41387270e2e0b4404280fb00be03040ad84a1095a143c2cc8f18815f0ee4057846100d649fc3b286e303721aec046802100be1994337870d1e7e3b7c7318ec301c647640ca8083005e11e423b84a1096e12f423d80c11e6a3cdc2938717131a1b444138d370f7e15cc265470d8d76023402f87230e1a0654070802f01f6042423c8477094212dc25e847b0e5a03040418e2f25563b22396c05f0e2e1c6c41388190f7e1cac2648e491a963d2a386c02100be1aec72d8e23235e39ac07184b301821c5c38d882710321efc3d5870d21de0fb421a850f0a2a166473447238042017c8ec8e5b235e39ac07184b301821c5c38d882710321efc3d5870d21de00bc1f692da8e1b008473584b31cb6038c25b84bd1cce39a4583898c8dc712fc9ac446183720ee49a686bb015e023401084611dbe398c75280e323b20654084870c88c30ee4057934d08ca1aec04686710cca19bc37191d9032a0dec017847908c212dc25e8e491d563d4c7a5852706961b4428a8c128dc74d34232802100be39ac72d8e570f6612cc071938d236a002c11f44658042017c25f934521de00bc1fb91511cc2396c72b8e59007a038c03986ff104e1d4c22440af8042064405786e324fe24548ec8de508ca3cc405786e324fe245435d8089032a042407091d9253e017c042872324320302391c021032249fc23f805f0e2e209c37f87230c4a31f470047238e2e209c37f805f18fa387a371c4651d12476437181c31c811b8e057846525b23a2435d8089032a042407091d91aa602bc96c83b908ca3a2404491d901c21aec0ca802d01f6042439186e30e5a12b425784a30f4e3d4a396c7bb010a1aec0448195021203ec07091d900be030438d88190e5625d4042872c92eb017c7198e051a7a3a5a371c6bb0112065408480fb23b226c468e4465815e0ee4010819108ca49fc48a91d901c211d46f289150d7602240ca810923b24a7c90c805f0dc637c476246e3a53e017c04280c10e2e209c3a180210322476423f915f032e05bc1e881e488ff319c72944759dc23ae43128ef088cb06e41dc80af25b211fc35d8089032a042407d802d23b2038439191f3015e4b641dc847f0112476407086bb032a00b407d81090e46486402f897501821c6c40c872b0dc602bc1dc92d908fe47644ba86bb0112065407d86710cca0dec070921908ca11d43dd872d854e1cb24bac66f0cca149c33685ff010a3d247228f4305fe14544ba472d80be45a223acee1252e38cc76680850dcd119623f808923b2038435d8195005a03ec08487232432017c23a8b5118c6020c232472381a60a94391447fa43200847358e651cae06e42f780850042481472d40af815e4d640dc83b9015e37d404491d901c21aec0ca81090c9a0bbc07d934d00be31b42cc850f1c263a4c7158dff1d4e020c0b6815b0e5a202438e847f0181384e0578647015e1aec63685990a1e0ee46fa808923b203840ca81090c9a0bbc07d934d00be178c70a91ed010607d43ad92e10fd61cbc23f8e450696057a23fc6710cca0dec1dc802103221b0435e845f08fd31b61dc80af1bea02248ec80e10d760654084864d05de4d3402f8c6d1d264a8c7158dff1d5e020c0b69253230931b61dc80af1bea02248ec80e10d760654084864d05de4d3470a864718da07d4041805f0bc64b848f684ad0eb6392c70c87eb069605b48e7470d9c821c347094e159c021c347174df580423994010933d1bd7396431181909aa73a9c636ce451c2a1c361a5816d118111d61f984ab010a4d3435d8089032a042407d91d900be030438b87190e36209c41488190dfe1b94395875708ea1c34371ce2b1bfe1b8c986470d8d7602240ca810901f6) (q (ReplayFast.packedGroup 6 0xdec0be83b912e905f6332866d0bfe1aec0be8eb71d4a3abc75985430bca30520bec66f0cca149c35d817d182a30248d093311e7d05f62a18f5923421362057d21923f200846dc80af130a05f223fc665030e48648fc807701160b8c152802d004a0a841538c89056e19c43d389850e1a11fa4c2c0f70fb312e406a47a7830e01dc04582e3054a05fc0bec6650cda17fc01086bb1b4237246da90e902fa37020c3c07701160b8c1528c8900421afc33886650cde2f9424d87a70982061c7348e631cbe39946cc8e571cce374c0bf848106f6388c293834b0a2a2fc20c3c0770f4e130435f8c8917ca126c04582e3054a0a1c01086bb0cca19bc0c38daf1e263c5c2c58f191e2205fc24085431c76149c28a8cdc8f4f0b8c32641878102061c5f2807701160b8c15082a7054a322415b828723f2202c9a8847f02fe1e9c7538e451e623d046f48f4305ba0d2c080851501be1b9a3d3c80b0cca19c41bd91f9010232245f2808b05c60a940f682a1054e0adc3d381010fb2150c4bac30d12211f667a58f371d1637b43d9c3f30082120406f8097002a4c5c38747a78d7e126c35d931b1c9237442408c5119c60edc5f9447f804202bc6dc417f805a009433886650e1902be0108da11b7a36746c682dd0082120406f921b012d01de3368665015e061c98181bf1e263a7c75f8f1f0c4a17fc78880770bde05fc642418788fe397c405818688ff202c97843b98a864c6c1a58eae815f0084057828f8f4e36ba057c665051e19b42ff87d9260619c4057837b072a0ee47538e451e920bfc1a58bd887731f6414793030ce21994057837b017246bc1dc92e9097211fa371caa1076a2ac223fc3950dc648648fc897508fe3adc3d98eaa88ff0d2c7208e5308fe17bc96349758cca19b42ff8bdb17b2189475b8f3f0bd209dc7ae46e3804236846ca937b1b910ee637183b88fb30a3c3388665015e0dec75f8ec51d2638bc1a58ecf0cda199476185ff18ca136630f8c28851f0a3c6f58e64851f02bc14786710cca0dec05c91af10160ee426c87a784e63bd226cc80b250a2f941ca84d88e47111c24b44d98cde199429384a123f21afc35e85ab0f4e4c6c26c81011d4e3cc47a1872313091e9e35d8bd3270e3abc1a58e4a89b312842a1931b1d5e3484080834b01d22f5406087190e3620a440c87370e56060c0ea8158877319c4332837b00421aec6d08d951b5e43a468b428f8ce219941bd8ebf1d8a3a4c717834b1c5e1aec332866f10163b0c2938ec90a2a150c60440af877202bc98184d9051d1cb678c86bf0d761af42d58f170b3a34fa393c30b01a90a3e39386bb0f4e3c4c788828f0a861cb478c47a78cca19b42ff83950f4e3a9c7988f490bde321a3d3c6bb0dc61cb629185988dc70e543718625191a1b4494346e38cca19b42ff8f3f1eb2150c13b872c89b30ee40578727094202e48d787a7097247e426c8ea71e621c8c9968f4889b302bc8d783b90e4e1e9c8fc84b9094202e426c8e9f1e221b8c78f83f30bde483226cc3950fb2136479a47d9872a47e425087b30fb1245607480c08fb3128406480690ce2199475b81f501d2030438c88290e6e1d8414982a7169e060c07d870d8e1a058a3d9c0e925060bda3d8c59d18dd1e9e26184c504ee1e9c7898f431e920e543688f288f4f1e9c78c8f59072a189494347a78cca19b42ff854322e61cb403b86251e3d1cb635d83951d8231cc75b85e91eb91c9e010866d0cca36846d78db91b920e5431285ff242a36d2386c27306e502be5f280b90e1a399c07480af25091c369428be5077202e426080af0dc61c8c38680e91a411c8e0748f408e1b0e5435e86bf0b561aec2a18c6f03be2882371c0e91e2d119601080e91b790ee60108da304e63af205cc0b905b20b5c74f40b99baa3afa057d1f9098212845f291af0042030405783b90172119423ccd9904e63972232c4a123f2030438d88190eae130401084651b5e3a7c788827723da17a478e4465868e008448890e904e63bfc230c5431e0902e625091f901821c6c40c8757019a0ba405c91331cad02e625091f901821c6c40c8757098219c433280b906e645b474f8ea71d5e150c48843c187820a4a05cc4a123f2030438d88190eae1c6441487370982008405c8395078209cc11e8da08783003c0fa81891d4e150c75743b98d7a1b041f282e904ea0e4e93c8648817300841398dae815f1c7440487e90e3220a439b84a11d7e3b1472c8ec71d92150c2ce85850a1e4e12010c0af077202e417883c9079a0f3c1a3836900420e4c92383c1097a353a1c9c461004302e40578b4b072602bc05c82f1079a0da41a383c9079e49fc6a78021078213040bb4393815e02e417883cd06d249fc1dc91b90c72245205cc3930172118605782ad015e0bd49a540b981720e4c0578461055900861dc802103224914312924a88c302bc17a83c9079a0f3c1a3925b07831aec044819501f6457c0cb91d907724bb40dd8e4a81730e4c1dc80b3017602bc010805f1cae396c05c808b22ea0bb415282a707920f340f691a68173008473283b9015e245472c82f5079a0d1c05c875b0c9a19243f584bb0bc61ebc73391d71cc50ee605780e107822d2c05783b901c20f0417883cd06d20d1c1e483cf24fe023435d846122be06543918d4f032e03ec25f8d1305b605da230c0af01c2) (ReplayFast.packedGroup 6 0x17dc78e861f24750a4e74f80211b5e0a4c18f82fe87830bbc328431f89820f0217fced7036a3a7c168806301023c5c2c5871b10321eac25184c10d76191c2f185991e220a5e2879182852706d40408f19095a0a4c99f84bb1dae039c03182d101821c6c40c87571d7e0b440318448852706d40408ed701ce018c1688f19095a030438e88090fd21c6c40c87570a8618d435e86c107ce1afc35d8f170b561cb42ce8cab18de35142c2868f0daa20c441587870c460e5c866831f047905f60be83b117f9061e3128f5883031af4360807707ce06049a681bf01021aec0c38ea71dc2018c1e880e705260a5c7a191f30942118214bc0211b723d240df80810d76458436880c11962313c38b817b104e1d0c0f4859d089a3d02149cee107a21af436083e71d8a0e5462541878d7a1b0403b83e70302061c14b82ff052511e62e98d6c85ff4d341e882ff1d6e19b433285ff19a50bfe07383d1037e020435d82ff095e47cc230c0630116034c15082a722d50bfe1e881bf01021aec8f980630116034c96a82a1054e1db2149c6bd0d8201dc1f381810d7611841e882931d6e45947578543125e0bfa149c6bd0d820f9c1498063095e1af436083e705fe0f4433686650bfe3cdc2f7861f198d0a4e0738063269a06fc0408f5922c2150c06082930f6a1c6c1a388190eae09b411e81ef1d21118601086bb1b9243a46e083d10da232c214bc6bd0d820f9c9a681bf01021aec74b82971de2018c17f8ee908c247ca23ac063047d1186031808b01a612e41528ee51dbe07b4074931c85ff4d340df80810d76150c3688cb114be07840ee85870182333c3f441878d7a1b0403b83e7030219b433281870bfe0bfc227c39507a2312a17fcecf07a2334a17bc0211b92368c31283952665061e9a684751d2e3ae494082971de224646468c49076a0bdc414875524663b7a0c0c18705de022c15082a700ee4d340df808105fe3a9c770806307a2039c0c0916a85ff01dc0c386c101160bbc15082a503fa0b2c0f68025054e4d340df80810042060417f84c101aa03b42308da685ff1af436083e7269a06fc04086bf0d76113c23080ed01aa12ec2d591f908f23aac17f8eae88f302040df934d0e1a1c6c40c875724ae08fa230c0211b42039c03183d122d5113e01086bf0d761af46d38ee901da150c06a84bb0b563b942ce8cab18de0ec46a2418780ee061c76283951dc21b0435d86bd07ce0f4423c844e878319b433283c0889f1aec6218c4f1e8615f42bb8c410a5e31121e0c44f08c1061e0c384bb00ee1b0435d86bd07ce0f047498e97072a0f446248c4308b6150c61e8eaf09aa16521e0c18709761aec9b083c08e331c7406043c180c61af4360807707ce4d340df80810e461e443d383950f661ec42a183d101ce312422f80c10e3220a439b876107820aa4745826d1e091ec635e86c107ce1ec23d9c65d0d7619b477485430526110c13682791db6177c73a8eed0ba631c23d3c08f0d7a1b041f384c5269a06fc0408eb91d924ca407387b5095a03041a3871b10321d5c73847918d821afc16381af0f220e543d387b10a864b946f647b18d762c923d3c6bb1bbe3ba40cd8543156d1e4635d8eb91bb63b240cd83d10a862b1a391c0210d76368c6d390e9072a2c920c3c1871d260e5403b8e970d821aec35e83e707a2310c2a184791d5d11862fd864685271b0433886650d7a0dcc1f18910830f01dc230934d0d821aec35e83e7030e0a4c23cc4c123e50a4e03181bf010211e41ca81f50e1a1c64414876105260a9c26c470d8b163b947a580e72531162e251891489b3012c23fc0ed010e1afc39180ac88f31af435f85ab0d763ae47648ec705ff0f442a1859d1955061e35e86c100ee0f9c35f86bb0ce2199424d81af05fe13042cc852306f6061a17fc6bf0d761af42d58479072a0bfc2a18ab718de076c62144798d7a1afc2d58eb91bb63b24763848107a216746494461a69a06fc04080211b4236f46d18da700c603ac25180c10e3a20243c88395037e008435d817f07a213042cc92bf0696148c6ca43b980421b0435f8dc921d237047608da3191206bc9738d8c830f1b0435f849b035e0ee41ca817d08c20d2c75581871bb1118672481871ba10ee67638e931bb638bc240819b06962a9217fcded1e96061e0cd8481156505fe35e86bf0b56008435d90e91b821ec46de417d8d762f6c5e9845b179902be230891080ef01dc010847880ef01dc14380af0b160adc73e80411d3e018c0c38bc31e26020496c808b05c60a940f68f1107e605f471d8101037a005437288290e3247720bec0211b5e01dc04582e302fe0a92057c1bf0102061c03b808b05c60a940128c890d7e19c433686650bfe11fc1bd817d130a126c0578ea71c8a3d2417f834b185218ac5fa40af8d7e322424d808b056e0b8c15082a7054a009404081bf015e199433685ff23f207b414383b909b21c341398e9a8e1b1afc24d834b1c923744720848118aa17bc1db8cee89b3322414384d90f4e4cdc3868eaa89b31aec26c8c148f4f17bc79a8de70e1b12045fb863717f91366614845b17e90ee60408e531ea6472c9568f3f02021eca0bec6710cca02040df847f06f6061c33685ff02fa3a9c7228f4905fe30647a1417d80ee022c17182a5004a0adc64482a1054e061c04081bf015e199413b847f0ce2)))) (q (q (ReplayFast.packedGroup 6 0xa76045829c8547022c15145538d76154a2aac6bb0aa9155e35d85568aa31aec2a8416980d205a2055c087015502a604380a882cf01a40b3416580d205922c5c67d0bc1156633e85dc8a1b19f42ef44d98cfe143219fc681067d0d163408344867b1a0419e44cb8cf61ae20c7c089031d0636044818c88ff1aec2ac40c188aa0302232c06b219511860108dc088bf00846dc445d804236d2227c0211b4d11260108da087d300846ca43e1804236621dcc0211b890e4e17a9258863f393c14a406fa4fa01ba17fc06922ad060e04080ff0332060a17bc6df0d9d06ae38188190ed60c0a0b1c06902c506a60d586cd03510a5e1d382c285270b4c0739378832b1da43b041918b2a165c278855682ff1fac3c9417d85ba018c0df92bf22da1d5c40c878e82ef0fa436383e08183013c33886650182476426540c1809e0b9c1e6804f05ce0f24060830d22e903060be804f0cca030436086bf0cda06540d7817f03220a4c40585ff02ee2654645817b16050a4e0c882e70cda19941348277072617dc0bb82930a862652149ceaf1d9237b47458f5705ae0abc2f39224832b03cc0278b4705ce021c06a81952346013a0cac04b010e02b426884d882ff013c33280c1168e0b9c36086bf0d7619b40d7817f101617fc0bb93030c4a3a4c6ed8ec3033617bc44b8aef130a116c24d8ad082ff1afc02782e707921af40bf8e691cb24c0c6e98be50936399c2d5859d0902314c146830d166d061e3ca87bc82ff013c0be82e70cca0d1c336817f04ee0e4c2fb899502ed05fe17381b50792150c75781871bda018c5f280db246105f605c80c1809e0b9c1eb83c8815f209c39a404f815e013c77f4077a2da0a348d2404f815e3bd40278077015e02e404281750ce219948ec837503221af436083e31222117c060927f04ae1d940be87651da6070c03080e707a239e48b5417d810a47648d982968183013c338866523b202bc1ba86bd00ee1b041f180b9018209c48ec8175032205fc0be80890d821afc32e86bb0ce219b48af8195005a04240d9833f014e08dc20f85d8847f01fc06e82b30082024a057c04f00ee02bc0108db904c23a9c1368e8503de3c4c9a691d91c8a01841a5823d0ea6209c3b386710cca0dec770817503221b0435e83e701ce0f445e582fd051a0a9c3dd8ec4815f0a4c130827904da47640578175018224d474f8ed71e3a39f40db80e722a207bc168808502ea064407d81091c1a011417f9179047e117417b42ff8bd23c42060c6bd0d820f9c8ec86710cca0dec04281750322244422f91d9015e4d34060829685ef0054377875a81831aec04481950212457c0cb81c3269a476405782f701ce0f44060916b0e2e0a9c41387bb0e8607940b58dfb0552380217bc0af1d2e381473a929703de2c541474297a3b238cc71381b901ce0f448b582a705521eec7174293810a05d40c891d90112008436086710cca1af46d78da71b2a0b4c03081c307ce039c14983d10f762a64153837b22d6117c3da4293a3b200846d380e71b2a070c1e882931b2203f40b5802123b2365403080850d76457c0cb81e50e8e1d2440c88090e561c740ad80c10a1e128425685991b810a4e0108da31b4e1b049348d8d058e0aac3118b26851f03f40b5815880ef008403b825b04ba36aa0c3c1871d91064e017842e830302244c240b9804236aa03bc021051e013c0ba91d90ce219941bd81910d821af403b827307ca02e4644844d0d7e126c149417f8302244205cc04f00ee09cc05c844d00ed05f602680890d821afc35d819281731b0435e83e5009e4764338866506f602e477f891123b202bc0ba81910d7e021422f845b1d7a38dc0e1817f02fa126c9348e9b22da1d6c3f5871f0f8a0a5c9338f02852f1c7c39780c102b203f40748e168527244477f818188b638dc0be817f86963a6a0bec17d17c102be03080631c5501de0ba819123b202240108da11b72365416e81b9069601dc6e486251b460b8c39282a480ef0214031802105d22f946de84650946030438d88190eae01dc12281ed03ea0a946d1407785d2495a027c02100ee013c6cc82611cb9013e0278077004236bc1308ef4809f1af4360817f07ce01dc93f804f1dc2113c762404f80ee05fc35e86c107ce060422680af00ee05fc35e86c107ce06040df927f0eca0bdc1ca826104ae1b04161804f235e486414b847f05250bde75c8ecf07a2187c66542938526039c8ef429780ca3bea149c0c10e2e209c38582931cea377c0cd8041055e024a149d1e722d1013e35f86bb009a012c8fa804f1bee127455b8abb08b62aca057c07705e605fc35e86c107ce06049ac84c10c92093c13080ae830349fc0108da70e4618e417b417f80ee00841498077004206040bf807704ba00846e4802124fe368c1ca932282ff01dc172925b00ee00840bf829384ba36ba0bfc077004205fc0c0c25d1b7105fe03b817f04ba0ee20bfc07724fe2f9412e80211b460e540bf40778302395c0318e65010a01dc72f934d1cb606e407382ff052e39ac2578292852f397c72b82970956398a14bc0e70372018c04280c10e3620643d584c10d76191c2f18599052e398a17fc0770302397c72b934d1cb6039c73280850372018c73492df0527030438b88270ece4a720c0c18100ee3c4c14982ff1dea008413c8dae85ff3c7c74f866d0cca) (q (ReplayFast.packedGroup 6 0x386639a87d0962b021c014801901122c52470c0870052006404488e111420e941c48b15962a06a270ac4eb0aad238670a8e19032e021c0148019011602241c48875028a23840918fa11fda0abc7f74e19832e021c014801901160224133838910ea051447081231f423fc41558fee9c2b22fc043808b1c2a22fc1d180870116099c1634e178712238270ac30d058938061d38e009c2715c48974e058746021c0458e049c1b021c04580891f9606747f74c19895630624c3c17b130d22ee4da862d1175381618682c69343268431489b49c0308941644dfb8d1637ea6ffd121106537de6fb83529bf70d4c3568df78df62092669c68119a537d627f872b1be3208c8694ded811a022427885569bd700a40b14d75874635d26f3c6cd07d5379645a81589bc7015405642098412082c33c4ddf89560fcc21e92b508cd376603181ef0c7112be25783f30bde10f26eac085095a1d3a6e9c2dd038e484a10ac1ef0429374607782b90159372634686d4905b20b440d4bf397e610d21abc4a5181210ea1a7c34f0caa0d5a6e2c037090202526e0c54308c536f602b814a9b731b6436747118e761c4404a4db58a660e426d7c0fd02023e826d5c06126e1369e15581f52445368e02d8032832b0b3c17e819524450a5616781f105520a526d0c4b30bca10da6cec10f02cd366619183a9067d365617683c49b2303bc0564d8d876e45326bfc56d014e06ca6bac30d07d5354e112833c9a9f1b6c3674d4b89e2154a0a7c109031905260a7801b02913516260864e9a7f03c426d4d3d814e0b2a690c6750a19347626f878509f9345e27584d89a2708cc1a14cef88521362671c6a30a4d337618c83b506a5334e1d086ce86830c8c1a04ccf8ae24522666c4290a1932c63c48777064132ae2b8855299271fbc2cf4c8d8102021462984e1191344c43ef4c85827e136263ec5bd0b7600ca639c4eb0aa131be33e86ce98db05041a14c678e4604bc0cf4c6586360e72631c1fd053d0f8e18683e298ab207c3564c5389c2152a622c2ed0799310e03187af241645ec909800b08e931063668496987b157c2ab4c2980aa02aa60cc3f3182b10dc604cc5b00e51dee03085150ef643e40af4bfd807a0efe071807282ff0b4c1e88b6102fe0efa5fbc56703652fd601e843717e7316c0384bf1809602aa5f2c10f02c52f86087818c97b717943214bd987a206e40374bd383860d2c0ac4bcd89e2156c2c685508fe70aa40f887f2978700ec0394b518ad61b3a5a7c2e706292d2e9448434968f020c16c918c966f051c593c3a906792c963c18474962b052c2b581ae960f024c319809495a3199c265482f905e0902563c32306792aee253874e87bb0f743674ab3806e12240388aa5a4ee0252550c2e906292a661eb83c494430c3490849b180d203524cac0d9006e01c24c6c5690d9d25d61738984926b051c0a7810b067924be1f78434872701a41c9491983ce025491a8744922b11d400984369223130440a436786da0d9c33c489785ea43d2417d203087520ae8d681e690530c6c1cb482789120252160c2c10d9d208628a815e90331d3c8c448178e9e4c1a40ac2f50c9d203e0168236901b04dc10d80329017056c94981849013148c0b44805868e1b9a401c1ff046d200603987830c3d1ffe8cb80728baf175c14147fd8d0219ec1c847f587de10da3f9c2cf247a0a523f6c02d02220cfc11b47eb883e445488545e1a35617823f4d197256d1f5e0da8199007201ba1fdd34700e50fe61fd83f90cf11f3e0e0874e8f8f01c445a85e08f7b0bd41e547bb8e5a167a3d5c0dd00820acc3d5437986f205923b1c7632412187a3dac16f0bc10de6351837286e30dc433583788f67090c3d8d203086d01de0318076863f0b3c18f47ab80fe47323d3c06322f11e9603191be8f43021496940a1895602823cfc06523691e760db91988f2b020c937479381ca131a3c8c4a725351e3e2b892aa8f1b0b4c94e4787810a4c023c0c06524651dee25691e0826703fc099428f836e0a3a3b6c1b726151da60db92b08ecb129492a476180fe4d8a010c02121d101ce02f807280eb017c03a407180be01c211ec0630479025e03f8096852b020c14a4185810206120c4c081031110e60328438886f019421b409380fe024a21ac065086910f6032843c8877019421d424180c60902122c0630489090e031824282bf01840af415b80c2056a0aec06102b90566030815888c70214231409580fe025214cc0830531119e04284668eb720843eb475790421e0235fc8190d7d1d4e40c87fc8ea320643a8474f904e4baa31cc8270c711d2641388048e831e7c3ce47378f3e1e3239ac79f0ef51cce3cf87328e5b1fd43f9472b8fea1f3a391c7f50e811c7e40688028dc320bc370471d8f2a200238dc7950fd91c5e3ca87c68e1b1e543d2470b8fd61ffa381c8090fd11bce40487488d7320a435c46ef90521e82374c8290e9d196640b86588dcb205432c46e1901e196200ac6f300291afe37480148d731b9400a46398dc20052037c0e100be01ba30fc0631bc51786080806122ed060e0da81828bbf022c88c45dd8116444a2edc08b220511c604684708163021c05840ad810e02b22ecc67d0bb50d06340834086871a041a14473811a11ca23bc08d08ed09460358250854b022c152429f81160a7a150c08b0541) (ReplayFast.packedGroup 6 0x149a75bc0cf0dba0f2a757c1f50f4d20b616b921e889f20b45ba40c180ce03042274eab8d1648e48944ea78046005c340867f02950306068806b00ce009c87780c108bd3a96939832083f320743ba912883ef07e40fb86e09d3f1aa4370881a8f5b1eb490590f7242600240ad4e978b721762749cf470ea93a4616e93548bfb1dd419b45f98bfa199c2fc4e8b82de4102744c00d087939e68d5815899df13a42b48cee9cbf029c24f4d7f83de38ea4b6c99f125318c445c48eb87624522453c3f308c521ee45e88df0426268a22cc4590d5d1ad630d85331cbe35fc0b78e5f114e35fc35a84c500ce23ac0b8853908a624a4201896d0d2e137c43d8500982b004c0028c149cbf034403480671cbe165c7bc4e5f914e35fc475815712d923ae4538d7f0046005c47585390702052c72ac3871ce135fe6bf8e5f114e033c1e580d10a6621542cb8877109a0ed484d48a7871e229c36d861b09961a6473c886b215201ac72a90789d0b102c37787009ce301a40338e709cdf1bfc8c98434914f186c36d86b5098a019c1c285330a72114c201838f09961a0c34c8e79215239bc4538e558bd242e2453c8f912b225cc26f81571ca90e1634e8385114d0e0634e83811c952fd61f78bf49cfb4af41804e7981a21a6c2cb4e758dde1022738c9091ec601a40338e6982d63dca730c023002e051c1d4814a921305bc0b88fe490af0914461815e906b01a40338f7902d63da235ac86f01a214cc2cb8e6100d239a435a8e5f106a23e442b89728d6b0344299859710de14e403384610cf603140348023002e1ad47388f7920a2136c0b88fe9028e24240a54e718a6621bc29c816f01a2165c0338023002e05ac7b4838d029539be035806900ce3e240b7902e9cd30344067806b0bc6193c733908120fe17948414e679cce43042f390c29ccf17a42f790c49cc31adc22590b2906b0344067806b0d3219342fe47bb8f7620d272fc0cf00d601a41b8869d114e0f226bfc8770d6635fa72dc3b5225e0f4c3a088369aff01ac033838d116e0e1c4248855109a0c641da86910dae20c441b87750e820cc472d83d291eb0eac6bf48eb91ea07844754e5d8eea0cca72dc20f05f209fa4b6c96d121b078449649098752437a482c9051219231e48488c70256213a4a9c5610d9d24a642c895303c224a272ac519223e13f2729c06900ce410c0b78f909c9f08cc690833c9c9701ac034832306ed392626f8e45223e445a722c12b2285390638287ad264210d271dc2d10f4d1e7e3cf84749c6f19cc33b820c9c5707bc713c2df08e9388e26387ff0f85385e178930e8ca3032406386509c2b1244709c3f708e1383616a80dd242538162a181889bdb06f4080815e9bd70ffc33c4daf85ae0912592c0590a1610ba56dc1a1029d202e0de8101033205ac4054a979862290e3158bf8940331643158c8a938f33c43198b5c92ff18ac66c49778c5628ea4b2c62b15a5256e00f8472928312fc1ff8472924324844a089db02562b6a4a0c123025e290a490ca01152e04945cd490d908221640978848920b241443e812b110d24160928123119523f6351867891d31b7487d46558ca6195471148c98ace16aa45bc38f114d219e2dc886682770c9c09d8342915b0eac05382c69157105421380328327006c0c948a78db6132a448c89111752266043808b04660b22448c08701160c3411282c4910b08941a24883964a01ca43fd0891fba0aac84a487b8f9221d63e9851890db04948a148678c1a442a432c3a10679217608d84fe90af055c82348538db6186c265484b8dca1cac27e48478ada126a421c6331209116640e877506410a2622c88ac825b0e3c43a812d1242381414488aa88af04ac2b1428987120a241c488a7108e0c7422b887a8ac749cc19944598c5622da145c31902460cca096c38f10ea04b4474838910a6232418c828b110a115e09191c706650a2e464831910a6021c04483a521a620743ba8333023604ac0d8856b121904b61c4812d05130e9458a412d805200641c48145071e21d46f5812d1106210c144828b051a2262145c87f0516471c190428b90860334046808b10ba2224448816b2072150c81d852b0a6a1642144c08b01122264146901302d63fba096c02900320e240a28deb010e02244bf828d025a271c0ce8fbd02d621b2096c389025a00a400c814512fe0a34144808d011237b42ab8555111225dc26e857112b623f4715886c851300a400c814512fe0a344b2412d805200640a2897f05160a241468deb128200a400c814512fe0234043807d0112271c42e85630ad206747e68fbd1b5e01840db816b10ce215c42581d9025a115c444886488af115c22c918a938f021c0448fa105560abc7f882671fd925064b2855f0c6625024c3c81d0eea2e2a4bfce0d03363834043808b03323e9a4b2c987113124163168940919f138427f4889811a02242ae8e1490bb2224467884b025e2172467c1250246233a444c84310fe04ac44448e18d2e449a43ac925120a238471388a102f6264443a855d12ca385c18e808d011204bc19987730ef2435c395914312fe13c44e3847f076e384a43ac92511c2389c450817b1322241404680891bda15542ab897f0ae2137427589651c5621d2719c7790e56450a715c69702ae049428c911f09fd389e1d283891629388e27f8e1f8666))) (q (ReplayFast.packedGroup 6 0xca90ac3f708e5483e6c2862d16c9324e329854a967b15cc64990c8938f271c315862d167948366a8862d1699339e6c1862d16c52e4e6738b92a40f18b458f513b89ba195c89d48678846219a89dd13b09b148163168b52a4071a9c5819201a35a360a8ffd21108a547f61fb84768eb71d6c3ef51f99ae218c45ae51f580a202a2598c631166132162bb8c84a3e709742fc51f18afa15dc69251ef8632158a8f6c11b230547ae908849e9a3f15f468f51e78b7a08742ec4cdf8c56337a8f2c55d09d6016c02b84d8a3c71bdc35551e1a21a2dd28c6d18d0d51477e09584fea3bb18b4587468d8c6e1a3436951db863220448a051cf825644928e6c1251411472e32d865f0be9471e70f8504a3871c2c3d751c18af21b4a8dac62923692d0e18c86950dc12d065a08b430c6234125a1c62d16832d043148b42a37f1a841bb4e1989be386489451bb8b7246e635091a4951318a454449bb9376434a544c631151146de18c9274a36b18b459751b39c3e39128d8c1db03a627fa8d7c387099537ae02980b099e7084c198c31906610ff61fe8dea99cf18ac3168b3e961718b43158b0a967712fc06a4b399672339c318862f1675339e5aa863319cd2e4e5af863319e52ce631586290c5a2ce2588cb110c662e4a8d6c12f2249335e315862919ad469e17c82c2a34b093c2fd51258caa449264ac62b0c5232528d1c3ff0b854686333910aa33f12dc23951998d3e17d28c8c229058526ee18c89baa31b20743ee90c8a3130c84199831917ad461e0ed81d314c144661d19118a30745343565181827200ca840ce83096e127a68ad081159127760ed89dc990b15e468a442b8ad210ac642517f8f1231563428c54a2fb0e0c1b851798212051287dd0fb1b0545de016802f054a034c7414c938fba324a632c17518c945ce017801f029545be016912aa2db18a46bc433586320cd28b2c41f089136e633d8db8a2c71a441da86d4a2c30ffc741515f86363a7e2d986871d3d4516190914516e9457620f8866831f043c0c751258d5a398e40e87750f0a398a70cce1909fd3b0e86491252285182e3058ec2a1070c34841515b8c522ef28acc6371a15455e097812b13c5453e31b8bbea29b17f440e44fd89c2314c89284fca27313cc0b08ce2a26704bc09589d0a207137c88151318c523272893c629196544860928c34a23f196c36750f589be43d26a7c67b1a9d081e63282071715189e2d986370c4d446618682caa227054428c5103825e43d2880c60f0bb143ee3148d76a1eb1a248a750f18c5234a2876c4d721d3108424f41f983f2434a4ecc12b025e2762865c5e91e6143161d891eaa18708a42c550c184521762841c229059542060ea8a2e94fb29c43148a7ca0a3184c2fc503b83c2272a81ccedf1605404e30c858a9fe33b846654f6983b63342794c62912413b863148cc29dbf18a457f4e6b8c523572732c6291a0d398e89c84fe8e7f207c39f4e5f936618a44cf4e59977a18a45e04e2381ca388a6c6c6911b192036115880c968f06fc5a347ed820e1fb218fc083063d246606d89189c8303947204e0d80fe383272bc0eb0605374e0318dd286af03941ab477b838a1dea5edc4b317b5028607280a08a371a2428d40978082025a702c0631dc12ace0e08e04904f037c413480581be2aca3ebc1710fad1e5616c87948f1f03a43c8478d82a21e3a3c3c0e70f191e0625587868ec30b6c3c0413382e204ca22fc4a31e51117601f8ede889315b472f43e9876a44ba147c061051d0f8606c8760818302040428e651cc6020c72c927f1cae4d14735866d0cca3da2010c025019e0a940119151235e01a403383e907c2040422e80270d760344741845f09560304035844905a2008423085990a1e06f402780e7100a0f3244cc3a711313fbe02982369fdb17bc3cf4fcd8102020c6324fbd89820bbc06a4f698bde17fc4d54f59a6de00040068bf29eaf30541204f538cea17ea7a7c3310cae13f27a5c67706ed3d261f784389e870aa41494f41897e0f023cfcc150f3d36be0fa8dae99e333a46b8862f19e133a6315862919d1146e26f851a9b031a4c344868f1b013cfe0f782dd04792fc60768bf09e6f13ac2a94f358b8200ca798c68522b21b4a794c3f108fa118a2eec2030bb93c9e02485d308153c7e25e854f0b293c7608792489c9f0e9c727464983f60942323c64701a6192278ccffd1ec609a47fa4f1785a603ac8764e278bde389a789c56d03653c462b484d89e1f138427e4f0da4ca213a37ec6fd0da5246601f89189dff1d5423a4efb8b4614fc2c84ef58a9e063a778c1b701ce36aa776c67d11d13ba60e2851502b51d4615981ef05a21eac77483cf0e1e1d449048215047a0cbc1a383909dd30acc0494ee5838a0562766c171007206dc03745a9836e038476645a78b4e16a276fc19d1dbd3b8604181f50d713b7e06d80949233067448c4edba2163b5e33984d89c7717a416880e7188610f400680131c7519be3278f988b5316a436740218ae203440348067004e008c33786650d760fa487791510a4e145401089689da7019c01180170d0219fc0a58d8e9d9f0d2c3b44ecd82de20ac0384ec78dfe01c204bc2b3012d3b0e2dc910a8e37161438d873087bf1e1428043dd87be0f72760c1ef04793afe03486730cce149a75ec7d10e6a0cda75cc6770cd6) (q (ReplayFast.packedGroup 6 0x252e26c841d0846252c31789a4a0a70c8449348e38a424c8c43a88e311e626044cb86830cd21ab440e877523524c9448b8321025625344c089690ae201ac034855d0aa605d448b831b07320eb48be48e393020c646fd83b7122d235e091932490eb265c29088d101a201a42cb88e30af221d4827884902ae42a41c188c490eb265c29088d111c615e40688597264621d44cb88d111c615e4035806901a2165c81780671f1205bc42448758d0601ac86588d70d42231443a851320a618042fc86350df9414e034861320a5432e2f790ca90eb452c1a5887521a94cae034834b208d4ca635a857911c54c8e991899d933a148429e532782ea49924cec521132e008c00b86b50d671acc0a58e71264925a64cb899d0af215dc4b4532590ee15e442f53238a7226fa491c3b71245403e4e2857912f93fe64798579120d148629585209b9318bc4cf48ed91da18bc47b45218d3e1a8c34d8521135a262e46f89630046005c439814b0256240c4e280cf00d6248c1e68321076e1dcc7fc900f21ae17bc6e4452191b61a8c29088ef239e2132290c6830d5a20748d48775264614844c5881d0f0a257c917886e8a4314842b08d4b02ea2474190926512ce04ac43b5323920a44a2990c06b20e6145483c531f80d601a498ec6750cce0dda98dc31b0dc14c6630c822d20494c5e22284d8a62b12c42c3531380ce14540b78f66a6231454188530f81560b2a886c06b00d21a84886867506f5392e3508e4aa61b3b5c286530b85de082415250838746420a720c4a51c81395e16a8e5697e705ac5f9529b814e4a6a93bc61324ed491e1d492469cd31b74464409781ba025a2adc55b1cd14a4e2b09292a37b041c0b2475181b21d42148c061237905fe0dc817e80ef0a4403b47ad80c21eb23d8c5ef0f62389a5f9c1b725a50c460b78e4121ee1db4008800317e50c26188830901a9387e722831b1c3d354e1d38d52a613442c8f388aaa60f0e9c36751418d124502982c31b2607048c2b153019b0618ac67a52ff8112021c0d752fd810e023424e52fb811202342ab52f98cd219ac08c52f58852442a978c0ed01594bbe2dd841b22154bb62f98678a5d70e945fb4a0b8762282a953c42d254d4ba627584ef22554b362de82210bb147c60d981af021236f26a1c0590295346e8f88d1b1a8536069668cd49a6336046984e698b1a352a484c9091cd23d8a973c429093d4b9615483d2a5c7106c27684d8a5c31b1c0d9516fa2de0a7a96ac08d25a94b7e1da83b1162d4b761d88398a5b712e42cb52d9875e2de2949c18b2525155617182a0832306442aa48278086209a96bc1fd05454b561fb8032a5a703f40ad52cf85da0a9288bc16506ed15068d488110a820e626c3d1170aad2d9e6c38b6699bb1a4466e52cd99220ebc61d52cb86460de247ec32311f90de61bc8370a53f158427b818b253e48cc2ab529f8ac24a642a98473031608026fbc6851bee44da5f6d29f17d94b1e17285f6a58b00e403852c186ee4afe0898678a56b031c1e44d879b0e0a3464852b18bb219d42dd85bd068604de09b8032a55b0c941938032a54f0ea420d92a6a5570ca4955529580d6033c94a435b86b619e2955c32b0065436e34290da8dfb1a1437e52a782824a92849d0791f2a424c3b4904697db31341db8bec9a3715e468d52a582760d0c1928032933b26744c9857313012966053884694530ebc5144a4d949a29642be8a4e94bf297c951c57314ad3d660328f58987f30fc1db8be2a53f0ed41d88bde90671d5c419529d8d3a4a726dcc5671b71042e085810d0cf14a761958372a53715b424e52998ac2154248bc9170af2243a94bc98716e94a5603483c906e14a4e27b85529a631a1c698528f96d60edc5bd401980520062945c6850d1234da943c6850d1630e25dfc603177d4a1623e8e22a50730bc354485d876a0f4a00cc0190296486a3eacb6304262f12369c68f0f961b4a3adc4df0d2e055c3ad851902ea1f540d6878510b90e2e1c583e48b3303242cc5281888a09fa79ac5bf1e6948ae2e0922aa4fb105c26c527b8d1e055c1f487cb8f96146262ac79718aa20ca43ac875103549e610d822b006549de350824f24eb16fc2fd52718c5a33026b9cb590c5a35ca937c11b228549ae5ce84c696bb18c43148b5c96bf18c43148b5ea4d303ac16a9168a3b71a2c8ed475b8d2e055c3ad46e58d2e0c64372475b8eb6151a933c7190e061612931c31923f304ac199480f80ae203a5abd1f90c5a18a45ab4d198aee15e468c512d87d244b4198525d8d1e1a445b74a4d8aee15e4526525b803a00b40a5475b8eb614628f4c4d123d1387e0958e1ea4af06b40d7925580a2052a929c0c90b2d436e86d86aca49f1864924524b897a3c8a924c22d0ab1491e09e8235068549162238280a48715c4293523f84aa17ea91ed15d138d48ee30b88b6a36704ac8d95233897a11ca918c175035948be09588cea45b1a7c2fd522b849217ea886c6a10bf51be634586f91e1d2c4688686ac96172c2c5885229845e162a5a2cd0d0c5a2d12912c3190d160d4288bc4bd0b2d39262bc8e48985f1a143458687185d2ece2de821d0a192eae271911697472e8c5d9857317552e8e2bc85771745488e03380c501a2136c229521f8982164290ec0c90b21486e044808703614206840849ca4330b8c14f44018802) (ReplayFast.packedGroup 6 0x4662058c051006604e405851af8d3a46ba995c39104f9443e16787188f570f4416987aa9ef33de495947cb8d1215cc88746d78d1e1f2c36b532989be1a3c3cb85790f954bc60ce803f01b6024c319845c8097012c9785325876e0c741cb532389824d22086c109021a154a968c56b09b12b1e1bf8ac6a57b1b2c36481aca36f0b44880c5e917554166041808120b13fb62598fec9d0b00f41f884831d0a43f606c8072a17f0bbc15250a9805a051283fc10102b5414e0808184a09f0e940d7500f84120a7a709c4bd0a9e384a7fcc1b702de01ba786c48d1e193fa615582cf05f93de695e82fc9e6f0fcc25584369e1b12dc90a4eff863a0e620cac1f1055206524c9c2d71325399e0db90fd02b139760b58faa9cab0b3c1814dff8e1a1c5269fc10f02c932f6026814a9757310c21b8ac5801a004c3d349d5958a07840ed89d4958b28b40ea8ac493c7278c65e8a3703aa2b3a4f1c9e315f6074c53449e383c2076c4f146438c5a190a1ffc3ff0aae154c2ac83f724652b4625a84a90b3d27162dc9100935b018403183549327381477f498b820e059a4b8c12b1cb925a60718e7d00e5252e25184c880b7016c11b493d871a08b449e833d0d8e2b442ec493d8cea176249dc1250a0924c60a08d9887ff19cc2a9855707fe48ca3f3c4bd08e116162c2818523361f9a496c569093d248e1d089228f370df43cd492386fa2b1a486c0eb094e45aa451c48f1a7d21ae2f785e7215521563488dff225d214e07584c8906b017c968482181d60c0426487170ee11f6607a80670fb11ade25583f308691a6e0878ef48bd7071441045cd8aba3cda2d6c3a50cfe2d42290c68b20a646da288c6891d49139e2868868877b236c2d685cd029a14441de8521132e03442cb85eb09ce23fa2f5c90710ee0e0c35b4521932e17ac1c1869b0a411ade0f0893c8d3715e437e86350d6e24c40f0886a8bd73fe448388f90dfa18d435b44e7a1aa206c3e990d7103a1dd4344806b00d215e43cb86fd075a18d4170863f06f60c5c2f585ef1cce25c482785170896070c27390bf01ca1a6c0b683328d3720e414843bd86320ef434d45eb80d601a483f902f0bd6144c37043bd8b5a265c2e680d10b2e01a403383bd10dd1ade0359050877b435440d90d70f2e0ef42bc86fd0efa1a240ab83551ef2413c86584b303be1e7a34dc5ad0b9a21dc86a881b0fa61a2435381570a7a1a6c99789691756264a34dc4dd09d625a428c4511932e435440d90d70d4e03442cb80690d36144429e887702ae411c4b484eb265d1a6e4cb86890d4e03442cb806b00d21a6c483853d06ee249c33b831710ee3a94981811b114615ac4a5469ba1aa206c86b806b00d215e43cb86fd215241e41d6863521960dc482888f88a2301ac2bc85110f2d17362d688d10b9a046c4c086851d4a243a2e6c5ad01a2165c2e6883510bd173635389690a7a13ac2ae85cc8b5b16b442f85ad12fa05344cb890d10a6265c2d6897d071e24322d6c9970b5a4ca446f45ad92461a6c0a6899700d601a449686970632055c42a86b50af214e44b384df025639147f28fe71fc21f2435b86e10b5a17b42fd89ae90ab1a6c496899710aa2712496c9230d3603442cb8997125a403c41ac069106a05c40b78fe8925b265c35a8e551ff1248e4cb8023002e052c4918539201d248e35a89be90ab237c18c815712461ace3478dff0f2d1a6e4cb8873264a1ad2288d32b20f10536288814d0d361ad442a899703c221ca34dc14d125a24ec34d89970046005c29c86b2927725f4351869f135a14ac4c5492d8a22053442a89970a1e21d60f0932490ab265c49d86b50d3624f42bc892c829b144401180170d4e053442a8875125a1a8c2958391029639c243ac511029a21d44cb85791279053643a8997029a24cc430857710ed24ce0f08996829b1a9c28889970046005c499855d0ac205344ce8e7107221a8c29e499d83b62102499c683132e24cc356881d235221d42b886690aa605d40f08f0d133949b61d788d69e1b3c3443b499d932e1a0c356881d235226742bc8876933b2134351899d11ae243a4cec6a3133a0ec44875053841e09fa499c99703c2212243ac9970a2221bc49988750d46243243ac93310ea1444437914b0d4e008c00b83911ce2052c2958f9d925a0ed447949338a2221bc35380d100d2019c287859712660e447cdd04702de3e52499c8750d4221bc28889970dfa078449886371265267635189808f6312cc0f787b090eb14444cb8521927a078443b45118d06148499188750a2226747cd8981132621dc27190d5103a206c3ba87d30a3205ac829499d8a4221d49918669133a15747cd898121aa20743ba932c9f374c8c7cd85110dfa18d403593230d4e148482886a49f371444991806b00d245f41d6914a91f723ec31688a8934b05ec936497180ce3e6c2f78f9c927f04bc894491786324c0a471d3031115235e18d83988a2321d44cb93230a421a0c33489690a22260448b831b264a4c0c2b1888b023604ac2b0894d0b9b136420e8423127e18bc4b8451191c614444cb8579264614844b488750d06199c33490d5103a1dd43c2892706362e2c1908811041e046c46b88a30ac2252c4b391070806173428689a491c721d44cb93230a4219a44b488e30af24c94997d0d5103a1e143ba8e4512ce1574996d0530236)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x467494486ff086e001c03a51f384ee47ca9d3c083055245a23d6c7ad08694e968bd8daea74709e472e53a197ae3d7a9cfc44b1f711ffe3ff876aa73b0b54181539b8a2a10ea9ccc16f257e3d7a9cbd3951f513de66448fb8853b3d7c7d683d105a603846c08fa31ef20a9c154829d1f4d4e5612d8faaa727039441a5391859e3ea40f593928c9302fc05a82cd00d622ec1f993910bc6119412886491f4e00b47d182cf00763ea403986ff232610d428781671f3e14549c988971f6d4e4605a8c1900764e127abc5e91ead4d7e7d783ef26bd4cce12e82651f52190c7dc52bf84c23eaa8e1c0eb1295215e13a8faa848b470c304400f838601841a5885724261b9c904800f0489215e004800b10ad43fe07582cd05e20bb47d28fa710a63e8c41690ff060137b616682e505ce3e947d681f506961e7612288c31bd917ce7cf83691f5907ae0418fb100ca035c06480c7018607ac7af80f527023ed47d484a5059e0aa48b481bb26663eda0f5c0d7007601cc37f870703d61dbc7d482db859e0c020f5c0f71f6a4e4407b8fb501ae03248d591930076178c0418dcd1b963ec41ab876526e6143c00887050de61e7405d82d905b63eb47dd85f10be64afc7cf816f0a2a05647db83470f7a165c1e7859b03d54afe1b481671b3b044495f479d80be1e743a78f9f036a06e47d08fad06d236723c1c78300e54e4e07b8fb527223ec40798f5f02de06dc041805f01ee3ed406b83110a2a4acc7db86ff232e1d3c9bd82db1f5a24447dd5391894a3ec29c7cfbb27170f5c3de538982de058c7cf53758a1e14549ba4c27838a070461352f7894e4bda9c3ca991f554e167d582551f454e0e4038fa2a703019c07980d4a6ff065c0c6537d83720b4c3a7537b81060b649094da38976168c2cb43f987f2368a9bccfab06c23e7a999c1b7036a3e7c7d0921b8a4634fa6eac1ef05a203ac26084bf1f6e3ecc04284a500ca37543d7920b22f6484c11e81c503820d1c613cc271f3d37561f98451086e17a47dc464580ca3ea4075803b00e61bfc8c9919d0c8a3e9416881ef203a08f47dd8347098212fc7db8fb31baa1adc0e281c10a1e3e7c6ce8fa08c8b3ea4075803b00e61bfc8c984a10c8a178c5ed8fbb098212fc7db8fb3010a1adc28785151f3e4ccc69f83691f423eb40df921a8c8b475c7d984bf0c8a3eea9bbc03b26e54dd60b38f9e8fb312c43ec8fb6a6e7039403953719f5209cc7d5536f81d613329b6c5e908e933163218fb917ae33147af430185520c029b5c3611f5519163228764a6bf17949af8da12386181299bc3f30f021edc9058da0a5bf0d747d54eaf81063aba919cd951f4d214e429901d81d63f0e16f8fec91073c347d747d9895612947d98fb5011a1f62429cf5f100f09b47d547498002002c441464587de3ebc32184451f71190e16a80eb0c8a0c042f284a50e92201c321474985aa03ac32283010bca1d4c31886048c8b179416a80eb094a1dac3b3877124161d2438b8da10876191442984cd07da0fcc2bc847b1f6648cc7db4bdb9f520b540758fed1f4a2f6c6c0c2551f552f6e7d48cc51f720b5425280eb1f4600ec03986ff0e121d2438b8bdb0c56214a662c2d501d63fb47d28c8984c63eaa641c163021e05a47d081c1188f148c7db4c2797ca3e825f3ce271f612f5e13c8faa967f17bc1f784b308792cd665888d696570eac2ed4b21875602740d94a37946e2c843188b23984e33141d78c82964318c4586cb0d17ce0edc6234b0d876a0ec45eb4a3794522c6459183b7166928a696f8b21075e2caa50dca0b145228da505ca0b14352a1e5f68d809507434c61346eb81c21baa525ca4b055e0aa47e14a4b9f7e0aac80e49eb8c5e2cfa4f2cc89149527264e489e5150e04ac54149e58246049458649c993d6272409789e49d173a2c7c7521b85a620d20aec16f02b947361f78da0a2af3d6c79c85ef1d61448e02a867d0cfe0fdc99b494b88fa252a751cea30bce17a479e4ea39d6a17947514b9d973a1322669cdab0f5a283600884349417282c5064c89a2ae473454f4bd589c232242a2459587620ed45ea40cd8b2a033406a4c07980e31841d78ca29343334c1d28148928b050489148bb9342251445d49b5849e0a0a4a2c6010452162c20f89b50c562512891c3a90ad6486a7e9c22d13893f2e270812509fd380686991232199116e146845a9237021c0458e0088b70234043808b011202447e98fcb08b605ec48d449b8ad210a497e4191811a021c24d40cd8d760334046808903214da633586750be94d9e0b7903ea6cb032c0618314a6c709842fd5361888e162a7a9c66b1ea53f7e0ab8fdea6bf3e8c2e98faea6bb066c0f343e387460f8a9acc24f0bf619d41b9412d870604b29abc61b235d4d56018802f06593b5e2b484291dae3332110c5bd044233329a9c4bf1029297e33d867f0d022f1452f8d0e941f27d4507812f13994d46365808b010e0b1c45d51a58cbe196c8d2534f977e2ef29a6c54f0b214d1e07280e31dc54d169ad85f6848307bc12052398d1648e4198534381d60bf29a0c2d108e94cfe1378da8a677316c03a5337892210ba24ac49518514cd607292a095c32b840958a9ca667058c0168250a6630b0c5ab4a5f825629fa526ca4d14be29a2997c6a106f5469e1d790cd07a60a1c8d34b518cfe0eac5a8532d8c26) (ReplayFast.packedGroup 6 0x6f40f5808102b63e942f787a48beb3ec4259815b1f4a17bc0888f9f037a02040f583470f4a13ce7d881111f3e03ec011802901ae03a406a8fb5097212dc7db877b1f65056e7d881111f3e03ec0118029005a056c27980d701d2039c7da8fa905ca4d6c9d5898504a212dc7dd8fb7068e097c7d98fb90bca1dea279c17502b613cc0888f9f037a02047d881eb0bea3eec7d5826304c23ee47af85e523ed17d604081111f3e06f40f5806102ea056c279871921ee03ec01682f304a20d1c1b744f39f6204440118029005a128425984b11f763edc179825101aa0cac08c84f709e616620adc1750222056c64485f482b71ef47da817515660bc457781111f3e06f47d880fb004600a425d80d506d203d437f8f5f235605bc0ad47bd849e4e547d4817515660bc457781111f3e06f40408fb100c207ac25292ed16c23eec3b78303079e1ef2577c11101ce1b447d4825f0be92ace5598f7882ff04447cf808100c20e540bf4ab382ea3ec40888f9f004600a430085f505e62acc25084a501aa3ed407b80f51f523d7c14ec16f05392ace08881750c0217d417986d10bc604447cf81bd01023ec40f58fab04c247dc7af45f5a5f24da42fa867302311d263a4938c94b70b9c1768fa91f4e039c7574a29a57e3e924bac1111f3e008c014897501ee3eb49ad834b1f49230e38292b68f7307ac2328fa7010620d23accbfd1f5d119e23380728e730efc233c00504790a66266859b0b2d07664618dae83a34e547d241bf8e7248240fa8195869608f2088cfb1022207447dd82f31f4a06fc1778fa703ea07ac1748fa908ea17a47dc82f51f5a187c7d58347021e3e841ca80e704de3e8c16282a9145206520dfc11103a23eec1798fa500c6043c7d082f51f5a0bbc7d3839505d23ea407381bf01a602040f580fb005e1d54904919b2732484a0e8c2990eaa04440ec8fa905ca3e9417181d08533043c7d0811103b23ea41738fad05c63e9c1ca82e51f4a07d40df80d303d603ec017922123360a640c48625266d07667d881d91f4a119c7af805f021e3e8408882f11f5a039c0df808103d612cc5b0876f07a2039c9ce4467821e3e8408881d91f4a0bc47d682eb1f4e0e547d683d101ce065412b8fa283b3039c0ec8fb7096a119a23fc0e70bde35fc9c14467837e018c0878fa1010207ac909920b16c245ec7d885ef1c4e1e940098347087a143c0b441d9a616039c0df810f1f4202040f58fb10bde119a0e8cfa703ea2f9a0dfc10f036a3e82088cfb1037e3ecc0ec8fbb0052008c0e880d501ae04447d2810f1f42044c0f5802f0bde12cc0da847f0eb106fe7d881d91f7604447d285ef037d07660e8864c837f00a401181d101aa035c0df8fad02223e940878fa103d612ac0ec8fb7036a11fe04084678f4a0d1c40441d98102070499c87a483a33ec40888fa503a24ee47d384a100c6043c7d0808103d607647dd84c1097e3edc7d981c10a860fcc39081870c46119a0ecc1f50942043c7d081eb1c4e17bc3ae8eaf251207040ec8fb707e612f47d941d18222043c08980e90da23ed425c84b708fe0744381c0e11ebd07467d080e91f6a12dc7d984b91f6e150c7dd81a901ce3ea40e882770bf107467d28fb10bde2bbc0e88a5a83b3128421b41bf821e3e8407d802d03b21c0c39d81bf098212fc3dc8fb6837f1c0c39d81d90da2043c7d081111f4a00b455985e31f624e140df81eb01f600bc1ca8eaf2733062425593378a7e3a0c7d94ab38c9607623dccfb315660e549c247599d0611cc2af85528e0707640878fa1037e02040f581111f4a018c368871909421d64016864b0bc620b49c246d1804600a406b80e901aa12ec7da41d9821e3e840df80fb004600a40168fbb266e035c07480d51f6a12e425b8fb11f6e3ecc368854303b21ee43c0938483b303a47da84b91f6e12dc7d98543016e1cec381818503b2161a99bcfbb02223e9499b85ef1f614cde0878fa1037e04447d2806303d600b41528fa703ea0e5499b82990c4a3ecc757802f004600a425084a908e647a47da5337810207ac910925f261712cc7d84111a6d60442976c4b326663d7c5ed825f23ee17947dc41119f62372c6e68113022200b412885f11f76043c7d081eb26164afc7af92ed005a03a40718fb51f5212dc25c825f1f663edc7dc8543266e4e161528fa6a5db4afc9768f5ea617372c6e68113022200b412885f11f76008c01480d526163d7c99980f51f694c2e014802301aa035c0898111005a09440878fa103d64bb66e58dcd0be23eec25985e30102320c8fb415b9dd2056c7db850f0b2e168c9ca80f886df4e640ac43699f6a03d47af816f256d07ae9dd81eb1f760b549cb42d986de057a0f5d3bb059a03ec01681eb098212fc7d88fb71f660b64128834706d23e7c28a85eb06df43e435b4369805a4eec16682d904a237346e5811306de0da47d6930b27690b660f585e3097e3ecc2608fb71f624eec16680fb005a0a947d382d91f5a0f3470b83470ef63e7a0f5d3bb059a008c014802d01aa0a947d3864b03d64e122f8c5f125d94eee7d282d71f4e0b349dcc02d054949461669250a76f071c641835f1f594bde0dd92f68f3b0b7c28a85ef0f394ed616c8fa6a767070c03080e90dfe00243a782dd05a64e5c7d253b180764ebe1298fa2a75b17a413c8fb8a7570ba492c53a98eba)) (q (ReplayFast.packedGroup 6 0x4a242578b3f1f6643947d740b381a6055408a8fa503123edc7d881111f3e03ec05980e901ce3ed47d4897505d20b8c0af8fbb1f4e1cbc2f793a4822f055408a8fa502223e7c0f580fb05ea0bbc7d68fa703860d2c797409982aa04547d281891f6e056c7d081111f3e07ac07d854f1f66021408b81871f760bd47d681c30131061e08b815b1f4206247db854f1f6614fc0aa81151f4a3ec40888f9f03d617bc0078ddf1f5a18941768fa6822f034c0aa81891f6e04447cf80fb016603a40738fb51f5225d417482e302be3eec7d387291e8e045a0aac1151f4a06247db8fb10a1e055407480e7037e3ed47d480d30b4625d417482e30b223eec7d385ef1b5e3a4c08b415582223e7c0db818702223e7c08a8fa502aa055c1a384f31f5a3ec403081eb2426465c1b781151f4a04447cf806103d600b475787a71f4e07bc2ed8d951f460adc15383cf22d63ea21b7c5e9256e090e9d08fb882ab06247db815504863eec2fa84c1255e0dba279cfb102223e7c08a8fa500c207ac1a581550bea484c8cb920906de17a47dc8f3f08ce0da47d1436f83d604543d28fa486d309c47af4243822a3e947d881eb0bde1e940c3c1891f6e056c7d0802f010a3ecc25e818682ab06247db815b1f4200bc0698155010a07667d981878a9e3a0a0aac1151f4a04447cf806103d6484c90481551f760bbc30f8fa682ab3ec40f585ef048504560c48fb7022a0bac7d382f31f76020c0f582e51f52039c0888f9f00c20bc47d681c30e42061c08b9213238a034c07d875f1b561db472e82611ebd045e0ad8fa11f6214fc2a787811f6504560c48fb702b63e8408b811502223e7c0f580fb005a37346e581bf02aa07647dd85f10bea09441a381b70dcd07660ec84f31ebe3ec49ca8bda852305bc7af415582223e7c148815502ae06247db81bf00c207ac07d85f50e3243dc1b7429183b206247db81bf02b63e8408b811502223e7c0f580fb005a37346e583691ebe06dc2798fbb0be217d41288347052113ce9998fb086d33ec40888f9f0a1e07640c48fb7037e07ac07d802d09e606dc1b445eb897a4d32279c1891f6e056c7d0802f010a00047d98071097a153c23887090b2211ec38b859b098d0da603082910e424aa41a39289000e09442f1876483b306247db81bf02b63e840888f9f00c207ac01180291f6a12e406a81b701ea3d7c0b781d90a1e168c2c8854f1f6602143a786ff06d107667d881eb1eb106fe011802901ae03a406a84b91f6906260c48fa5037e039c9cb41bf837e07641a3802d03123e941788251188a3e9c04185e302223e7c0e28fb100c207ac3909289273507660c48fa5037e0bc40888f9f038a3ec428a81eb01f60764373808324fe3e9a0eccfb101ce1b442798fa90bd63eea0dfc1891f4a3ec40118029037e076406b80e901ce3ed47d493ab05ca3eec27985eb8bca097c7dc41d99f5a3ec407d81111f3e06fc2f591c503123e940e2851500c207ac373937b1f4e0bac2fa41bf83123e940888f9f038a3ec428a81eb068e4e547d48fab01ce098412a8f5f1f4600ec03987090f7220d494485e31d1106260c48fa91f6206fc7dd85ef03b204447cf876109e60d1c3de41d99f6204447cf80fb05c60b9c7d38fad069607642f547619f6206fc7dd85ef02223e7c0e2851503d605fa0dfc1891f520ba40df85f5805a020c9c241bf83123ea417486d102223e7c0e28fb10a2a07ac07d8dab02de39741398f5e831304447cf81c51f6214540f580fb01ce06247af8e3b1f7217d47dd81bf274636aa0dfc02d037d17d607381111f3e07147d8851503d611fe2f7817e8313039c0888f9f038a3ec428a81eb005a05fc2f78fbb031206fe04190bf1f4d06260888f9f03d607147d8851501f605bc6d5417f98862b1421e415b82fe3eb40c48fa9037e056c7d281111f623e7c23f87d91ebe4ce43b4447f82fe3eb40c48fa9037e4ce4040815b1f4a04447cf81bd03123ea4073847f0bc607ac3d2417f83123ea40ad8fa502223e7c1a5817e831306247dd815b1f4a04447cf81bd01023ec40f580fb004600a417486d10bea03549c080f71ebe3ed40b784a51f560a441a3834b27163eb22fac1891f7604447cf81bd01023ec403081eb094212fc26087211f663edc944876088ff06247dd81111f3e06f40408fb100c207ac7d480e70bea1c84944847f097e13047d98fb70ec30fcc28a843488ff06247dd8fa9037e00a4011847e8beb3ea40df81891f76008c01484a108ff194406a439592223eda0bfc1bf01ce056c7d2802d072a05fc9c243959f6204447cf80230052128425280d51f6a03d47678f5e837f039c0c48fbb02b63e940888f9f037a3ec40f580fb005e034c17a82ef1f5a3e9c1a58395037e4e640bf418982b63e940888f9f037a3ec40f585ef096611fc0c48fa901ce1dec1a58a5b1f59062623f80d31f62056c7d285ef02223e7c0de80fb05c60b9c7d38fad03ea37b41ca834b0f3a143c3b0877b1f6e1d54074919b1f6a3bec0c4447f9f62056c7d285ef02223e7c2fa847f01ce13cc7d487bd86964e1c7d6447f9f6212cc0ad8fa50bde04447cf81bd010201840f58b610e4245ec944877b0f7a3ea423f8e271ebe004c002843d02ae46123dec1111f3e056c7d28fab1f6212cc0de81eb010201845b0917b0bde099c7158fa28ef73ec425981111f3e) (q (ReplayFast.packedGroup 6 0x5fc0ad80891f5d05fe05e8f9f0386000c14e8f5f001e3ed407b8fa90f6a0f447d0937f0dd5056e05e8f9f03860a747af800301ae0314061800f1b9a372c7d5835906c6045c7d1803b1069045e0fd83f8822b02f47cf8fad0386000c06b829d1ebe3a4405e8f9f053a0a4205ec00302b60c4c08b8fa5017a467408a83470c3e3e9c001815b056e3e8c79f92b51f59057e2ce8588822b003c0b140bd82b6074437f800302b603dc7da80bd0a1e148c7d88fb7094a06ec08a82dd1f5649447d6415b9f623ea408b8fa505a202f4287815b0dfe464c8ce815f031211d4009843882bf02f4287815b0dfe464c7d481171f4a0b448ce800f1f6a129421a801302be08f20adcfa9022e3e9405e850f188e0b4425881bb022b000c06b829d1ebe017c0bf8189022a3ed208bc00f26d6058a08ad2c300024dca001c0031f6102f60078164811300f49b94003801e000c05e8114800702247da829d1ebe045c07380031f4a0b440c4879e822b056c08a815b00d206fc25581811f6506fe0448fb5022e000c7d282d101ce05fc0c4c5e9273d06060448fb5239202247da811700063e94168829d1ebe039c7f68fbb273e0bbc2f48fa7105a1d748ce92890dfe10e400383be82b702247da811700063e94168829d1ebe039c7cf815b0bc606047dd879f0962026604c8fb683030a747af811700063e9416880e71fd9056e7cf811700063e94168829d1ebe039c02f815b1f7617bc259847f13561e9c3d2874f000a055c763415b81123ed408b80031f4a0b4414e8f5f273e17a43d08fb31e823e9c416919d0dfe2ff421f8fae8113045c0018fa505a20a747af80e7203a07642528fbb0f3e178c0448fa701160bbc06a80691f3e06040ad805f0e9e484c41a92c30dfe482400292b702ae08f20c0c1c3037e3eb2044c0031f4a0a747af811705a21294073879f0bc640747dd81d9001e06047d682f5031206fc7cf89b101123e840e08242837f07141ca418980063e940fa8083094a0a747af811705a2039c02f800f0e9e484c96186ff2412143c95b823d02ae06220c0c0031f4a07d404184a5053a3d7c08b82d101ce017c007818124264b0c904850f047a0d2c0c4c1651f3d0606252829d1ebe045c0018fa505a2003c0e18f9f030208f43ae919d0dfe0efc00381650a1e2d2a0c0c1c31f3e0d1c641400380060bcc7dd811703023ed46628fb08303000c1758fa705e63eec08b80e7053a3d7c6c08fa30fe60b6c312876b1f66465c7868758800701ac0018fb523923ecc7d880031f6a01ac0c08fb70972035445d939e8303000c7da806b273e045c14e8f5f1176035425d8fbb0bca0b543d081811f55000e0358117053a3d7c6448fb9117603541b48fb10c863eec0df84c1097e09447db8fb3068e06249bc851505b21adc00192890e124dca1b4cfb91f62178c14e8f5f022e190c7dd84c1097e3edc7d991d70483482c3e1878e83034edc0e28f9e822f3ea408b81d1030217a47d84181853a3d7c1b4806900d63e7c0708fa51f620dbc12088f906963eb47d582671f4600ec03986ff03024e3a120c369053a3d7c0358fa501c20d1c1208fa304ce3eaa1b7c29d1ebe0da40358fa500d203843008f5306de0d1c350837704ce3e8c120c24100761e0a1b7cfab06d20dbc0678a9886df0a747af806b1f4a01a40708f9f0c02003c7d6910d03864e24748436983a20da47dd829d1ebe0b7c3818fb109661e7a1b4c8bb053a3d7c05982e91f6a035407484bf1f623ecc8eb87af22f6306401d8fa304a63e9441682b71f4d0bb616a9212853b4dc414e8fb501ea2f5c7dc88bb00ce3ec417683691f7612ec06a82f305de0bd47d28fa71f5a20b4904876b1e864e0a1b4cfb1053a3ed45eb8fb9100e110c9af42ed81ea2f5c7dc88bb00ce17a42f28fa51f760bcc92c429d94522f5c7dc82ed1f3e0a747d8835b85a212942f4936f0f86482c904891485db0b440738bd71f7206dc7d884a522010a76007859d04874a447db41eb894a1fd20eccfb11f4a07ac7d181d91f764074321824283d70b4403280e90942003c4298fbb097e13047d98fb7010a0fcc0dd8bab16c21d3c90985e922f61bfc9058fb9086a4dd41a3846706d1076617c80d31baa19147af41bf9f7613047db806501d212840fd82031f463e9c16793a7184e06260e281c70be5061e06b8072830346748c98e27002636820afc34702c5056e7a080851f6505560b281630a3e14941ad411790ae3ee208ac50f02c902ce07b93aa81333d7c0b780b7017a02fc059806b01323e947d48fab022a3eb49c583471181045605b80bd00d604467488fa4816702cc08882e9130902ce0468fb309563ec204cc09900d602cc7d241119ebe3ea40888fa5022a3d7c04c829c822b3d7c0888fa501324b7c1e64111813202ce3b48ecf068e0f347d6409985e60bd47d28ecf1f59003e0178fb102b63e8400784a1096212ac0ec8fb6801f056c7d081111f3e07ac07d8023005206247db8155001e02647dd85f5098203540598fb5030203d47d48f5f02de3bc2059c00f03123edc2fa81bf02aa04547d28fb102223e7c0f580fb036e0c440bf8dab1ebe4eb472e4099801e06247db8fb1022a3e942f781bf02aa04447cf81eb036e05fa007c155022a3e947d881111f3e07ac04c80b3022e3eec2f7800f1f5a0b9c1768fa91f4e43fc4168fb50eba) (ReplayFast.packedGroup 6 0x2c0c6458a7b1b0a1a1498249dd93ba32dc57b81d314c537365328a3303b6277a6e0cd671ed22c126d7c5331b5e370431583ab1b97480c6864dc18c56360a6d7c62b074e2f026d5c3b12295369e57f8bbd1a0e46b46bb4b238a462f846a54b0d961a2c8a6caccc31aba36060f08a6e9ab318bc6bc4cab82ea32aa698c3b111ad348633a866b0ce219dc104927f217e17da689c56317013316271857d0a2d304e34586851825322668d8d5895df06d45774625845a1892641c2d11b4d065616e819498e712c49cd415d836e0572347c68f238131b630991a4988f03747f446eb836e1baa59fc02d167d31164a28b14914f12ac4534c43894a24ba121c3a704852a8607b8aa0987715a493e4c27806e43f260cc69f24e9228e25b88a297cf12fc99e4b318d4e2cc25edc55d18e524f630b893c97b319943368bd78bf6191a24ac0f109292e5e1d492b096c30cac9604b4b895249a259fc01b253d2cee0718c188fdb006c3f648fd8d0223f2598c6851a61026e04d90ec8e371c6c9694b2180ae44d2577c0db26b92b2e0de907e958b0eac90c43db87aa0f6c36742ef85de318a3d9c2df0f6528c63348f4a93bb27740ea81e1159527764ee8a3095770ebc51445bd88524bbc88586730b7a4b44215918095670e943d04a4b82ae292a54cc1fd217d296e26e911306e5292e1db831d0d6528a618e88e08c8718643214a1b8c32430a505c229136318643c14993849e45f24c2d1f1059525d609290f492e30e8c186919092a735f431b8d82922b4d9c7c648c1a09605bc7cc4883a4121dac90b47b3896617bc3d948578c522cc2429cca3025e2b3a403c083246d1dee3bd8a4b1f811fd635d89528fe708e417c827c8fb3185c1c247c7a04e05bc7c241f583ea264a3dec31d10211ee625284c88f6b010c2048dff01291eae42a88310eea46a4190880b25b91e9e4c391368da3019436847a583b217da3d0c31307d5100609f850b08010c4625283108f3f06dc0f3479d824604ac56145c38a9a170c88d801d028919662d786930cb11e6e30c90e687171b6c1d0838a8f07107c2c547818c061a1c920477b811e292c80d82b320651db600e802d028d1d8619d8dbc887b12c428a843c8eb312b46e04739a6e612947374729835e01440d64719a21616ec840471198fa08cc286470397da30ea37ac4bf1c291b9e68d8d6a8da3473425986f48c93010c06d819b0e220612322cc7d0ab1190e98491e718fa22ac91446259a42454a2fac6c5093d17ce1d581ac8be3093c82845e18d0a355a2c8c3a71a2516261d38225158d1536017801f028913ce092812b15291306260812502562a6a260cadf02462e7a257c4af15ae048c5cb44af824a04ac549447f811a01ac1798b3a822304447eb8fcf05523f52233c4d521e5110e2b98d36872b350468c8d5686e719a433b837486df1b741d283e4822f01ac08b436985ae3aba1b1c6bb0abe0d66340930685db0ea463642db876e0c740ab8df685b310fc968429d8b62476a148c31912e24502121c23102860d0a101c0f10151076633a866706e5074611489c4837f0bd406a41ab829224220c4c49123f9060607382ec82ff282c50d83b5076e28720adc19d0f5504561d283e68223044484282af20c9044615982ab20c102f636292e0817703a455d409987421e6a007c05525a9002607093108007002404c8fa500063eb41699396800702647d29395001e0d1c04c8fa5017a3e7c14e8f5f02de002405f800301ae3ea407c82d5059e3eec7d38fb1273e119432485e31f662fd4441400f81323e9405e8f9f053a3d7c0b780090006035c00780bb1f520b3c1698fa71f5a080c95b81110dfe17847d040bb81323e9400480bd1f3e000c05d8fa727224eba05dc0bb1f5a02647d280bd1f3e0a747af816f0006035c007820302223e849d887c68177000c07b8fb501323e9405e8f9f053a3d7c0b78009017e02ec06b93b100e21bfc9d98e78822306342ed912b0ac22c8204ccfab00120b747d682df1f760b447d4938b00120b447d482751f7202f47cf829d1ebe05bc00180d701323e8c95986ff233a02fc1a38f571f61026600482d104ce3ea2004c0091f6202f47cf829d094a12cc2588fb501323eea004c0bd1f3e0a747af816f001204547d281110006003c041808501023e9c7d98fa1040606342ed912b0a9a2c8208ac29d1ebe02f47cf816f0006035c08a8fa902fe0f3c0d5815a82ff002495a800282b7000c06b829d256e3d7a08ac009017a3e7c00180d7053a3d7c0db88c11f560d1c1eb8111010648ca088c0bd1f3e000c0db80d7053a3d7c02f9166801302f47cf800301ae0a747af8fad038605bc08893970006035c14e8f5f00be02f47cf8fad0386045490992090e9e1bfc0048fa506961ce2004c009017a3e7c7d681c3053a3d7c02f800301ae04543a786ff02fe3ebc0ad803500763e8c0fd8003018e031414e8f5f001e09442f192d51f661e847d8415b817a3e7c7d681c3053a3d7c02f800301ae04543a786ff02b505fe14e8f5f007a000c06b829d1ebe003c9c48070822b3eb414e8f5f01023e8400080bd1f3e003c0b7937f17b100267d6811500123e920adc29d1ebe061c001400982b600240008347017a3e7c0e1800301ae0a747af816f1bca01c20adc347017a3e7c0e1800301ae0a747af805f0e9e484c37f8743238a)))) (q (q (ReplayFast.packedGroup 6 0x3647f6434d8dc60d34560488f977215f45d2488d9a3e357a403c9870d511f6e33f898c8fa3434c86c9162863f0aac18f47a78982277c0978a048f3b12ac8574739a1f22b2a391c03901c205c4038462381060b3c90945e192a636222d5c92f007a4cea2bfc37f1b31152633b84ed09de49e41764503897a454401790ee890b1214675863316b1121631889ea86672d7c6b941f38a660eac0f98b050a5e07cc2998333090a074c533448583b60cce0f9852f07460ccc2998cba86670ccc1d181f3090a14cc657448583e60e8c66883a3090a14b4650448587460eac242857e89c307c44034485890a1f4439a913306421ce2242d22f151e233a0f9c52b09c212140ed81f30afe0eac8928ade89c30ccc1d183ab090a15fc31181f30a564494190877323a61f6c18d8c9b158605ec2a44485890a14bc1d18cb8890b15fc311831b03e60ccc24284e102f616aa270c57f03e6188c19087790e561e74297833307562bac2958ad909c2140c2018a1a890b15fc0f9862306421dcc8e9852f075634c42f0848515f517862bf81f30c460c6c19985ab8bc2158a242c57f03e6188c190877323a634c43bc87230fb61e74297819f011e14ac2d5848518a634022d5c57f03e6188c190877323a60c6c69887db06660eac29585ab0d9a107c38c849d0c02115464991468f3b15fc31181f30a5e0ccc1d583a30f3a32cc57a8d3b02f60c843b991d31a62357a3cec6290a5e3592311c52f18f60eac1d186230e732ac40ea8a1c8c470eac29781db139d15fe2bf852f074e0e8c31189ff03b627e2311c57f0a5e0e9c1d1862303a62e1a311c1d50aff0e9c1d58a9a89e70fbc39c41f38a5607cc19983ab074e13cc2bf861d895e2a4a279c3a7075614bc0f9852b09e60e8c5c181e113f515fe1d383ab0a5e07cc29584f313ca0e8c2bf89f9139627f4504457f83e60e9c1d5852f0a5613cc4f283a3024a2a444fe8a9e89e72e6427989fe83e714ac0f94549873a188c30e854883e70e8c0f9857f07561e7451546238c46327a30ec577194515fe1d183ab03e604bc3ce89d083e707cc295812f0246291a2a0c97f1a1907ce4f2831b0a5e0ccc1d582a7111a223c4498afb07621a146d5913721b615fc3d3855b036a207441291a90a821d041cb81f30c3a474416780e7100d223e1d589e5066614bc44689fd075614bc1d189e2911b0c6c446888f15d62bcc1d88dab226e15ec2ad81cf03c6207441280ff030a46a43a0873b072e443c8e8474d8c721d3410b49fd8aee36aa4f2c52b074e0eac6ef49cf957207844e7480b959a2e340918a328aeb0ebc18e90d31bf62074412816b037603f45f991a90e8247148668eff07a61d1c04182cf0332202c0738ef10aea079a162c087058924663158b9490a7083c74b47ab86e60bc451846e3869a1b8a3ccc219044e00ca1a6c34d159e0edc55144af895e28fc09789fc8eef1ddc570812502462e823bbca4913c204bc503472f876a0ec45b4471ba5b22e02381d049203e174c820458d875e3bfa1a6c3b1075e2aba199c533066614ac53183ab074e0d32199c3330b1a0eac29583a70746282c72c8d950c522c0c9008d0c8b572b548d68cda8ab745fc698434d94762e542608cd9224a33d2199c33309e20eac3668d4b17c2338a199c52b07560e9c1d1834d10a6287c19983af07622abc603812f224a14cc3814333854e0e8c1d383ab14c614ac1a68a1f0636214c1e386cd164614fc28786c70e5e166c2ad8bcd0b1a14c42d581750722052446b8af7207e426c7ff878913ca06dc38d8919103e02dc7ec91370666123c5fd472f87460eac4f18a1f10a60e8c1d383ab0a560d34278853f0a1e1b3450981db03c2078c0e7872f11ae05d42a985710f562732397c2a707460e9c1d5852b069a287c18d88530a1e2734199d1a90f321cdc41b87890eae1ddc66e910922c60ccc1e992d305be1cba509c31b0a7e143c50987ab0ae206ec6a5817524da1e2439b87770eae20dc1998cdd22c605ac25a871a94272aa40e98a12943f214c1d183a7075614ac1a683c7153a2de454683b1143e076c5b84a1f951a2db429881490722287c4fa4a9d90a60e8c1d383ab0a560d3454e8b7d153e28260e98a08953b214c1d183a7075614ac1a683af078e05245c78531140e2a7455a8ba0971f0e9c1d58853171e27fc0e98a94971f0e9c1d5885303b640ea429c3a3074e0eac4298a9117962e3c29889f903aa2e1a5e5c3a70746214c5b58b91075614ac1a68b7d8d220edc366914b0d5a15c440e8d4b23524c9a55ac391143f04947ff485387460e9c1d5852b069a13c436688530d9a0e9c1d5852b02920e8c5918533143d2a3e09789d0943f0f1c1c88a3519aa2fb457b49f7a24e32da429c853154646b45f148538d161ab4752881d1036214c8d490d7076e4994655912e869b1b34591834d189e2f2c3488b7b15620c6450e93030a6631321a6c34d13ee2a3c0ed8b7c93ef052450f8db5078e3ffc4f1817f0b2b07842ca434d878e14c41c8834d16d22f3c5ef8a1f22490d361a68a8f03a627da1a6c1490632287c7f28fff069a0ed46898c90943f287c55a812b139d287e0978123143d377e62f8abd025e2dfa3d5c3af063a1eac1f44dd5a2da36126d7cc250c5230c2397d1fb0e5d360e537862914f52bde7ff816b207d298e6d783a7075614b43158bc11b06) (q (ReplayFast.packedGroup 6 0x24dc06780c5004a07840ee81cb132e2eac1b482dd05a23dbc7ba8f711656139c5fb400b8af60344067806900ce002c7bb85ef0c9e3df2005c93703c2265c29a81cb03ba0484034802302e2002c094803b039e3f9c3b09020839f14bc0e74129932e14d429789bf023e065c03987010e1248d43748717160e04a40fb8215096210cc8658980842b04840348023002e3f9c3b0814b20420cbc10a41f7932e14bc0628069002e0a9c056847b09aa073c267904c839f10cc4bc412980d23f142f484a51f92112c7e3400b932e14d409089bf126e1a1c35688250e821a9c08f819700d2002c09480730e121c5c0fb81cf047a3f142f48fc9089613347e3423d80fe1d4441a82dd07a5073e03490210bd213340e741f7824214d409480730e0248d408f8197126e01a401187610006099c03f80931fc60bec41a4129824201a4011803b006e000c3b08fbe8017265c29a89bf126e1a1c35688250e8220743c287f7025217b42f4800b0002001401d803d0baa07dc4df86a7024201a402e92132586482411e834707224c644aa84df0a01002e4cb8535025217bc29789bf126e1a1c356881b0fa601cc37f919d0fca10c441a800b107a20fc646823d09be1f442c38518886326fc49b86870d5a20943a081f785ba0b441e941cfa046112c8124129823e048406780c500d2008c7f387610342408480b803b010220d416882d7207a139c81b411f926e047c297899703b6047c29789970df224da08fc121039e047c54f889e823f073c445857b112a1ad486a881b023e073c44590d5103a1e1435a9143110d047e42089370396077444384df0d2620ec090806b00d2019c02e8129023e24140b8816b06fe3ddc7b68881086610c40fb823b2315073e35a8121126e20444cb853b107221cc42f885921aa20748d48785228624141bf884d0332073a41cc1d3126d2046090859b077a0e3429e46b5926e14d44cb86b50df3078442046b5926e14d40ed89968c9b23dc31888a88b9719dc26c457b80d6184c2fc80d1019e19321fac31923650ece1d792e52199078e1d58d3c831b26dc31489a28263089413d41219192048442c85351192048442c852b132e232409088590d6a21cc49b885f077a4354197881d026246a4426818d0ad605041d481ad02ea073e2c6884e831b23244cb899d126d048646486b510e6232449b806b00d204840c683ad06e221341da8876831b265c035806900ce008c297885f21aa207441291a90f0a1d040e78841109e06341e9914303323dfc2c690570ed240520e7c9970a5e217c86a881b21ae20e4035806900ba065c0e788772292436c1fa85830b02038440c82df1539073e2b8914b10ed04c6034806b06e20eb498f8a310042212447e885f18aa21da090c131263e01a40358a310b36048427d88c90d6a008442488fd0a7904c609889371192078c0e7884d0d16434c40e881b0f0a435c3be857b109e15d41d9457b9192213449b80cf00ce13fc32b887707960fa48b1857b076a44247c682df1eb2425a098c50f0b3613ec35a853c8243232435a8937120e048409844e785720c52098c32f029a21cc1de81310ae20ecc342887687671ab440d90d7124e21da098c0691582149c75f884d09ba13c434583191376434c430820f103a1be440884030b96139a090c121026204bc2cd852f10e6217c26f83b307ea03844d74a9da642409a4d7c0710e0a145e37981bb03cd0fd603480671ee614547c843b3a1aa20943a0881b0fa61a2441c859b00d6019c28b851907660f4c0db80e703ce1d1c3a19197238a01c41478f851376476c1fa8dd8876720e42cd806b00d2019c02e83ad038626bc1b88f85264221342d183b320ee03842528818924f01ac034914b07d20eb449349af80d601a41d6834b124f0dc4426490791921ad489288729193232403480670046005c483814b1211241e46488e78a5614d41de48c9926e033c035806900ce2ae43e38e53137e23244b388e711de0f2c54e48e780d601a41b88e4b075a2ad44ac48c980ce01a44648f9b137e394c03587c7126e033c473891522960f2c72589af0bde244446048e780d601a41d68371120e36ac1da88e6919324dc0118ab9002e39c40a3806900ce1ad42b88abf0a7a2b0c46492951d6e24545678907920e0ebc4934acf937e01a40338abf00462ae400b8e71028e1ad429e857115864a5454986ad103a1e1408d88c91d6e24548a18f9c95872ae435a8abf0a7a39c473086810042169a560c06b00d228c46714abf926e14bc49949bf8d6a26fa55cc9370a6a24ca55ac5ef21b52ac60a083a925a219dc19f4aaf80d2019c7454a9d876a245243ac53315391ad649b853b0a66265c43a86b4953f14cc1c68a9d8a760ef2549c6890d1623ca548c4290ad23b6a547c02f004615fc4068ac6801342e485584b1215642d482480091f2d299e36381ac94c749fc161488f9746223c5d64a1f8d861b2c1f541a98ac244ac0d447ad99a600343d64a1d896610ea509c6891825282686884d889eb13dc27a803292cb259458149ff895213324fec617235d27ee0ea8abe93f3320466188eb1af127ae6ae8d290af235e24f2c1b5036e4042486c1c5121922161d3888493a312fc23949cf89ee04624e5c08b1f791f3e04087ce931b02048c7498783de4db24bfc4512015254e01d8e229127038c73e8bfc8dc7) (ReplayFast.packedGroup 6 0x19e0058017029a008c02e814b071201ac033822d0c320a0202ec00b01220e94098830d018a008c00b805d015a06a40d9405d869201740058091026200842b683dc80bb19f472f4025829a002c04883a5032e04c41e7802100d6019c0118017004a0e2413a83d70706099c0a58453016e488c2b6858b1e260ef424783dd00ba01a41a58d9f1cda00ec7fc4069801604c401283d7002e053401183890296019c13a8453016e488c04883a51e26123c2b6802107ba01740cb83cf1c163b346d6405d80d601a4033805d1c8637cc71f8d931c72021425580e1007205c40dc918505ba38a205bc0670262009413a8453002e0534011800b0712052c048830d018a135405692ea804b04c4005830d019e01ac0348067004a0df4437839904d6034482190271ee6412482083ef0bd200f414f9035105a1d748ce92890dfe10dc05b807281a3019c098817306fa21bc1cc826b0016189406880cf00d60f147cb8f8f1f223e142f483ef07d60ef43d98e4b0cdd0fae033806b1f0a3e44098800b061a033c012815708721ebc8bd882d053e3e2a1e2c16f10dd0ef6098800b061a19321ccc06900ce407c0b78f8086fb01ac033886f00d22abc1be87c7031a394a1bec06b00ce083c140861306fa01a4460437d826203448754173802e0534011814b06910536048814d02e62ac4473417380160e24473414d883a239c098800b061a005c06280ad012215ac1d2814103650246437800b029a0e240488023002e39c42958146829b053431689b2829b0244098800b061a22f4452884510f2048c2959125115d02460118017029a05141a48091029a0ef4005838315260df44268849063205cc2b1437d8122002c1c18a93026205341de830d11f60df4445891711a10df61be887d052214d4443437da1aa20743c2891710da239c4654091802e008c0a68145018a04c4005830d015201a443988bd113e25f446f8123000602444a3839906fa09d41c18783120621ec7ef43998262099c738437d9ce221ca0a6c00b071205341a4ce7110dd0c0616f86e283ef0fbc204414d829a21ba0c6c3ef0f6105360118017028e14d44cb81d5113504c61a4806b00ce0a0c005838303ee240c1a4806700d609fc1078873031a237c09884c500d2239c4b1812b066a1de4395872d119e263c1808997029a0ef427892430b3d0c062978e4512f907de00583830692019c035827f031a04c447381f70dba14bc54986ad10361df41be88cb129a21644778319122e2384180888686fb14bc549818d11ce0df4356881d0f0a241427f91430cae217c47188d086fb04c426a800b031a083c01083a50b4e19f447689bb11b507de21f88e7041e002c1c184c501a203144cb814d077a136c1cc80170046052c034802506fa15c475f85272216137411b88f5120a37d40fb437d86fa167a1ccc8cb137623ba1bec7ef0fe21e1440f86ad0ca61a2c462884d23be23ba1a4c44b02610636098844b001601ac0338389050504c6033800b031a01ac1c4813104f5063646d818d0692002c035806711fe0e0c141827b0c32184c107899f123a26a418d87808693063434586ad103a1dd4035806711ce0df41a4827f041e2e2c46383348693239c222895f0d161ab440e83490eea0c646e4894308920e648fc8868873333cc45c437d831a01ac033837c86931a2c356881d0eea0d2444d437d8c3214821a4c28b127e239c42c418d831a01ac033861908a609fc20f8229128e18cc45e4301875a04520eed31f03b904c6098822d12d90bee36e83a507d50bb60958ea48477172c1a1421582820bb433b92d083ef22040ea884c83bb002c010806b00d20df451888fc82e714d44824131801601ac033830d0261054e2b786ce82430504968411f8aba345a005c86f03ee14bc2bd843312e605cc090811f0a6a26fc49b8215103a1dd4005816b0f0a253446782fb06fe23cc11d83490696054c0b781cb03ba20943a091a9032e033c0338023121e0f1486683991eca0f4c0c287610e7a3e0c3b7830085f70bec4684433801605bc0b581f70a6a05cc4df857b0242019c011801702ae10cc4ac88ef06fe052c7b393132196259a219c9bf0af607dc2978215103a1e14005843182d6450a17dc321121d08f68ce86ff077d085635690d50d0e25ca0fbc933126d073e252843482e724dc499800b0a5e01ac033816f1f0e05cc28a897882e7019c035800b02de14d40b58f611cc23b4c08f856700423e242d286ce825314fc238400b926e01ac034800b205607844cb81290962129481785a3205904a6035806900ce002c7b68121126e077401181e1132e14d40b88fe10ec2406401d80730e121c5c37f9193137e04a434386ad103a1e140b984cd205905ce29a806b00d240ac21f9029125e450c4af41298af601ac034806700163db48158937137e0484011801703c207740e58171132e3f8429785350ec2052c4b9895920320dfc86a868909be00ec47c881b186a01cc3be87d30dfe0d3c28c87e5076a4c52005c937137e15ec005812903c2265c297853512e6256486a868909be206c3e9851b09621462094c129001624dc4df857b03c207740e589970e9214bc16e82d112e61bdc86a4129801624dc4df857b00d2019c7bb81e1132e14bc29a897312b2435434484df104a206c39987d302e6146408d84b100d2019c7bb800b023e))) (q (ReplayFast.packedGroup 6 0x2f022dec9c90c5a280a20cc419221516062b98d628aff446c085451d875a333a280c579162111de00d80ac8843223469d43dfa37a0dc21bfc729015a413a197c43f09b10bd668e88308423100c8834201964a114a0ecc4770842029484041a9a08a05bc7c9414d88661362093cca50c52329a04cc8570c4902462758652802f024428e80170c0602642958d0a8133180c53b91cf0e4d024604c80170a3a14ac0a68091024e39620a6c37f0401049e8e791ad13bd02660a68e590a3a005c29585c1012318a468640178a3a180c04887270a3a024430180171a5a29dc0e585351a15024628e80910e26005c29a809101320bd41764091802e4a2c19780910a6a1c42048c0990a3a4a2c359851d144a0c6c00b928b012214d45234099849e1a8400b88bb024e0e0c10881d903522a6c93b8098842316f457341d9824e147400b81d9035322ec2de4127802e14740938ae714a605345d4928b035214d467d41a982561ab48c18563103a174c32b83de824f005c28e812703b206a454d41d993be072c29a8ade824f049c0a68e58824f005c28e8535024e28cc65081cb89be04ac34490d5103a1e14280412783b225844ae8a471a22317c0e590d5104a1d0440d90d7103a1dd43448ea5171623ac1d891d10afe049c08e82110b021b540c084e50d7d1406280918283b3435440e878503b115fe5c585c92635005e28e8603002e34b43448a770afe1acc393457f8a3a180c00b8b010a3a180c00b8d2d0a3a180c86a881d0f0a1ad45df857f023605048a18d0a8d6b147430190d5103a1dd435a8c868e4f2efc2c486f98c622d6a359c1230d65005e00b86a11176093c93b86f91a46299434487270706026463d9305176d1c9e53281d319711c4e5d485890c622d2237cc01703aa360a371c1d514091ace2e8918285db2e7c4ba8a0483b3173c88340178dc6005c37c409189be024200bc8bb07061a84127927701321804176867f0be218d45ec90db075a264c0ec801685db1a1438886b3176e33fc53282ed18f51c4667d8ba914a60bb463446f98dc644dc40d90d70be218d437c8cb90d1e32a2280c5d30a011be686d86fd076231ec2bc8c688dc71b8c81c46f7841e47b2371c51d029a4a2c5e38c8f0d5a20743ba86b58ba22e2a2e0d1cf1b05156e8e78a808a3b156c297851c8ab734a42ad851d14de2bfc4ba85c08c8b4d2c2fc41a986fe06a432245c18a6a341a2adc5c10a3a22ec5988d291ada35e42ad83a50dba0e0c1f283ad078604c47348571116645222adcd790a3a156c6a3857d21aa1bf440d85e50fa633122adca6f21aa20743c2855b177a15fc1bf89310236450c683455ba1aa206c86b8567239e341c275855a8b8329bc0a68bbd0a3a14d48e78d068ab7330c6bc8c8113f232ac2ad45bd87060dbc17d82e7062604c473481370be114766ae82f50a3916a60c589ce829b1a841d48323117618042bf8a8f06fe2b1c127814d06ee30640b2451d977a1ad453785c11ada1a1c53786ad10361f4c40e87850b5234a47228c811a0e3a9408d81e119860e0c6bc89eb18aa16f41d685e514b61474968816d088e3e4235ac24f177a180435a83831af232043428a6f05da1acc683852b1a511ad66c08cc28b83473c2958d06840318041278c190d4222ec63691b90be219b433a85c103b24c8c9a484bb2272080403c8281078a114a359c6a10af21bf48a58635075a1e92337c1390065194e33f86bb23ca200a326c13900151916350860126b1190e1d890da8c4b49c459745a98b523b7c57e45a985ea32042cf8bbd063614ac69486890b510bd62c48b5683530f2417a85f081330c8c04c81a9020e0dda2f6c30d16ad172e5b091168b7b15e437e41a98352248a2d4d30314dd167e57f8d07235a2ef22c3c1e305f221722bdc199228510264a284088adf0eac053856d035d149e0ab831d076e149c470454982ae1aca293c77f10aa46a42b88eff02ea1732290c38911090a8e1db831d0d0a1f44869881d103620946c681bb23521df43a084b5264a0d448e880e706d108c601d85a884130824151421f874e136411d84ef09da08c410f80328a330b3c83544ffa25606c227ad12b209d01761d5805c89e334fc0d644e797ca06b2269c76d06850e6618983988017002c50444718016272a21cc00b09e910ce0058b208813002c2a4440180161e621fcc00b0b790fae005840087bb002c32243d780161c421e6c00b1e69003e005800e878b002c1fc40b3801602ca0dfc00b037d0ef60058c7c819b002c066439980161c9a058c00b01610c2600583088717002c321438180162e5a1bec00b25590d2e00592a68693002c95242af80164aaa0eec00b23d106a6005927882e7002c455414d8016203209bc00b112d035600580d48263002c2694033801600ca068c00b21a1033e75e8e44818b029416440b786be05a2048c5c70b9e212a035c20f223101a639a865880cf0c340f1405d814e0b22013c0ef0629009602082af03e2024c389879480471d8c6414021801604f409b40179b3a0592005c01710ea002c00b80cf07020f341c54017802e0534005802300ba052c1c4809102620c34010836f125201a2010c091004a005c0a6802700ce10bc2b6805d1d4e04c4005802107b501a60058017029a008c02e814b0712019c4aa89a302360094201853d0a0a07743958df111ed) (q (ReplayFast.packedGroup 6 0x276c0f08af486972aa40f089cc853740ec54a424d8246360a11dc0591269078e4a2834a818b0934183827a8043184c01040a5844a0e9c4428d53064a050c49a80a505960314164414380ba078c062c307054900862aa87af0286155411283a703a2156448d80c504760a6c60c8f530d3e0d0c91580210e79031648d8225074e1a04062429b8aaa08941d3855904763d4c1a1814303a21a9c29e84d50536017439e429b87720a6c14b43b9854a1db43228a5886b3016421740c5910a354c69080c500ba007c49a4297a17e17e2062c3a70d023484062837c8477089493f825b052d050e2aa87af0aaa019c35385590a6a1b7c1d382250276246c20e85690476050c1e683590cca19c41dc8d53089a13922acc7630aab3f4c5ab4521980e165461f451d8aaa09f2272c61326c6114a23ac229061a0a121aac56725d6042482742ed8e1a2ef216ccd711a0e1c4c5de411d823a1df40ab88e106aa07bc16e84750eaa1ae42db84e50dc108d65ab8cf10d1647bc08d88f484470c344e3421f844a2d5a10dc62b192d019e00b821b1b5e086c17680670ad6087c72c8cf116ae07e420e83ab014e112408d81b125d20b6210fc21b05da019c2b588bb028233c45ab841d043d086e1768067002e053454b88bb05da019c21181cb029a18042e0821583f226ec08d820f25a219cc2ac41cb8282085496882350445019e10d84950436005c0338daf0a3a360a033c21b002e36bc10d8d8305da086c0e590d3103a1e142908cf116ae0894033452199e22d5c7f888f5023614142e781e11ab9072e10d84950a5e072a193cd711ada35e414ec6370fa1072e10d8017064e072c50c8a7b14de294c14e8a0483970c9c10d81cb0a3b115c72c41cb802e2ddc61281cb181d0c9e10d8d830436005c6d782ed0436148426a88bb21a6206c86b8327104a1d045ab8ff1044a161c6ea432787120dbc193851d1cd1148610d8cf0864f0ea42b3838905f60dbc73482e7062615c406a858f1aae1d6c69b421b8a420bb400b860104360c9c3c1820f0d6a28644dd8a048d6b473c8674521802e180460286b5173e26ec10785208d6b1804312c22d0a431e0c2a04327864e148208cc5670d9e06940d3816902310c9e176821b917618040b99247043505ce33a8325064e05cc92442bf857e3642290c0170b821e9430089bb08ae083c35a42ed8a420bb4300822d0f061ca431289648e53005c54b46258a420bb411686250e521fc2312c4230c491ca629086010f06434c40e87850e521504201893a8fe30bb42908601045a1ad2290d0390a4214d46c181d50fdf39ac6b247b39a52180c69647af87120e843408225061a354c69082c28a431cf4176838907422d5c11285212232014449a473d9b063fc40e99038892b399468642ed8e7a125429a8a9b05da14bc5d4473d892a14d439e87af1a16180c6838b45141615023d7c7af0f4e07e23d7c0170f4b473c50c477f99c218ac6a8473d8dee125400b852f0efe1c366128d0714de0a446944495892a1cf438687a5084618042b4849f08a6282c90847a58e7a1c343cac4230e511c3639e86010e1a1e5486787828f2b1704386c73d0f2a282c3864795802e2a5c0fc8541025e259239ece590efe1e92386c0170f29171e8ae8b56802b0054386840c8a03005c61286031855125628085c70c021e0c24a80170f5e2a4408d873d03f2433a3d7c5010b8e18043c18495002e433c3cacdcb0f2a18b45454795968a18b409781f9163d171e24a89c68a032d5c24ac501092a171a280c7950b8e140424aca1b092a420a2cfcce50c563592280c59f0a56131400b8a130a021e966ae8aff03aa29ba2cfc59f0efe1e065db86e38dc62a6a280c77f176e2ea42808bc68eff005c3bf45c78f0214d43d28a0b0f021e9400b852b142610742b48e591fe2005c356881d0eea44ec3d786290b8e476c61847af9aba076c57f47a58f5e1e063c087a48f631a243458c0a8f03282c3c047af99e2108c50d47a599e210fc50d479994e628541da8a2e8f2b13546784781802e1a9c72c8da70eff174431489bb18611d8e0e88cf0882715ac0a0821f084a104c1128348884332142104381a6561194161433f803a0864987422b8d0e1d8a10dc8bb0c0208b41c0413d827a08ac10d833e827b0ea45938345027a0df219fc3a900420df419f44d3864a134a3bcc3810bb219d492347638d121a2c606414d885205323aec12f238d088e11180d08b7316e497a475191ea33c23a4c6ad103a1e143ba85b922163a5c201820f1e9d1cf69038c308e6704bc719429d89be0a72146c28d1c011c4e18c868b235a158c57f811b11ea33a222bc68b0632115a37bc1d12479194e029805703650d76142835d04fd005e00b86530846189437b84230e25190e5bf8bc70c862e32312c22d0c491bde00b86530e66108c50d86012516271c3c186f7152105362b586011522162c09c814c8e6714ac32947299436271a393c783138d1c4e5e08a1b0e2318b458946bf861a0bea35aca7b0c561e0c51d4653802e194c86780170ca608a4359cb45239e199e53d862d13dd194e00b86010f06194c2c489c68ca7005c30087830ca617062e08b948ca7005c30087830a8244940958a3b0c5629ea10ec22f043a00ca312c6010b1517266c2862b19ed053630092ef0cfa22ec88586730cda199c0a645c18c56) (ReplayFast.packedGroup 6 0x19c345828d042a1aa440e87850c32439c2018acd146624ec650413b823a0a3448d811903e608b409d842d0836142c1a4428d851a019c34586a9103a1dd410a829b053a44a4151ca9b03a6281214ec7a70982291a14dc067023a085414681190a521a2c354881d0eea18ac14d9129023633bc569812314750a36033868b0d5220743ba8215171a202c8944215823a0bb410a802105220a3414e82a3190d0a36647828d16c90c061f487d1053a217431d863d037626ac4d386f0842b0bb408c821500ce1a2c354881d0eea0c043168b450cce498c58943018a52199c0f0920485db0474176829105b10bb610a82d98c5a2cca10ac6a7072208d408ecb57023a08943148ee121a620943a0881d235204640f991a719010476314811d09f60b6208ec215023a008489886291a060a746844215842a04745a0421580ce1a2c354881d0eea04743148b9b2252046c49088f519ad04762958119823230c408e821505da084610e89c6823b0464699811d02320854010806704561aa41768d0d103a1e141088a1a85db2d5c08c8d33023a046410a802100ce08ac3548d0d103a137c1768a7514da16bc3de8a2285db047408c821500420894033822b0d520bb4686881b0fa61df440e8785157621b40ab851b0d4e14f45818067064e029c02e846708ca05a43238445088e40c47e4905506023dea193cc7f0c5e315a176c81d0456327c6638ca7198216bc26f87bd1891085608c811d17820bb408c8bc1064e019c34586a9103a1dd4198820f042a1864393432782322f0408e82ed00ce08540e8822b0d5220743ba811917821a9c1c8811d225208d452242158232047410a85551782019c34586a9103a1dd45ae8d0524c629b210ac1191782047410a82ed9806473c50b421580ce0464357881d0eea2f0408e912902361d445224119823208545218daf043b186411687828233085408e811914222dbc8e78bfe823308541768119043a27d488189cc843b25d455541198d4e0e4408e8067064e19f430c82351e1214f42b381692092271c3c1841f08324bf4233910b043a42ac33986750a2a04642d290b8864f08546d742ed842a047460242358c32074411483ab14364b34922838104370b9412842158436085431586290c5a28e45288a0b13d9085610d8215046a074c5734235843608d48788619045a1e0c4e38291845a186444c8778846b086c869881d0eea08d49318ba8846b086c08e8cfa8437434c40e8785023a086c11a8a471b061864148423585da085411a897521a6206c3be8abb15790bb610a90d310361df455d821b00420ea4643823509be086c869881d0f0a019c74f82ed062e08b4937834285db08540108629064d0a4610890e6846b086c08e8e650c32189210dc21b09be08d414886130d1628148ed85b10e9229ba148c06714ee281418c8e9e846b086c3538391023a055c033823502d2412211ad0d3103a1dd493189750c3211142258a9b05da18bc5ae84491729086e10a811d148e434c40d877d02ae2e7c66e8d10842b2fac10a8ee10c3208b43c1821a842b019c08e86a7072208540b49049046a32645168457170908d60ab8a32842b18646548a330c5232741488b88823b047429a8215142e2fa40f08c1c842b08542118a1b0a6a04741d982350696074c31689e6846b08d411580670d52207408e82150846286c3ba856b0396161c89d862d1636457c58b43b38c5a2c6210acdaf023b183c08e86190846072c50d821507f22c2a08ec60f046a019c08e83b3236a08ac1d58c4508260f5c20e8c9487af15ac354862917120f5c65f43b39996047630782350456019c35483b3023a139c34f86b90b6615ac20444e78d72048208ec3b30c1e15ac11a822b0d4e0eac2738c4508260e4432286b500ce1aa4314881b023a16cc72c8b43088a412428990aa8d6b19142b580670d52206c3148e59023a0f5e2d983d68c8b191420e862919bd191603386a90ad619142d9840987ae39621d9c60f046a08ac03386a9104a1d0440e91a90eea1ad435c812117822d7419883b316a9048620481208d73107459c46b58c1e08d411580670d5220743ba83ab188a104c337cbc12252046c3a844138756104a307c60f0846286c29a866f0d6a18b45968a8503aa27a235ac6190a6a108c3cd858b041e26ec14dd1b1053519be29a89dc8c1f183c29a83b88b7715ac286930d176616ec09f866e8d3f019c354881b0c8a18a408ec9ab14d604745dd41cb845a072a322c6291a4d0f5e40e8775103644ec5a1411d937604740fc434b86962a8a121cacd03c22be209dc3a702760f5c28686750485183e3148d831996173e0e98b0282e718640b9459581d627fa0afc4a702bd0c46360859483c7038418841cb83c625140e5402f805e2cfa20cc5bb083113b62768c3a87d7141c1f545b985a2220a2c2c1c10b0916de073937c817706ec05d415f8376057a2cac6c7134102c604380b087f3126c1fc43d791320f5a2c3c53516d627d40f08b7087670ecc63f44e79316139a2aacc230c622c7211ac23510ce36ba11ac0210b2a15542c382348b2b39645e089190c1e16e22c3c60f10a626ea08ec0450efa0c644d6811c8aab00842aa86a70722052403386132016280c37b86a707220524794900a8ab324843148a028aab14d443383cd93ba18a41dcc3b9230e34544fb43b99592))))) (q (q (q (ReplayFast.packedGroup 6 0x17146ea43898c52026c5e08b75103a1dd41c4428b976a298457a828b18350e360178cf0871329ec581828b1861033e09580ce86231b34188438180c224320ecc13907d5007e00f81d886ff026c401433d81d24bda18bc197095d08ce0da864884474d541fe412f874a1fd2017c12f138e0eac0178423188a16ea017c9c71436271c09783ab04461a9c01786df0466019c357881d0f0a100c19e402f862e271c50d812f138e0eac03386af103a1e142b3809b0806109c00c86190bb20ef4017833c825f1e5404d80670a821704097896486c7034c1e4411d8ce60474968434581aa0d340988e690b1e0d52111c345044618641c1936105090d56895847706910d362b383a506fd0d262b3835509e90d1654b8067138e00844b882870d161aac40e91a914024c942e44343861a0ab219ec5411e1e1dfa097c12f0caa398c354409d813a06ba15fc49908d60352029c053057d088608d813a843b087460886931859087634a86971a5d04ee09d822082e7041c88b409b82e6026c2c4834882e708740b990fa85cb10e42368c3d2532068496d8846843b0874172432584ae0dc218bc42320250bde4dc88a1124a22fc4a4845b13210b966788173127a4c02108c425023d05ce0b982110b120082108c21116ad02a68408051040602a424b80c922c10b261c48a4c852f09f4228827a844b080c24b40998772026454481db044908b620e892c813705cc010809b071a0a5c11686190f064c0214bc1730042026c1c690fa851349fc14b423587520e047b540a5814a29ca112c63116a5087e48484c083e7111c0a9409b813624f40f9409b82e6026c1d384e683e7026c1d38b5682870f1c192413d81a60f2a052c63113e5026e04d8143027a4bfc2b680a4828707cc04d8031028608745ab421b9a2245646864143844a050a0f9c1f302e6008498040a5923602920f9c93d19e1054e142821b0501029642182888137026c29d82f7014a089444281f3046a0d0c02884670982026c29d80a5110a0bdc112834300f205cc297898b078e245404d853b014a05cc44282f7044a08d41a1805108ce07cc24d40c587ae27ba052c17309cd026e10f82f7068a0cf426982350686014403c809b014a0a141408307018a0942052c61b0c26180417b8343068a0cf42698235013601e433a924f02e614f40528eb90ae2054c0bf8a650a0a28d40ed89e082a70f1c1728914814b186c17b833d046a05cc33a924f014a008453e40a5867a0d1417b834300a2134c11a809b02a2186c0b986df0cea493c3098601062e0b94052836305920a1c1a683a0814b05cc17b8345067a08d426983430136186c3408671014a054a1a6cc2f2506207440d91a90efa0e5c1a98bdc82a71b7c0a942e58dbe0d345868a870a424a0c40e87851f960b941b1845685cb35040f08cac813701e433a924f02e613a4142828105ca09442838079050a0a0417281730cea493c335853d09961b1418a809b1671141e9968aa108a513a60b9861b05fe180429e8eb90ae213a40bf850514e218c44f84505889e278a274c3c7146e245217bc1730a720bdc11284e78042339a17bc681067a19c41a285090a7214d40b982f6898328ec3178a6e89372c3422bc62f17f233dc1db8c58864b2a1c2f0909c818b354c1928225018a0a941644443a4321774141442d8bc242ea20dd24d1a91105e0e2905c882b19d43358178870b186c1c24409888e111414143b39b0e154a1d0ccf50c5e35da1c4cf9702de41220b9c173043f08b410f417387660e241d081730812298c13e44139a361b9c64485731a711026228840882e70e24432889102e62d5a204c38910ca248c448817307420ecc142827b0c26119499843d78c6229ba1d9c38910ca22440b985ec875f0b7c16b908c875305c40b78fea872b22d4969438182d63dea16dcc811af229bc61282db1a510df62b4849c86970d2c2f385e921590d2e83985e520f90d2649e8b56868724d41a242ed8dba1e8214dc29b05d90c9e6b581d516110c0652a8d2503aa2ba2176cd231ad215f41ca429b9a32110c1ca4291a15a41f42f490bc851b1f6c4e3423b8a0e19e211ac23b068908ce35d856118dd088676b849b085215a4971908100a6002c11080a9019203c47419110842b107408f41f3846622641d38e4f067a1054213837c827710a408f412183a6090a08ec13f02720ef208cc0b908a23c22010c021186204640108beb1432074c55541198042481c0108119052236ba08cc021240e1a9c1c882351b5e0086010813b023a173c53d402182760474033868b0d5220743fb811903e608540108121051a34342cd819700ce1a2c354881b0efa435c40e87852352143c6bd8c8b1b0a0c741d7858d07d21f441a985750c7e04044678584851b29ec0f08d64842b0474033868b0d5220743ba8119178214ac686926314f507ce10a8225023207cc09d811d00ce1a2c35488250e8220748d491a7191508563538391046a019c345811d0d5220743ba866e82770474665412180ce13a40e58529024229b40f08d5a8243048420189450282072c1d48b390856105c1a4820f0baa16bc37c411d8d16019c14680210d52206c41290d70e82047409d862d0602483a09dc2d9023b047414680670d161aa440e87850276085414d86192182439c33a84030b22046c2828a4703a62b7a14dc13b023a) (q (ReplayFast.packedGroup 6 0x178400b897f216a4124074816b1ccd011683e900d217a41a485890a521160d2c02283f103e901be05280090706027c0a78069078604c403d80d500460c341c28a2100ee09dc17c807b01aa1284098806d068e1ddc7038ff71e32401c805800300de07bc06f81730bc61a8480791f320063fec09b882f06d22d9c2c1900882e73fdc22390012006174c2f48d6e804712841c1859b070a0bec0118077802e0a744bf402387060f3c3bb8ff71ffa401c16880eb00460a9c17e87710e2e4dba011c3831ffa401c0758ff707860f3c1a39211000605cc13e817718c607b47fd802300ee0c7a0b9c2d1068e09c47fa85b91d8102960348383029e027c00486dd079e0dbc1f180a50b7a0dc469f817d243200b40b240a580f21b741c183e306e20594016823708a209f2034c383029e027c004838502e60eb41e1813103820c341ea806908ae159c73484af0ae2242453e8017089e0292034c009013e053c0b981c1073212841ea830d078604c41c1859b070a01a400b85bd1ec6401c805826b1fea0e3423d895280d312843bb8e071fee3d8c803806f03b24c740d580690d4205e20ecce071a7e0db40b287ed1fe6403c7fa8081036a3fec01d82d727250706004809f029e05cc1e181310706166c22d82fb0ab23d8c8038ffd01c63fdc2049001200600f47e184a5201a388c9a9847d200905ce1c186dd079e0dbc1b883e31a7e05cc0e085bd02fb0d1c7fb8fff1fe605f47fd41c18dba0e0c1f19219005a0ca41bc41738dba0e0c1f1850706e1053e04f80090b360e0c123824f029e05248b98311032e1afc22b82fb0ace0dbc21384f904ba12bc1b2836b0692495488d86791cee36a41188e34829f092c12383830b360f3c0b9807b04ba0bec09880d50942053c14e81779ffa401c075936f0f8a1dbc1828e55054e176c7fd40698eee29e45248a2714e2281c52a84df063601a419041738496053c09883831c2e093c2cd8385079e0d1c0bb801702e6097c8058f97209242d448480fd01ca399a0b9c59b079e0bec14e900b1ec63ff40b9900682ef385c4848a7c82e709642228ff52002400c01d8089094a388c383847d0ede401472b93532019053e36e838307c62d5a04fc53500130e1429e800900f20e141c1809f24ee093c1578173042a070204fc67f00120e141c1823b0382027c12e91bd07b60dc204fc38300120e1403d823b0382053c09c817708a209f41ef91bd263a0f0c06a83cf013e0a9c10c8401089a4b3c32381d9097a11bc895842d002e41ec85c90952092416485a83af0701027e0a78177070600241c2823b0cfe01bc228827d041e07048de811b052e1a0c04f83830b260ccc00b86ab059242e20a7c38300120e1411d84510382053c1a08593057e005c14d90b882ef0e0c004838500f608ec0e0867f00f2091c125825701a205dc1b2836b1c2e035433c85c3027200cc22683fd07920e1411d83830c8e130c2c9809f813e2ce211dc383042b15a408b830d04d212120e0c67f00f2006c123806f0765006e223800a80130e0c00486a1049e116c30983eb061a0a0411b801b082a445a004c5ed070a14f41c2838300120a0c300827b041e05dc33f806f0382046c8de823b074a15ac10a8341013e2b6c8ca8b38842b0d1c2c9821521262cc435582c9a29a223a11dd1bd068e053c1a085930536424a0e0c117262d01be334842a80130e1429e81771c2e0dac1b28247070a0e0c1e7867f001208ec0cb83a5027e04e4019850b07fa0cbc1428453084e4b6c8ca8bdb034210b40e08017059201ba197d27f04b24cc211dc00902ee0dac1b2823a842b164c2098f9b14f9045e3628de6801305dc1c1867f1c2e0dac1b28385121208541d2856b035a4ba498b832f25a20a1408b85a914fa164c00b8008842b0e0c48483cf09ea085426044f5a2aa13d2216c6470b26104c216423b8cfe08ea0bbc38302ed12161c684848a0f09ec0b2802d003608da282d073096241e2037cf9521423e6c037423b8b8608ea27ac593121229347ca905d0fae4022274c3ab13090dce3d58372867f1b741d1830d12e20f8c176833f259d139e30c86dd09ae0bec55987eb06160d1226bc619070a2e4c269c4d5083e47fc879406f807a01ba16cc2d9199512be8b891bd035905ce350817288ef1074224929b098a11da24dc51f06cd10e6127809b087236f465e8280884b153427643b3888e136215fcd6714fe07545824297857e19fc1bf829685cb0c3419942bf827e1094968409f883a14ac27582e5048e0dc41e181dd0766068404f82be88af0bec18584570731084609f8210885719cc33b85ca85cb047c275842b02720b9401944398656041c21c42f585ea1a3a23bc45516790d062ae8340844b15a4112837c88b7184c4da434189d60eca191c323166e0d0222bc58f026239a221cc24f237d109e02b823682e705cc8df441798f20c521e4c3a305864b3c0bb4219848e086413e437387920dca162c08b05890fae0168329048e445a1ebd2f3256d0ef62b680a321d10ee636f90e286ab0c4c01042278432089c32684008627026c035c06706aa0e245ae86af103a23d408d8629014e2f0403585fc813f01ec04f41c18382105c80a41c1837a070482340f98cca447a04fc09f0626135c07c43a9820e495a1d3c2390bf10d562e28cf0869b0d541a64397a24228121c4c0670712) (ReplayFast.packedGroup 6 0x129c06b80590f86122c263405980da02c483b80c31d323a6c9059197132a1f1c0b882811fee041c8de850f0d46147c62181cf20e20fb402c850b0866053a006d07d001a41b40798f8500ca02c483b80a10f1e1f0c3df9197022e1f944ca864102be1f1c0b8850f03fd045e9059197143a31cc4ca850f204e05c40ff40a180fe02c419e9076801b01fc03280b1014241da000d07300ca41e4058907701de41b40009075010a003483e80a185aa0cf2006d07501da3e14058907720f2028400690708143129c01e9284801b41d40dd80ef20da03b47c280b120ee0324063800d20d60b3c95780a0801b015483a80ef01da3e140589077001a0a5c15d85d7022d0a5e7c2937720bd003605890770192031c37f9193255e475a000c0ef20da02c483b84a701ae000437f870923261c5c00684c70b2a0fb423d89d120f90006077906d016241dc253800126dd058690a9070801b02c483b80ef20da165483e80ed1f0a1d942f18650800303b47c28065016241dc25380d70f861efc9058161017600043e7800d0f8e415c21a850f1a7d0586077906d01920b54167907d20d605842398031217d05860768f85016241dc2488160841720ac4ca4187857644120b0c08920e1000602f87c30f7e465c05d800100e103d67fb818720e902c607880f51fa23e1405881611329061e0cb819b20ae042477a416181e23f440c381611fed061e380923525e105ce0dd81b720f2409c2918da282c341cc37f91ab0162058483e81730956141483a85a31b46143c291902715963c7c82b41738dfe464c0b9850f1b4641e403d91bd204d05ce21a892f0d6e0fb48389075091a2742058c0f51f0a017c0788fd1006e01fc07b906d01863a6474d87c702e20a047fb91bd020e143c29190730a0a41e40dd81870dfe465c8c985b7016224bc21a906f20d641c41f6849b04160164019416181ea3e140788fd1006e035c0b0907902e601c4146c7c702e2148c0ff4173a0e612cc0b0907901ee41b416a80f51f0a017c0788fd100fe035c37f81730e9e06d482b416182c241c407b906d01ea3e1402f80f11fa212d40dd8e0d232e2ff20b9c701246a1bfc0b0907101ee41b416a80f51f0a017c0788fd1006e01fc06b81730e9e06dc813810f051a120c83a854f22e10a369bf809482e712cc8394161a0e612cc07b906d05aa03d47c2805f01e23f4401b807f01ae05840b98e0d232e4aa439187c703ff46f47fb4173837606d40db907920ae486c813416182c206ec0db90790a46409a0b0d073096603dc83682d501ea3e1402f80f11fa200dc03f80d701863a6474d8e0d24be1d3c8cb92350ece4aa439187c7050205cc7fb851f0a4a058482f850b03fe0f1419c8d4285033e143e3817105fe3fda0edca4103b6274a138ce1d1c361b3a132c6db0c2a1faa0d8c1b1050e31920e8c017089d04860908dcc831319b435d86c103a208a486086470a1a09940278189059609dc13a80b884cb0d0c619424ba2ca092c2468a1a8497107c94d41dd83ba2962121c0e1103108fe49083550eed08ee5438355161908c62bc87bb0d1d08be2a787e68433142c6a142158e222f0200ec01d215107f6353801706260e42009c4b30bde4ea47138013000a4cec21b406b986e01ac61241f58e8a466c3a391c502022b2c0c2850f03db14fc2c941d9827e03420e0c20f0fe506ae3488351106644ba0bec0fd1dc905e603280850956484a0bbc2d11d8105ce07382b3047e074c17e414f8646350a098c1b3035e042465e4121848607540908cb880ef01dc2108d2a822f07f404d823681f315e426f868f0da620c43c284308163037431140a5894611f43c9409f81d645a440b82a708f6012a03dd1ab232614542588a0d1dd101de210841a80df275452740699f02174c7c740538976193a022c32b223900261c18009008a186403486dd0a6a01dc037801700a601ec13482fb029216f44bf407b936200ba029c38320f619f41a3828305023e5c15b90890c3e467437f8c271fba2b74870805280ef0e0c35f8a0b067d01be1c184e680d301a430c83830b8a0f3c1a384fb0846219c50d864700f601dc00b806f20f6428c85e90890c3e1d54904919d0dde1dac37f809f04d2425472b844d2169027e1418f97007a309c2078fdd08f6014a03dd2d70a3901160048383048e093c022825d04ca095c03c89b1005e01ec03482fb067e135a03dc9b1005e1f641c185350846034408b800b07ba10b408483fe808b00243ec867d0706011430c847500f60524188853d0dba115c17690df069901ee1c1861908ea091c2e283cf09f6108c2218077002e01bc7cb90892146094c01e909501c601cc38087070dde1dbc207840d188e11ec1f680b11fb901de3ec8ce680df00bc214858a808b092c00487d90706186423a804500de005c805853d0dba01dc3f58ab3068901de1c187d90c32005c29e824b1392134c017825318c637ac43f406f8706139c034c7d90a79011600483830c3211d41238423008a008c117800b0d8a1b341464045884614d408f824f0fb20e0c21640239dae00ba004c38300121b7404f814f0046052418884570ace12bc1a49255065603e41bb40238706053c04f80090b360e141e7834700d201ec05283c302620354011830d04d209dc1ea806f08ae159c73484af035a111c09b84bd225645bc2f880fb008a))) (q (ReplayFast.packedGroup 6 0x28483880b120ee03a40f38747232e4cd47c2805720e61144813806507de129408080148163025c7e881a7030d028604b8fd1034e010c0a380a1012e3f440d09057036a010c2cd800d032e41dc07481e701761d1a02cc47b0922016426340978086065c2cd80b120e2037c7c2809720ee03640068995022e1c1428b9078812f025c82b81a3030f010c0a3ce991d36169a04bc0df1f0a010c2cd800d012e2bba06fc187016302c406f80d9046641da058c1970086166c0a3902703c6113483b9073094a02c20f1c1970b3600347c280970f3d051e02181970b360034083929120f2015c7c281bb0415025e3a391971329015e29a80d68087003404b81e320e2015c0fb8197028e11ec2478fd100860906119814d932a03645524147812e0a0402bc1e320e2025c0a690750482041c06b8f85089641ec146814700a2015c1228fd0851b078c838814d0482035c7c2803d20ea00340cb828d1fa2265406c848315490a361208107029a026c92a4241a04e090483a4245a0be174c742424183c641c404b800d089a3e1483984ab0b56025c839850f0a2a4b6c83c41f58e9e079616680d483c710fc04b411781d2003401b89950e021c1491a86f3012a3714577847b022d057e074800d07ad035e083804d01ad053e7c2800d0fd1025e83b814d001a0004074814f20e2025c7c2804d08a241cc83d809b07de22ec0a48cbd02be065c083905713ca409c0f1907903ea07941e782410a1e14f43538245026e41bc94e817e84831ce4621401581d200343cf80b10e963f4438b8015098d078e074859d00f61d0c3cf409783ee00340a79071266a1c2438b87050de61bfc05791ab01d2053408d8197100a3f440d09057036a079c2ce9079012e46f48138acb20a6291c4a58ec2829f07dc0f1814f204d078e83984471f0a03a400681e30a1e145483c88c30b2614fc0db8197029a003439d86f320a61bac82b83cf021244fc6a192cb02fe41ba0fbc06d029b090483b84fb001a142c28490710a720a3423d81f71f0a1144839907b029a0a7c14c81ea853f0fbc3d4920b0dde1f0c793905f04d241b407587b885330a5c537414d829a286c8f542978c0629fa0fbc00d007a07dc99a428d8a1641c4120907709f6003483983ef052e0a647c2803d051a4cd214cc00d0a7228f4228806720f50a5e285848720e10a3673a870084830904295828d25b62f6a120c24105030004140428d801a164c5269078850312dc26d424188f613ec226850b1f0a41c4070803d001a01c40fbd0730e021bbc0fb4233889a3e120f8c0670c11066e83986b7087641d437a834a830f111c838414f813603d60838218815b037c5ce8094801b00347c280f5204e05ac7fb8447009a1134839907120ee0fbc252809b01d2057c82b8101030e3f440cd84890162209c0a78233015a167438a8bd520da1c5c8e1418781ea409c0b58ff7001a3e14026844720e2113483b907307de026c074815f20ae04040408451094a06dc0308015030e02b60068f85088e41c4226907720e60fbc074845120f61294134905f1e4e1e8c3e184c8802b41ec000847b015a0a9c12082691ba2005482f906b080a101c0f8874c848341b413e809f0576146200ac2691ba2417c83580490ba607c400a4187810241b413e809f05a60b3c837818720d5057e08481450296065c0d084fb1fa2053e24487b481eb03d40068f85029e113483b414f9a7e143c223921b20e641c483c8241188503d60068f8520ae03d47fb819901fe111c838815f00521134228907720f641cc07483ef050241e40a781fe850341cc03284a50002202400b8245026e11c48378b4720d50916839907d069609146d041ff82be41cc032844d20ee129407484510136044c014802d088e41c482b8ff701fe06640da80811d323a6c83c859d01623f440ff906f02d20db41b38009050241b413e809f059e0b54835907d0576177a140c00108a241ec04d844720e23fdc134905f0ba60a045f88f1113622482140c45125a22d3c2f986c50ace132c29e41ff81023c5c5a3906d20d60b8c0b0c2b9053d057e2239071252241e4226907720e605940a7c0e90a1e310c90587c30f2103d60068f85020e026c65e852b02c901b604d8148801b01b4006850520e605c47fb87c7020e03840b2850f01360864838803d181224ba076c47b0719035e04d814a8177465c95c40b1891249ac41340a1888e3e1204bc09720e50166251907480030004058907701ae41cc0508fd100b241c424480430f721f0c3e0920b1e8e48d462180ed0a1e14fc2cc4059888e028483980011fa23e1401b80b120ee129406b8059012e003438787470f6e1f0c05d907101ea131c577847b0902045e82b8e1320e903d605890770b36487429f848b01db035c22e8095114e03d205dc4a509121322050c00101da3e1400692b9016241dc000907301da3e1404b84a501ae032438487170531025e287852303c6409a006c28d1f09000600080b120ee167483c4001a0f241cc0008fd100fe01940589077094e035c064800d01761efc263847b090212240b09074801b00340589077094e02847c280f320da0b3c83581170f861f049058f47246a025c83a83f309021adc3ac84630a2a415c29f9171204d025e0589077029e025c54c905e829f11ec24489d107ee41c208bc0b126de41da050c0b120ee) (q (ReplayFast.packedGroup 6 0xa40a2418784da0c920a2c033162a05120c2c23f0307381c70486ce82f707541fa8cfe8117283c0458aa702562a320bcc32118f5057e21280a88247019c08d814f0136011c091815f160905ce28081570f65057e19988f50741053e14c8a76829b076c5154147971631ea09ac09b026104ce04d8390824b1cac37241178d12463204ec3ab013904060de905281ff08ac10e40e580ba2f1206fc5490cae49ea06cc03b047a05da063c0170d5d00be1148a0b005d02ee36386c5082d02d60678cfe81632ca43bd8c6b144e055c5ef40af8c320fe2052c0a50a7229fa056cccd005d02966c180a5144a14ac529868900ce072c50288070a2202ae107811b004502966c18a2513be02ac2958a530d12108c03386a9103a1f744d28a5d023e046c22c80a4815714d453240a58136281204bc4eb0aa6047c8f29178811704940918b6c80bb2f0402e8b9f01162ec45e38685123201641cb8a9a8117396404b808b005d025e04b8bb700b21b8a04bcbc100ba2dfc03386af103a016454d87110f0a46a42af8e590d7614fc33e8b9f11b223742cd88e9171a2f1c3218dab076218ec31e862103ae07241cd857b24cd022e1148b0a80bb170472c805901161e045e085690cfe1aec38888e900b9022e3c085292516019c045873f0d51022e5d8813b023610a454d8569084a4204047819f02f62dfa038c68900ce1f2c8c684c508aa444202ec2a3171901665e08e5904961c4202bc051021206840a2404b8ada0eac05381b100b9011e9a78bc48087038c14a803b07f500fe000886b0521003606382e926890006839800d000241c2006c03f20ea0fcc025804720ee167407484ad001a11f402184c71f0a1f0c02b920b039d000602380971fa2012c83b859d01d206ec0068001088e053c3a387c300b2079a023c04b037600fc83a80151fee003421f9071008e022c2268f8520e60384038919702f1022e045823280af143c0258571002a015c28a80ac811702d400a8ff7087e41c4023803f20ea012c256800d00e21bfc8398bf500f6409c225808b20f641b445d80b30695022e00082d3059e0b54837906b20fa022c1c94059832e0164614404b809641e2050c7870b6e1d9a04bc015014a3fda025d073007e41d400a8ff7012e0284025850f0a461adc0579026814300547fb809720e2011c01f907520e60fcc255800d0b36168c29d907701d211f402184c71f0a1f0c228920b0f4641ec0f582970815025e01f907520e60fcc2558065002a3fdc0068001087e111c22290771f0a41ec074803900e222ec0a786ff232610dc1a5813720de06e49bd847120d5012e01f907520e612ac0328085001a0004838804b097211342258f8520f603845fa92a111760d2c37f817303e9012e838803f20ea41cc006907701d211f402584511f0a4cd438487170f71012e838803f20ea41dc23e80e920e641ec3dc87c30f82482c7a381eb08be0d2c29f921e807f012c7e880151fee067401f80a120e2011c006809708f60902025d0730156415c0da80810162012c247907708f6023400081e5094a01940748816815702ac058804b091e41dc25280e90926023400680011d323a6c06a82cd0176069436785a50bd6143c2919027036e1eb205dc0b10002023405580d5059a153c025848f20ee1294074800d0d36409c0db875f0f5902ae025848f20ee028483884a501d211ec00a8ff7001a41e405581bb0b3a079c26381990f86415c9058057188502c6025848f20ee1294074847b002a3fdc00684bd08d641e405581bb0b3a079c263819703321efc82b807b031e409a025c00d012e41dc074804b097a02c2025c09720ee028483880151fee02ec025850f0a4641cc81384a5125e02be87c8bf2809741cc05d8015015e3e145f8804b01b216842f9854f249503660578f8500962fc405d80150bd617cc2b08f22815f025c83b84a5014241c41f78065017615c407480151fee011c22a800d266a2fd437f9193015e310c34980d90b3617ac82b808101fe06d40cc8133030a060c31c90c709c60c6c2da881281b3003404b9077094a019405d808d002a3fdc00080d5059a036482b854f1e45036604081b50332090a05dc09720ee03a400680b1a0f206ec2ce80ab03ce065c5f88f8502be1e42055d0730e8602ac00680a120e21d1c8cb93351f0a482c83c80151886015c03d80ad83fe409a055c50f014241c48c98c4320e5028600a8ff701423f4421f80a5833a00fa050c3f7002a3fdc00680010142124402a80ab032e111c7c28039087e41dc07280710e021bb4052842f09f604d407e80ff204e34fc82b40a5888a00042488de3259a003c05280550002124405584bd252647f2052c491242900fe0568f8520ee00547fb803f001a0292056c44720ee41c400a8ff7007e41cc252848901590296245814c814341cc02a8491000230a46f183f70a1e00547fb800d088e10fc222852b1f0a41dc83d842f0072039425292cd00e2053c00786ff0f8603ec8c980a10336409c29192928143003472090f7094a2b2c774905720f24b241174097846612dc00a8ff70002038404b87050de602840cb819d1fa2256c05540a1896e000426d800d0b36168c0f381bb20f1025e00a87231fed015e28785151a7e409a021d33525e6029200ac0430a6a01b4021859b001a065c04b8fd100a2068482b8081036a) (ReplayFast.packedGroup 6 0x19fc340829c802b003433e867b0cfe1a04087825b04ce09cc0628015005a05240608df91bfa363c01d80e102de01cc10d86ff016e467470582dd130e3842016c10f04e6031400a825b001a00b40b08d3f02a90586087827304b600b40628015001a4af407681559b26367c33e865f0cb619ec6d985fb0bd205cc6be402d821e031400686c90d9605bc0b8802d035a34fc6f9402d821e03140b780e1032e09cc00a826704b6003433d867f0d0245cc0768e250a7a00ec5e1859b0e021c1491a86f3005a04240d082191b9e119c71e85d3104e3a14723919f1c8500b671480e1032e1b2432d86630d9619ec33f868124ae06bc710802d036a07a41e78133068e0dec40082e702c238b2076c6c90d9619fc3408d3f0751005600686c90d961b0c33f86811b8600540b88e4d04e234fc0aa40c584e6099c33d800d14fe03146e1818501c24ae42cd87090e2e03b41c684d5099e3d32062c67b14fe19f400b87fd061a03120aac10702a9010633e867b14fe4ae400b86ff0e0a01040b486f3032e38d4375835500f60f3c3cc914b14e5043e33d8f07001a043c11e805304ba000410e82011af908760068f07021e08f433e801702d2087211ec67d0cf6053a087c67b1e0e003411e8053021d08f632f865b04ba17ea029c6c90d961b0c6d4805302e246f40c142018bd23be20c2c67b0cfe14f207bc6c90d961b0c3408dc302e205bc13880f51c9903ce209835500ed03be94481d680a7014c71a401582de09cc6e1400d81e6003412d825f002a0c2c0778da904a639dc01d85e30a1e197c77c919906ae498478040f3802a197c0f340ef802a197c12e8277245902ce36486cb0d8605c40b7818305fe38d2020c6c90cfa1b2c361867b0cfe1a040a48184801b0054309820126ca00542f1850f0cbe02cc006831501e603bc916825b04a63c046d48de11cee3be40208356801b197c32d80d3001902ce9b2865f0cb603dc05992c706290806100823d060e0f2a11ec23d04021ff211ec2011de619ec0108a86843719f433d867f0d0239340608df2840331b400a40278c8e080200ac01504ee09d4135850f1cee36a401d844b088a3be478084f31ded005633e867b004e0b9401380150cf6191c10d42018bc23c2a00ac67b0a5e009c11e823f002a3702029c16f1b51005633e867b0d0219fc36581230d861b240c19173060e0c3c0138d7d1df217a42f280151e1611fc12e805314b2080211fc67b004e35f412d86471d4508f633e867b004e0cca10dc5e11eb5009e33e868100ce191c7ad821b056e0b8c746823d047e0d541a38f070c5e18a45e0821304b60e0c1398eb11b860b7c7608755246a0f846f782b9004d08fe6b886371af108f633e8d6d0c5235ea10dc67f00ce191c7ad821b00ce3b2c31086811782473c53d42338ac2029c2368411093902ae91c80ab1d55037606e82b305f908ae5db882918f5088604d86a701ca360c8e78494843b05cc71a420b8ace00620c8c56509aa06420afc09b00b9000e7f78427000502b635386b301c9008e0568569004610a40af41e78c2648b2096c7b100ba49cc8c44115874a04541f2812d073106ee64088d716e628a45d34147828e2eda0c4d16307d212d41da83190e821cd437d83d30662442407381bb03cd02862b281891dd901f603e80a0813f01f404f420780fa1b420c0c07d030107fe03e92a883ef01f419e41f580fa20d20f5c07d1695079e03e8d7e83cb01f46ec41e380fa374a0edc07d102d075e03e8720839f01f48b441cb8c1a46ea0e4c13d0b2d06f6399893e8117022c30e41b195e206968d68cfc834718a46a8419f8d5620743ba81a3066e08840cf41a38d5620743ba8b8b156e46b462e419f80ce1aac40e8775171631d43158c50833b18c45d7408b862e022c0ce8ae307ea275a0ceca3f18022b5c0bd8cf882ab495c0a4412f8ec20cec407410f80ce29fa06ac10f1dba055203cc06721f5006e03c801a81831ddc00b823e81531b6c6ba409789720352041c4290b16442c1fc8419012e02a203ec08300fa1abc033807c8107247c04d881d23523f3402e807c80ff0ddc178837480fb01f449c887103a622744e0807d00fe020a042c12b19fd020e49c899903c221c2040c5330b2d01fe04083ab1b72021403f80830d7603040ce8ddb025e37a20cec0c10e4a1aec053819d259e0a9402780d31e45067606091d9010a020c7178ec50f1a140c764408180fa026c36c85370a62067404088cc833b2374438812b0346247a040c081010624ac42d894f1162242c7e682070f12084c3ab8957157627f4478407d80fa14ec4e0412fa2ee454203ec12f00fa270404d819f034a06c40de85390a6606720dec7e30e6e3f3429c890a836314e446641a5810202140418c5309fa1f84201871f034a2f0431488e511aa189c30589aa834b02140408c530fc61cdc3ef87cd245e3f34428419f833e14cc4b541a399623f320cfc86311a6067c29c8950833f387c489419d8102021462990c9129d04be03e899b130614cc4b784e30102021404d854b176e1f8c39b8fcd18f501f64e086db0cf61aec03e89c31332247c0ce8901013604bc4b0852d001104be040807f11ba3f34097878b18ce22720cec08101060c741db839f0e6e20dc3cb853312f5066e04d8b7a831f28141908a2482f305e45db414586124a3416540298056)))) (q (q (ReplayFast.packedGroup 6 0x14c7758e8d1d9600ec16787ff2685010e0208263004e003400a80070cfa19ec021846506ba0d8402d8067029e02dc0468cd107a239ea05bc00d013b05bc718408d8cfa19ec2e88d7680b70034009934700be3bac7468f1b1c9a00ec16981c303d63d6c7a08f45094607d2021c04104c6003400386cb004e0b0c02980430029014e33d806716c5010e0068eeb1d1a016c3238f5a80830034013801500264d1c1428601001a3b4473b8041056a2f0c384871700760034768867d12d202fc16a82d3099243746ac40419cee00347688bc30e121c5c01d867d0cf61a040728d77042625a405f862f0991009e003825504b23c1c033867b004d005600a82551b51005600380531b86019c33d867d001a36940098dbb1aee26f4340804701d61b2c1428d9b002a1f5410982cb0586448c2328db706ba0d842518dad1b260b4c0e181ce800f001c0468613001a004c0218041000e178c3658f4d1e72114c78382550139016e01d82d5056a25a2021c00d002602dc9a382490082001c2f1867d0d02184c7a68f3908a6129402d8c151d1a00ec1df86ff0e02464c3748f371e8a448c2ee8ecb0222010c3148216816f001c046409d85963a34891803b077e3d1462d91d68083001c00686131dd5001e020800d000e09547684041801a001c6d280131dc618042f18e7326ee1c1c142870b0139001e02085e3002602dc12a809d001a4d1c2f187f90e3a464c38480731786001c04b87651d0102de2f1804100263c0405b87f90e3a464c3848ef926e6001c3b240b78bc607c204ec6090c0a1a040fe40979d0e09547804041849e19ec34080131b76039407585e3047219f40209287012e18146128d790ea61ab43b5881b104a435c3be8189244a0b4c181409786261ff46d44041801a19f4365867b0d0218246bb87f9232636a412a8d9b002a1f541658db322463cdc6db40159b36174c6d84013802619ec33e80788027004c0068041087e112c00a8f2b1b863bac79c83bf0dfe464c04b850f1e9224bc2f184b109663d544888f5a812f112c6e18013087e00540068eeb077e1bfc8c980410cf619fc04b85a30a79025e2258f39087e3cac1f78f55096210dc21a85e30a2a393404b84bb1029025e70b802c808301042258dc2811b370c029c2631b51010602085e3001a197c32d8097087e112c2fd8f391e563bac1f780e317861bfc38391930ede10dc79b84b11e8a3d540468052812f004c2258e8c808301043238013089600346e18eeb1d1a3c6c7aa8f5b01c600ec16981c7096a07d2049cdb11b66366c0c68d9e80f7003476c8edd1ce6063474a40418026003436486cb0cf619fc34086610972010406180cb25f60b14066819104160e3417b4041801a112c7758dc300263a340718041002a01cc383876f04fe014e0068eeb1e360f441698f4301ba3b2c6f782eb01e2025a00ac0151b6201246cd40418882004c7468f1b1e72370c01d800d1dd60b4c364867d0d961b0c33f81b9008212ac7a2912307ee12346f7835902b609c2020cdc3001a3bac07180f703fd004e21f8012805b3a8c8ab401380261804016865f0cb648fc0168013016e19ec33f868104aa014c00b8d7d01821d840a481070081014e016867b002619f412a8053016e083c006867f0ffa02741e78d7d01821d840978107054e364c718807b1c79014e0168013016e1804107865f0cb619ec33f868102a2014c6d98d8f04aa05242fd80931b3d02de300867d0cf602dc091405382a2180433e865f0cb619ec02980c51c1e48fc09140c59e421804107865f0cb619ec33f868104aa05242fd8ea10127010404e85e91af9014e300820f0cfa19ec33f80530ffa02dc12a8123013a35f4060812f054e024a060ce110bd237f204ec6810cfa19ec0238123185e460a049c3cf001a19ec6be807b1dba17a474a407b81c62ff4383876f0609014e33d801702de29fa020c01711761804364867d0cbe196c331867b0cfe09543b0812f0bf60dec084809d1afa3a8c25d81be802700b400686c90d961b0c02080531dd63cac79c803d07de01ec13880131c9a09540498701077d024e0068eeb01c63ce432f865b0bf63ac47e18f5b01263b2c4008e05068e03ec0b1409389760f0203dc00d1dd6038c33e867f0d02095409781491d621d841538197077e03ec3808e05246a3b2c04982bb1bdd004e79c80b700260954758401382da003477580e3258a1bfc03d8f55235603f40098bd31eb6244478d40b78cbe196c91f405384de00b2020c02d04de370a016c02d087e3bda016c02d001a3b446d48f0b00823c1c5fe86ff2326473477c40419b5200b412c8001001a3b440718f0b1f863be2016c00d005a112c141402d89760964179802d008202dc3254041914614bc6d48f071df2014c020402d85e607ec12c800d005a03041778ed11b52378475d82ab059e224a060c00d0d962f9c163402d805a094405bc5e3001a3b446d48ef91dfa00f459d402d88061b2424e867d0cf6093c7838de11dfa120c6764015807a00ec73f400d802a00b4300800d0cf609d4309825f04ee09ac0008da91cee03840f7803b17861bfc8ce80b700a629fa05bcda9032e003417c86c90d961b0c59880c1030603b405b40c1832e003417c86c90d96046c0d68d3f016f38d47fc819523c500b633f86810292005436486cb0d8600b413a8182805b) (q (ReplayFast.packedGroup 6 0x346aa80c71036435c6ab8013002a1a340d18d4d0396351a009c0230b360a6c003800d1aaa005c6ab8f3103a20b8400982a7018e208c396881d2352026c5d88c7715e2262418d9145252e0eec8f08ad1033203a4270839c802b008c2cd829a802700b404d8035002a004a01ad1dd178100b604d802d169a001c0068d55018e20748d48d57002e18c46388aed0636451494b819905620e72016c19d161d009e006815f1aa9008e0068d55013601742958012802b00346aa8d570d0a001c00b809b033e083c011838c802700340d88d54801b0e14003c007001a35541c48d46801b001c6aa800d182e2bc403380ab0349003604d8bb0800f14e429d85330b26026c0458149071e0a6c804400580260034002800704da0052003c007000a472c364867d0d961b0c33d867f1e0e048c06b8182802b00142238007004e00547ad4027800e00148e584470cfa19ec33f812304c2035c0168df908f2383a00ac0051e723cac7468261031a3ac2006c007000a19f433d80132396113422380150b3614bc01a814f006e009c006867d0cf638c476e81730bca35f2013c037000a009c71a8e3f1c8e09841ad8e28804f19ec33e814f024605cc0138d7d0bca3c8201ac007001a3d6c7268eeb1e9a3ce403081b705aa165407584a50e2e075a00ac013000a1134223867b0cfe14f428780072396003400286c90cfa1b2c33d867f0d0200540918037006a3c947078ed91c7a3c84252814905aa01840db809f026100de0038005001a3bbc7a88e511e163cf407584a5036e09848db8eb4806b001400680351da20984136807a806b19ec33e814f02460b5407380271c7e179410381cd1ac1009e03082d5000a1b24365867f0d02039c0db82071e663844254809f026a052200ac007001a3d6c7268eeb1e9a3ce479582d5095201840758c43036e03ba003c005000e098413c865f0cb62f5a003c005001a19ec33f8ed1000e11342238f011df23bdc075853d0a1e310c90587c3090e1ee2009c4510009001e002800708a23c1a003c00d1da2001c780859b000a19f433d84471df23bdc1ad800104ae39dc2e980671aed001e2268005801a004c0138015000e001413d8283041e180430980010d0219ec0068a1f1e02039401a803b016629fc91c8a18806b1a0433d80e50cfe33446508a33199204ac3439182800b19ec34080e5001a004c0139347002a001c33e86cb0d8600d41688037079e0e0c1f3830300d60eb43b58319232e48245e18073000a00e49a083350d2a1dcc3be92bb06a500de00a8013000e009c01a867b0d02039433f87fd068e036401b803b19a2328451980c70256453201dc67b0d0203941a382d100be19fc0fb876907a200ec0e8855b1a2100ee33d867f1a1e29fc0f08d670a5e34d426f86d71b1100de1a3867b1d0e1da41378e471e9a0d7c00b8f1507a2334201ac00d268e3aa401b803500e61bfc38391ab0ede1e1c74e867b0d0203943fe834706be38a40db816f051e057453f81590d12040c2b14037801a197c36586c3079e0f9c9a8803500e61c1c384876f0e2e0c0c72b878f017e3ad475684cd026e24442cd81e724a500d633e867f0d0200d401c803d006e00ec6fe8ea11bae39b40a5814900ae04bc2b78192804f01046c780271b6200540038d9f05a2018c0098dbb01d619fc34091730292065c0fb8dbf008e371c254804308f611f42448db71b161f9c11792550a7e365c07d81b51319011e0098dbb000e367c031801505a2009c0fb8dbf1b52197c32d8db309ca1294488807d1b59010e6d480411b1e00540038d9f05a2004c6dd80eb0cfa19fc41084c9054e1f0c3e2812f24121dbc6cd830302ee0f3c1a387fc808319ec34080e5002a001c6cf82d100c6004c6dd80eb0cfe297c0218041094e011c86d81c703b618cc0e740479b52009c003867d0cbe196c33d86350bfe011a020c67f0cf61a040728a5f008636a401380070cfa010437e80478246370c137809280872a040958d108083297c003800d0cfa197c32d86810c2617dc6e182830c6a1bf40fe8d78804f009c99f867d0cf601e46e14027800e00349404015802600347718da5268e005438092350dfe001c74a80270082046c0218197008e39cc13f803b001a19fc34084451db23b7441383ef1bba079407d9254808f19ec53f8681140a0034768867d0cbe083c1378eeb029e005c0f38a132305010e020867f0d020522020c00d00263b8c6d280071d2a4d1c0068e03004e19f433f86810ab2003470180150e0a1bcc37f91ab232e01047188bf3032e19fc33d850f0a7a166c3cf4041801a3b4402092bc804f00543809235001a009c0b88e028083003432f865d1e3a035490d8ed5094a078c7734027801a19f433f868122e605240cb80271bba00dc41380951db211ec1ac40278cfe1a040069255020e027200ac00d0cfa19fc34080891db22f0c61380731ce6377401c8e031da204bc8b98149014e0d62003c007002619f433d8681004e01047a6804700ce025c00a82131aed00560068013002a4d1c003802700823d34021809717861c1c3b782551dc61b2c02982c308ca0d741498f148087004c0138f008083098c7804027804e010402182a70bba0a9c131867d0cf6016c033833280b700347758e8d05523b2a021c04104c6009c0068013002a4d1c00386cb00860f3c1c184650586) (ReplayFast.packedGroup 6 0xac03c806b03aa307a035c02300f202a402d80670a6600ac18c817b0eba2d24201863100d501e6011805d00ce04ac299807715563864573406b80ba01dc033806b15fe30940de8d2880ef0e1401140738c36008a02ec0230c360172038c61700450176011805d074a02a46a7856d138d019e04d85c10046026c0338bc104ca456a035c0232476185c8d040678046026c29d878080c7075454d405f810a2eda02ec0230cca22da02dc539004501065d48b8d178e01045bb405983c2328470f8c4a80af0784661405383c23322027c04f254629a2027c57d009d01462998022809f15dc527404d8c22008a025c1ed2165011e696857d0b01010e25f8128805b010c857402b8a7600b429d802a808b05ac8224043a166150c82d40418af20ed406f403b8a7e44aa003c553000d00de2ab8006806b13dc00340338ac2001a018c0590b8100be0c5800680130024303402b801200ac05090fa805b002467340238012008c6738a0b260100ae00493008047002487d4021a526001a004c0210046002401789c680430084011c023005e0882014c551000d009e2e68006804300246784005800a15fa00fc00500890076002837e803700140854017800a081200ac0050581002e0028678801314e4004852b0016001c00a85350036026c00b915d00ce03fc354881d0eea04ec08d817900e203940fc8ea517a1005e004852b0a6a006c1aa87b1002a002c04d8007083a15a407986ad103a1dd43ee8016803714d453f8015160a07546b340158a6a02bc2b4841d0036136427784dd001214ac00580070b2603cc00e83a509fe029c1998355002a20743ee92310a8d006e00580090a56164c05780f3003a050408d80090a56006c1aa812c8037107400d8333006200ac2b480a7044e446200ec3c7004d006e20e800b003615a497e822d08961c640a0813f02720df42268033001214ac5ab80f3000a002c29585930012118401b82230dbe1a9418682891159006e09f8139010e00cc0a081d900120cb420e800b0a56007400f83c7023a16fc88a83d9003610b200ec005001614ac05381a7010e002420e80210d7a007433c811d16ad007605380090a560072013c1330476426a010c7db009e164c23481150266008401d401f8282021c09c80a703b20024196800b0a56164c1e3801f0b5a009c2098355015e01da013c4611e0a1144130827317b20ab200fc005001214ac35e8679003b171c352401785162c44262849708aa15148638657174e2b949818a508017002400b915d083a14ac0058355023e046c04d812c801714ac29a800b014a00241808327003e00742938c20803f27ec63d401d83aa292c556400b800a14d435d841d0016171c00b401b86aa0b6a00bc41d023e14d4295809b002e001400d80af0a56002435280a5013603fc20e811f023614d40b484eb11121aec00e80910412007c01383410bea12640ba846b073204541d68029016234d461b8527166a2f22014c6ad06aa207440d91a90efa06ea013c005083a047c09c82110a6a13ac44486bb0a561344226844b25b60e645ed827f08da0814019401f8c8e00840998142803b001400d85350d761074005c44900160ee200dc0050a560024352809b0a6a107408f88890d76109400e801b003e286c2bf822d004e100422591190266054a00fcb570a56107429a801b0136047c2b4861925ce4b6c041401b8136047c00bc0570681002e05383a30ad2107497e84d1023e08cc1088139028a00ca004c535001614ac2b4841d25fa00d400b80090036286c1e6401b803e006c225822c8037002c295841d0136006c212805700a247d411280c906823a0a00fc01b001610740148051003d00a62958569083a4bf401a80170012002c014838b013100a611684d1083a026c00584250ad2420400d852b0b2e043200fd2110406114a00dc09b001614ac2b4841d25fa00d400b8009018e20748d48535023e1364052813b000e19a4339867700361144225849708aa00b4484826304de0dec1d6802901a2007c5ab4029841a0a1c11581170081006e2b4841d09b213bc2958035002e029400d844d02ca08d200dc569083a1364334852b25fa114c01483eb0035002e05785350a5615a420e92fd006a005c00480c7103a46a43ba80430ad24bf404d8bb702f2051c63d811b041e047c26c84ed009619a433986772102028c0058247041a45d4016837a8013026c1c181190011010e29a85390086001c35d86df16a22d5a021c52b16ae11dc052804183c2049a01ec613237100ee2098f04806f2d44053802708c100d620e8035143614e487d40358a72339a014c38704da26c420e8569005243ea016d1bd02ca13bc26c40298a5600b401a86470d4200a426c844d0ce61392014c647009a46f404d826124ee00a4157932f2692134425f8496806b00b43538383002e114429a86df04c21f6c79d8f2d1d1e3acc0c68f5c805b0e0c29a92fd004e11342288c410b160984016801b023e13642768e371d060af406982a0805b069c1e64027889a08b2011c09b0159005689b8a8280271a74265400d89be049472240078346351c003800d169a092c3bf400d854e4832003ca5d15e2074c656920d0346009c009800d1aaa355c00380170029004e0068d55002602841c6820f1aae1a140038017033d00566388aed049a4512009cd41000e))) (q (ReplayFast.packedGroup 6 0x14402d804d00261b143638439049e00f4278931c80030144006800b001201cc0028703036e0184004800b00e60014003800d0e0600641a3809b0002005c0b792b70dfe46ac0ae828f02b20414081818f0e6a19640204001800e0034000825d006a0dc2000c44d000200240058073000a003c32380110c6207aa002c073001a001c002818704ae012440a803f00810066039800b00120064002844d01d20002002c00700661b1c36286bd005e0fac006805b0012171404d805d0ca647c411b80a7043e001492a401981d20384000844d002f01a47cb4011a17a42942e99068801f425484785d320c5003669f805d000e016c04d80330d8a1b1c1d486c514cd002e003809b088a004c36286c7001603d4278805c8017001c0218007088a004c02d809b001644f400683290656086402e86c70d8a495c01d80bd001e00a2006c007005e01fa005c007088a004c36386c5088e02e421f805b00121714017809b001a017400c801107ee006c1de82af06ee002c00b91a28037001c00986c70d8a10bc02a81b280230034003844500261b1c3628447017200bc02d80090b8a026c00c8909017a015400881dd003a0114142401180121714260400d800e111c05c802f00b600242e2809b003e350a004c009001a016c02e8023002247545238a8114f60bd41188403098a199c22489768023016c04d8011009e2f1a008c1e1004a004431b80f8801300340048a6501362edc02d8071016a083c3c1859e801b348c52981e1004d00266ae804b14dd001e003800d0452199c003805b00120034114809b041e08540678b44801b001c4e2807123ce07cc2c5400980a6014403b8d2303c2294a003c05100ee016c01580070136006c0048059004e00940068a4b1c92011a006cbb7005a00842d7800c80b3002404d807700b607845db8cff00af0fd4691400980ee307c0f08008803701dc0158a1900e6026c502801b14a629942bc8056805701dc04d805100b22edc0158a0480b32a040288d371872016c1fa8d1080a7014401340078136014402d805900ca014c00a8027004a0fd4003405380b20784029406580b2014c0f0805900b60144029809b004a009c0048e49005501660288053009a2a0400d809b140a294c2bc8a1900af0c641da912d1cb607040d5405380ee1fba020cd610047008c53b400380061c6c00a402b80560102027c02b00b1012e0158056804700ac02940138026008a024c02b06c5011e015819a808b00ac05d404380560dca01cc02b05b100de0158ff0806b00ac9134033a6ae008a017c69d004500b60158cb4804f00ac654402580563282010c02b1965006e0158a32802b00ac5c840118056332a004c02b17d5001e0158bee800700ac397928e8003008c008853b0a66186c001809b0002281485a88bb002a42cc0038175144a14e42238009213e429c010838b003634fc28a9044803700ac5288ca914ae174c862400780460054859853b0a66186c001809b004e0024010803324ae001c36386690995005601180150a76020200ac0230a7614cc001801b26ae1b14012904502ca044c69f8015000d0096008801b214e0194223909f07de0d1c01290070942034c0db80fd051e011c39891c521224a240c08435086e42dc28a85e31a8a42ca00dc02b0002006a012c0230056004429d85330006000404d8025003704f400d4025804614e49ab8cbd00da1b1401780350042005625e80368023008c008853b0a66000c29c90b30012008400a83471f2600040b29045004a401c01c817d116a01d2012c0230c36026c10c84528023008c012861b0a7614cc89e8015068e14e47c990b50002038495b86ff232646ac0168439237a351482290b7214e06dc0ac80111b4100b601193570d8e1b141a38533200e13c41479044804b008c29d805c802b008c015853b0a66000400a81c9003705fc84c40158046186c22990a70a7614cc00185391f26000404d90b30012008410c8167200e411401c81c50a2a0e5403a4009804600ac04d8001140a14ec2998149200e01bc0a689e30af22762001c001009e012a000c0230c36026c0008f9308a605c40d480f5200d0006011809b1e0601e48228045036e401c028861b0a76111c29c90b500da427c65e917324b6429c0cb83ef01f6042482d8043004a3f6c023909101ce00b412b80010bd20b4400482070b8a42dc001856f002a0aec358908700360da44a0879c805b008c82d83ef032e186c85a853b20ce09f42e980090bc6179485b82f30c9e351425f802d0041002600487fb0ff2466c8c98101087a012a023c02307de186c85a826904ba419c00085d3009217a40f287f900110096011802b0136014430d853b00f20114803853900da45cc8538cbd0212010c82d819724b6023c06d813100f61b1c562826926ae0f1c8439067004a4262021c023216a1b14019856d099607b434c90b3005a011c02185e5216d01ee011809b00f20114803853900da111c24f84e9138d01e60118533004600ac04d8079200e054469f905b036a016c30d853b088e42d402f909f214e07840ef8ca1195204ac5c8932904620b8410340798046041c29c8cbc80ef14ec011406b8a62008a033c38700450176090802b80460e3c015805d00b6019c67f8a4703aa2b7a033c02300d614cc03b805d00ce026c02d829d14a6386450c406b80ee) (q (ReplayFast.packedGroup 3 0x433340038002000c53d8a0b12ed000e6c180018136016c00180010256009403b81e100bd000e0048051000201dc5db81e100b6009400a802702d64ca2000c0050002026c5bb805b013600145cf800700d6026c00080051782000c5e3925d0016055c8a187c921ae1df436a834f0c6a0e9c8a7400b800e01ac04d8005175100260008002800f001404d803100c62eda002c00700a200140008c0f1c3e2f72003c0050002016c602400580b600140128319238e100c01c8a1b006d001602d8005000e078467f806b19f5001e02d91290ee61df40ab8abb19ba3182002c05100ee078402b400180ce01dc000805d000e) (ReplayFast.packedGroup 0 0x730006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40770 : (runProg 6 (evenMask 217) (s40770,get4 s40770 0) p40770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h56 h64 h76 h79 h84 h93 h99 h100 h108 h117 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s40770 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R Z7129 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z4793 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1706 u99 99),Z5465,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2666,Z6124,Z2666,Z2666⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4062,Z7630,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1020 84),(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1928,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6374 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4359 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5048 u56 56) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5773 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3352,(R Z6550 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z618,(R Z4618 u127 127),Z618,Z618⟩,⟨Z1424,(R (R Z5339 u93 93) u127 127),Z1424,Z1424⟩,⟨Z2418,(R Z5868 u127 127),Z2418,Z2418⟩,⟨Z3575,(R Z6796 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3861,(R Z7208 u99 99),(R u65 Z24 65)⟩,⟨Z897,(R (R Z4818 u76 76) u93 93),Z897,Z897⟩,⟨(R u100 Z1751 100),Z5492,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u54 Z2723 54),Z6170,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z289,Z4116,(R Z7745 u28 28),Z289⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4952 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1977,(R (R Z5614 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u121 Z3059 121),Z6418,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z450,(R (R (R Z4412 u56 56) u93 93) u120 120),Z450,Z450⟩,⟨(R u57 Z1254 57),(R Z5221 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2221 108),(R Z5798 u117 117),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3390,(R Z6602 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z683,(R (R Z4684 u56 56) u120 120),Z683,Z683⟩,⟨(R u126 Z1539 126),Z5380,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2481 108),Z5980,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3633,Z6885,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3974 u76 76),(R Z7249 u28 28),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),(R Z4861 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1856 100),(R Z5512 u93 93),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2843,(R Z6208 u99 99),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z317 7),(R Z4249 u127 127),(R Z7830 u99 99),(R u7 Z317 7)⟩,⟨Z1119,(R (R Z4978 u93 93) u127 127),Z1119,Z1119⟩,⟨(R u71 Z2023 71),(R Z5639 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3199 126),Z6464,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z485,(R Z4540 u117 117),Z485,Z485⟩,⟨Z1338,Z5271,Z1338,Z1338⟩,⟨Z2308,(R (R Z5820 u56 56) u120 120),Z2308,Z2308⟩,⟨Z3456,Z6656,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4723 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1579,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1579,Z1579⟩,⟨(R u121 Z2548 121),Z6020,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3690,Z6905,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4018 u76 76),Z7510,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),(R Z4883 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1888,(R (R Z5550 u93 93) u127 127),Z1888,Z1888⟩,⟨(R u121 Z2952 121),Z6264,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4308,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u7 Z1149 7),Z5019,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R (R Z5729 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,Z6512,Z3317,Z3317⟩⟩,⟨⟨Z535,(R (R Z4579 u56 56) u120 120),Z535,Z535⟩,⟨Z1375,(R (R Z5309 u117 117) u127 127),Z1375,Z1375⟩,⟨(R u126 Z2384 126),(R (R Z5844 u56 56) u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3519,Z6735,Z3519,Z3519⟩⟩,⟨⟨(R u16 Z777 16),(R Z4749 u76 76),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R Z1653 u80 80),Z5432,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2612 u118 118),(R Z6062 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3738,Z7040,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R Z7134 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R Z4798 u76 76) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1734 u36 36),Z5473,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),(R Z6132 u28 28),(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4084,(R Z7650 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1025,(R Z4933 u117 117),Z1025,Z1025⟩,⟨Z1937,(R (R Z5580 u93 93) u127 127),Z1937,Z1937⟩,⟨(R u57 Z3021 57),Z6384,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4382 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,(R Z5056 u127 127),Z1210,Z1210⟩,⟨(R u108 Z2175 108),(R Z5778 u127 127),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3359,(R Z6564 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z625,(R (R Z4637 u56 56) u120 120),Z625,Z625⟩,⟨(R u84 Z1431 84),Z5346,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2426,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2426,Z2426⟩,⟨Z3593,Z6815,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,Z7219,(R u65 Z28 65)⟩,⟨(R u84 Z903 84),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1755,(R Z5499 u117 117),Z1755,Z1755⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6182,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z294,Z4194,(R (R Z7751 u28 28) u99 99),Z294⟩,⟨Z1077,Z4959,Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R (R Z5622 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6430,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z455,Z4430,Z455,Z455⟩,⟨(R u121 Z1276 121),(R Z5233 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2269 108),(R (R Z5804 u56 56) u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3424,Z6620,Z3424,Z3424⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4698 u56 56) u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 Z1545 126),(R (R Z5387 u56 56) u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 Z2497 108),(R Z5990 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3644,Z6890,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3986 u76 76),(R Z7255 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),(R Z4866 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1860 100),(R (R Z5517 u93 93) u117 117),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6216,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4260 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u118 118),Z4985,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R Z5644 u56 56) u120 120),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u126 Z3205 126),Z6484,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z489 u76 76),Z4548,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1355,(R (R Z5282 u56 56) u120 120),Z1355,Z1355⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5827 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3472,Z6672,Z3472,Z3472⟩⟩,⟨⟨(R u16 Z761 16),(R Z4734 u76 76),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5417 u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2564,Z6028,Z2564,Z2564⟩,⟨Z3707,Z6915,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4026 u76 76),(R Z7530 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z4888 u76 76) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1898,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1898,Z1898⟩,⟨(R u121 Z2956 121),Z6284,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4316 u93 93),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u71 Z1165 71),Z5027,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R (R Z5740 u56 56) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3321,Z6524,Z3321,Z3321⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4590,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1384,(R Z5313 u93 93),Z1384,Z1384⟩,⟨(R u126 Z2391 126),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3546,Z6745,Z3546,Z3546⟩⟩,⟨⟨(R u16 Z782 16),(R Z4771 u76 76),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1657 u80 80),(R Z5439 u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2623,Z6080,Z2623,Z2623⟩,⟨Z3754,Z7050,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,Z7175,(R u1 Z16 1)⟩,⟨Z873,(R Z4804 u76 76),Z873,Z873⟩,⟨(R u100 Z1739 100),Z5479,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u84 Z2701 84),(R Z6142 u99 99),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z267,Z4092,(R Z7692 u28 28),Z267⟩,⟨Z1038,Z4939,Z1038,Z1038⟩,⟨Z1957,(R (R Z5586 u93 93) u127 127),Z1957,Z1957⟩,⟨(R u57 Z3031 57),Z6400,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4390 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,(R Z5204 u117 117),Z1222,Z1222⟩,⟨Z2202,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2202,Z2202⟩,⟨Z3376,(R Z6576 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4644,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R Z1443 u76 76),(R Z5351 u127 127),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2449 u79 79),Z5960,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3610,(R (R Z6841 u28 28) u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,Z7225,(R u65 Z33 65)⟩,⟨Z907,(R (R Z4834 u76 76) u117 117),Z907,Z907⟩,⟨Z1779,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1779,Z1779⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6190,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z298,Z4215,(R Z7758 u28 28),Z298⟩,⟨(R u54 Z1083 54),(R Z4966 u93 93),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1995 7),(R Z5631 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u108 Z3103 108),Z6442,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z460,Z4450,Z460,Z460⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5243 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2274 108),(R Z5810 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3430,(R Z6632 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z703,(R Z4707 u127 127),Z703,Z703⟩,⟨Z1557,(R (R Z5394 u56 56) u120 120),Z1557,Z1557⟩,⟨(R u57 Z2512 57),Z5998,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,(R Z6894 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3995 u76 76) u93 93),Z7284,(R u65 Z66 65)⟩,⟨Z969,(R Z4870 u76 76),Z969,Z969⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5534 u93 93),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6230,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4278,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5007,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2057 100),(R (R Z5650 u56 56) u120 120),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3231,(R Z6494 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z493,Z4559,Z493,Z493⟩,⟨(R Z1363 u28 28),(R Z5291 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2342,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2342,Z2342⟩,⟨Z3491,Z6686,Z3491,Z3491⟩⟩,⟨⟨(R u16 Z769 16),(R Z4738 u76 76),(R u16 Z769 16),(R u16 Z769 16)⟩,⟨(R u16 Z1614 16),(R Z5422 u93 93),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u54 Z2573 54),Z6036,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3715,(R Z6961 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7589 u28 28),(R Z163 u36 36)⟩,⟨(R u84 Z1012 84),(R Z4892 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1919,(R Z5560 u93 93),Z1919,Z1919⟩,⟨(R u121 Z2960 121),Z6356,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4331,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R (R Z5033 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3326,Z6532,Z3326,Z3326⟩⟩,⟨⟨(R u16 Z557 16),Z4598,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1388,Z5320,Z1388,Z1388⟩,⟨Z2401,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2401,Z2401⟩,⟨Z3551,Z6753,Z3551,Z3551⟩⟩,⟨⟨(R u1 Z817 1),(R Z4782 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z5455,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,Z6100,Z2652,Z2652⟩,⟨Z3760,Z7057,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,Z7202,(R u65 Z20 65)⟩,⟨(R u84 Z891 84),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1744,(R Z5487 u127 127),Z1744,Z1744⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6160,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z271,(R Z4108 u117 117),(R Z7736 u28 28),Z271⟩,⟨Z1049,(R Z4948 u117 117),Z1049,Z1049⟩,⟨(R Z1973 u118 118),Z5608,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3046 121),(R Z6410 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,(R (R Z4405 u93 93) u117 117),Z436,Z436⟩,⟨(R u57 Z1239 57),Z5209,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u44 44),(R (R Z5793 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3384,Z6592,Z3384,Z3384⟩⟩,⟨⟨(R u16 Z653 16),(R (R Z4663 u56 56) u120 120),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5375,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2453 u79 79) u127 127),Z5968,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3615,(R Z6847 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3895 u76 76),Z7232,(R u1 Z37 1)⟩,⟨Z917,(R Z4850 u76 76),Z917,Z917⟩,⟨(R Z1789 u36 36),(R (R (R Z5507 u56 56) u120 120) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2837,Z6198,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4242 u56 56) u120 120),(R Z7766 u28 28),(R u7 Z311 7)⟩,⟨Z1105,(R Z4972 u93 93),Z1105,Z1105⟩,⟨(R u71 Z2012 71),(R (R Z5635 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3119,Z6452,Z3119,Z3119⟩⟩,⟨⟨Z473,(R (R Z4459 u56 56) u120 120),Z473,Z473⟩,⟨Z1322,Z5262,Z1322,Z1322⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5816 u127 127),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3445,(R Z6646 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4716 u117 117),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1568,(R Z5402 u127 127),Z1568,Z1568⟩,⟨(R u121 Z2535 121),Z6008,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3666,Z6899,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4010 u76 76),Z7341,(R u65 Z70 65)⟩,⟨(R u84 Z1000 84),(R Z4876 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1876,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1876,Z1876⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6248,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4301 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5014,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2074 100),(R (R Z5714 u56 56) u120 120),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3302 126),Z6502,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z514,Z4570,Z514,Z514⟩,⟨Z1369,Z5301,Z1369,Z1369⟩,⟨Z2347,(R Z5837 u127 127),Z2347,Z2347⟩,⟨Z3503,Z6708,Z3503,Z3503⟩⟩,⟨⟨(R u16 Z773 16),(R Z4744 u76 76),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1639,(R Z5426 u93 93),Z1639,Z1639⟩,⟨(R Z2607 u118 118),Z6052,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3722,(R Z6992 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4054,(R Z7594 u28 28),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1016 84),(R Z4896 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1923 u117 117),(R (R Z5565 u93 93) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2964 121),(R Z6364 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z386 u80 80),Z4350,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1182,(R (R Z5039 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2131,Z5753,Z2131,Z2131⟩,⟨Z3337,(R (R Z6542 u28 28) u99 99),Z3337,Z3337⟩⟩,⟨⟨Z606,(R (R Z4610 u56 56) u120 120),Z606,Z606⟩,⟨Z1392,(R Z5326 u127 127),Z1392,Z1392⟩,⟨Z2407,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2407,Z2407⟩,⟨Z3569,Z6761,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z827 1),(R Z4786 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1694 65),(R (R Z5461 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u99 99),Z6114,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3793,Z7098,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R (R Z7130 u28 28) u99 99),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z4795 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z5469 u117 117),Z1712,Z1712⟩,⟨Z2668,Z6126,Z2668,Z2668⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4064,Z7631,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1021 84),Z4921,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1931,(R (R Z5576 u93 93) u127 127),Z1931,Z1931⟩,⟨Z3018,(R Z6376 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z401 1),Z4362,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5051 u56 56) u117 117) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5774,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3353,(R Z6552 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z620,Z4623,Z620,Z620⟩,⟨(R u84 Z1425 84),Z5342,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2420,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2420,Z2420⟩,⟨Z3579,Z6797,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3863,Z7210,(R u65 Z25 65)⟩,⟨Z899,(R (R (R Z4822 u76 76) u93 93) u117 117),Z899,Z899⟩,⟨(R u100 Z1752 100),(R Z5495 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u54 Z2729 54),Z6172,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z291,(R Z4118 u127 127),(R Z7746 u28 28),Z291⟩,⟨(R (R Z1074 u93 93) u117 117),Z4953,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),(R Z5616 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),(R Z6422 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z452,(R Z4414 u93 93),Z452,Z452⟩,⟨(R u121 Z1265 121),(R Z5222 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2222 108),(R (R Z5799 u56 56) u120 120),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3412,(R Z6604 u99 99),Z3412,Z3412⟩⟩,⟨⟨Z684,Z4686,Z684,Z684⟩,⟨(R u126 Z1541 126),Z5382,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2485 108),Z5984,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3635,Z6887,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3976 u76 76),(R (R Z7250 u28 28) u99 99),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R Z4862 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z1857 100),(R Z5513 u93 93),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2848 u56 56),Z6210,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4252 u127 127),(R Z7831 u99 99),(R u71 Z318 71)⟩,⟨(R Z1124 u118 118),Z4981,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2024 u99 99),(R (R Z5640 u56 56) u120 120),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 Z3200 126),(R Z6468 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z486,(R (R Z4542 u56 56) u120 120),Z486,Z486⟩,⟨Z1339,(R Z5273 u117 117),Z1339,Z1339⟩,⟨Z2310,Z5821,Z2310,Z2310⟩,⟨Z3469,Z6664,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1584,(R (R Z5414 u117 117) u127 127),Z1584,Z1584⟩,⟨(R Z2556 u117 117),Z6022,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3691,Z6906,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4019 u76 76),(R Z7512 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1005 84),(R (R Z4885 u76 76) u117 117),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1893,(R Z5551 u93 93),Z1893,Z1893⟩,⟨(R u121 Z2953 121),(R Z6268 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4310 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),Z5021,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R Z5731 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,Z6514,Z3318,Z3318⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4582,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1376,(R (R Z5310 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u126 Z2386 126),(R Z5846 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,(R Z6738 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4750 u76 76) u127 127),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1654,Z5433,Z1654,Z1654⟩,⟨Z2613,(R Z6064 u28 28),Z2613,Z2613⟩,⟨Z3741,Z7042,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R Z7135 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R (R Z4799 u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1735 u36 36),Z5475,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2694,Z6134,Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4086,(R Z7651 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1028,(R (R Z4934 u56 56) u120 120),Z1028,Z1028⟩,⟨(R u54 Z1940 54),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3022 57),Z6392,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4383 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1213 84),Z5197,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2177 108),(R (R Z5780 u56 56) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3372,(R Z6566 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z632,(R (R Z4638 u56 56) u120 120),Z632,Z632⟩,⟨Z1433,(R Z5348 u117 117),Z1433,Z1433⟩,⟨Z2427,Z5954,Z2427,Z2427⟩,⟨Z3595,(R Z6819 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R Z7220 u99 99),(R u65 Z29 65)⟩,⟨(R u84 Z904 84),(R Z4828 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1756,(R (R Z5500 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6184,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z295,Z4196,(R (R Z7752 u28 28) u99 99),Z295⟩,⟨Z1079,(R (R Z4963 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5625,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6432,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z456,Z4431,Z456,Z456⟩,⟨(R u121 Z1277 121),(R (R Z5234 u93 93) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5806 u127 127),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3425,Z6622,Z3425,Z3425⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4699 u56 56) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1546 126),(R Z5389 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2504 u80 80),(R Z5992 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3645,(R Z6891 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3988 u76 76),(R Z7256 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),(R (R Z4867 u76 76) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6224,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4274,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u118 118),(R Z4987 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2054 u56 56),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3206 126),Z6486,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4550 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1358,(R Z5288 u117 117),Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5828 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3475,Z6680,Z3475,Z3475⟩⟩,⟨⟨(R u16 Z764 16),(R Z4735 u76 76),(R u16 Z764 16),(R u16 Z764 16)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5418 u93 93),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u54 Z2566 54),Z6030,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3708,Z6920,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4030 u76 76),(R Z7568 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1009 84),(R Z4889 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1899,(R Z5557 u93 93),Z1899,Z1899⟩,⟨(R u121 Z2957 121),Z6292,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4318,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),Z5029,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z5741,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3322,Z6526,Z3322,Z3322⟩⟩,⟨⟨(R u16 Z547 16),Z4591,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1385,Z5314,Z1385,Z1385⟩,⟨(R u126 Z2393 126),(R Z5852 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3547,Z6746,Z3547,Z3547⟩⟩,⟨⟨(R u16 Z783 16),(R Z4774 u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1658 u80 80),(R (R Z5440 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2625,Z6084,Z2625,Z2625⟩,⟨Z3756,Z7051,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,Z7176,(R u1 Z17 1)⟩,⟨Z882,(R Z4806 u76 76),Z882,Z882⟩,⟨(R u100 Z1740 100),(R Z5480 u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u100 (R u84 Z2702 84) 100),(R Z6144 u99 99),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨Z268,Z4093,(R Z7694 u28 28),Z268⟩,⟨Z1044,Z4944,Z1044,Z1044⟩,⟨Z1959,Z5601,Z1959,Z1959⟩,⟨(R u57 Z3032 57),Z6404,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4391 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),(R (R Z5205 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2204,Z5789,Z2204,Z2204⟩,⟨Z3378,Z6580,Z3378,Z3378⟩⟩,⟨⟨(R Z650 u93 93),(R Z4646 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1458,(R Z5369 u117 117),Z1458,Z1458⟩,⟨(R (R Z2450 u79 79) u127 127),Z5962,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3611,(R Z6843 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,Z7227,(R u65 Z34 65)⟩,⟨Z908,(R (R (R Z4835 u56 56) u76 76) u120 120),Z908,Z908⟩,⟨Z1782,(R Z5504 u117 117),Z1782,Z1782⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6192,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4221,(R Z7760 u28 28),(R u7 Z304 7)⟩,⟨Z1088,(R Z4968 u93 93),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z5632,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u108 Z3107 108),Z6444,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z461,(R Z4454 u117 117),Z461,Z461⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5244 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R (R Z5811 u56 56) u117 117) u120 120),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3439,(R Z6634 u99 99),Z3439,Z3439⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z4710 u56 56) u117 117) u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1558,(R Z5396 u127 127),Z1558,Z1558⟩,⟨(R u57 Z2518 57),(R Z6002 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z6895,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3996 u76 76) u93 93),Z7290,(R u65 Z67 65)⟩,⟨(R u84 Z997 84),(R (R (R Z4873 u56 56) u76 76) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 (R Z1867 u99 99) 100),(R Z5535 u93 93),(R u100 (R Z1867 u99 99) 100),(R u100 (R Z1867 u99 99) 100)⟩,⟨(R u57 Z2940 57),Z6232,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4283,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R Z5009 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2061 100),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6496 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z496,Z4562,Z496,Z496⟩,⟨(R Z1364 u28 28),(R (R Z5295 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2344,(R (R Z5834 u117 117) u127 127),Z2344,Z2344⟩,⟨Z3498,Z6688,Z3498,Z3498⟩⟩,⟨⟨(R u16 Z770 16),(R Z4741 u76 76),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5423 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2576,Z6040,Z2576,Z2576⟩,⟨Z3716,Z6976,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4042 u76 76),(R (R Z7590 u28 28) u99 99),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1013 84),(R (R Z4893 u76 76) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1920 u117 117),(R Z5561 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2961 121),Z6358,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4334,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5035 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),(R Z5748 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3327,(R Z6534 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4602,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1389,Z5321,Z1389,Z1389⟩,⟨Z2402,(R Z5858 u117 117),Z2402,Z2402⟩,⟨Z3563,(R Z6754 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4783 u76 76) u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1672 1),Z5456,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2657,Z6102,Z2657,Z2657⟩,⟨Z3762,(R Z7058 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,Z7203,(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R (R Z4812 u76 76) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1746,Z5488,Z1746,Z1746⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6162,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z286,(R (R Z4110 u56 56) u120 120),(R Z7738 u28 28),Z286⟩,⟨Z1050,(R (R Z4949 u56 56) u120 120),Z1050,Z1050⟩,⟨(R Z1974 u118 118),Z5609,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3047 121),(R Z6412 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z440,(R (R Z4408 u93 93) u117 117),Z440,Z440⟩,⟨(R u57 Z1242 57),Z5217,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2213 u44 44),Z5794,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3385,Z6594,Z3385,Z3385⟩⟩,⟨⟨(R u16 Z654 16),Z4667,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5376,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,Z5974,Z2454,Z2454⟩,⟨Z3616,(R Z6866 u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3899,Z7235,(R u1 Z38 1)⟩,⟨Z935,(R (R (R Z4856 u56 56) u76 76) u120 120),Z935,Z935⟩,⟨(R Z1790 u36 36),(R Z5508 u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2839,Z6200,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4244 u56 56) u120 120),(R Z7767 u28 28),(R u7 Z314 7)⟩,⟨Z1108,(R (R Z4975 u93 93) u117 117),Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z5636,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6454 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z476,Z4462,Z476,Z476⟩,⟨Z1328,(R Z5264 u117 117),Z1328,Z1328⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5817,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3446,(R Z6648 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4720 u117 117) u127 127),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1569,Z5403,Z1569,Z1569⟩,⟨(R u121 Z2541 121),Z6010,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3668,Z6900,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4011 u76 76),(R Z7357 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R Z4878 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1879,(R (R Z5541 u93 93) u127 127),Z1879,Z1879⟩,⟨(R u121 Z2949 121),Z6252,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4302 u56 56) u120 120),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u7 Z1145 7),Z5015,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u120 120),(R Z5716 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3303 126),Z6504,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z515,(R Z4576 u117 117),Z515,Z515⟩,⟨Z1370,(R (R Z5304 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u126 Z2377 126),(R Z5839 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,Z6710,Z3505,Z3505⟩⟩,⟨⟨(R u16 Z774 16),(R Z4745 u76 76),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1641,(R (R Z5427 u93 93) u117 117),Z1641,Z1641⟩,⟨(R Z2608 u118 118),Z6056,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3733,(R Z6996 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4056,(R Z7595 u28 28),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1017 84),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1924,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6366,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,(R Z4354 u117 117),Z387,Z387⟩,⟨Z1184,(R Z5041 u127 127),Z1184,Z1184⟩,⟨Z2136,(R (R Z5758 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3339,(R (R Z6544 u28 28) u99 99),Z3339,Z3339⟩⟩,⟨⟨Z609,(R (R Z4611 u56 56) u120 120),Z609,Z609⟩,⟨Z1393,(R Z5327 u93 93),Z1393,Z1393⟩,⟨Z2409,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2409,Z2409⟩,⟨Z3570,Z6762,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),(R Z4789 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),Z5462,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u99 99),Z6116,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3794,(R Z7108 u28 28),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,(R Z7131 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4796 u56 56) u76 76) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,(R (R Z5470 u56 56) u120 120),Z1729,Z1729⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z6128,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4068 u93 93),Z7641,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1022 84),Z4924,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u54 Z1934 54),(R (R Z5577 u93 93) u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3019 57),Z6380,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4364,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5054 u56 56) u120 120),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5775 u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3355,(R Z6560 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z621,Z4632,Z621,Z621⟩,⟨Z1427,Z5343,Z1427,Z1427⟩,⟨Z2423,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2423,Z2423⟩,⟨Z3589,(R Z6808 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,Z7213,(R u65 Z26 65)⟩,⟨(R u84 Z901 84),(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1753 100),(R (R Z5496 u56 56) u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2735,Z6178,Z2735,Z2735⟩⟩,⟨⟨Z292,Z4190,(R Z7747 u28 28),Z292⟩,⟨(R (R Z1075 u93 93) u117 117),Z4955,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),Z5619,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3069 u127 127),(R Z6424 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z453,(R Z4416 u93 93),Z453,Z453⟩,⟨(R u121 Z1270 121),(R Z5227 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2225 108),Z5800,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3413,Z6610,Z3413,Z3413⟩⟩,⟨⟨Z686,(R Z4690 u127 127),Z686,Z686⟩,⟨(R u126 Z1542 126),Z5383,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2486 108),Z5986,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3641,Z6888,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3982 u76 76),(R Z7252 u28 28),(R u1 Z43 1)⟩,⟨Z943,(R (R Z4864 u76 76) u117 117),Z943,Z943⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5514 u93 93),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2850 u56 56),Z6212,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4254,Z7852,(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),Z4982,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2030,(R Z5642 u127 127),Z2030,Z2030⟩,⟨(R u126 Z3202 126),Z6472,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4544 u56 56) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1340,(R (R Z5274 u56 56) u120 120),Z1340,Z1340⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5822 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3470,Z6666,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z723 7),(R Z4730 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5415 u56 56) u120 120),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2560,Z6024,Z2560,Z2560⟩,⟨Z3694,(R Z6910 u99 99),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4020 u76 76),Z7520,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1006 84),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1894,(R Z5552 u93 93),Z1894,Z1894⟩,⟨(R u121 Z2954 121),Z6272,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4311 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),Z5023,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),(R (R Z5735 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3319,Z6516,Z3319,Z3319⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4584,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1378,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1378,Z1378⟩,⟨(R u126 Z2388 126),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3524,Z6739,Z3524,Z3524⟩⟩,⟨⟨(R u16 Z779 16),(R Z4768 u76 76),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1655 u80 80),Z5435,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2619,Z6068,Z2619,Z2619⟩,⟨Z3750,(R Z7043 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R Z7136 u28 28),(R u1 Z14 1)⟩,⟨Z859,(R Z4800 u76 76),Z859,Z859⟩,⟨(R Z1736 u36 36),Z5476,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2695 100),Z6136,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4089,Z7687,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,Z4937,Z1032,Z1032⟩,⟨Z1951,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1951,Z1951⟩,⟨(R u57 Z3029 57),Z6394,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4384 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1219 84),Z5198,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2187,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2187,Z2187⟩,⟨Z3373,(R Z6568 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z4640 u56 56) u120 120),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u84 Z1435 84),(R (R Z5349 u56 56) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2428,Z5956,Z2428,Z2428⟩,⟨Z3596,(R Z6839 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,Z7222,(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R Z4829 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1758,Z5501,Z1758,Z1758⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6186,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z296,Z4212,(R (R Z7753 u28 28) u99 99),Z296⟩,⟨(R u54 Z1080 54),Z4964,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1992 7),(R (R Z5629 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6438,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z457,Z4434,Z457,Z457⟩,⟨(R Z1282 u93 93),Z5240,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2271 108),(R (R Z5808 u56 56) u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3427,Z6624,Z3427,Z3427⟩⟩,⟨⟨(R Z701 u80 80),Z4702,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1553,Z5390,Z1553,Z1553⟩,⟨Z2507,Z5994,Z2507,Z2507⟩,⟨Z3647,Z6892,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3990 u76 76),(R Z7273 u99 99),(R u65 Z63 65)⟩,⟨(R u84 Z950 84),(R Z4868 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5519 u93 93),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6226,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4275,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R (R Z4988 u56 56) u120 120),Z1129,Z1129⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5648 u117 117),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u126 Z3209 126),Z6488,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z491,Z4554,Z491,Z491⟩,⟨Z1360,(R (R Z5289 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2330,(R (R Z5829 u56 56) u120 120),Z2330,Z2330⟩,⟨Z3488,Z6682,Z3488,Z3488⟩⟩,⟨⟨(R u16 Z765 16),(R Z4736 u76 76),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5420 u93 93),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2570,Z6032,Z2570,Z2570⟩,⟨Z3710,Z6926,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4036 u76 76) u117 117),(R Z7578 u28 28),Z141⟩,⟨(R u84 Z1010 84),(R (R Z4890 u76 76) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1902,(R (R Z5558 u93 93) u127 127),Z1902,Z1902⟩,⟨(R u121 Z2958 121),Z6350,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4326,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),Z5030,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R (R Z5744 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3324,Z6528,Z3324,Z3324⟩⟩,⟨⟨Z548,Z4594,Z548,Z548⟩,⟨Z1386,Z5317,Z1386,Z1386⟩,⟨(R u126 Z2394 126),(R (R Z5854 u56 56) u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3548,Z6751,Z3548,Z3548⟩⟩,⟨⟨Z811,(R Z4775 u76 76),Z811,Z811⟩,⟨Z1659,Z5441,Z1659,Z1659⟩,⟨Z2629,Z6092,Z2629,Z2629⟩,⟨Z3757,Z7054,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R Z7178 u28 28),(R u1 Z18 1)⟩,⟨(R Z885 u20 20),(R Z4807 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1741 100),Z5483,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u100 Z2706 100),Z6148,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z269,Z4102,(R Z7695 u28 28),Z269⟩,⟨Z1046,Z4945,Z1046,Z1046⟩,⟨Z1963,Z5602,Z1963,Z1963⟩,⟨(R u57 Z3033 57),Z6406,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4392 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1232 u120 120),(R Z5207 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2207,Z5790,Z2207,Z2207⟩,⟨Z3380,Z6582,Z3380,Z3380⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4648 u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1461,(R (R Z5370 u56 56) u120 120),Z1461,Z1461⟩,⟨(R (R Z2451 u79 79) u127 127),Z5964,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3613,(R Z6845 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3885,(R Z7228 u28 28),Z35⟩,⟨Z910,(R Z4836 u76 76),Z910,Z910⟩,⟨(R Z1787 u36 36),(R (R Z5505 u117 117) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2825,(R Z6194 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),Z4224,(R Z7761 u28 28),(R u7 Z305 7)⟩,⟨(R u54 Z1089 54),(R Z4969 u93 93),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1997 7),Z5633,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u108 Z3116 108),Z6446,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z462,(R Z4455 u117 117),Z462,Z462⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5246 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z5814 u56 56) u120 120),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3441,(R Z6636 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1560,Z5397,Z1560,Z1560⟩,⟨(R u57 Z2522 57),(R Z6004 u99 99),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3663,Z6896,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3998 u76 76),Z7292,(R u65 Z68 65)⟩,⟨(R u84 Z998 84),(R Z4874 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1871,(R Z5537 u93 93),Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z6240,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4291,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1139 7),(R Z5011 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2067 100),(R Z5652 u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6498,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z500,Z4566,Z500,Z500⟩,⟨(R Z1365 u28 28),(R Z5299 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2345,(R (R Z5835 u56 56) u120 120),Z2345,Z2345⟩,⟨Z3500,Z6702,Z3500,Z3500⟩⟩,⟨⟨(R u16 Z771 16),(R Z4742 u76 76),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1634,(R Z5424 u93 93),Z1634,Z1634⟩,⟨(R Z2584 u58 58),Z6048,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3718,Z6980,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4044 u76 76),(R Z7591 u28 28),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1014 84),(R (R Z4894 u76 76) u117 117),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1921 u117 117),(R (R Z5562 u93 93) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2962 121),Z6360,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4342,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),Z5036,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R (R Z5750 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3328,(R Z6536 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z599,Z4603,Z599,Z599⟩,⟨Z1390,(R Z5323 u117 117),Z1390,Z1390⟩,⟨Z2403,(R (R Z5859 u117 117) u127 127),Z2403,Z2403⟩,⟨Z3564,Z6755,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z823 1),(R Z4784 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1675 1),Z5459,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2660 u99 99),Z6104,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3763,(R Z7085 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,Z7204,(R u65 Z22 65)⟩,⟨(R u84 Z894 84),(R (R Z4813 u76 76) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1749 100),(R Z5490 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u54 Z2720 54),Z6164,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨Z287,(R (R Z4111 u56 56) u120 120),(R Z7740 u28 28),Z287⟩,⟨(R Z1070 u93 93),Z4950,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1975 u118 118),Z5611,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3048 121),Z6414,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z443,(R (R (R Z4410 u56 56) u93 93) u120 120),Z443,Z443⟩,⟨(R u57 Z1248 57),(R Z5218 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2214 u44 44),(R Z5795 u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3386,Z6596,Z3386,Z3386⟩⟩,⟨⟨(R u16 Z663 16),(R Z4670 u127 127),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5378 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u16 Z2463 16),Z5976,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3619,Z6882,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3935,(R Z7241 u99 99),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R Z4857 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1791,(R Z5510 u93 93),Z1791,Z1791⟩,⟨Z2840,Z6202,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z315 7),Z4246,(R Z7768 u28 28),(R u7 Z315 7)⟩,⟨Z1110,(R (R (R Z4976 u56 56) u93 93) u120 120),Z1110,Z1110⟩,⟨(R u71 Z2018 71),(R Z5637 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3195 126),(R Z6456 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z483,(R Z4466 u127 127),Z483,Z483⟩,⟨Z1336,(R (R Z5265 u56 56) u120 120),Z1336,Z1336⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5818,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3447,(R Z6650 u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4721 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1571,(R (R Z5405 u56 56) u120 120),Z1571,Z1571⟩,⟨(R u121 Z2542 121),Z6012,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,Z6901,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,(R Z4012 u76 76),(R Z7359 u28 28),Z88⟩,⟨(R u84 Z1002 84),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1883,(R Z5543 u93 93),Z1883,Z1883⟩,⟨(R u121 Z2950 121),(R Z6256 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4303 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z5017 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z5717,Z2083,Z2083⟩,⟨(R u126 Z3306 126),(R Z6506 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z518,(R (R Z4577 u56 56) u120 120),Z518,Z518⟩,⟨Z1372,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1372,Z1372⟩,⟨(R u126 Z2380 126),(R (R Z5840 u56 56) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,Z6712,Z3506,Z3506⟩⟩,⟨⟨(R u16 Z775 16),(R (R Z4747 u76 76) u117 117),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1643,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1643,Z1643⟩,⟨Z2610,Z6058,Z2610,Z2610⟩,⟨Z3735,(R Z6999 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z194,Z4058,(R Z7596 u28 28),Z194⟩,⟨(R u84 Z1018 84),(R (R Z4899 u76 76) u117 117),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1925,(R (R Z5571 u93 93) u127 127),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6368,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4356 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),(R Z5043 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5765 u56 56) u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3341,(R Z6546 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z612,Z4614,Z612,Z612⟩,⟨Z1421,(R Z5333 u93 93),Z1421,Z1421⟩,⟨Z2413,(R (R Z5866 u56 56) u120 120),Z2413,Z2413⟩,⟨Z3572,Z6763,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),(R Z4791 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z5463 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u99 99),Z6118,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3795,(R Z7118 u28 28),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R Z7132 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z4797 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1730,(R Z5472 u127 127),Z1730,Z1730⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6130 u28 28),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4082,(R Z7647 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z4927,Z1023,Z1023⟩,⟨(R u54 Z1936 54),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z3020 57),Z6382,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4366 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1209 84),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2166 108),(R (R Z5776 u56 56) u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3357,(R Z6562 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z623,(R Z4636 u117 117),Z623,Z623⟩,⟨(R u84 Z1429 84),Z5345,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2425,(R (R Z5871 u117 117) u127 127),Z2425,Z2425⟩,⟨Z3591,(R Z6811 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R Z7217 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z902 84),(R (R Z4824 u76 76) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1754 100),(R Z5498 u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2745 u61 61),Z6180,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z293,Z4192,(R (R Z7749 u28 28) u99 99),Z293⟩,⟨Z1076,Z4956,Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R Z5621 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,Z6428,Z3071,Z3071⟩⟩,⟨⟨Z454,(R (R Z4418 u93 93) u127 127),Z454,Z454⟩,⟨(R u121 Z1271 121),(R (R Z5231 u93 93) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2241 u99 99),Z5802,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3422,Z6612,Z3422,Z3422⟩⟩,⟨⟨Z695,(R (R Z4697 u56 56) u120 120),Z695,Z695⟩,⟨(R u126 Z1544 126),Z5384,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2491 108),Z5988,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3642,Z6889,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3984 u76 76),(R Z7254 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5515 u93 93),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6214,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4258 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u118 118),Z4983,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2052 u36 36),(R Z5643 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3203 126),Z6476,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4546,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1341,(R Z5281 u117 117),Z1341,Z1341⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5825 u56 56) u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3471,Z6668,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z725 7),(R Z4732 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z5416 u56 56) u120 120) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u54 Z2561 54),Z6026,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3696,Z6912,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4024 u76 76),(R Z7526 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4887 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1897,(R (R Z5555 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u121 Z2955 121),Z6276,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4314 u93 93),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u71 Z1163 71),(R (R Z5026 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),(R Z5739 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3320,Z6522,Z3320,Z3320⟩⟩,⟨⟨(R Z543 u76 76),(R Z4586 u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1379,(R Z5312 u127 127),Z1379,Z1379⟩,⟨(R u126 Z2390 126),(R (R Z5850 u56 56) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3545,(R Z6741 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u16 Z780 16),(R Z4769 u76 76),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1656 u80 80),Z5437,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2620,(R Z6076 u99 99),Z2620,Z2620⟩,⟨Z3752,(R Z7046 u99 99),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R Z7138 u99 99),(R u1 Z15 1)⟩,⟨Z864,(R Z4803 u76 76),Z864,Z864⟩,⟨(R Z1738 u36 36),(R (R Z5478 u56 56) u120 120),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u84 Z2696 84),Z6138,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z247,Z4091,(R Z7689 u28 28),Z247⟩,⟨Z1034,(R Z4938 u93 93),Z1034,Z1034⟩,⟨Z1954,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1954,Z1954⟩,⟨(R u57 Z3030 57),Z6396,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4386 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),Z5200,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2189,(R (R Z5786 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3375,Z6572,Z3375,Z3375⟩⟩,⟨⟨(R Z647 u79 79),Z4642,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u84 Z1438 84),Z5350,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2429,Z5958,Z2429,Z2429⟩,⟨Z3609,(R Z6840 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,Z7224,(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R Z4832 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1763,(R Z5502 u127 127),Z1763,Z1763⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6188,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z297,Z4214,(R Z7754 u28 28),Z297⟩,⟨Z1082,(R Z4965 u127 127),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z5630,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6440,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z459,Z4437,Z459,Z459⟩,⟨Z1288,Z5241,Z1288,Z1288⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5809,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3428,Z6628,Z3428,Z3428⟩⟩,⟨⟨(R Z702 u80 80),(R Z4706 u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1554,Z5391,Z1554,Z1554⟩,⟨(R u57 Z2509 57),Z5996,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z6893,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3994 u76 76) u93 93),(R Z7275 u99 99),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R Z4869 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1863 100),(R (R Z5520 u93 93) u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6228,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4276,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R Z4990 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2056 u36 36) u56 56),(R (R Z5649 u117 117) u127 127),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6492,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z492 u76 76),Z4555,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1362 u28 28),Z5290,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2336,(R Z5831 u127 127),Z2336,Z2336⟩,⟨Z3489,Z6684,Z3489,Z3489⟩⟩,⟨⟨(R u16 Z768 16),(R (R Z4737 u76 76) u93 93),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1606,(R Z5421 u93 93),Z1606,Z1606⟩,⟨(R u54 Z2572 54),Z6034,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3713,Z6957,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7588 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z1011 84),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1908,(R Z5559 u93 93),Z1908,Z1908⟩,⟨(R u121 Z2959 121),Z6352,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4330,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5031,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z5746 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3325,Z6530,Z3325,Z3325⟩⟩,⟨⟨(R u16 Z551 16),Z4595,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1387,Z5318,Z1387,Z1387⟩,⟨Z2396,Z5855,Z2396,Z2396⟩,⟨Z3550,Z6752,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5442 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z6094,Z2632,Z2632⟩,⟨Z3759,Z7056,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R Z7181 u99 99),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),(R (R Z4809 u76 76) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1743,(R (R Z5485 u56 56) u120 120),Z1743,Z1743⟩,⟨(R u84 Z2707 84),Z6152,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z270,Z4104,(R (R Z7734 u28 28) u99 99),Z270⟩,⟨Z1047,Z4946,Z1047,Z1047⟩,⟨(R Z1971 u118 118),(R (R Z5605 u56 56) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3034 57),Z6408,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4394 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z5208 u93 93),Z1235,Z1235⟩,⟨(R Z2210 u44 44),(R Z5792 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3382,Z6584,Z3382,Z3382⟩⟩,⟨⟨Z652,(R (R Z4662 u56 56) u120 120),Z652,Z652⟩,⟨(R (R Z1469 u30 30) u61 61),Z5374,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5966,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3614,(R Z6846 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R Z7231 u99 99),(R u1 Z36 1)⟩,⟨Z915,(R (R Z4837 u76 76) u127 127),Z915,Z915⟩,⟨(R Z1788 u36 36),(R (R Z5506 u56 56) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2836,(R Z6196 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z306 7),(R Z4240 u117 117),(R Z7762 u28 28),(R u7 Z306 7)⟩,⟨Z1103,(R Z4971 u93 93),Z1103,Z1103⟩,⟨(R u71 Z2007 71),(R Z5634 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u108 Z3117 108),Z6448,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z472,(R (R Z4458 u56 56) u120 120),Z472,Z472⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5261,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2280 108),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3443,(R Z6644 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4714 u117 117),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1566,(R (R Z5400 u56 56) u120 120),Z1566,Z1566⟩,⟨(R u57 Z2524 57),Z6006,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3665,Z6898,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4008 u76 76),(R Z7322 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z999 84),(R (R Z4875 u76 76) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1873,(R (R Z5538 u93 93) u117 117),Z1873,Z1873⟩,⟨(R u57 Z2947 57),Z6244,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,Z4294,Z334,Z334⟩,⟨(R u7 Z1141 7),Z5013,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2069 100),Z5711,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6500,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z503,Z4567,Z503,Z503⟩,⟨(R Z1366 u28 28),(R (R Z5300 u56 56) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2346,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2346,Z2346⟩,⟨Z3501,Z6704,Z3501,Z3501⟩⟩,⟨⟨(R u16 Z772 16),(R Z4743 u76 76),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1637,(R Z5425 u93 93),Z1637,Z1637⟩,⟨Z2602,Z6050,Z2602,Z2602⟩,⟨Z3719,Z6990,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4046 u76 76) u127 127),(R Z7592 u28 28),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1015 84),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1922 u117 117),(R (R (R Z5563 u56 56) u93 93) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2963 121),(R Z6362 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4346,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1177,(R Z5038 u117 117),Z1177,Z1177⟩,⟨(R u121 Z2128 121),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3333,(R Z6538 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z605,(R Z4608 u117 117),Z605,Z605⟩,⟨Z1391,(R (R Z5324 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2404,(R (R Z5860 u56 56) u120 120),Z2404,Z2404⟩,⟨Z3566,(R Z6757 u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4785 u76 76) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),(R Z5460 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,Z6108,Z2661,Z2661⟩,⟨Z3776,(R Z7097 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R Z7205 u28 28),(R u65 Z23 65)⟩,⟨Z895,(R (R Z4816 u76 76) u93 93),Z895,Z895⟩,⟨(R u100 Z1750 100),(R (R Z5491 u56 56) u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u54 Z2722 54),Z6168,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z288,Z4114,(R Z7743 u28 28),Z288⟩,⟨(R Z1072 u117 117),(R Z4951 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1976 u118 118),(R Z5613 u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3058 121),Z6416,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z444,(R (R (R Z4411 u56 56) u93 93) u120 120),Z444,Z444⟩,⟨(R u57 Z1253 57),(R (R Z5219 u56 56) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2219 108),Z5796,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3388,Z6600,Z3388,Z3388⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4682 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1473 u61 61),(R (R Z5379 u56 56) u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5978,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3620,Z6884,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3939,(R Z7248 u28 28),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R Z4860 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5511 u93 93),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2842,(R Z6206 u99 99),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z316 7),Z4248,(R Z7824 u99 99),(R u7 Z316 7)⟩,⟨Z1114,(R Z4977 u93 93),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z5638,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3198 126),Z6460,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z484,Z4518,Z484,Z484⟩,⟨Z1337,Z5266,Z1337,Z1337⟩,⟨Z2295,(R Z5819 u117 117),Z2295,Z2295⟩,⟨Z3454,(R Z6652 u99 99),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4722 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1574,(R (R Z5409 u56 56) u120 120),Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z6018,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,Z6903,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4014 u76 76),(R Z7491 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z4882 u76 76) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1885,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1885,Z1885⟩,⟨(R u121 Z2951 121),Z6260,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4306,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R (R Z5018 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z5719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6508 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z519,(R (R Z4578 u56 56) u120 120),Z519,Z519⟩,⟨Z1373,(R Z5308 u117 117),Z1373,Z1373⟩,⟨(R u126 Z2382 126),(R Z5842 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3517,Z6713,Z3517,Z3517⟩⟩,⟨⟨(R u16 Z776 16),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u16 Z776 16),(R u16 Z776 16)⟩,⟨Z1650,(R Z5429 u93 93),Z1650,Z1650⟩,⟨(R Z2611 u118 118),Z6060,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3737,Z7039,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4060,(R Z7615 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1019 84),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u54 Z1927 54),(R (R Z5573 u93 93) u117 117),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6370,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4358 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5044 u56 56) u120 120),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5771 u56 56) u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R Z6548 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z615,Z4616,Z615,Z615⟩,⟨(R u84 Z1422 84),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2415,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2415,Z2415⟩,⟨Z3574,(R Z6769 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z845 65),(R Z4792 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z5464,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u99 99),Z6120,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3799,(R Z7128 u28 28),Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40770 ok40770)
