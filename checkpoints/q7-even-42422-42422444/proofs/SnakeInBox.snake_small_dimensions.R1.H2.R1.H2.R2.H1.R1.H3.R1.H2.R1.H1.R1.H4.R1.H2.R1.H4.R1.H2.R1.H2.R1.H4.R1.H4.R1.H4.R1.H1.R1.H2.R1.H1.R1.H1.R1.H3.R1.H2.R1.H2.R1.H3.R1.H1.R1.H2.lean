import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s28872 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954848890023739420) (lf 155653) (lf 155653)) (node (lf 12483649698) (lf 7822338327135587500096) (lf 12483649698) (lf 12483649698)) (node (lf 972894631594852500) (lf 1130512371275055172) (lf 972894631594852500) (lf 972894631594852500)) (lf 3162391)) (node (node (lf 385035) (lf 8486421102795223040044) (lf 385035) (lf 385035)) (node (lf 4228309031) (lf 8855392030659290234956) (lf 4228309031) (lf 4228309031)) (node (lf 1826911) (lf 8191327221019652587528) (lf 1826911) (lf 1826911)) (lf 3473755)) (node (node (lf 117659959222418) (lf 918833286070501428) (lf 117659959222418) (lf 117659959222418)) (node (lf 96111964126363120197550110) (lf 1117024657037197418) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16712081641) (lf 7674728322658879438870) (lf 16712081641) (lf 16712081641)) (lf 7822122132363240767512)) (node (node (lf 1335331) (lf 9150503894947532996662) (lf 1335331) (lf 1335331)) (node (lf 12249124496039062568972) (lf 1130507970141470742) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 958517) (lf 8855392002071987912728))) (node (node (node (lf 2483101701) (lf 6715425585324827770924) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 1080969471202115648) (lf 3288719403) (lf 3288719403)) (node (lf 122609976533143) (lf 1130534362313244752) (lf 122609976533143) (lf 122609976533143)) (lf 3326251)) (node (node (lf 14161191059) (lf 94565114265644) (lf 14161191059) (lf 14161191059)) (node (lf 450613) (lf 9150666036628746534988) (lf 450613) (lf 450613)) (node (lf 15101321433) (lf 7969660049559096819724) (lf 15101321433) (lf 15101321433)) (lf 3457387)) (node (node (lf 119307280490633) (lf 1008905279020679220) (lf 119307280490633) (lf 119307280490633)) (node (lf 5570650179) (lf 1130485978969063432) (lf 5570650179) (lf 5570650179)) (node (lf 7315742797) (lf 7969759141945038684196) (lf 7315742797) (lf 7315742797)) (lf 98966247473176)) (node (node (lf 3557138469) (lf 1080963973644107830) (lf 3557138469) (lf 3557138469)) (node (lf 1712331) (lf 1130522264061280282) (lf 1712331) (lf 1712331)) (lf 16577650871) (lf 6862963500321660567580))) (node (node (node (lf 13221798021) (lf 7822239236948668891180) (lf 13221798021) (lf 13221798021)) (node (lf 7583834161) (lf 13691076684) (lf 7583834161) (lf 7583834161)) (node (lf 66526426865689) (lf 8559955857719852957704) (lf 66526426865689) (lf 66526426865689)) (lf 3547567)) (node (node (lf 99516339626131) (lf 8264961099116549947444) (lf 99516339626131) (lf 99516339626131)) (node (lf 991257) (lf 9150621005030519259220) (lf 991257) (lf 991257)) (node (lf 15637979301) (lf 8781587004781436207116) (lf 15637979301) (lf 15637979301)) (lf 3375481)) (node (node (lf 102265051635858) (lf 7527109351664846848054) (lf 102265051635858) (lf 102265051635858)) (node (lf 14295802051) (lf 1130484879725854732) (lf 14295802051) (lf 14295802051)) (node (lf 13577312605488510992464) (lf 8191291208715307974694) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 819738702179123224)) (node (node (lf 126456052375714) (lf 12483117114) (lf 126456052375714) (lf 126456052375714)) (node (lf 12396716473473078755344) (lf 1130512369261789222) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 7986864223) (lf 8264952078723155656732))) (node (node (node (lf 1155085) (lf 8486367059599694495788) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 868442) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454570648) (lf 8191102041038283653128) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3178833)) (node (node (lf 7822230220957683957892) (lf 864790090541957172) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575931) (lf 123152416637018) (lf 4362575931) (lf 4362575931)) (node (lf 127008828350631) (lf 8560226080294565445652) (lf 127008828350631) (lf 127008828350631)) (lf 3383707)) (node (node (lf 990878240020267148) (lf 9150449851752004452406) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 1130488178797658132) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 8560262132181328658494) (lf 811091) (lf 811091)) (lf 116558433779736)) (node (node (lf 860209) (lf 8486511182484352008250) (lf 860209) (lf 860209)) (node (lf 1744981) (lf 1130507971886301232) (lf 1744981) (lf 1744981)) (lf 3383707) (lf 8855274910680699322396)))) (node (node (node (node (lf 548883) (lf 1008892084881145884) (lf 548883) (lf 548883)) (node (lf 26941055131661) (lf 918839884214009920) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775721043) (lf 1130517868967493702) (lf 52232775721043) (lf 52232775721043)) (lf 3326231)) (node (node (lf 5435957261) (lf 954857685043019820) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 1008918473160212556) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087639) (lf 8781695088973470040072) (lf 6376087639) (lf 6376087639)) (lf 3318163)) (node (node (lf 1677910025) (lf 8855355988668131672116) (lf 1677910025) (lf 1677910025)) (node (lf 12886466742) (lf 137999716098084) (lf 12886466742) (lf 12886466742)) (node (lf 61030211084331) (lf 8560262110191096102934) (lf 61030211084331) (lf 61030211084331)) (lf 6715389545532692463640)) (node (node (lf 6644129827) (lf 954863183674900534) (lf 6644129827) (lf 6644129827)) (node (lf 114912724082829) (lf 1130525562327777302) (lf 114912724082829) (lf 114912724082829)) (lf 8121147447) (lf 963853890255241240))) (node (node (node (lf 4630618117) (lf 7527082324569524437036) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 9150593972437638709312) (lf 3154468903) (lf 3154468903)) (node (lf 9076770979996205891734) (lf 1130534363252768862) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522869)) (node (node (lf 14161240211) (lf 1008900881645305900) (lf 14161240211) (lf 14161240211)) (node (lf 450585) (lf 9150548947436481200212) (lf 450585) (lf 450585)) (node (lf 15101272273) (lf 7231799293808627335180) (lf 15101272273) (lf 15101272273)) (lf 3342703)) (node (node (lf 32437673631771) (lf 1116991671688183860) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161584323) (lf 1130494775062216712) (lf 14161584323) (lf 14161584323)) (node (lf 7315497005) (lf 7969930278730879074340) (lf 7315497005) (lf 7315497005)) (lf 810731501850624024)) (node (node (lf 12148121765) (lf 864793389076840506) (lf 12148121765) (lf 12148121765)) (node (lf 1663175) (lf 1130494776941264932) (lf 1663175) (lf 1663175)) (lf 13872496543863466164312) (lf 7822194192156302082076))) (node (node (node (lf 581639) (lf 102266124582956) (lf 581639) (lf 581639)) (node (lf 16107577516) (lf 126458065109076) (lf 16107577516) (lf 16107577516)) (node (lf 119311441764505) (lf 6272631650169745866760) (lf 119311441764505) (lf 119311441764505)) (lf 3162439)) (node (node (lf 117108525703317) (lf 7527109350565335220276) (lf 117108525703317) (lf 117108525703317)) (node (lf 33539064422427) (lf 1035945568885227606) (lf 33539064422427) (lf 33539064422427)) (node (lf 15168209060) (lf 7969732111551181389844) (lf 15168209060) (lf 15168209060)) (lf 3473785)) (node (node (lf 33537051025429) (lf 8264979114614571089974) (lf 33537051025429) (lf 33537051025429)) (node (lf 14295801989) (lf 1130494775330652172) (lf 14295801989) (lf 14295801989)) (node (lf 132507192074417) (lf 8781650069469870669862) (lf 132507192074417) (lf 132507192074417)) (lf 837753100688637976)) (node (node (lf 401447) (lf 8265060181606887161914) (lf 401447) (lf 401447)) (node (lf 132506252353741) (lf 1130525563401519142) (lf 132506252353741) (lf 132506252353741)) (lf 210014640652382) (lf 9150395794262824747036))) (node (node (node (lf 81000834017446539126980612) (lf 112161729380396) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 15033253984) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 7969759126551875895304) (lf 50033349713947) (lf 50033349713947)) (lf 3375445)) (node (node (lf 84022336846697872777953286) (lf 8855301945472603127860) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362575925) (lf 1080990361923141722) (lf 4362575925) (lf 4362575925)) (node (lf 8781695141208057757862) (lf 7010456384819777716246) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506559)) (node (node (lf 4228112407) (lf 12214550582) (lf 4228112407) (lf 4228112407)) (node (lf 12175256454401242972170) (lf 1130500273425743892) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 2023651) (lf 8560262138778398425162) (lf 2023651) (lf 2023651)) (lf 126454038577176)) (node (node (lf 58827026571307) (lf 8855473085556978401338) (lf 58827026571307) (lf 58827026571307)) (node (lf 12544308434414017740820) (lf 1130522265537675312) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178765) (lf 9150449837458353291292)))) (node (node (node (node (lf 1335429) (lf 1008892085552283676) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307602444) (lf 8265096213702441074752) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232641372183) (lf 1130517869235929162) (lf 52232641372183) (lf 52232641372183)) (lf 3293467)) (node (node (lf 1204243) (lf 8855392013067104190508) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 8486511192379956658252) (lf 135802505322647) (lf 135802505322647)) (node (lf 15034212566) (lf 6124985642184786214924) (lf 15034212566) (lf 15034212566)) (lf 3490145)) (node (node (lf 5972893705) (lf 8265096207105371308084) (lf 5972893705) (lf 5972893705)) (node (lf 4362592305) (lf 138001460928574) (lf 4362592305) (lf 4362592305)) (node (lf 61030076604459) (lf 8191327230915257237530) (lf 61030076604459) (lf 61030076604459)) (lf 7527046284777389129752)) (node (node (lf 15235063971) (lf 963870382929657910) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301381) (lf 1130494776270176282) (lf 121510062301381) (lf 121510062301381)) (lf 7986798679) (lf 8855446045267516456984))) (node (node (node (lf 10000343173) (lf 8486313016404165951532) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 1080969471202246720) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 6493884492663606050824) (lf 53332287348821) (lf 53332287348821)) (lf 3473723)) (node (node (lf 46731190542357) (lf 1080958476085968940) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362510361) (lf 1080980466318393428) (lf 4362510361) (lf 4362510361)) (node (lf 1892579) (lf 8560027917512914272268) (lf 1892579) (lf 1892579)) (lf 3457393)) (node (node (lf 85231410240267290920763402) (lf 1035926877456089140) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 1130511267736879112) (lf 14161633475) (lf 14161633475)) (node (lf 7584211047) (lf 6494019617145101828134) (lf 7584211047) (lf 7584211047)) (lf 8855247886883911794712)) (node (node (lf 6912532515) (lf 8855301948771138011194) (lf 6912532515) (lf 6912532515)) (node (lf 1958087) (lf 1130512369127571492) (lf 1958087) (lf 1958087)) (lf 136905708339416) (lf 8855211860285916020764))) (node (node (node (lf 10201669764) (lf 8486340038001930223660) (lf 10201669764) (lf 10201669764)) (node (lf 3691421747) (lf 14362034262) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930389) (lf 7969732104954111623176) (lf 136904298930389) (lf 136904298930389)) (lf 3293511)) (node (node (lf 99516339626117) (lf 8486340042399976734772) (lf 99516339626117) (lf 99516339626117)) (node (lf 32439015923739) (lf 8486511197877514797142) (lf 32439015923739) (lf 32439015923739)) (node (lf 65428391780423) (lf 8191210134026410508308) (lf 65428391780423) (lf 65428391780423)) (lf 3375485)) (node (node (lf 10537361549) (lf 9150422830154240180278) (lf 10537361549) (lf 10537361549)) (node (lf 1468229558381068294) (lf 1130507969470382092) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 132507124760752) (lf 8191327239711350259754) (lf 132507124760752) (lf 132507124760752)) (lf 7896071238244798824472)) (node (node (lf 860199) (lf 954865382698156090) (lf 860199) (lf 860199)) (node (lf 6107603027) (lf 1130511270018580522) (lf 6107603027) (lf 6107603027)) (lf 3195139) (lf 8855256896282189807644))) (node (node (node (lf 112711552835717) (lf 123156845821996) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025196665124454420) (lf 131956831289446) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1558295504352788506) (lf 8781442887394336833544) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3539285)) (node (node (lf 84023517546408279781031942) (lf 117659824472116) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094074909) (lf 1117024657037197402) (lf 4094074909) (lf 4094074909)) (node (lf 1908841) (lf 7453232285785140805654) (lf 1908841) (lf 1908841)) (lf 100062672109575)) (node (node (lf 15100780697) (lf 131953610063926) (lf 15100780697) (lf 15100780697)) (node (lf 13758980291) (lf 1130517865612050452) (lf 13758980291) (lf 13758980291)) (node (lf 2056403) (lf 8781650092559614853200) (lf 2056403) (lf 2056403)) (lf 7822338305145354944536)) (node (node (lf 90068884478223274941366282) (lf 116561118134336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530389) (lf 1130534360165761072) (lf 119311307530389) (lf 119311307530389)) (lf 3162383) (lf 10469720092)))) (node (node (node (node (lf 1597603) (lf 9150620974244193681436) (lf 1597603) (lf 1597603)) (node (lf 96768634470564) (lf 963875879414054976) (lf 96768634470564) (lf 96768634470564)) (node (lf 119311441748119) (lf 1130534361910591562) (lf 119311441748119) (lf 119311441748119)) (lf 3309863)) (node (node (lf 5570256915) (lf 963864885371519020) (lf 5570256915) (lf 5570256915)) (node (lf 1107986125593821334) (lf 8855473095452583051340) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 193520556818520) (lf 7231790286609372577804) (lf 193520556818520) (lf 193520556818520)) (lf 3457383)) (node (node (lf 14563877015) (lf 9150539922645040398388) (lf 14563877015) (lf 14563877015)) (node (lf 4765294659) (lf 138003608412254) (lf 4765294659) (lf 4765294659)) (node (lf 13355938164705535279146) (lf 7674593222366639472676) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 9150359763266782461976)) (node (node (lf 12013887651) (lf 100062672404534) (lf 12013887651) (lf 12013887651)) (node (lf 936861435992506508) (lf 1130511268944838682) (lf 936861435992506508) (lf 936861435992506508)) (lf 16712130775) (lf 1116976278525526040))) (node (node (node (lf 11074117765) (lf 6863008545114027376684) (lf 11074117765) (lf 11074117765)) (node (lf 7583703087) (lf 117661435084876) (lf 7583703087) (lf 7583703087)) (node (lf 53332287348761) (lf 8559919828922833928200) (lf 53332287348761) (lf 53332287348761)) (lf 3244351)) (node (node (lf 83418980732527781374738436) (lf 7084369478396991160372) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120606745) (lf 8855446078252865290324) (lf 8120606745) (lf 8120606745)) (node (lf 15504007331) (lf 7969786150348663422988) (lf 15504007331) (lf 15504007331)) (lf 3424627)) (node (node (lf 85232590957989897410068490) (lf 1116991671688314932) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11953868503918561476612) (lf 1130522262853320712) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16108085478) (lf 8781442903887011250214) (lf 16108085478) (lf 16108085478)) (lf 100065759117336)) (node (node (lf 12215181474) (lf 117660227125306) (lf 12215181474) (lf 12215181474)) (node (lf 62128917192781) (lf 1130534359360454692) (lf 62128917192781) (lf 62128917192781)) (lf 892989) (lf 98966515908636))) (node (node (node (lf 106507) (lf 7527136367765052981292) (lf 106507) (lf 106507)) (node (lf 12550840499) (lf 131955757547606) (lf 12550840499) (lf 12550840499)) (node (lf 1117015867454570708) (lf 6494001586253917896712) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260747)) (node (node (lf 6641530511650192507012) (lf 105565196386356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1126004372998078634) (lf 1035945569153761366) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 128108608643239) (lf 8560181044298291658772) (lf 128108608643239) (lf 128108608643239)) (lf 3473789)) (node (node (lf 10537312397) (lf 8265006136212335362102) (lf 10537312397) (lf 10537312397)) (node (lf 15503777987) (lf 1130525561656688652) (lf 15503777987) (lf 15503777987)) (node (lf 958547) (lf 8781695110963702595632) (lf 958547) (lf 958547)) (lf 864774698452910104)) (node (node (lf 303113) (lf 1035930175722438714) (lf 303113) (lf 303113)) (node (lf 14295916691) (lf 1130522265135022122) (lf 14295916691) (lf 14295916691)) (lf 3318163) (lf 837755298638151708))) (node (node (node (lf 112161729912964) (lf 136350985551916) (lf 112161729912964) (lf 112161729912964)) (node (lf 99517749035156) (lf 136355548954736) (lf 99517749035156) (lf 99517749035156)) (node (lf 14832804045) (lf 7674755336560062316552) (lf 14832804045) (lf 14832804045)) (lf 3490135)) (node (node (lf 100065759912082) (lf 12080463924) (lf 100065759912082) (lf 100065759912082)) (node (lf 4362592311) (lf 1080987063388291168) (lf 4362592311) (lf 4362592311)) (node (lf 8121098345) (lf 7453340372176197894166) (lf 8121098345) (lf 8121098345)) (lf 6641530511643681980440)) (node (node (lf 15033663640) (lf 918834385582129206) (lf 15033663640) (lf 15033663640)) (node (lf 59928820162635) (lf 1130493676490096662) (lf 59928820162635) (lf 59928820162635)) (lf 1728691) (lf 918817893981454360)) (node (node (lf 102266125508770) (lf 126456722931776) (lf 102266125508770) (lf 102266125508770)) (node (lf 119311307415701) (lf 1130517868430622782) (lf 119311307415701) (lf 119311307415701)) (lf 3293455) (lf 131951865233436))))) (node (node (node (node (node (lf 548869) (lf 8855392004271011168284) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 918839883140268096) (lf 1417261) (lf 1417261)) (node (lf 990909030104334484) (lf 1130525565414785092) (lf 990909030104334484) (lf 990909030104334484)) (lf 3211543)) (node (node (lf 9961448981879765155846) (lf 918828889097732140) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 4228309015) (lf 9150539935839179931724) (lf 4228309015) (lf 4228309015)) (node (lf 53332690034775) (lf 8560262102494514708488) (lf 53332690034775) (lf 53332690034775)) (lf 3490139)) (node (node (lf 1253401) (lf 8265060178308352278580) (lf 1253401) (lf 1253401)) (node (lf 106115691405495) (lf 137997837049864) (lf 106115691405495) (lf 106115691405495)) (node (lf 136355549880550) (lf 7674755344256643710998) (lf 136355549880550) (lf 136355549880550)) (lf 8855139800492854706200)) (node (node (lf 2885984291) (lf 954863182601158710) (lf 2885984291) (lf 2885984291)) (node (lf 12249124497688531337228) (lf 1130512368188047382) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2023543) (lf 9150539907251877609496))) (node (node (node (lf 4630585349) (lf 6862999537914772619308) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 1116998268757950528) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061571270) (lf 1130525566756962392) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391789)) (node (node (lf 10403111059) (lf 1080958476085837868) (lf 10403111059) (lf 10403111059)) (node (lf 3691421721) (lf 8265105231896812109908) (lf 3691421721) (lf 3691421721)) (node (lf 15101321425) (lf 8191020978444014092300) (lf 15101321425) (lf 15101321425)) (lf 3506539)) (node (node (lf 14563877001) (lf 1035926877187555380) (lf 14563877001) (lf 14563877001)) (node (lf 6644392003) (lf 1130488177992351752) (lf 6644392003) (lf 6644392003)) (node (lf 7315742765) (lf 7969786163542802956324) (lf 7315742765) (lf 7315742765)) (lf 7527082313574408159256)) (node (node (lf 11611185315) (lf 1116992771199942710) (lf 11611185315) (lf 11611185315)) (node (lf 1712327) (lf 1130525562596212762) (lf 1712327) (lf 1712327)) (lf 1117028512710705334) (lf 7084324429206577840156))) (node (node (node (lf 73735) (lf 819749696221659180) (lf 73735) (lf 73735)) (node (lf 91882494649641645491191824) (lf 136353133035596) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526963769369) (lf 7674521149379438624776) (lf 66526963769369) (lf 66526963769369)) (lf 3178821)) (node (node (lf 117108525670547) (lf 819754095341912116) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 1080980466318524500) (lf 1531963) (lf 1531963)) (node (lf 15571108036) (lf 8560262104693537964044) (lf 15571108036) (lf 15571108036)) (lf 3408249)) (node (node (lf 12483518610) (lf 7822257256844736544822) (lf 12483518610) (lf 12483518610)) (node (lf 14295867589) (lf 1130488178260787212) (lf 14295867589) (lf 14295867589)) (node (lf 13577312605488510992432) (lf 8191327237512327004198) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 9150404799263056248856)) (node (node (lf 3288653861) (lf 131953878499386) (lf 3288653861) (lf 3288653861)) (node (lf 1513271053890756624) (lf 1130514568285077542) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 7986864191) (lf 8486313007608072929308))) (node (node (node (lf 42334217805837) (lf 864785693569187884) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 16107044954) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454554264) (lf 8560036922513145774088) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3211601)) (node (node (lf 7822230220957885309060) (lf 8265006135112823734324) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094124085) (lf 1080987063388209242) (lf 4094124085) (lf 4094124085)) (node (lf 131407143297191) (lf 8781587009179482718228) (lf 131407143297191) (lf 131407143297191)) (lf 3408255)) (node (node (lf 2080595991) (lf 112162400469046) (lf 2080595991) (lf 2080595991)) (node (lf 50032947060803) (lf 1130493676355878932) (lf 50032947060803) (lf 50032947060803)) (node (lf 679987) (lf 8191327254005001420868) (lf 679987) (lf 679987)) (lf 117657945423896)) (node (node (lf 7046832137) (lf 1008908578226700346) (lf 7046832137) (lf 7046832137)) (node (lf 48933972254741) (lf 1130512369932877872) (lf 48933972254741) (lf 48933972254741)) (lf 3178761) (lf 9150422815860589019164)))) (node (node (node (node (lf 548899) (lf 85769021243420) (lf 548899) (lf 548899)) (node (lf 24741897609229) (lf 8855355995265201438784) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 1130525565549002822) (lf 52232775721031) (lf 52232775721031)) (lf 3195163)) (node (node (lf 3288473609) (lf 8265096202707324796972) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 1035940071327088716) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087583) (lf 5534689831825006821388) (lf 6376087583) (lf 6376087583)) (lf 3375457)) (node (node (lf 5972893719) (lf 9150503893848021368884) (lf 5972893719) (lf 5972893719)) (node (lf 12819316918) (lf 137999850315814) (lf 12819316918) (lf 12819316918)) (node (lf 59930564976683) (lf 7969732114849716273178) (lf 59930564976683) (lf 59930564976683)) (lf 6862963498122637312024)) (node (node (lf 11208532131) (lf 9150539923744552026166) (lf 11208532131) (lf 11208532131)) (node (lf 121509793849541) (lf 1130531059885998102) (lf 121509793849541) (lf 121509793849541)) (lf 974951) (lf 1008889885857890328))) (node (node (node (lf 2483200005) (lf 7822230229749414133804) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 1035933474525855808) (lf 4228243499) (lf 4228243499)) (node (lf 9076798002144061472918) (lf 1130534363923857512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3359035)) (node (node (lf 7748434236364146507923) (lf 9150593961442522431532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 991287) (lf 1008922871206723668) (lf 991287) (lf 991287)) (node (lf 1013431976714764496) (lf 7453160222693544607756) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375473)) (node (node (lf 50029725442067) (lf 1008905279691817012) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235326147) (lf 1130496974085505032) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 8560262117887677497380) (lf 1957999) (lf 1957999)) (lf 8264952076524132401176)) (node (node (lf 11611185285) (lf 8265006138411358617658) (lf 11611185285) (lf 11611185285)) (node (lf 1827019) (lf 1130496975964553252) (lf 1827019) (lf 1827019)) (lf 136905708339416) (lf 774704903854850076))) (node (node (node (lf 1122313) (lf 7527109346167288709164) (lf 1122313) (lf 1122313)) (node (lf 16107700401) (lf 14227947604) (lf 16107700401) (lf 16107700401)) (node (lf 136904298930391) (lf 6493992579054663139336) (lf 136904298930391) (lf 136904298930391)) (lf 3211591)) (node (node (lf 99516071190661) (lf 7822257255745224917044) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638576115755) (lf 117654858448982) (lf 34638576115755) (lf 34638576115755)) (node (lf 15570862244) (lf 7969741118750436147220) (lf 15570862244) (lf 15570862244)) (lf 3506553)) (node (node (lf 1279055281468424212) (lf 8486340043499488362550) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 954875284410613892) (lf 1130496974353940492) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132506789224625) (lf 8781695105466144456742) (lf 132506789224625) (lf 132506789224625)) (lf 9150422813661565763608)) (node (node (lf 3288653833) (lf 8486421110491804434490) (lf 3288653833) (lf 3288653833)) (node (lf 131956429430988) (lf 1130534359494672422) (lf 131956429430988) (lf 131956429430988)) (lf 210014640652350) (lf 6863008536317934354460))) (node (node (node (lf 81000834017453136398098442) (lf 116559775957036) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3557187605) (lf 131956428636256) (lf 3557187605) (lf 3557187605)) (node (lf 1558297154224275530) (lf 7453277314084833198088) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391829)) (node (node (lf 84023517438318590189256710) (lf 9150449850652492824628) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362575917) (lf 1117019159478976602) (lf 4362575917) (lf 4362575917)) (node (lf 9076843046387410583718) (lf 8191048005539336503318) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539327)) (node (node (lf 6375596055) (lf 123157516910646) (lf 6375596055) (lf 6375596055)) (node (lf 12175328511995280900106) (lf 1130507970007253012) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 2023635) (lf 8781623067663315697738) (lf 2023635) (lf 2023635)) (lf 10201415704)) (node (node (lf 58827831877675) (lf 1080966172667363386) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308436063486509076) (lf 1130525564072607792) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3195149) (lf 112160655638556)))) (node (node (node (node (lf 1597573) (lf 9150593952646429409308) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 8486457142587358347328) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151174) (lf 1130522267282505802) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3440925)) (node (node (lf 1812111379) (lf 9150539918246993887276) (lf 1812111379) (lf 1812111379)) (node (lf 855784546461073558) (lf 1008918473831350348) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843297) (lf 6272559594774731063308) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 10268893333) (lf 8486457135990288580660) (lf 10268893333) (lf 10268893333)) (node (lf 12953575601) (lf 138001997799494) (lf 12953575601) (lf 12953575601)) (node (lf 58830516477995) (lf 8781623041275036631066) (lf 58830516477995) (lf 58830516477995)) (lf 7822194189957278826520)) (node (node (lf 11476983971) (lf 9150548930943806783542) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 1130496975293464602) (lf 114912724033677) (lf 114912724033677)) (lf 7986798647) (lf 9150593950447406153752))) (node (node (node (lf 11074084997) (lf 810742498040643628) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 1116998268758081600) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882133) (lf 7231754255613330292744) (lf 66526426882133) (lf 66526426882133)) (lf 3506491)) (node (node (lf 46732801155093) (lf 1116987273641803820) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120705077) (lf 1117009263874228308) (lf 8120705077) (lf 8120705077)) (node (lf 1859779) (lf 6494001588452941152268) (lf 1859779) (lf 1859779)) (lf 3482023)) (node (node (lf 85232590831888008332066826) (lf 8855473082258443518004) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 1130512367248523272) (lf 15235375299) (lf 15235375299)) (node (lf 7449960551) (lf 7453277330577507614758) (lf 7449960551) (lf 7449960551)) (lf 9150395792063801491480)) (node (node (lf 6912663591) (lf 9150449853951027707962) (lf 6912663591) (lf 6912663591)) (node (lf 1958111) (lf 1130514568150859812) (lf 1958111) (lf 1958111)) (lf 16712007896) (lf 9150359765465805717532))) (node (node (node (lf 1122436) (lf 837764095804915756) (lf 1122436) (lf 1122436)) (node (lf 3959857203) (lf 123159664394326) (lf 3959857203) (lf 3959857203)) (node (lf 123709622493337) (lf 8560027915313891016712) (lf 123709622493337) (lf 123709622493337)) (lf 3342663)) (node (node (lf 117108525670533) (lf 837768493851426868) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584834534455804051498) (lf 1008923971389489238) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 61029808136231) (lf 7453367392674450538516) (lf 61029808136231) (lf 61029808136231)) (lf 3391869)) (node (node (lf 14832345243) (lf 105565330604086) (lf 14832345243) (lf 14832345243)) (node (lf 1468229559387742214) (lf 1130512367516958732) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1085498367650955440) (lf 8191327243009885143088) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 864774697379168280)) (node (node (lf 7046750217) (lf 9150539925943575281722) (lf 7046750217) (lf 7046750217)) (node (lf 6107619411) (lf 1130512369530224682) (lf 6107619411) (lf 6107619411)) (lf 3219847) (lf 9150404801462079504412))) (node (node (node (lf 112711552966797) (lf 126455380754476) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517816152213) (lf 136354877866086) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305045) (lf 7969849198544423469064) (lf 15101305045) (lf 15101305045)) (lf 3359063)) (node (node (lf 100615582834835) (lf 12080332852) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094009373) (lf 1035951066711900256) (lf 4094009373) (lf 4094009373)) (node (lf 66528037642343) (lf 7969741119849947774998) (lf 66528037642343) (lf 66528037642343)) (lf 100062672109579)) (node (node (lf 15101075613) (lf 136351656640566) (lf 15101075613) (lf 15101075613)) (node (lf 13691871426) (lf 1130525562193559572) (lf 13691871426) (lf 13691871426)) (node (lf 2056371) (lf 8560289168072744091736) (lf 2056371) (lf 2056371)) (lf 7896125281440327368728)) (node (node (lf 90068884532267570048622602) (lf 117660629778496) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510330785989) (lf 1130511271360757822) (lf 121510330785989) (lf 121510330785989)) (lf 3211535) (lf 123155772080156)))) (node (node (node (node (lf 106663500726404) (lf 1080949679992946716) (lf 106663500726404) (lf 106663500726404)) (node (lf 96768634470540) (lf 1008911876090445888) (lf 96768634470540) (lf 96768634470540)) (node (lf 122610110881943) (lf 999913474338046032) (lf 122610110881943) (lf 122610110881943)) (lf 3195179)) (node (node (lf 10134659219) (lf 9150548925446248644652) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220062870) (lf 9150621000632472748108) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 193520556769360) (lf 7305577262904345001996) (lf 193520556769360) (lf 193520556769360)) (lf 3359083)) (node (node (lf 119307280507017) (lf 963869282344288308) (lf 119307280507017) (lf 119307280507017)) (node (lf 5033730115) (lf 138004682154094) (lf 5033730115) (lf 5033730115)) (node (lf 13355929156955920744490) (lf 7969741127546529169444) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 6715425574329711493144)) (node (node (lf 15235113123) (lf 1116992771199811638) (lf 15235113123) (lf 15235113123)) (node (lf 990906280989769868) (lf 1130512368456482842) (lf 990906280989769868) (lf 990906280989769868)) (lf 16712130743) (lf 9150666008041444212760))) (node (node (node (lf 13221601413) (lf 7084369473998944649260) (lf 13221601413) (lf 13221601413)) (node (lf 4362477613) (lf 13690945612) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882073) (lf 5534689829625983565832) (lf 66526426882073) (lf 66526426882073)) (lf 3277119)) (node (node (lf 86321931657363) (lf 100067638165556) (lf 86321931657363) (lf 86321931657363)) (node (lf 532505) (lf 9150593983432754987092) (lf 532505) (lf 532505)) (node (lf 15638225093) (lf 8560081960708442816524) (lf 15638225093) (lf 15638225093)) (lf 3473779)) (node (node (lf 102814874558611) (lf 9150666023434607001652) (lf 102814874558611) (lf 102814874558611)) (node (lf 1459208065340948484) (lf 1130525561388253192) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1974385) (lf 7453340380972290916390) (lf 1974385) (lf 1974385)) (lf 7527091320773662916632)) (node (node (lf 15436406946) (lf 12482986042) (lf 15436406946) (lf 15436406946)) (node (lf 1513271053890756684) (lf 1130496976098770982) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 208914994790460) (lf 7527082315773431414812))) (node (node (node (lf 221195) (lf 7822284272944942678060) (lf 221195) (lf 221195)) (node (lf 12148170915) (lf 136353804124246) (lf 12148170915) (lf 12148170915)) (node (lf 1008925627905638552) (lf 7453232278088559411208) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3293515)) (node (node (lf 7822122132367603810436) (lf 7527136372163099492404) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1126004372998078618) (lf 1080981565830152278) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 131407277777063) (lf 7674755343157132083220) (lf 131407277777063) (lf 131407277777063)) (lf 3506557)) (node (node (lf 14832345237) (lf 8486367065097252634678) (lf 14832345237) (lf 14832345237)) (node (lf 127008023044291) (lf 1044912087216488460) (lf 127008023044291) (lf 127008023044291)) (node (lf 974947) (lf 7969885257028256448574) (lf 974947) (lf 974947)) (lf 8855301930079440338968)) (node (node (lf 860197) (lf 102261695660090) (lf 860197) (lf 860197)) (node (lf 14430134467) (lf 1130525563669954602) (lf 14430134467) (lf 14430134467)) (lf 3350935) (lf 8264979100320919928860))) (node (node (node (lf 112161730035853) (lf 7822338316140471222316) (lf 112161730035853) (lf 112161730035853)) (node (lf 12148048020) (lf 8265096220299510841420) (lf 12148048020) (lf 12148048020)) (node (lf 14832803997) (lf 7969903241739952013320) (lf 14832803997) (lf 14832803997)) (lf 3359067)) (node (node (lf 117657945956498) (lf 131953475846196) (lf 117657945956498) (lf 117657945956498)) (node (lf 4228341815) (lf 1117015860944126048) (lf 4228341815) (lf 4228341815)) (node (lf 16175145191) (lf 7969849206241004863510) (lf 16175145191) (lf 16175145191)) (lf 6715317487938654404632)) (node (node (lf 15033958556) (lf 8265060179407863906358) (lf 15033958556) (lf 15033958556)) (node (lf 44535388921869) (lf 1130494776001740822) (lf 44535388921869) (lf 44535388921869)) (lf 1126035161941164210) (lf 9150503878454858579992)) (node (node (lf 11544125602) (lf 12885770304) (lf 11544125602) (lf 11544125602)) (node (lf 121510330671253) (lf 1130525565012131902) (lf 121510330671253) (lf 121510330671253)) (lf 3326223) (lf 136349911810076))))) (node (node (node (node (node (lf 548871) (lf 9150539909450900865052) (lf 548871) (lf 548871)) (node (lf 26941055131685) (lf 8265060184905422045248) (lf 26941055131685) (lf 26941055131685)) (node (lf 990910679573102740) (lf 1130534361507938372) (lf 990910679573102740) (lf 990910679573102740)) (lf 3227927)) (node (node (lf 1140957193) (lf 8855355984270085161004) (lf 1140957193) (lf 1140957193)) (node (lf 3691307031) (lf 963882476483821644) (lf 3691307031) (lf 3691307031)) (node (lf 6510338139) (lf 8781623031379431981064) (lf 6510338139) (lf 6510338139)) (lf 3211615)) (node (node (lf 13745439023113) (lf 8486421107193269551156) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565935583414) (lf 137998105485324) (lf 105565935583414) (lf 105565935583414)) (node (lf 61030211084387) (lf 7969930271034297679894) (lf 61030211084387) (lf 61030211084387)) (lf 9150287705672744402968)) (node (node (lf 2886000675) (lf 8265096208204882935862) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 1130514567211335702) (lf 114912724082885) (lf 114912724082885)) (lf 991351) (lf 963853889181499416))) (node (node (node (lf 1409392645) (lf 7084360466799689891884) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 8486511185782886891584) (lf 4228259887) (lf 4228259887)) (node (lf 8191327264458147414166) (lf 1130534362850115672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3457325)) (node (node (lf 12013723795) (lf 1116987273641672748) (lf 12013723795) (lf 12013723795)) (node (lf 8120623157) (lf 963886875604074580) (lf 8120623157) (lf 8120623157)) (node (lf 15101305049) (lf 8559955859918876213260) (lf 15101305049) (lf 15101305049)) (lf 3539307)) (node (node (lf 972861642219094152) (lf 98963160776756) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13356277955) (lf 1130493675550572552) (lf 13356277955) (lf 13356277955)) (node (lf 7584194637) (lf 7969849213937586257956) (lf 7584194637) (lf 7584194637)) (lf 7822230218754297856024)) (node (node (lf 12148056227) (lf 105565599039546) (lf 12148056227) (lf 12148056227)) (node (lf 1827025) (lf 1130531060154433562) (lf 1827025) (lf 1827025)) (lf 2039929) (lf 94568469331996))) (node (node (node (lf 188423) (lf 8264961094718503436332) (lf 188423) (lf 188423)) (node (lf 132504104607917) (lf 117661971955796) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709622509781) (lf 7969669054559328321544) (lf 123709622509781) (lf 123709622509781)) (lf 3195205)) (node (node (lf 117110136283283) (lf 9150404814656219037748) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638710399019) (lf 1117009263874359380) (lf 34638710399019) (lf 34638710399019)) (node (lf 15571108004) (lf 7674521155976508391444) (lf 15571108004) (lf 15571108004)) (lf 3424633)) (node (node (lf 1286173) (lf 7896044233139708969014) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 738667312554737676) (lf 117111747289221) (lf 117111747289221)) (node (lf 13577312605488510795824) (lf 8560262118987189125158) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 7822257240352062128152)) (node (node (lf 319525) (lf 136351925076026) (lf 319525) (lf 319525)) (node (lf 16174948557) (lf 1130517866820010022) (lf 16174948557) (lf 16174948557)) (lf 7986733119) (lf 810733701947621404))) (node (node (node (lf 80999653353768227677749252) (lf 8855301941074556616748) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 16643981402) (lf 12550824099) (lf 12550824099)) (node (lf 52232909905995) (lf 8781397851398063046664) (lf 52232909905995) (lf 52232909905995)) (lf 3244369)) (node (node (lf 1237015) (lf 8486367063997741006900) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 1117015860944044122) (lf 4094124077) (lf 4094124077)) (node (lf 9076870068535266394310) (lf 8191327227616722354196) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3441023)) (node (node (lf 4228112411) (lf 116560447045686) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 1130494775867523092) (lf 58829979623499) (lf 58829979623499)) (node (lf 13651122103079349665842) (lf 8560262136579375169606) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 10201284632)) (node (node (lf 860169) (lf 9150593969139103825978) (lf 860169) (lf 860169)) (node (lf 12544308436063486623812) (lf 1130514568956166192) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3211529) (lf 105563585773596)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548650524) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 7896161332227578953792) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 1130531063107223622) (lf 52232775720983) (lf 52232775720983)) (lf 3244315)) (node (node (lf 5435957257) (lf 8486457131592242069548) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 112157300310092) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913153249393756520478) (lf 5682263784414951669772) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3408225)) (node (node (lf 1677893641) (lf 7896161325630509187124) (lf 1677893641) (lf 1677893641)) (node (lf 1581121) (lf 138000118751274) (lf 1581121) (lf 1581121)) (node (lf 61030076801099) (lf 7010510430214329516058) (lf 61030076801099) (lf 61030076801099)) (lf 7084324427007554584600)) (node (node (lf 11476967587) (lf 963870381855916086) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 1130534358420930582) (lf 112713566560397) (lf 112713566560397)) (lf 974935) (lf 83569997987864))) (node (node (node (lf 4630683653) (lf 810742496966901804) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 8855473088855513284672) (lf 7449468971) (lf 7449468971)) (node (lf 9076798001593970114710) (lf 5460866824533992112136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391803)) (node (node (lf 1220629) (lf 1035922479409578028) (lf 1220629) (lf 1220629)) (node (lf 8120623129) (lf 1035944469373599828) (lf 8120623129) (lf 8120623129)) (node (lf 1859683) (lf 7674521151578461880332) (lf 1859683) (lf 1859683)) (lf 3408241)) (node (node (lf 50031738724379) (lf 8855446060660679245876) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 1130500272620437512) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929895) (lf 8781623046772594769956) (lf 62129856929895) (lf 62129856929895)) (lf 8486313005409049673752)) (node (node (lf 12148056197) (lf 8486367067296275890234) (lf 12148056197) (lf 12148056197)) (node (lf 1958091) (lf 1130500274499485732) (lf 1958091) (lf 1958091)) (lf 16712122600) (lf 8486276978811053899804))) (node (node (node (lf 9739988966106397196292) (lf 837764094731173932) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131954281685164) (lf 131955623329876) (lf 131954281685164) (lf 131954281685164)) (node (lf 123709622509721) (lf 7453223270889304653832) (lf 123709622509721) (lf 123709622509721)) (lf 3227975)) (node (node (lf 117108257235077) (lf 837768492777685044) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576115739) (lf 1080981565830021206) (lf 34638576115739) (lf 34638576115739)) (node (lf 1892455) (lf 7969786154746709934100) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 1279055281468375052) (lf 837769593363054646) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1630279) (lf 792710508083281932) (lf 1630279) (lf 1630279)) (node (lf 132507124957392) (lf 7969786166841337839658) (lf 132507124957392) (lf 132507124957392)) (lf 105563317338136)) (node (node (lf 7046832167) (lf 918836585679126586) (lf 7046832167) (lf 7046832167)) (node (lf 1728595) (lf 1130500274902138922) (lf 1728595) (lf 1728595)) (lf 210014640521278) (lf 100066027552796))) (node (node (node (lf 95118293049477) (lf 117659287601196) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094074901) (lf 136354475212896) (lf 4094074901) (lf 4094074901)) (node (lf 1558297154224275482) (lf 7969786148149640167432) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424597)) (node (node (lf 84023517546404981246148614) (lf 112162266251316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575901) (lf 131948912394330) (lf 4362575901) (lf 4362575901)) (node (lf 9076870068535266164902) (lf 6125057705276382412822) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 83569997447179)) (node (node (lf 6375858207) (lf 126456051843126) (lf 6375858207) (lf 6375858207)) (node (lf 12175328519691929477130) (lf 1130512368053829652) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 2023603) (lf 8191327260602071187536) (lf 2023603) (lf 2023603)) (lf 131951596797976)) (node (node (lf 58827831894059) (lf 1116994970223198266) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510599237843) (lf 1044931878425788464) (lf 121510599237843) (lf 121510599237843)) (lf 3244301) (lf 116558702215196)))) (node (node (node (node (lf 1335443) (lf 1035913683316555804) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 954868681233039424) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151126) (lf 1130525565817438282) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522845)) (node (node (lf 1812127763) (lf 963864884297777196) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220161190) (lf 8855446073854818779212) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690018385) (lf 6493920523659648335884) (lf 53332690018385) (lf 53332690018385)) (lf 3408231)) (node (node (lf 119307280507029) (lf 954862084163272756) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953567408) (lf 138002266234954) (lf 12953567408) (lf 12953567408)) (node (lf 13355938164705535475786) (lf 6494001601647080685604) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 774702705905336344)) (node (node (lf 12013854883) (lf 1008906378532306998) (lf 12013854883) (lf 12013854883)) (node (lf 121509793800333) (lf 1130500273828397082) (lf 121509793800333) (lf 121509793800333)) (lf 7986667575) (lf 1035911484293300248))) (node (node (node (lf 13221568645) (lf 8855247897879028072492) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 9150666030031676768320) (lf 1450033) (lf 1450033)) (node (lf 48934106603545) (lf 7453115184498247565320) (lf 48934106603545) (lf 48934106603545)) (lf 3522875)) (node (node (lf 46732801187861) (lf 9150666019036560490540) (lf 46732801187861) (lf 46732801187861)) (node (lf 434201) (lf 8486511196778003169364) (lf 434201) (lf 434201)) (node (lf 1859747) (lf 8560036924712169029644) (lf 1859747) (lf 1859747)) (lf 3359091)) (node (node (lf 85232590957989897477251082) (lf 9150620987438333214772) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8338874188302428700867) (lf 1130514566271811592) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13503521126143666995246) (lf 7969786164642314584102) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 6863008534118911098904)) (node (node (lf 88859811120685952352403462) (lf 112162668904506) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1071978771065159878) (lf 1130517866685792292) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 2056379) (lf 6862999529118679597084))) (node (node (node (lf 10201669764) (lf 8855274919476792344620) (lf 10201669764) (lf 10201669764)) (node (lf 3959873587) (lf 126458199326806) (lf 3959873587) (lf 3959873587)) (node (lf 136903762026649) (lf 8781388844198808289288) (lf 136903762026649) (lf 136903762026649)) (lf 3195211)) (node (node (lf 117110136348821) (lf 8855274923874838855732) (lf 117110136348821) (lf 117110136348821)) (node (lf 11584834534455804051482) (lf 8855446079352376918102) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 108203214782563847118798918) (lf 7674728321559367811092) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3416479)) (node (node (lf 86322065875085) (lf 7527136373262611120182) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504384708614) (lf 1130514566540247052) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506722107568) (lf 8560262124484747264048) (lf 132506722107568) (lf 132506722107568)) (lf 8265006119719660945432)) (node (node (lf 401445) (lf 963872580879171642) (lf 401445) (lf 401445)) (node (lf 14430150867) (lf 1130514568553513002) (lf 14430150867) (lf 14430150867)) (lf 3252619) (lf 7822257242551085383708))) (node (node (node (lf 94568470126724) (lf 11543593004) (lf 94568470126724) (lf 94568470126724)) (node (lf 12148162724) (lf 16107044970) (lf 12148162724) (lf 12148162724)) (node (lf 15101305037) (lf 7453367386077380771848) (lf 15101305037) (lf 15101305037)) (lf 3408215)) (node (node (lf 118209782161559) (lf 123157382692916) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 8855473106447699329120) (lf 1564735) (lf 1564735)) (node (lf 7584161895) (lf 8191102048734865047574) (lf 7584161895) (lf 7584161895)) (lf 15435874315)) (node (node (lf 15101075609) (lf 7822338321638029361206) (lf 15101075609) (lf 15101075609)) (node (lf 1679437) (lf 1130534358286712852) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 8781650096957661364312) (lf 1859795) (lf 1859795)) (lf 8265060162915189489688)) (node (node (lf 90068884532267569981440010) (lf 12885639232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117112149942421) (lf 1130512370872401982) (lf 117112149942421) (lf 117112149942421)) (lf 3244303) (lf 126454307012636)))) (node (node (node (node (lf 872488965) (lf 1116978477548781596) (lf 872488965) (lf 872488965)) (node (lf 95119165653132) (lf 1035933474257322048) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311441649815) (lf 1130525566220091472) (lf 119311441649815) (lf 119311441649815)) (lf 3260715)) (node (node (lf 10403094675) (lf 1008900880974168108) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1080976068272013388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025212121) (lf 7453151215494289850380) (lf 123710025212121) (lf 123710025212121)) (lf 3391851)) (node (node (lf 10268876937) (lf 8265105214304626065460) (lf 10268876937) (lf 10268876937)) (node (lf 5033746499) (lf 1130480481410842632) (lf 5033746499) (lf 5033746499)) (node (lf 13355938164155175485482) (lf 8191102056431446442020) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 6862999526919656341528)) (node (node (lf 8338730055520019054755) (lf 1008906379203444790) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 990904631520952460) (lf 1130514567479771162) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577781975) (lf 6641602571436743295004))) (node (node (node (lf 11074183301) (lf 100067101294636) (lf 11074183301) (lf 11074183301)) (node (lf 7583703085) (lf 123158993305676) (lf 7583703085) (lf 7583703085)) (node (lf 66526963769429) (lf 7674512142180183867400) (lf 66526963769429) (lf 66526963769429)) (lf 3309887)) (node (node (lf 99516071190675) (lf 7527091336166825705524) (lf 99516071190675) (lf 99516071190675)) (node (lf 991297) (lf 1035944469642133588) (lf 991297) (lf 991297)) (node (lf 15638225061) (lf 7969849200743446724620) (lf 15638225061) (lf 15638225061)) (lf 3506547)) (node (node (lf 10470252690) (lf 7084387493895012302902) (lf 10470252690) (lf 10470252690)) (node (lf 117111747289283) (lf 1130531058946473992) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856716849) (lf 7969849215037097885734) (lf 62129856716849) (lf 62129856716849)) (lf 819738701105381400)) (node (node (lf 126456052375714) (lf 123157785346106) (lf 126456052375714) (lf 126456052375714)) (node (lf 1513262256791060496) (lf 1130500274633703462) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 2056413) (lf 7822230220953321111580))) (node (node (node (lf 352267) (lf 864785692495446060) (lf 352267) (lf 352267)) (node (lf 12148170899) (lf 15033172058) (lf 12148170899) (lf 12148170899)) (node (lf 9150593986187843240088) (lf 7674593206973476683784) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3391821)) (node (node (lf 7822230220957885309074) (lf 7822284277342989189172) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1126004372998013082) (lf 1117010363385987158) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 135805324288167) (lf 8560199058696801173524) (lf 135805324288167) (lf 135805324288167)) (lf 3539325)) (node (node (lf 14832345229) (lf 864791191127326774) (lf 14832345229) (lf 14832345229)) (node (lf 15503909063) (lf 1130534357749841932) (lf 15503909063) (lf 15503909063)) (node (lf 974931) (lf 8191246185913173721150) (lf 974931) (lf 974931)) (lf 9150449835259330035736)) (node (node (lf 7046733833) (lf 1080966172667232314) (lf 7046733833) (lf 7046733833)) (node (lf 14430134419) (lf 1130531061228175402) (lf 14430134419) (lf 14430134419)) (lf 3449251) (lf 8486340029205837201436))) (node (node (node (lf 918828892453707908) (lf 918828888023990316) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499191) (lf 8486457149184428113996) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 7969930263337716285448) (lf 14832738461) (lf 14832738461)) (lf 3391835)) (node (node (lf 963870386017198226) (lf 136351522422836) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228341807) (lf 1117019159479009382) (lf 4228341807) (lf 4228341807)) (node (lf 16712016103) (lf 8191210135125922136086) (lf 16712016103) (lf 16712016103)) (lf 6862891440528599253016)) (node (node (lf 15033958552) (lf 8486421108292781178934) (lf 15033958552) (lf 15033958552)) (node (lf 42336231399437) (lf 1130496975025029142) (lf 42336231399437) (lf 42336231399437)) (lf 991349) (lf 7896161310237346398232)) (node (node (lf 12483657899) (lf 131954281152576) (lf 12483657899) (lf 12483657899)) (node (lf 990910679573217476) (lf 1130531062570352702) (lf 990910679573217476) (lf 990910679573217476)) (lf 3178773) (lf 954848888949997596))))) (node (node (node (node (node (lf 286739) (lf 8265105201110486532124) (lf 286739) (lf 286739)) (node (lf 33538393350187) (lf 8486421113790339317824) (lf 33538393350187) (lf 33538393350187)) (node (lf 1761367) (lf 1130514570432561222) (lf 1761367) (lf 1761367)) (lf 3277079)) (node (node (lf 3288473613) (lf 9150503889449974857772) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 8265105227498765598796) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338135) (lf 8560289124092278980616) (lf 6510338135) (lf 6510338135)) (lf 3293535)) (node (node (lf 1677910037) (lf 918833287144243252) (lf 1677910037) (lf 1677910037)) (node (lf 12886466746) (lf 137999045009434) (lf 12886466746) (lf 12886466746)) (node (lf 61030211084363) (lf 8191327228716233981974) (lf 61030211084363) (lf 61030211084363)) (lf 6641602569237720039448)) (node (node (lf 3422904355) (lf 8486457137089800208438) (lf 3422904355) (lf 3422904355)) (node (lf 121510062301387) (lf 1130517865746268182) (lf 121510062301387) (lf 121510062301387)) (lf 8121147479) (lf 8265105198911463276568))) (node (node (node (lf 2483134469) (lf 98967589650476) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 1008911876761583680) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061571222) (lf 1130531064717836382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3309873)) (node (node (lf 14161207443) (lf 8486511174787770613804) (lf 14161207443) (lf 14161207443)) (node (lf 532535) (lf 8855401042256591503444) (lf 532535) (lf 532535)) (node (lf 15101305041) (lf 8781316788803793485836) (lf 15101305041) (lf 15101305041)) (lf 3285391)) (node (node (lf 1269787) (lf 1080962874132348980) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 747672312786239496) (lf 13624713411) (lf 13624713411)) (node (lf 7584194605) (lf 7969903257133114802212) (lf 7584194605) (lf 7584194605)) (lf 7896017195049270280216)) (node (node (lf 99517413499013) (lf 7822284280641524072506) (lf 99517413499013) (lf 99517413499013)) (node (lf 1958097) (lf 1130534358689366042) (lf 1958097) (lf 1958097)) (lf 8121032793) (lf 7527046286976412385308))) (node (node (node (lf 319495) (lf 819749697295401004) (lf 319495) (lf 319495)) (node (lf 12886352044) (lf 123159530176596) (lf 12886352044) (lf 12886352044)) (node (lf 136903762043093) (lf 6125057697579801018376) (lf 136903762043093) (lf 136903762043093)) (lf 3227973)) (node (node (lf 99516339658901) (lf 102266661453876) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638710399003) (lf 9150666041026793046100) (lf 34638710399003) (lf 34638710399003)) (node (lf 127558517031076) (lf 7969669061156398088212) (lf 127558517031076) (lf 127558517031076)) (lf 3449251)) (node (node (lf 15944730714125) (lf 837769592289312822) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931077) (lf 1130493675819008012) (lf 13758931077) (lf 13758931077)) (node (lf 13577312604388730732592) (lf 8560289140584953397286) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 837753099614896152)) (node (node (lf 2617548809) (lf 918836584605384762) (lf 2617548809) (lf 2617548809)) (node (lf 16175079633) (lf 1130522264866586662) (lf 16175079633) (lf 16175079633)) (lf 7449862207) (lf 8855247889082935050268))) (node (node (node (lf 81000833945388945089052676) (lf 9150449846254446313516) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 126458870415456) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 6494019600652427411464) (lf 52232909840411) (lf 52232909840411)) (lf 3342673)) (node (node (lf 47832447000599) (lf 864790091615698996) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124061) (lf 126450951569498) (lf 4094124061) (lf 4094124061)) (node (lf 9076870068535266394278) (lf 8560262109091584475156) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473791)) (node (node (lf 6375596059) (lf 117659958689846) (lf 6375596059) (lf 6375596059)) (node (lf 58829979607107) (lf 1130496974890811412) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056439) (lf 8191327257303536304202) (lf 2056439) (lf 2056439)) (lf 123155503644696)) (node (node (lf 1400875) (lf 1035930175990972474) (lf 1400875) (lf 1400875)) (node (lf 12544308436063486623764) (lf 1130517867491098672) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3227913) (lf 7822284264148849655836)))) (node (node (node (node (lf 1204357) (lf 8486511165991677591580) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 954868680159297600) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106488855) (lf 1130534361642156102) (lf 48934106488855) (lf 48934106488855)) (lf 3277083)) (node (node (lf 5436219409) (lf 954857686116761644) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 1080976068271882316) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321431) (lf 6051198665889813790732) (lf 15101321431) (lf 15101321431)) (lf 3440993)) (node (node (lf 5972893717) (lf 954862083089530932) (lf 5972893717) (lf 5972893717)) (node (lf 4362592317) (lf 138000521404464) (lf 4362592317) (lf 4362592317)) (node (lf 61030076801067) (lf 8191210137324945391642) (lf 61030076801067) (lf 61030076801067)) (lf 94568200896536)) (node (node (lf 12013838499) (lf 8265105215404137693238) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849485) (lf 1130493676758532122) (lf 121509793849485) (lf 121509793849485)) (lf 974903) (lf 1008889886529028120))) (node (node (node (lf 9463472261) (lf 8264952087519248678956) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 9150620994035402981440) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 6124949611188743929864) (lf 1777753) (lf 1777753)) (lf 3440955)) (node (node (lf 29139004497941) (lf 8855473077860397006892) (lf 29139004497941) (lf 29139004497941)) (node (lf 532533) (lf 116555346821204) (lf 532533) (lf 532533)) (node (lf 7181492323) (lf 7969732107153134878732) (lf 7181492323) (lf 7181492323)) (lf 3441009)) (node (node (lf 50031738740763) (lf 9150593965840568942644) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 1130507969201946632) (lf 15235342531) (lf 15235342531)) (node (lf 7584211051) (lf 8560289139485441769508) (lf 7584211051) (lf 7584211051)) (lf 810731502924365848)) (node (node (lf 810742502000967812) (lf 864793390150582330) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1827015) (lf 1130507971080994852) (lf 1827015) (lf 1827015)) (lf 16712122584) (lf 774704904928591900))) (node (node (node (lf 10201669764) (lf 8264979109117012951084) (lf 10201669764) (lf 10201669764)) (node (lf 1466419) (lf 136353669906516) (lf 1466419) (lf 1466419)) (node (lf 136903762043033) (lf 7674584199774221926408) (lf 136903762043033) (lf 136903762043033)) (lf 3260743)) (node (node (lf 117110136316053) (lf 8264979113515059462196) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638576050203) (lf 1117010363385856086) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731273252903) (lf 7969849205141493235732) (lf 57731273252903) (lf 57731273252903)) (lf 3219847)) (node (node (lf 10537361557) (lf 8855274924974350483510) (lf 10537361557) (lf 10537361557)) (node (lf 1468220762288046086) (lf 1130500272888872972) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 132507124957360) (lf 7969849217236121141290) (lf 132507124957360) (lf 132507124957360)) (lf 7822284261949826400280)) (node (node (lf 319497) (lf 8265096210403906191418) (lf 319497) (lf 319497)) (node (lf 5839167571) (lf 1130507971483648042) (lf 5839167571) (lf 5839167571)) (lf 3187075) (lf 819740901202378780))) (node (node (node (lf 112710479093893) (lf 11543461932) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557072917) (lf 15435907174) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224209946) (lf 8560081958509419560968) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3490133)) (node (node (lf 84023517546408279848181766) (lf 116560312827956) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094074925) (lf 136347495776346) (lf 4094074925) (lf 4094074925)) (node (lf 9076870067985174806694) (lf 7010501420816051503126) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 837764092583575559)) (node (node (lf 12953297049) (lf 12214681654) (lf 12953297049) (lf 12953297049)) (node (lf 12175328519691862294538) (lf 1130514567077117972) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2056419) (lf 8560262142076933308496) (lf 2056419) (lf 2056419)) (lf 136349643374616)) (node (node (lf 90067113590792198824411146) (lf 112163071557696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307530437) (lf 1130531061630828592) (lf 119311307530437) (lf 119311307530437)) (lf 3326221) (lf 117658213859356)))) (node (node (node (node (lf 1597587) (lf 8855473069064303984668) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 9150539929242110165056) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215052822) (lf 1130531063375659082) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3227943)) (node (node (lf 3422773267) (lf 8265105209906579554348) (lf 3422773267) (lf 3422773267)) (node (lf 1107989974220161174) (lf 9150593979034708475980) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1585320401457315920) (lf 7010429357724455305228) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424615)) (node (node (lf 10268893321) (lf 8855392017465150701620) (lf 10268893321) (lf 10268893321)) (node (lf 1597507) (lf 138002668888144) (lf 1597507) (lf 1597507)) (node (lf 13355938164705535475754) (lf 7010510435711887654948) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 8855211858086892765208)) (node (node (lf 15235080355) (lf 1035927976699183158) (lf 15235080355) (lf 15235080355)) (node (lf 990906280989769924) (lf 1130507970409906202) (lf 990906280989769924) (lf 990906280989769924)) (lf 16712130791) (lf 1080947480969691160))) (node (node (node (lf 10000375941) (lf 9150395803058917769260) (lf 10000375941) (lf 10000375941)) (node (lf 3288719405) (lf 116561923440716) (lf 3288719405) (lf 3288719405)) (node (lf 66526963769431) (lf 7674476113383164837896) (lf 66526963769431) (lf 66526963769431)) (lf 3211583)) (node (node (lf 83417800140907063963435012) (lf 6863008549512073887796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 991285) (lf 1008922871877861460) (lf 991285) (lf 991285)) (node (lf 15504007363) (lf 7969759128750899150860) (lf 15504007363) (lf 15504007363)) (lf 3391859)) (node (node (lf 85232590957988797898440714) (lf 1080962874132480052) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1613893) (lf 1130517864806744072) (lf 1613893) (lf 1613893)) (node (lf 16175194343) (lf 8560081975002093977638) (lf 16175194343) (lf 16175194343)) (lf 7084369463003828371480)) (node (node (lf 127005875298467) (lf 116560715481146) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 1130525563267301412) (lf 1712209) (lf 1712209)) (lf 958525) (lf 7084360458003596869660))) (node (node (node (lf 1245321) (lf 105564659515436) (lf 1245321) (lf 1245321)) (node (lf 12282405043) (lf 14362165334) (lf 12282405043) (lf 12282405043)) (node (lf 136904298930329) (lf 6272640657369000624136) (lf 136904298930329) (lf 136904298930329)) (lf 3244363)) (node (node (lf 117110136283269) (lf 9150422829054728552500) (lf 117110136283269) (lf 117110136283269)) (node (lf 11584825526706189451290) (lf 9150593984532266614870) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 108203214782563847118798886) (lf 8560172037099036901396) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441021)) (node (node (lf 121506572230805) (lf 864791190053584950) (lf 121506572230805) (lf 121506572230805)) (node (lf 14430036163) (lf 1130517865075179532) (lf 14430036163) (lf 14430036163)) (node (lf 958563) (lf 8781650074967428808752) (lf 958563) (lf 958563)) (lf 8486367048604578218008)) (node (node (lf 3288637449) (lf 1008908577555562554) (lf 3288637449) (lf 3288637449)) (node (lf 14295916739) (lf 1130517867088445482) (lf 14295916739) (lf 14295916739)) (lf 3285391) (lf 7896044218846057807900))) (node (node (node (lf 112160656171140) (lf 131952938975276) (lf 112160656171140) (lf 112160656171140)) (node (lf 12148162708) (lf 16643981418) (lf 12148162708) (lf 12148162708)) (node (lf 15101304989) (lf 7674728314962298044424) (lf 15101304989) (lf 15101304989)) (lf 3424599)) (node (node (lf 118209782145171) (lf 126455917625396) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592315) (lf 9150621011627589025888) (lf 4362592315) (lf 4362592315)) (node (lf 8121032807) (lf 7305766419586253045782) (lf 8121032807) (lf 8121032807)) (lf 6346382606463792283672)) (node (node (lf 12886179992) (lf 7896125297933001785398) (lf 12886179992) (lf 12886179992)) (node (lf 44535388921925) (lf 1130488178931875862) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 8781695132953935151192) (lf 1859763) (lf 1859763)) (lf 8486421091800106762264)) (node (node (lf 102815948431523) (lf 123158187999296) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510599237829) (lf 1130514569895690302) (lf 121510599237829) (lf 121510599237829)) (lf 3260687) (lf 10469851164)))) (node (node (node (node (lf 1409359877) (lf 9150666010240467468316) (lf 1409359877) (lf 1409359877)) (node (lf 96768634421388) (lf 105560230543424) (lf 96768634421388) (lf 96768634421388)) (node (lf 122609976631447) (lf 1130531063778312272) (lf 122609976631447) (lf 122609976631447)) (lf 3309867)) (node (node (lf 12013707411) (lf 1035922479141044268) (lf 12013707411) (lf 12013707411)) (node (lf 4362526773) (lf 1117004865827848268) (lf 4362526773) (lf 4362526773)) (node (lf 15101321437) (lf 7674512144379207122956) (lf 15101321437) (lf 15101321437)) (lf 3441003)) (node (node (lf 14563877013) (lf 963869283418030132) (lf 14563877013) (lf 14563877013)) (node (lf 5570617411) (lf 1130484879457419272) (lf 5570617411) (lf 5570617411)) (node (lf 7584194667) (lf 8560036937906308562980) (lf 7584194667) (lf 7584194667)) (lf 7084360455804573614104)) (node (node (lf 1351717) (lf 1035927976967716918) (lf 1351717) (lf 1351717)) (node (lf 990906280989720716) (lf 1130517866014703642) (lf 990906280989720716) (lf 990906280989720716)) (lf 16577781943) (lf 6715389547731715719196))) (node (node (node (lf 13221666949) (lf 7527091331768779194412) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446957) (lf 126457528238156) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287332377) (lf 7969660047360073564168) (lf 53332287332377) (lf 53332287332377)) (lf 3350935)) (node (node (lf 117108257235091) (lf 819754094268170292) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120705049) (lf 8855473099850629562452) (lf 8120705049) (lf 8120705049)) (node (lf 15235326117) (lf 8191210129628363997196) (lf 15235326117) (lf 15235326117)) (lf 3252619)) (node (node (lf 12483526811) (lf 102266795671606) (lf 12483526811) (lf 12483526811)) (node (lf 13758931139) (lf 1130534357481406472) (lf 13758931139) (lf 13758931139)) (node (lf 62129454063665) (lf 8191210143922015158310) (lf 62129454063665) (lf 62129454063665)) (lf 8264961083723387158552)) (node (node (lf 15436529831) (lf 126456320278586) (lf 15436529831) (lf 15436529831)) (node (lf 1513271052884082704) (lf 1130507971215212582) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 2048220) (lf 810733700873879580))) (node (node (node (lf 614411) (lf 8265006130714777223212) (lf 614411) (lf 614411)) (node (lf 12550856883) (lf 15435874394) (lf 12550856883) (lf 12550856883)) (node (lf 1117012018962530456) (lf 7969741112153366380552) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3457357)) (node (node (lf 7822230218758660702340) (lf 7896071253637961613364) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126002723126591642) (lf 1035951066443415642) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 128108608413863) (lf 7969930269934786052116) (lf 128108608413863) (lf 128108608413863)) (lf 3359103)) (node (node (lf 121506572181645) (lf 8855301946572114755638) (lf 121506572181645) (lf 121506572181645)) (node (lf 126458200121538) (lf 1130485979774369812) (lf 126458200121538) (lf 126458200121538)) (node (lf 974899) (lf 8191327250706466537534) (lf 974899) (lf 974899)) (lf 112160387203096)) (node (node (lf 401417) (lf 1116994970223067194) (lf 401417) (lf 401417)) (node (lf 963886882651390098) (lf 1130534359763107882) (lf 963886882651390098) (lf 963886882651390098)) (lf 3482023) (lf 837755299711893532))) (node (node (node (lf 253969) (lf 8265060173910305767468) (lf 253969) (lf 253969)) (node (lf 4228309043) (lf 954875278302806092) (lf 4228309043) (lf 4228309043)) (node (lf 1008927826794610844) (lf 8781587002582412951560) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3440987)) (node (node (lf 117659959230615) (lf 7822338320538517733428) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228341791) (lf 9150666050922397696102) (lf 4228341791) (lf 4228341791)) (node (lf 136905372803303) (lf 7453367393773962166294) (lf 136905372803303) (lf 136905372803303)) (lf 85772107743256)) (node (node (lf 123158188490904) (lf 918834386655871030) (lf 123158188490904) (lf 123158188490904)) (node (lf 44535388872717) (lf 1130500273559961622) (lf 44535388872717) (lf 44535388872717)) (lf 958549) (lf 954846689926742040)) (node (node (lf 102266125508770) (lf 136352327729216) (lf 102266125508770) (lf 102266125508770)) (node (lf 990910679573217428) (lf 1130534361105285182) (lf 990910679573217428) (lf 990910679573217428)) (lf 3227925) (lf 8265096193911231774748))))))
set_option maxRecDepth 524288 in
private def p28872 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51c2fa8b69010602145968e61823a180a72fc16b008a03a4081810702122da45968603806201522e9c6030c0a174c2ea860b0bea04cc041846701122f9472bc3a117cd392635f8604945b28c42998a2c9b5b181435f85f497df370c07445d79c76062c01c8e31000a16d4183830b061a09f414781511c92080c72681bb099a395c72d8dad179a2dfc1168045012a2fbc26f805317c62cb408480e90c0a181c2ea85d70bea193c041808d17ce0d441d0831d17c92fbe5f781e51cbb014c5964dad8ade159c6d684e50746014c729804503be17626d6c4df00a6394c0ef8627808a15c42b38b33165617641d083a51b5a2cd42168b3b0a22104456545d9844e392c59b80830a7a090e2fc82430bb2189a72dcb9503be39660298b229caf39140298e5302c639560ef8b229ca7077c5904e519c9e2e8c0b58b769c9f058c0b38b889c9b016c02e8b929c97023c0458b369c93062c01c85731c7a09dc0d74e47867e130a722cb9502c62dfa721cb9302c62df271ec1591c2d38ee71e802f1c7539060ea8b949c3338642f14e3f882203c271ece31043216d4183807502de013c71dce33175a38e60ef8b249c6707540ec8b2c9c6316d4716c193040100160028bb91c62076471646598cb200167188005042e2fc471981df167d38d60b180e882a305447144e339c6638c60028e2f9c6e178232ccbcb038a2ee22f0c5b50436173e10f8421831a0802002ce2517be38dc5f885e104122d741028bb9007201d40ac8b7502a22e9c21081450009108601c8103021a014459f40058bc238945ef8e3717e208245ae8205177200e403a815916ea088402e80931c6a00145c6804502c638c407486050baa17d404140059c6a17847128bdf1c6e2fc41048b5d040a2ee401c807500f20dd4110805d000a0e2460c846718520e946108659080e173c2108c0e8b9f0c74024834f0c92173c330823d077d19662da849102e60c1a1c4c37507520e341c48c0f180a308418c8659075630a270ec6cd0c9119660248167010617c42fa85cf0baa198432683bd09060d3a002cbf104122d740ac8b750126088402e800518320ea46078049075630a40b381330106182c09bc6cf0be500165f8820916ba05645ba809306ea088402e8e2f0aa2001470e8c291c7219642eb860f026e07ac3c68aed02de08fc50f4e3980ba0da418e83af181d0016099860b0c1e174c2eb85f30cb2020c00283689c5f0dd41d28393185230140b38e2e9c6b38dc2f08e251c6a2f7a71bc5b506260c1a71acbf1040a08240458bb916ba2cfc719c03900a538c62da827d061538be18d813306d2183c35386589c5b2cfc715c02f00a538a62da813e9c4f026c07c4e258b6a07f2711c11700a118662ec86189c431b8c34ec6d50d39387e2da8e1a9c3b16d40b58167171a2e9c70dc0a30285386636685f09c2f00dc03a4e15981e0ea460c4e0f979607245f845e18bc2384c7078b3e9c27382c0294e0f83b2073c5dc8bcb112b062c0dc45e1912a17847078b3e8bc317842b385ad0bc213f40e781d917962ee4708c18b03751ac62a185df8bbe1ac22f0c5e110f213c444a842f05ea381a707cdaf1c1715bc01980350991381e2c285cb1b0336042d445e1912a10bc17a88791c0e21dc2a683b7074221bc43a8c190b0a0d942e588690dbe0f242f088710d16121424b4e0789f230aa44ace07112937a60098019035d225644a8878984b00d402945dd8dbe1b942f085dd0d561a5c2a181c909ad225644a8e0b184a16f42da857105821c3c0798e09174e21b44378849086604b44358de90f49382e07a82c10e1d38262da8142912b382461285710ace0a3c5c685a71856382c7078429181e12442078c29112e121444a4e0f89be383c00c81ba9c1f15c42b3835f075e109a705cc25171a15c42b38e0b0852303c207886c9c1b06ec0c584c89c1716f41d183af095538262b985670531381e2b385ae9c0b16d41834e0388f20ff2700c4470b5d065e0ca81970af537fe07a8298829704b40a54dfd8b0a17326fdc0c71bf3095c13b4df784c2006a6fac59b0b5d37ae6f584989b7f36fc00d4df38b32113c2d74df18b1e17326f7c0c71bdb096413b4deb8cd61b543464de981920ffa6f3c2591bcb033c13b46b98d721592309c6130cdb1b1c3364de389fe37862cb85ac9bbf1a0c34986329bbb19a433dc6e10cf5376e33d86e10d8116ae27f85aa9bb3159433f86c70d7119ce37086729baf066c0fd4dd58ade36526e9c47906860e5a6e8c5c90a821b7c37086aa9b9f125c6e6c6c50d8e1a3a6e5c00f002e0d2a6e4c18f031a0b7a6e3c2df1b8b06340fd42df8b6a0b7a6e1c6a70c0d370612c82749b7f063c0c8857a884b0ea42124dbd87562cea6ddc11702ed36e605083de9b6f15a42ba84269b6b165c2d84db3802e0ca419580e104e615ea6d8c11702f136be09180509b5b0e946cf4dab823e118a6d4c1131b4f026c06d4da588ea0e7a6d1c6490d9a1982215c42b0ad610926d0c4a70b7d367e59a8467167536760bc849f0b7d366e1ed83dd0af209d46ccc1ad034a006a6cbc5711b2b11f42df4d9386ca14842358d918b7619ec6c7c6e10da1363629083650a31362e1078d898b76189435986d89b0f15c46c2c4750b7d360e1b284709b031b046bfc6e10dbd35f61eb83d9003535ee2418d7987a611aa2d4c57d0b51) (ReplayFast.packedGroup 6 0x3a2763c05d03dd30363788667181a387c2b9856702a238bc14b4ec18a6e15bc2b38ec0981b30340ec86671c3e1bc42b98567052e38dc0ef8bac981b199c2b985b51d8e3b2460681ae9d9300547044ec78b6a003c0a14ec189ca0e8c2a64e5585c60ba44d74ba18dc618b636a862c96c31a9c30e46ed89fa16b2333c6ed172a39545d086670c062d825d0c6ed172a199c5b0811d1ca91d260ef8b948ddb199c5b08e61164638dc37885730ace0a5c3338b610226026c5cb80430b6a2e843a486ed05fa0bfc76081d903ca2e3c5d280fb007a062c203801b06ae06ec18b8b9b099a136c1aa8ba70c9a171c35f8ba30bea0e94041808d173d3b0675d86f097431bc42b98567052a199c5b0811301362e5c0ec81e502222e3c5d28ba101f6062c20d81bb1746136c2e38ba69d7715cc2b382948bdf18fc2f74bb5971e085c1234667976a1bc433382af056e3b0475d4ec5842e39e2760c5730ace048c08c8b23052e077c75fce3717293aee05685bd0ace15c41ff85af158a28cc05a816f1039199e056857304ee23e22edc5db0ccd2ed60568b5f0ace2ed415a82b704de1e645c785ad1d462c8c0e78b91031613f40dd4bb58e5e043402b8b2296bf15cc13b49919712171c5c648c38b761b0c36a86d28de31bc475d82fb13211bce216811908451bc65da8ebb13223aac75785b50de21bcc4cc82fd05fe230c5af810302de05d409f899d16c2121400f8ba3074a2e7c0468e19810638640264b5f91862ed44c88ebb1d7e3b045b08e1f02122d7a760c9911d763afc08688c39186264475d8bb51d563abc2da8b23163e387c590813f02de041c75f48c3976a26447558eaf0b7a15cc2da85711d8205bc09187cf027e09dc1ff8b61118602d44c44ec19c16013a5dac5b5176a3b0408e8b23039e07645c7889517213b0675d89911c4e2ddc75f81090c062c8a75fc2fb0e813aee75d8ec116ee3afc761c09b022603e2760c5b5027e053c75fc5b50ae63afc13b88d29d7f16d4150894c9d7716d44a682831321367e6e6849893233afc75d899112ba16d45cb8d9f056a1d040b7813e9d7715cc2da8ebf172e303475d4ebf8b6a0c2a452c8a517293af671b85731d4a38240a88277002a003c2f081ae9d77159c15582a905421cbc49289390b5e113c22b891f12560f4c2448e3b08da3ae6371867d8daa19f24c8c5b5061a0c142b382bd054e0aec4d189990e8216bc2278457132212442448bfa8d8b1b1c3624eb78bf2020a75acb971c3e2e02759c6790d261ba2335c6d50cd53ab606382769d570c342da8ead1d553abe2da8eae9d6314f44f54eaf935e3ab617d82f712b93aae17c894c9c77163424385cc9b3f387c2b985670b6a0a5c4618c0d84ee2ed604e814282ab16d400e801f16a22dac04e815502811b4636885ba8dbf1b8436f8dfc96c72e4c2888b9c89c708d427185d3039207540ef8ba90c4e2ca2271c5730ace16d418584e3053207240ea81df17522ca40198e22914b07245c848979b3e2c8a271c5b50616389417a828f09c614e40dd853b074e0ecc00a818b1c12393472885b506160a3c11a8307061a2d8c71d804503aa2eac5a38bb50442022412144e389c6136c5b183b31d5215c42b3842d0b5a14ac1d38897114a122444d48979d5207842de8c0d183e381c208842f092a12ac44b4ea983c2309a71fc22104462eea71cc04517b62f4c71c816b1c7d3a9e0eb8ba89d4b02747044e958a7214ec1214bef97de011c2fb80829d0f3a547438b4a9d4700cc02a4ea197aa0ea45e94e9f830a134c0da4e9d96fa2d9c5958e9b820a03a274cc08b010e2c7274bc1c303962c9274ac20d04122eaa749c6bf0bcd3a4659a83a916653a3e2888bc29d1b01140418dad01e118ae370862a9d170e847254e89850a267a743c205168d3a162da85730ace0a641854e839786134c6034e818d9e17aa6c7ce691b611ad62b285bb1b1e1ad273fce7b0b9939f62be8dfd1cf716ec6c786de8daf1b5c2dd4e79807201d273bc6cf0c3539d609789e89ce717c436685e89ce300ec03c4e6f805e01d2736c5b50a5e279a735c5b515d227a409688169cd3388c733c5bd005e00c40b04e658ca6176e04185db0bf5398e04183510bea397e35f864c9cb72f742d38bd89c8b011c0248bc09c8706041004e41821203a25f4c31d08220d522ecc0150401175e5f283a917c517561d48c0a8ba7175c2f08e25000a16d42e98bcd1696089c02c8087060e0c2c13e828f16fa38e42ea8be91c85175602281df01062cac2fa85d50bb218140744e39812202547048b928bb3040c083804f00622d9a2e9c5d3000a175c2f08e250b6a0c1c185827d051e17640ef8b1d03aa189c5a342438486020a2ecc5d916c7394c0ea8b790c4f00cc02945d99c72077c0ea808704120c34116805d012a058c02280830bea175430280e90206041c5b18627074617625b1c04f006200cc5b14e3997d2077c7208b23171e00cc72d4be98ae63824714814f001e00540b78277009e06bc7198e388ba700142eb85e10b6a2d3c183830b04fa0a3c2e98b7f008a08b402e83a517ce022472f8b951c8a025404185f50baa181407880e9080e042c24884a117d1397e2b98e5e8ba72dfc116805d0ae62fac2e98b951cbf3824714814f001e00540b78277009e06bc59681d91759174e0b58045012a397c30285d30baa)) (q (ReplayFast.packedGroup 6 0x3b640fe820116b2080c0c0801d06c73bf40328363025704ac006438998063ddc1c48e571e7e2ea40468f751e112ea61c48c031eee395c79f8bff045a059c02d8043010617c42fa86cd0d7e19843268f7f0ba63cc45d48f089eff300c02d816707123ddc79f8f7f17fd3e060218f290a5a3e02794c0431e513dfe1168043010617c436686610bea1afc3268f7e9f030f0c1df848306ea0d3c18b83729eff0e847c18f419c6e2fe2794cf5306a60c5c2418f2906e5395e7bb8f411efe022c0468f091c6e395a7bfc38918063d045ff822d1eee0ea40b3805b0086020c2f885f50d9a1afc3308f811efe3d927c2c1df17793dfe30b864d17520e847bf4f819806016c0b383891e822ffc1168043010617d435f86170c9a17c436686611eee0ea41d08f811f070ea45d48f7c9f0330247bfc22d008616d45e28bf9030a134c185827d03693df671b8bf49e83300c7bb83891e7f059c02d85c71e7e02347a04f3f8456010c04185f10bea1b3435f86610c9a0ea46078f411753010c2448485069e0ef418b837506e50e266018389175238c47ba8bce9cd72efc5dcc1cb17c12ea67be8c0307122ffc7bb85b51e7e08040c68bb904622ea25dcc5b5040200641b98375074206340fe82030ace0ea42b784ef02ce016c02180830be21b342f486611dfa2ee476c80730aa2121440a8e6b07822f142698c08902b14bc2988e6d025a20525ffc00517fd3df60e78bba8c871b34321833a9ef72f2c7bcc1cb17e10e267bb8c031e7e0e247188f3a9e7f022c042808d1e7e0e845f38ed916ad0e2660182f51e0a3ddc0b3805b0086020c2f886cd0bd2171c1c44efd803a01a25dccefd16910e2602d85b517be07f41008203003206341b98bb906ea0e24010806916b93dde2338c031eae3dc45fb8f759c6e174a7b8c5c718313dbe1408bc298070eb41d38c029ebb2fac0e58bc89eab010c18e83509ea7010c1a84c039ea6305460e85b50762302c7b78bfb06162edc5ed8c031eba393a601cf53182a0c740468f5500b6010c7b88351099a14e429d8c0304422fac2a48f7383ca309a601c0830be217cc36686cf0cc2186c6014f71811a016c021864d0d7e17d404182211c6e2faa7b7cf530762302c18e808d1eaa016c0218165176e2f6c11580830be217cc2fa86cd0d9e1afc330861b0c9a0d4426685390a76300e1df837506ca0ddc1bd81f318062d641018e70976f16d45db4f6d811602145a74f6b979a072c5dd4f698cc20efa7b3cbc503962f9a7b2cbc11ec3072c5f14f599eb22f927a9c3a71ea53d660e58bc29ea73d847a9846702ce016c2da83b1075a301c5fb8f5918220c2c79b808d04fa02542088e8d044238dc5f24f61874e0eb47a9822b1eca119c0b38f5500b6010c79b8c11012a023404185f10be617d436686cf0d7e1984305861b0c9a04c4608808d0762301c7738f6103dd3d961d38f551ea608ac1d6805b08ce304404681670086020c2fa86bf0c9a17cc367861b0c1617c436686610bc60ec46038ee703de3d840988091001200041a7804d1ec7101c08180fa9dcf010c0c0800b030a0d447738bc29ec305142de82031ec201d403d803b072d3d866088b5500c612141de4f559eaa3d6c5fd8e3703be2faa7aac3ad1ea93d7e10284e29eab3d542338bf71c6e077c5f24f5d851e073c5e44f5b8b6a0b3c5ed8bb79c6208045db8bc89eb316d45fb830b051e3d5e0e78bc29eab0b3c7a9c467075a3d462da8bd51c6208045e1818d1e9f071c5d94f4d8b6a26ea7a5ce311e793d261678f478a2216d44e04f45985210445c64f43874230727a0c3a118413ce679c8c189e132fec5fc84671e113cfe5ed8bd708ce0e845ea4f3d9e5a2f3a79dc5c717bd17ee2fd80829e73171c60a4f1f859e144423384691e2207cc0fa836b1632170c1798f1e9e6f2e242338b849e6b303c2e38c0a9e5f3bb47974f339dd23b2a798cbf517f60ea42338bf69e5f2f3c1168bfe932339347978139012a2642797cedf059e3c52796cf1517bd3cae082804c9e530dd41de4f27820a03aa792c4cd1e4706fc123827d061a0c02790c01103753c7e0c481871e3b14a435a4f1b981a3c665b18ba69e2f14441b74f158b8e2f6a776c22b1dd93a4e74986649e270bcc35a4f1184560b3c004800b02720d9c0fa4f0f8b8e2faa786c4111d193c2e2f880829e130e845fb4f079dde08945e74f059e0a08c41198bbe9e0b2f2c1178bfe8bab175460a4bb7831a071c5db4f03838e1082780cb9103962e5277fced1038e2e3a77ec1c7168d3bee28889da9dc73b8c04146b78daa1adc2b24ef9830a0b3c10181ee8a97152c1254ee585f23b9277bc5b512ae0bec4d44ef5859e0c02779c407092612425d4c1d917513bc65ef8ed117712ed65da8b949ddf08ac1108be09ddb08cc5ef4eeb85062fda774c283179d3b9e26681ba9dcb16d417b89469dc717dc770c6a70c75392604a816300ba0b3c14381311d96392430649af9d5626ba09bc00d010604dc2e845f98bf207bc30fc6890c3d2eb62a48538884316d45d6842117993b7e76f8ba69da306347684edf859e2f7a308c16500b61842323c6bf0c8d3b7631f86529db715241254ed98b6a08540fe4611860204c431e86890c213b5e73980829dab17cc0414ed3979a0b3c5f04ed18b6a084c0ff4ecf80860214032804d1d9b3a4c2f64ecb812a) (ReplayFast.packedGroup 6 0x1984305864d03063d4c26685390a760f0c4dd84871eb52e2e2b985670ca70a5407f45ef875a059402d80430b6a2c54041822b045e3d445dd831d1db207f41a78b490406194c1bd85ef1df92c5602185f30bea1b3c35f860b0c9a060c1a743898712133c5e4841116f50e2661384111715060e0b2812b00b6002418e8139059e3d42095c389030604ac045808d1eea38dc58a4f77810636b40754f75874a2fe27a3c28f06153d061d28f4089a3368c1e1412b83060e241d783b302562fd42688be30ba62ece0e58bc089a3060c1c483af1efa04ae0c1838907660e940958bf909a22f9c2e981cb178913460c18389074a3d04095c18307120ecc5ff83ab074a120402d80430b6a04ac1168bb30aa23d1c2e98bf716222f84288853d13d604bc16480830be217d436686bf0cc219341df8f5506f2134473f4f4787120ecc1d28bb30aa2060c5ff812b045a0eac1d7805b008615bc2b385b509de3d642888e6d010604bc792c9e90a6227aa736c5f50d7e19342f886cd0cc2010c18e8f55069e134c2038bbd092214f47bb4bb383060e241d58e6d1766060c1c483b317fe3d1c0954bb387120eac0c18bb31cdb38dc5fb4bb380b6060c1c483b317fe04ac1168043025e020c2fa86bf0c9a17c43668661063a2eca095c3890766060c0958e6d1c62174c5e74e6d87120ecc1d2812b0aa2060c5ff83ab075e15bc2b384ef1ed60d8c09789e909a63cfc5de49e98b6a39b44f4436386c6272e1138231177904ae0c1812b1c623dd2095c18307120ecc5ff83ab075e0e942b7856709de04ac79289cb1ef2060c71b8b50939716f4030837b0736272a792c5b517aa3a0c5fb81fd1cda0c1c12289e8939716d44e68533139504ae0c1838900b604bc0968f250bd604ac7bcced91eeb38dc5e7412b83060e241d98bff07562d2c0958b489e4b060c1c483b317fe0eac5ea8bc3025708c409545eb803a0c741bd80670bda17ac35f86cf0c9a198c5a34ef3850e14444a64ee7874a0ebc604418387120eac0c14b15874a2f9a585c3a516132d5c76c8bd68bcb2f7c76c8b5c8307060c046808501160e242da83a51de230445f38b571db22f5c16782338a2227020c1c3890756060a0c4c5e50d9e191419d4183846608ac0b2838900b6010c04185f30d9e182c30d865503122c240c183af180d2c260c48389040f0ebc1d98c0e831308cc115805b02ca010c04185f30d9e182c30d86551de6060c58a8b0b0a5617d435f864d0be21b3433082cf071212041d28c111dce07d40f7820303122f9479f82070a7a0d441df831f1b25062602d81650086020c2fb86a70c7617d435f864d0be61b3c30585f10d9a19842f181891e4a3d4a0c4c05b0086000c004804d0262040c0a282490a763ddc0bc4183859e08ac0b2805b08d23c44288836b03ea07cc1ba8529000e060c0c481870406170c098814505e6018c35a8b0516123d8601c807c96173bcc119822b00b6059402180830be61b3c32a861b0c163d5c2958567069a15bc27782cf0456059402d85b508d23c44288836b03ea279c0f98529000e06140c4818709a204c45858f129de70e247798f751ec13dde24983c29eeb08cc115805b02ca010c04185f50d7e19342f986cf0c36182c2f886cd0cc20b3c1c48f111de23d545a384cd06ea0d941bd8f2103e6080c1d9807916b93bce1c48ef31ec30ecc60c4ef3846608ac02d81650086020c2fa86bf0c9a17cc367861b0c1617c43668661059e0e247888ef1168e0d940fa818507662f2a778c3a5076630825a3c043069e3bcc1de423387120eac778823302ca0e2402d8043010617c42fa86cd0d7e19843268b471c622f547a18f1f863a38c402183a517ae2ece7aa834f080e1244249853107852d1e778823302ca0e247a4812b168e0e245d983af17812ece1d78f60968f08cc0b283639eb2016c1b18bbd0b6a08040c68ea686c7010c04185f50d7e193478f412b80b6010c04183890b6a3b4476c81fd0402080c0c0812b075e301c2f986cf0ba217c436685e900b6010c5d88b5300420d8a095c05b0086020c2f986cf0ba217c436685e9168e00840e38bc316920c740954b478be61b3c2e885f10d9a17a402d804317662d1c18e801d025704ac0324f498466016c0b28043010617d435f864d17aa2eec78f8f43875e2f4a78fc4d31ea93bc61c483b317be38c45e58f791caf2f7c7188bcb038e3bc2601c225045e2ef25d4c2871d190e26601838917523c7c72b8f319e86016c0b282cf1e613d0e0468f429e7f16d41db853d0aa214cc4f54f31875230a4605822d0086020c2f886cd0bc617d435f864d0c2e3cc42f986cf0c3619841d08c1d1e7e3d4c26681bb030214cc0fa4f3f845a0c5c005837303ea0dd429783be9e6330a41168c0b00862f240c284d3036a0d441a9827d050e000c2038b89009a040c07f4f1f87122edc5ed4ba998060e246148c151752022c0428beb16b238dc5fd8ed91e922f6a784c4d313cd2ea66018389182a2ea472bcbfb039e3dd45e44ba998060e24614805b0086059411980830be61b3c305861b0caa2ea47188bdb0a220b3c78f81f5000e04c25d4cc03071230a402d8165008608cc04185f30d9e186c5e48ba917b61444167818503e92ea61c48bc9180630a402d8165008608cc0418ba903962faa5d4c5f30d9e17442f886cd0bd20e2402d80430b6a))) (q (q (ReplayFast.packedGroup 6 0x3c4608463b87660e9c60e45e782520004718812b00b6010c2f38f2f010617cc36786550c762f3c5fc8bff074203c45fb463b80b6010c04185f30d9e186c3058129025616d45a382cf13b604e409a85c70b8a001c04c8097163630841d081ef1ee20bcc29185130d6917de28685070d69179e02d85b5075a0e9c6088bf9162e390c5eb44818b6a302c5ed8c2907520b3c77d8c1486f304ac02d8c2917b63cc40788c1486db2d945ed41299c6e04a2078c31d1e2d00261a78009063a03c45c2432395c2121c56543218b6a275c24389d4825304a4190816516f20ebc5fa4321825200047188b131e5e04ac02d80430b6a020c2f986cf0caa12045888bcf17ea2ffc1d483af17ee2fec2888f7913b60db4190832305a20b242e083790d6912060008e3116263cbc02d8043010604a41db812b0b6a30142e38481059e276c288852f0a6627744ec854d09be302c1d58c0689033d0c5ed412996260004718812b00b6010c2da848102ca2de45e78bff07562fdc18e85111ef2276c32b81290d7e17ac40585e716a205645b5801f021a0132240c0011c622c4c797812b00b6010c04184810be61b3c32a85f717f62ffc1d58bf7063a3de22fbc0011c622c4c797805b0086020c2fb86a70c7617d435f864d0be61b3c30d860b090204ac5d782cf027200240038f5303de13341018f22975f38c45ed83ab0bea1afc32685f10d9a19847188e571e3e2f52240cb13000204ac02d8043010617d435f864d1e262ffc2408bf3099a06ec0c581d9175d2fce02180830bea1afc32685f10d9a178c7a981d9062e000c18c8baf009a2fcc0c58041021a006c04d8b6a890312041a685670ae210b45c08411159614cc1a94f13825616d45b28b478b8e395a589c0011c6204ac02d80430b6a0ecc1d683b116f22d1c5fa8b1317a6302c6038e43859e08ac4ed80830a16144c2e285f30d9e182c30d81350272001c04c80971e2607ba5bcc16502ce2fea5a3c05b00863c740418001168e08ac5bc85390a92390a5bcc22b09b6390a5a3c0011c622de471884db168d3c761d683b30be2060c36684cd0cc214e429d854907863dcc1d68183099a14e42a48bdd1c8707945fe4bdd890e2c525bcc5390a922d1e0f28bdc830717d435f864d0be61b3c3058f551ea6060c5fb40019c6e00045a38b79178f3dd45fd4b7982ce00045a38bf9177e016c02183a107460e9c5fb8bf51e0a2ffc18e84d31cc52d1e0008b47025615bc2b385b5074a0ebc1d983ab1de23b9c5e28c1109de134c57389d90a220bdc2978f49143a2ba412281fc968f00045a38f0516f23cd41d18bb1983a171c6104b798ade159c1a684ef1df2059402d8043010617d435f8617025616d45bc84d313b20b3c17d85c717b6390c0da4b7982ca016c02180830be61b3c30d860b025616d46148b1b1842395c1d08f71059e06144ed8135027207bc5a9c50b0a26171404c80971e252d1e0b2800100b6010c1d683a7076230445e28c09063a08bc04185f50d7e193400583508ca70464329400b899a133c29c8549183d00060008bbf001604ac02d83af07660eac5fa8bff17ee134c18e8f551ef2192c2f7c6cf0ca900060b2800b0256016c02183af07660eac78280830be217cc2fa86cd0d9e1afc33086550c9a00045e08bc317960c745bc8b468003016c0b28043010617cc36786550c36182c2b383b30ade0ebc27783ab025600046038bc717620da2000c05b02ca010c04185f50d7e19342f986cf0c1617c436685e3025616d42f782cf02722764048800900020254269834f009a3d8c5c645ef80b6059402180830bea1afc3268e571e92134c7688f551e9d002e2f7812b00b6010c5a98bfb16222fd40b383a907622fdc7828bff010617c42f986cd0d9e17a4305861b0caa3de4001800900160c84191813902660b9c7be8bcf05a214440f8836d0b823c727bec5b51db207f45a8820306f601a27bccf1706d22f3c1bd8ed916a12d4e2f7804302562d4c0e78ef8980b17cc367861b0c16059402d8e151cae3c446024ef99792309e2e38bca980b17cc36786550c160594095805b1c2a395c1b482cf06ea0ddc1bd8135180a2d740a28c01807601da5a9c16500b616d41d683b1180e2f0411780830be217cc36686cf0bd2182c30d8655178e0da40018f1117a63b640fe8b53040601a25e3c22f00b60dd41bb837b18022d4c76c803b17a63be403c4bb182ca016c7888bd3038e3b445d84b799e2e0dec5a4cbbb1db22d225b2c2cf137517be1a6812b00b6010c2b785670bde2fec5df816716ca2ffc78284ef09a6020c57385f10bea14bc36686bf0cc219341e1848706a52d96095805b00860eb45fb831d16ca3d5426684cf0a7215245fe4b658c96193436786bf0caa17d41b4808306f608a44c8cb511db22f3a2f7c34d076e016c02181650bde3c141da80830be217d436686bf0bc619345e3840713222e2c0818113009a000c00f8f5316ea134c5b2499180b6059402180830be61b3c305812b024e26445db8ed108222de40e38b7a978f17d435f864d0be61b3c30585f10d9a19842f181650256016c021834f062e000c0048373009a04cc1ba8103028a0ef424981788bdf059402d80430b6a17bc2038c27010608ac1178bc917761044205820116f62f1c00a8f5b823203ea613c5ef075a04ac2da85f10be617d436686cf0d7e) (ReplayFast.packedGroup 6 0x2e1d3800b001b0004042808d16ae05445cf400b80020ecc0f683b1075a1204115805d074e010c2da80830bea1afc302800b0ba200345cf863b1c3e050c5c38091013a27a62088f2716e1174600080430b6a2e6c70f814317060054048809d16da04141b3c0e9063f09f40dc400d8002010c2da831f173a305470f8143170a024404e84111e4e2dba005c48100ba08ac00083b303da010c04185f30d9e17441d883ad074e00344ec8bc500163042006c05d0002303402185b517362f046038143030a0d9c048809d001a007c5b649d980020ecc0f683ad0b6a0c7c5ce8c151786185e70f8143170a02441438f0c89030e9c30b84811c6200045c98e1f16fa16d40a1809d16ce041400f8c0d00860eb41d983b11ea22f6c2f389cb86ce1966208804d069e38742f14421800216d45cb8421179d120630b8001075a0ecc1d884810bce3d440f6822f0015185e042808d1611002e02f80010086020c2fa86bf0c9a0c7c5cf863b0016387c5f48b868bcf00042da8b9b08422f4a240c0010b6a2e445dd84218bb2050a18fc001181a0d9409541ed82d205b45c48e1f174504ae02f80430252020c26685f10a721b3429d8f688253010c02f8e651ea9000609580010116023409481ed17ce0e9c210848083db38dc094c129063e179c5ff812b0002022c042808d0c2e0e840f68bf68bcb2efc5ff856f0ace13bc5fa84d315cd04a6094831f8002022c04685e7063e0004042808d0bce2c2c4c88f4b000202145a4808d1616179c2f2812b0002022c042808d0bce185c2b78567074613bc79a84d314bd185e2da8be717f2308458482cf0b8e276c60e8511075630422f3c3a700020234042808b17ce2fe40948b088a1f2fe42b985670b6a2f1414a8281128d142675d831505933b9477b400183be0002004ce8f1795000600080090592174c58944218ba62ef45f8856f0ace0d3426984ef15ce071c210851107422f92240c3a317c5002600082c900120c7e5f383a5063d0b260008009074e2f9a0c1c2cf050e251a004c1df0012000428481830ba619647b28bbd1e060ea45f2812b03db1444530418383060edc00085090aa20024095850f1c623cbc164816503d90b265ff8bf5179e14f41d482c883db016c02180830be61b3c30d860b1c620edc00085090aa2002409581270bce0ebc24085c717be3b7c0f645e78b6a303c5e9853d059e2772287c1830a1e04ac0048509076e00042a885e7075e072c77c45e78ade159c60784ef06c5060e1db80010a1215440958183000238c45de81e71e051426004800103be1422287c1cb177d04a616781288a130ec45f143638a7a0dba18fcbe105a33c3c5f8412982563d32004c3b7000204ac1b18e310012174c2a88183025205945bc8bff179e0eac29e82c997ee14445764129825600041b18e310012174c1db855103063cbc02d8043010617cc2fa86cf0d7e182c30d864d025207b416782d105922ffc588853d15da143c28485331ea60d4c2c6831f0d6907b6095805b0b6a04e44ee8007047a07ba0c1c5b51da62fc44ed852f13b904a61db8551179e2f345ef853d15da171c2998bdb1eaa0eac5ea400986c616d41d9800916f23d1c7274009875a0ecc1b18e31069a000409580430ace16d42b88129061609f4147842d030600241108379159607b44ea40098002016c02180830bea1afc32686050012077c1bccbeb08222dfa0c1c34d17b62f545be831d1c7210443048edd069d04a61d683b306c60004095805b008604a477780830be217cc0c186cd0d9e1334330860b0a723c8429d83c3077e0dd41bc8c1517f60dec1678b59026a051403b43798bea1afc326804317ba2fdc18e836d890e0d3a094c3ad07660d8c718800100b6010c5e78bdb179a08940944363869a0edc000812b0ade159c1b6855109de0d8c0b2816717fe0dbc29e8bbd17d60de426983ab15ce14447ac436f95da14cc574436380020db41b7805b008616d404183630bea1afc30b85e70616196413e8e9f1f09179e000836d06de0d8c0f3805b0086020c1a685670ade13bc1db85510256179c4e581cb17922efc5e583ab059e39b474189e893970d342b3856f09de16d45de8ed317e2134c4ec45e78002179c0e58c27177d179e5f085c717e10dbe78289cb0cb10d8e00085b506da3dac100801900b6010c04185f10d9a19841bc836f06c6072c5e5436f86e60dd41df853d1ef50db600083b306da059c7ae436d876600047ae80010bce079c1b68e3f04522ef21b6c5e70b6a0db4183830d075a00045898f5700b6010c04185f50d7e19342f986cf0caa17c4366866102560c747aa836f069e133420385391d2a14ec0f583c309260c82589c1cf1779179e2da836d0002016c7b58201031a179c58982231d4d2c4e00083788bcf16d4183830d1ed607f410183ad0086020c2fa86bf0c9a0de474a84cd03963d545e143799e062ef21b6c3b3025616d41bc8bfb176e0db21bcc3ad000239ac000805b0086300c094c0830be2060c58a86cd099a198429c853b090e0f0a000c1290002059471b8f4116f1000671b837902520004718812b1dce179c5898b170b8e120258bcbf907462fd2589c5e718420e8c60745e7874e0ec460443799c6e04a40008e3100b6010c2f3863b1e5e020c5e385f30d9e1954094863b000238c4095805b175e0de41d283ab1de2)) (q (ReplayFast.packedGroup 6 0xe242da8143013a024400b8015001603a470f8001181a17a477681550086017c0418001181a38c40ee8043009617d435f860501d6144418f8e9c81d717d435f860500862dd4607810501d6078c2038c2b09be0d7a1bcc155001600040108e1f06f205a40f683af17050556006800b000230342408e310712387c074863b071216d40a1809d1c3e3bb4021861702aa272c5ea41559dda010c02f80830be21b342f18001181a387c2da8143013a38a40a283a50bce05542f585110d4d185e1c485b5028602740488e1f000230340218acb00be020c2fa86bf0c0a077430b85111e8a3c9c5ba461780862d9c30b8bda83bb07745c64acb80862f545c28b6f182a017408284111eed17a65f28bcd0a222fc2240c00d00160004010837903da00242f343798016003478280210b6a050c04e8091002a387c07485b5040217a2095c4650d6903a60a88f6c80430004780400d8016000402185b5074e0ecc1d8800d03da008470f8143002a024404e820113b204ac5f18c0717062db402f8105010617d435f8605039603a418f8bc08257002c2da80210286005410089d9013a387c00083b303da0e9c0958481099a136c1bc49d99dde3c1c5e643799596307c0f18be682ab00340218b6716162df2095c00b074e3d9c7ac831d0016300c00083b303da0e9c00680430b6a00840a180150402387c048809d1612017404185f50d7e19342b98567053a15c41d8842d1c52303456589d902560d3c2668ee505920dec1bc8e9503d605440b9832116b1008600083b303da0e9c00683b100862e545ce8b9f1736089402f812b02520dd41bb837b099a2e645a1803b00f2080c1888e948017000460680430b6a002c0108b971d6a2ffc0a18155013a2dac0828b1100ba08b42888bf707420eac0068bfb02d63862588c021084119260a88b4a8c87190c3244607894210a21c4c0011e3500860108389001638c4303806b9c3e16d40a180150ae6159c0354607800230345cf8ba707422d8a1c4c0210712179e0008c0d0b6a0e9477883ab173e30440a18511002a08045eb4389801600841c483a117610e2600081ed00163c1460685b50712387c0a180150122027410085e9010a3cb4353851102a22d521c4c001181a2e9c5c88eff16c5008600580010b6a0e242f381ed0c0e38c477680211c3e050c04e8e311dda00040f6808d181a010c796805d010617c436685e3162214442eac5c70ba92c460468043171a2dd4585c01f1e55181e00083890bce07b40058f050c0d179e0008c0d040e0ebc1d585e70a22301a303c08d008616d40108e1f02860054048809d040217a41b083a91d422f045c1860716d917a60008c0d00862c2402e80830bea1afc3028b0b0a222f0c5c285e916dd2c2e0218b8d16ea17a45e54b098086012c7a88bbb16fa017c14380831b5a3a72010c08d0002303402185b517362e9c1d48b63173a3b4476c81fd00be2e3c5a18203010600841bd8e7300d12b2e046804302523d444e5cb8516de196602e801f020a38621c4c5730ace002c1c48e1f001216d40a1801500d70a5c0dc40098b6a050c00a8201013a024470f8001181a01ac1d580090c7705a45c68b8503bb14445be40099dda02340008c0d008607742e8805d010617d435f86050012010c2698b8d16ea17a61438e9a83bb0234021812917863d445c2860716dd01ae70f8567069a15bc27785b5028600541008eed013a024400b8e29028a02341db8001181a010c2b881ed076a10b41b983750c76077479e805d010617c436685e90cc20efc1de8493064207ac03586590a5a1a9e0a88b5c8cb3121c564463b800207b4776804317b62f245c48b730c0f0174143810517dd0776776808d0002303402181dd0ba2017404185f10bea1b3435f86610c9a0ef47c08483171a2ea45e545d197be134c5dd41dd9dda02340218f3b00ba07721c4c001181a2e9c1c48e310ba10e260008ba7181a2e441c485d196c60bf61d582fc8713000477f42fd8b8e2e8a0eec0830be217d436686bf0cc21934794400b874e003400580011d6a2e5c2da8143013a2dac082815500860eb41d983b117ee2fec5fa831d0cb1002e00583a7001a00042b385b50ae20eb41d983b103da17440ee8b9f0c76304470f814300be2e1c21680910822275417e83888ba300041d981ed07620e9c00680430b6a179c5cd805d0456387c0a180831706024404e85f516da1afc082860501d217441438bc083bb00041d981ed07620eb400583a7001a159c2da857103ba3d445ce8c1500ba08ac70f8143170a10b4048841113aa0e2617d8e8c83bb0e247188001076607b41d3800d008616d40ee8e1f02860054048809d090213347aa81290c9e08ac3538bdb16fa2d9c303861788223c9a240c5730ace0a5c0e041dd871238c400083b303da0e9c0068235172608ac095812906ea0ddc1bd84cd17322d0c29c803b00f215241228ba503ba2ed21c4c001076607b41d683a7001a16d41c48bc31ea22e7460a822f00ba185a1c4c001076607b42da84811c3e050c00a8201071208ac267c22f17750e2618e805f074e00340218129010613342fa85390d7e15243268389069d120600083b303da0e9c0068b91045e04a426684cf0a7215245d2400b874e003400580011d6a2e5c2da8143013a2dac0828155181a010c1d683b307622fdc5fd89cb17e9) (ReplayFast.packedGroup 6 0x80c76c8ed102ca00341d180e900022cd40008b29008e01a2006c5b5001608047688ed903fa080c006805b02ca03a404b40eb859a0b1c2e186b4812f39140008b3500d20e940008b3f0123171c59d400d8b6a002c1008ed9000216f42b985670ae20e9c1cd83b3076200345d18b9b172e2e745918b91173e2d0c048837b053a2ddc2168287082225da006c00b07620ecc2de8ed9074e0e6c2da820103ce00042b38571001a2cbc5fb8bf913222fec5fa809106f6119c5c0842d08222a12006c05b001a0e9c00585b503fa080c76c8ed11c8a025c2da820101d300440294097800201a459a4091802a15cc2b38571052a03e4080811b084501a60008b29166e2c9458e822f004e0dec044804b9dae01a2005c56f0ace16d4005800d011605945bc8bf7177e2f3c5ff83af0a2213bc5fa85e509a604bc4f3400d801a2e5c1d981ec801b0ecc5bc400b8ae6159c005829d001a022c048804b012e2fdc5df8bff170214441428001165e16d44a68999025a1f3c7338052812f025c60c85c7075e305204bc5730ace0a741a68097050203aa04cc4671e6e0a1c5e44097859e16d44a3894d08ce14441038c288097024400685730ace002c14e856f09de012c5fb8bbf17ea2ffc5c084d30a223a22025c567001a15bc2778091011615cc005829d0b6a0b3c0258bc3170a306474182871295012e048800d011615cc2b3800b053a012c1d282cf012e16d40748099128d03a62b3856f09de03a4075c28316f503a62da828717062e340ee8f08813316f42da894d06ca2504715839a812f00042da8b2916423bcc59f404b9c26012a048c00d011615cc2b3800b053a2f3c5ea8bbb16fa2f7c1438091075e3c52048cbdf161a15bc2b385b517a613bc2e8894b132e267c16682c708d2170c2fb400d8ae6159c005829d001a2e5c5ce8b9307622e445bb82870cce144c2858b070ace16d42b883b3173610b45d18411128a26342e282c5059604aa006c00b001a0ec42b98567053a15c41d9842d009602445fb8bbf17ea2fec5c0841108ce0a144c640918ae2159c1d9842d074e16d416780911e6e025c5e18c07182a0a1c2088944812316d4164894713aa02440ba874701ce0a045bd40978ae2159c21685bd0b6a3cdc2338bc918160a1c4a6894506ca103c4a08c23073600bc6d740918b6a251c1908bc9050e2e22025c5730ace0a7400085b516522c845978897030500362b98567053a2f3c5ea8bbb16fa0a1c1d88b7d0ace15c41d98bd3085a2f6c20884671319002e025800b0116384c006408b9e32199a006c0010ade159c2da8b29165e2cd459f82cf0a22276c44b83af09de3c24599400b800215cc2b3800b01162c8a005c3b30096002c00085730ace16d404b800d17f62f2459d82cf022e007c186829501f20a04048809b0e6a18445b98277015e22da04bc0010ae6159c59a808b822e0a54040c0f9001e388a00fce691b750036025800b1c9a119c00686cf0c961a14040808b080e007c246408b822e2e2a040c467076239141d983a7000216f42b985670b6a2cbc59982cf063a0db44eb848d0956101c329400d88ce0ec41d983a70caa020408b808b17f22fd418e836906f600345a8408b8766020432a861b0c16119c1d385b5059e3c44287800913b604e409a83690406148c2e285130132025c0a282f306f639bc58286b48103186c305846700022ca45978b03030a0b3c0fa800902722d4c09a404b80022cac010c11700ad007e2498d8e801b00bc028400b801608ac1148bbe8017133c5e7400983de001c0c281391786119c5e44001801238dc000800b001a0022000c009001638c400f802102a2178400084e31d7a3a1a000c00b001200842e985b506160ecc147800116fe05ac5f5401f8012002c2da830b051e38c40008e5107660e22000c0090002002c010800d875a174a000c0090002003471b80e88003002400585b506160a3c718804b011638a47528145004205442f080eb000208dc2714001810200046068b69179a2d3c00f810503d23b3a075cb7f04422df2045c00900022e4c1108ebe8097002c2da80430116050c04880210096020c02e805f1ea1012e00485b5061609f402185f50d7e181472080090b6a0c2c147804b1ca62dfa045c0010e92008671b8008801b022c00480011d7d002e00480010ae6159c2da830b0532387c0e78b908013000402185b5001600245cb8be11d6a387c0a180e9002a005c048809d001a2fdc1d4837317ea0eb41d083ab06ea10841008f2f17fe2fec02e816b06ce020a006c00100123ad45cb85b5028602745b581050122005400580e9181a017c0068bbf1c622f3c4ec851117fe00840b583b317f500860218154801b002c5dc80098016000400680091c6227641d68021075607b2010c361004238541d585d48043010c2da80eb0042050c0748017012202741b983a107560dd416882fd06ce020c02e80590c910d9e02185f10bea1b3435f86610c0a0c7c5c389e918390c7e29e83be85fb010c5ef8b8d0cb22dd2075ce1f0043000417e8ba68013002c00683a906c200245d985d68013002c00683ad004200241d083ab176100360008c0d001a0de471883891c3e18ec00683791c620e242da8143013a024400a800b01d2387c776804301d62e145b78bd5020a01740aac083008617d435f860506cd03ae00683791c62)))) (q (q (q (ReplayFast.packedGroup 6 0x1892043c05d02ca0b3c04381308103045c040408783ea2d8430740838d1218f2035c1c9039e31aa032c281050633c2006c00d0ccd00c671b8008801b0034018812d102a206a018c5b51e4900361b7853115cd002600085730ace16d400481271c3e003418a82970de200c459a8bf717ca2e147758311127a01947188bd503d601ac715821a80cb00340188be503922f0a018c009024e15cc2b38e1f052e1bc400685b500be05447148143028a053c00a80311d6a2f845a88b6b008a021c01280831c622f3c288820917fe01941d885ed03822fd435f83b3099a19345f48bfa810700c45df8031001a03aa035c5b510760bdc41c40318012003401885b50286003c029403180be38a40a7814502a2387c0008b2d16423a6458e8b1f044a01140b4802500623b5c03240318002080c1048e2516550036006806b0011003600485b502860054006802b8b6a0802006c5b50012050c0078e29024e387c2b98567053a1bc4000800d165e2fdc5df8bcf009e14440b78bff049615240e88bfc801b16d40a1800f1c52053c0a881270de2387c02980010b7a2ca459a8b21163e2cac00682870a2205bc0838b3f0e7a0e9c1b2839b0e75003616480010b7a2ca459a8b2116560a1c1b28511001a2cfc1d3839a801b00344aa401f808a011c5bd4009801200ac0188b9500022c8c2b98567062a007c14b81b9031607545c7403180560024718808b00022c8c0f48ba503de076c5c7402b8056002400080b7165d00ae01882cf0056002471885730ace16d40418091003e0a5c08d8155026a025c04c8b84826b16d45c68311050624f208dc5730ace16d414b82c9037e136c1d98f3702362f9404cceeb0131046e2338ea917d502460158314810700c4167802b001238c400085b5165a020c18a8091062226a2048c0010305020e0008b2d166a2cfc04883a50aa204d2018c001001238c4595802b179a15cc2b38315062200c40178e23009e2df414b8123023a3ba42d7827712c20adc45c4031801238c40158bcd06220c545ea85bd1696021c0188bdf0b8e2f6c1d2855117ae0e6c29e837b141500c601580091c620c540008b2b13b2059472685730ace0ec45e98049010617d435f86050062004473381b91b760a5a018c0011c622cac711804f16fa040c799402b8012046c0b2802b006202de2b9856700a600440dc8021052d00c61678001166a00042da8233167d00ae0048e31000215cc2b385b5165607bc5d58031005e388c0278b7d0206047402280951dd23b2c13a829716ce1804015826f0d9a22dc45f85fd025a02da018c0091c622d2c0008b2b17aa16f42b981ef175609d402980311cce00d45b38bd1073a051c137837d0f75046e0048e31000215cc2b385b503d2046c60b8b3517aa081c167802f1c46013c5c28123182616bc77582970b4e254208dc00902360774715820783d238c40f7821d0492014c0088ec1037507be2b9856700662254711829683bb0b3c0ee82cf03d2000459e85670b6a16b41d9889713be076c15b82c1164a23343a38ec5018e2d7a0f4c4db1759077600083a7166e16f42da8b1d07360dec4e381838766225a08dc0091c6200045958e0b000238c459583b117a615cc2b385711c46013c5be81231dd22f642d78429052e103c0df899309b6396a005c0f30155002600580091149014601a8050801300245df800b01d707245f0400980b6002c00081651806046c1d28009166a2f0c5f28c11008e023c04185f50d7e181418a80eb0206045c5c28f6f1d9503ae0bb8e6700a10026004800b02360e942a885730ace0c5470780eb052a0c440c185b513620bec4af41838a5e3aba075c315074a15442b985670b6a2ef45878295050203ac75582f70305003617b800c812f16d41678096827311a435a4135800216d45958b37059e1444758411b80123ce40ee8009001615cc2b38139023604d45e48b19052a0c4414080ea8123000404841dd80160c520c1c52f129d03ae16484690b6a03ac75741558b6a17a476989ae81d7143428380eb127904e609a8c28825716d42e781fc8013002c00485b503fa08040c6821f025638ac082412b8022000472e410580023a5c5944009801615cc2b385b500122f945ea82cf052a0c547b78099862224f2004c00b020a0e94095818302720774284802f03060b3c1d28c0302ca119c00486cf0c6e0c441d281651dea388c04c400980b6182c30d8155001107761d2800b0002225c2844139859e002c601816500b616d410d81390412021c42686ef08ce2f2404181850bf1060e1d2811a82570e94095411b826a2faa082c00b020a0ecc09a8bc8820b002c08283b3008e300c0b2811b02560b3c0c28135183a016c5f5808f010617cc367860b0c3607bc0aac2031cde38f40a28b73012604c2095c13517b5046e2de85b504360e6c08d82cf027204ac5f38c1d0412119c426413996b204d62338508825716d41bd884b138e08242338bea823715cc2b385b516962f6c5eb846706f6271c17d829512f10416601816500b600045948b3716562cb4023808f059e061404185f30d9e182c30d81ef040608241028b1d164a00e471e8b1f00ea024c0a28130812f14444d74069808e3922006c5b5129a251c1b28940801700042da800b0402004472c85b5001608040088001001a014c597400d80b616d4005820103fa) (ReplayFast.packedGroup 6 0x10d421c83390caa0ef25bfc435087210ec55d46b585d2094435a494187a20f9224dc94109352df60d784c88c1b0f7c2bd414788f61a2205cc025028e02e22e1c5c30c192dee2618b798aea100a5bbc4b109850f062ed83c096eb3d7c0a84233846607725b9cc7906fa30da043c185010d2dc625884c496df15d42b4842889db140c25884c889d313b42b484e896db16142e44b6b80e60e7a0c4c023031201325b4c5990b592d9e1e783e496cb070c0e38c6c96c7166c2d64b6183522d76363827496b312c42754b57802206e232bc013003235f420046478c8e195a099c093028e04ca5aac19703710116022816b1d6d2d4e199857a96a3027c008825b01b12d3e08980fa96970d2401e84c89693133c3404b4787aa2d0e2d0857a967f147c242884d0ac2157428a8b3d9c42172259dc53900092136242851f109a2cd2234c2f308d11b4e26284c300821b4a234c52900c60c842348382967316842114b3784ba031413c4b35890a11aa599c52d095e1452598c07304352cbe01d807c965b11542d74b2b8a2234e2594c2831a2d2c9633984149647164c25786b484ab15fc12a82fb13d12c862c981b305b92c7e58f8cad06ee32a258fc37b06fa340258eccfd050a34fa58dc94109312c6622586bc962f35fc2e54b1588fa0e6a589c52b0b952c461b386c3161f16142d44b0d8aee09d2585c473088a1a22584c1eb0a2d2c1e1b2846a960b0f441f34b038aca19c2565c4cf0c612a163298516941739ec2e549e985ca0b4a4f3c48508d9179600e804d1d9a17924ecc5df0641196632c86d693ab1afc1f249cb832606ea4e3ce11031606e42cf8247049206bc27d84b109860c4c12b85bf0af609dc14b83f302b636a24d8c5230a660d9c37189ae85a7148c0f582d2833306640cd857a935f162c2e54991842625e60c681f892ef005c4618d7d01b525564aa8c6f039e34da4aac1e10392077c63146df8dbe1b024a7c37b06ee3262310c5430bbe1b221b4c46706d10e261c48620929700f406f49418a1e0db249ec0410035230e25b88a58b3e15ea074c0e90375225e28b82f503ce08da426c50b0dd21a04267852f0a2a156c2e4483b8606097c11b481b8dc612bc35b48158ace19e23ddc4570b651d261418cf28de30f3c3784747879e10c42438deb07cd1cf621884871c761cee24c87358a1e1ba2378c4311c760f9c33686e48ddf11cc2df464588e60ff2071c59b0c890376071800f01b91b8629785ca8dbb027409e46db8aea130a36cc5710b7d1b562b385be8a8f0c842ef85468da70c9c1a546cf8b6215a426246cd8a0216ca363c57709911afe283836c8d7b16642d746bb890a126235cc3cf0cd60f9228cc51f0a311ace0d482788d53096413c464980e61922353c34308051a862d0842c8d37095c33b46998b420a5a34bc4c50ade16fa349c321099e146a348c575098a130c020832906951a261ea83fe8d0b095c13c46838686132233cc4770b7d19de2d080f5052d19be2da85be8a3314bc28c46678d1a125a331c4b5003518ae33e862a8cc31214237465f87a2197633f86598cda0f9a32ac3790cc518a625a86288ca71084368464d887a0f9419b8649873e0edc24d46458a0216b2320c8c30b5118fe12c82368c7b09142a842d784a60b5a315c68d093101963158065050a34ea31dc337098518de1e884708c6b003c0d742dd89ae120416e41638c6e058c31a46378c6e33a40b58d0e8c6f05a40b2816d19d518d60b3816519f900be01780768c57019467c46298966006a197c47b0b7d0cb6197832d0af518960ad85be8c4711d41cb461d86560d2a30dc3d507f9185e2b485ac8c2b095c13a46118a9209220afc15f0b7d183e23c85be8c170c2412f82de8c0b036c071809f04e9180618c834e8bff05742df45f980820d2a027c00f009d0b4e2fc82d285170a44145857a8bfb094c169406786fe019a2fcc62b0da117de2dd8f6886a30c641a845f5872601e2195c32b065215ea2f9ce7b0b910a6e07d85a105290a4e149856d053517c630e8ee10601012e02c804a8bdb00fc6d940878456021a2f5c2351e7d03c602f80f08bd3012474f45e780b23b3a2f2c0591df90136021804c83e301740f8413380b604ca1a8c04906a10dae02f836a869f01241a7435580920d521a9c04906a506d602381b481db011407640ef808a03ba1b4c05f06d1019e02c806684e3160413843eb8afe0faa1f4c57f07d10f9e2bf83e687cb15fc1f241f380ba07ca2ebc6c70d71175636386968ba31b1c33b43678daa0d9a2e7c6d50cb9171636a86228b871afc2ff45bb8d9a3c2a2d5c6410c69159632086288a27190430a450f8d261a42285c6930d05142634986788a0f1a4c33744cf8d661a82240c6b30d3111a6359865e88431b8434d43898c7e1aa21bcc6cf0c890dbe36e85ba86db1b6c2dd43678da616ea190c6d90b750bf635e856485bb1aec2b242db859e0594115830085b302540228e3485a3166470042cd8b6a0b6a164c5b505b908de2da82d884670d8401841ed82ca07b2117c0011d2108962cb85aa840f000459f41f580022cea0f7c001167107a60008b3683bb000459a41c180022cca0c1c001166105560008b2c82a30004595413580022ca2098c0011649046e0008b2081d7000458f40b780022c7204cc0011645025e0008b2e8123000459e408b8d66)) (q (ReplayFast.packedGroup 6 0x14bc59f86a30f82142c6c28637058e2ffa0a4c5b903ce0d8417388cb0a3214bc59f869d0292233c356842f08ea12ac1db854088df233417387be87172f143e242d78c560eb471683a903ce0d841c58581033611bc34087f105ae2ef42c088030fc20f441298693102e12c43fe84ef103e167c3e842d78b022ef42788ab1138604b416b862f0c6218cc36284cf0a1618dc2388ac7079a0f4c587851d154e10bc55f859d08452ac63fe89c3025a0b5c3188633099e142c31b851d157d1a061d683a903ce0d843408ab10b022ef2558c2b715e11a062c087fd177a16044ee8ab115d21a04129869315c60f341e78b49159911be315838b14c21fdc0cd85810752079c1b087f109e2270409682d70c5e18cc362850b0c6e11c42378ac3079a15741e98485154a2adc5a48d370b520a942178c3a9693112c2cc84228d2712bc2c58bce8ab30eb41d0854c8aaf0acc5f28a1e871718ac0f3836103360e2c465890f0f7a245448b812d0a3e1a4c2ab85590a362d2423846938da21a4c33d8bb6871718ac0cd81e706c215fc47c88010f7215fc47d851f0da219ec31b812d118d066e71683a906ea080c1008011002a066c0c680e109920f141d6838b071a014c2a882450b7e0c1c07581e91c8a3c1404b80b703da00940254801977a249a3ffc5010fe308040cd818d098918ae1b085b5181a1fc45eb862b1b0a203417887ff100120364878c37122918ae2da862b101a0adc6794d3b87a210f4601826d0cfd33ce2da88f91b0a23cc59f88f4901b33cc178881d101a36144094cf39272304c6c2892e8c5716d4679862b05e21fe2315cd850c5533ce49d82f1103d2f5e60681e706c233cc2c08bd7149a2ef45254d37977a2b1268bc44d08452f5e6798c0d0fe20adc5eb4d01887a29a267cc43d14d52f5e2c085b503ce0d8453c8bbd15de20741e880b519f20f9c334867b18062f5a67ccbbf17af361457d4b3d8b1614cc28e8b3d099e0bd45eb4b3d87a212bc2c5851d0d3e1a8c2eb850b049e2cf431b4cf3981a1fc40f38361179a33cc48a8bbd122d33ce1b081e7181a1fc45e68b930b6a23e46c28bbd0c5724b4493843d090a18ac6014cf18d8a13c45874ceb852e331e051813c972724ec49c851f172532b62578dd882930f4434f86a30cda142c0a44c7985e20ba43f44c198f920bb447547ff98321ffa136c66d04da0f9a406cb3f101930ee59c89888cbb300c1e8843d0cb9052631b814907cd304e59f8928967b049c16647fd89fa12c461347f18b6a16fc23a8c0d03ce0d846378c79187616043f88c130b02203c59f8bbd05e21ff2407cc15157e2ac42c5851d090a2cf23f8cc6f03ce16043f88c1714d614645de869f0d46133c178850b0dce203c4048637135e12bc2c583d1024e0bd42eb824f05991fc62c08681167e2ef417887f08d03298c6018681099e14745384ca9895e1a4a61dc1e7187624ce47a8933167e23ca499c927185624ca63cca4b14d229842428c030a161ba453a8a6f98d629ba49bc92b126e24544928931090a300c75c8c6a98df13f46f04c6b8b1614c42e44c3b921e30de48b8b3f122130ae6018b490a39309e2cb84e4984328c42988a2a92bf0abc150895e983f07246324c1d8a5e14cc5384c198ffa2cfc4014c139572304c3ff4c178a5e14cc57a4c158a5e14cc55f4c1385e22ef2608c1cb1a852e9e21f8ba6981f14bc2998932981b2f94604c66f08ea05ea603c437148930161578a27146628545fd8a1e98070f4459a4bfd91c2237447188eb17f70f4459a843d1bb62c3a5fcc3dd0af52fde15588c097eb2494495893907a210f459a8ddd07c92b462448ad097e7026c14c4bf1857a24ba5f7c3dd01ee1a825f5c29f13112fa62b682cc8bef023c2fb4be784261322345c67b0d152f9612283c517c70eb42a84be185821caa5e7cbcf0a3b12bc299851c8a0b14142e44bdf831a13225eecb9714e92f6e17b89e297b314bc7034bd78dce172a5eac34717a706ac2644bd191ce0af449c4ba197422f2a5e7c5d70d3d2f362be857f12312f2e29889ae8fb70b8c17887da978f10bc2d84bc585c60bc43ef4bc38f8e0b9c46a4bc1887a1fea5dfc43d14ed2ef628c851f0ca52eee3dc82ed11b11f4615587d09773091418a4bb3887a10c452d4ba788621d8a4f0c53313c11f5617182f10fa92e7628c87c6973710f447e47c591a60b9c3e24b9392762ecc49c4129811a04a20a5c2e7029502e604980b8967f14bc59f40678112019a2f5c52b0bd517a611685e88bcf00742f34b918246015a5b5c47d16d52cce28f8b328deb0be46f84001800236f202dc05b00be2e741d48b9b00ba2e4c7188b91075a2e9c2b785670de9195626c8654976f158423846f589a613bc37a4bb58ada08da5d9c6530a312ec612f8294975f161c2d44bad96723b0a5d5c18b03792ea601e80e0974b223c2938ac297470bc41798836973f11cc1ff4b99821e30ea5cbc5310a5e29ba5cac59f096213925c7c4f909ea29ca5c6c2df0426371a5c5cb8b11b20ae43a64b8b85660afc3904b89816a1bc2025c08900952e1e2bd832b170b12e400d4b838b0a36042e44b81832607ea054c0a9028505de0bb867902f919562b4856f0aea065e0cb81ba877b00ec03a4379987e0424663433986fe00a404483190caa18043258e5f06f2199419c843f077919561bf80290112) (ReplayFast.packedGroup 6 0x1afe426880f126918ae1b983a1075a2ac40a28373002e0eb42bf83a906c22a941d683a10c56233460c462b86e61f641d683a906c21b443158421120918ae1b9801700320eb41d083610a32079c31588cd0d7e24d24d4c47513512a9e093824f05bd20b60a28aa7158e05241b08acb05e620b2565caa7158e05140a48acb0afe0ea41b086d108420eb4426880f11ed2b2e1b08523105b19bc23a8387075a20b4417854d0cfe10f46784ac786e60e841d68ab18c7a1f62416c82d180620ba28cc13d0a312a9e0a28aa70292205a553c361075205141d68373002e2a9409e8bbb06e60c9c19983ad0afe0ea41b086d10842241442684c9154e0c2416481e70c5623da553c25f171a1922482c80f109a2412552c13d0afe1484480884d120a2cf40f385198a320b22537c25f10760c0c2cd8b81052928c624385c8944f166c14a4663899613141a3866294470a944c24a218d3a203a469c5230642234c27884fb162220624f6c5771b8d27ae2cf829893bb113c2cc85b093b714045b449d58afe27524e8c421101d26ae05986fe8e1b0ad438649a9879212aa4d3c3c90a9924de1db852b0a9924ce43d888d0a42247a498c2a512e921061528840925715b42d6492786622d4a48fc32111a7133c40748cd8a021532426c4fb0cce13a45ca8894903f0a9441f47d98032004c3ec4817848e1922407c4af0a661452400c5230a4220a23ffc4f1162615323fec2f305da20923f0c2e905de216a3eec25f06060b323ecc333064e2df23ebc34b09911f5601c80768f8b2ce43e247d1856e28a23e2c42306122ed2375c6a1167203d423146c58ad2130a35fc4b109f6131426181ab0d470c9c00d4667896213ec262464987422f8a319c303062918be17a831489ff13fc613462b8a4232a2305c43314ad17f635f83ea8b6f167427245ab8b6a097c461438f890e2c6a0a4c149071e30222abc2a71189146609e860a895b0be44c1438f8b6a091410d838f0b7d11be23a866e85c32eb421542d788f219ba15fc3a1073d09b624c8dcd0b5105261d481e706c2052423e80730c5e0eb413685d902860584237816f02e2047c089842b057e0b5c17082b70b0212b428c82e3177914662c08633134d12b65638ab90ffa203a170c36110190b5e0f38361122a274450a8ab7155e395455284ad1af50afe1d4807308fa17640a1816108de044c08f842b02e205bc15f82e1056e15fc039847d0bb2050c0b080ad075a0ea40f3836105ae0f4428c8bbd109a0ba417189aa8a330f442bf89c304a61a4c53c87fd14e10b5e2bf851905ae2ef228cca2115c6277456682f70de111be06f801104010b8615b83ad1c5a0ea40f382e108de14642ab8559855e28ca2abc47d0b7e05c43fe85710ade2d245ea805503ea081c09a81c109a6122456c451983ce0ea41d6846f07a20d8428c85ab0ffa155c2ac45ab8faa28ca2acce5513c6289c5798bdb174217f22abc3d1166a121428586e914dd146672a8a3115f227ac59a84ad85ee1f12237ce5513b62bb45778a1f05ee17f42d586eb17961ff457342e182e60b84530438b8cfa199a170c47d0b7e37545ea8a6900a612140fa42d785d20b8c4d442bf8afe079c1b0838b05ae0afc1708173095a146423742e185c205cc47042bf82e60afc47342d7875a0e2c2bf83a903ce0d8447c81730aae235c16b8b928aaf11f42df87fd02e215bc6078bd500aa081a1c5c1e706c20e2c2ab88f885c3233417088008aaf15fc03985570c562cfc46785850a5e2ef428c86a3099e142c3738637058e172a2abc9271242146421e869f0d8a19221c5c3ad0752079c1b0838b0b6e1ff449942d785c223aa136c62f02922f9413682d7056e2f941d687f10ffe13ec6ca8ac513a6285c56082f70a662ffa16bc8dd0ffe0af448c426d829218bc16b82b705ae01cc2ab826d0afe2f942ac83d1055e2f940f383610fe21ffc27d89b3145e094c349455983ce0d842ac82e90fe21ffc27d89df15d60bdc28e8acb0bf915663ff8a2285af01cc2ab8be506c2156447982bd05ae238a2acc0730aae09b40f383610ab21fc43ff84fb125e30ac49a45598ffe24a22abc47d02e2080400880150286037c0b0426d84da2f9403983610ab2155c15982d7144d15665f2847d03ce0d843e885590ffe1f5617489ed15f60bdc60187c59bbe17f22acc3ad1c5a0ea45198a270b7e12142ac8c290f8a13fc51547d1855e287a136cbe506c2234c47382f70fa209b415f89388fa324941d68e2d08fa0ea42df8d970ab22ffc27f89310f8a1224242891f169224aa3e2cc0b09a62f22340c94b0c9b050c0b0464989f22c3a319c2e9177918c61ed801a8c5f066c0a4462b85ae24b22dbc93b182624ba256c3d100e611f41b0869f0d4619b42858637024e058405683e9066e0e845b544718b1e0be42e5446f857a23a21c5c26d0ffa24da136c92504da245216bc3d108fa300c33f867d0cda1a3432642bf82e20afc397426d927211f44958bf5087a300c19b867d0d1a19220cdc47d0cdd05261d481e706c218ac71683ad05ae0e2c0a487d505e20b8c3ec819b095a12bc3ee87fd09de1f8c2b38d3b1b0a1f6a0cdc3d105c60bc42dc85b70a361a7c351850b08d6300c24487db0fae361c5a487e30b0a175c1368251085e2ce43e5414987160eb40f3836108de066c5e187f109e205243de87b5173a))) (q (q (ReplayFast.packedGroup 6 0x2f265e08dc70989229625888a494132824290852310f9279e1e889e695272a4c290852310fd2a4e54985291151292627b8a4896a712d42598b52978b2f0426184c5067e37245a94bc3867e132221fc43f0edd2e9621e84410ecd22465d2851f0a46224245cc2ab057a22e2037c47d00de0d1c15f443f887e29b2510ca2115852f062bb84b5106d2eee57283d115752e6e47a8b9b11dd0ac65c588fd0ede0ac44ff4b1385422c4a5d9cbbb1766301c5274b7f97762ecc5be878316fe2aa25ddca4714da10cc5294bb781f60a4a5dac3b911d924962428924975b23f441388f911b223cc2be852905d62e4a5d1c43711e12e8641482eb11b52e7641382eb11b1246e24384851235155e2ab88ea97270d942674b8789f223ea483c529120d2df622184370ec52d4e133801b027620da5a4c7670876294a133c26504ce006a59ec4b503392cd615a82a10e6d0e2e1dc836507152c4e1578960857f0afc1ce4af18b0e16244c742d785d20b5a576c99512f61b4433d8d8295d714bc5b6473f854a1cfa573c365167d2b6622a85b28717120c1c58d7a933b267429085230a3e221256bc3b914c52b2e1dc8a74957b0ee424d49af895e14cc44b89ae944b289457685231145289628f8527114122ce51285230a3e22d2443c8b30a42148c44348b3916614a454f4ab189fa36d2553c4fd0b612a962988dd0941322842948a8c90c7218c2948a08953b121c50c42a3932a0a8c0b7878a95370a7c4ca4a2986062ec22adc52f06ca36342ad851503ce0bd42b082c9024e360a4f6ca0508e225ea409c4c313da132a279c53109e61502330c1b70cbb13ac1d884e68a37121459f8885102622ba267c6d10cf60c8426784850cc22cd409385610aba146c73f81e70cb91cfe15c873e8ab714bc28a855b0b95151611f8544944b2c0429388b294432abc4c28abc9407371c264499d933a2a7429488b093a30c9c1b9499d8a4a149c4414985890a31aa49bc4130ba219fa3dbc7b7143d24d61778b1090bf0ba417788628f1f2674151878e8fb30bbc3d742d785de217a0a4c14905ae146623d866e85af0b5c1d683a10a321f62489c4851059244624286f492030ba4177886691a7167c25c857a909b12242428ad68fb30b5c3ec8372906f07ec16f46418afa190232ec2f505910b5e16b81488c5712c427d84c28a3b16742bd426b8b3e2e1a0a4c26b0c56052432e851d15891976315826b056e24520a4c14906e61f64135862b06e60ccc19883ad0742245431e8a1505662b144048bea8c57197431548098b6a097c2cd857a8c5709ac1b0862b0cde2b1c5f28475106e213415b8ab311262aec4048ac08fe71fcc0fd484d921e20ac48889131013148c404480b930e260c4c28809890a1ff2315c26b06c2202c3158a0f142212144048149106e216c50985230ff920261d4836114020eb4290884d0ffa284a315c80b04d620243158361106e0acc5598abb158212140a487fd0a46224a41bc3a9075a2132315c3a906c20dcc1d687d9109a18ac1598ab315762a0c5608485102714843fe48119b9e2c3a404c809101718ac40b480984d6243c48883a906c2121440581491056148c1d6880890170ea41b088ff075a1484404c84d12261ff64078e2110591ede14f89988f470f3c56745d78ffa1e7417587b688df0ba417882ef0f4509ae32e846f04d50e1e05983e684d709ac1c383610bae1f641b983c5075a066c2a68811101620742788bfa8fe712d45ef46bf8b0a300c242843d17f6142c33e84f10dd21a3434fc5c9126e125a2ebc26b06c20e841d6854d0c7a13c46028bd08a3b1f641b983c5106d08de1e8857f095e14cc2c5880f0a3a1a7c37185d7046e172a135c26b0cbb0e8441b426b84d611be31587d908de0dca315c3a10cde11dc23a86be84d70e1c2bf83610cba1f641b983c5075a19bc2a6847d09e218ac13587b310260bbc5e088d284d7202413587f2901315fc40487ab087a0bbc469462b8f7e1f245fd87c08a3b12bc1e8857f0cfa1a7435b86370c5614723e2c6e91059197632e82450c9119762bf83a906c219743e2890114520ba40a48a97075a148442686d113a22bda480c57f07520d840a483ad109a29941e88c03090a142c374882d145e2a6c1748d92905b14cc2c585c88f8b24042bf83a906c205241b983ad06620ccc42686d309e220b449a8521140610bc2198a6714a62cf40f387c494072c3c15986c31442289249ac2b3140924061d48361087a09ac0a48373075a0ccc42686d309e22c3c361869d12021484159880f143924061598a028cbb0ea41b0814906e60eb4199884d0da613c45fe88fd17e210f45fd8b0f1202248c3618521144114161e889d48293066c0a442fd854a210a135c3d10b0a15fc60184850cba2414285826b0dd2141417e49058afe300c69d8d90905b0acc50d423785ea093c11b4387870e20b43ec8373078a0eb446688f9056e29da416c145029220b2315c1e7154d0e1e31582f1028a15fc1d48361120a052415b866f070e0eb442688cd10f2148c3688421101e29ca482c3730fb20514416c3a10d7f0eb428cc63d06e6005c28c832706662f9c324462b8b6a20b4315814502921afc2df8ba3070e20de1d688cc8d7f16d4416862b028a052441b857f07520d8436884210cde0e1c1d688cd0d7d20de29188370a0216fc1c383ad0a99) (ReplayFast.packedGroup 6 0x146403784ff024e1f142e48637067e160425682670b021b44210836d0a1620cc3ba829f05fa265a31bc58106ce0db4371850b090a279c4168c15130e11c4509455b8a2a0a8c11f82370272146412f8bc9024e1f142ad45c980de2d4c261455b84be2f24093806f0b0214642ad86d1084217245a9859b0986202419b83cd178e27522e4c88905fa2ab22adc48506da142c5a9846d079a202228ac23f027237842da81390b7e11f4151823f046e146407185150b0228244838a030a42148c24283d104a2163c42c888110361bd228ac58106ce0db436886370dc6142c21081270b0214542c0855b053e24ac419455b9086265c49582fc895b22245568a0f095a26c228ac4cf13ce12141b28a010dea25d2151c23f046e04e415182d79bc204e2151c5150b021724151899d06ce1b8c16b855b053e287a2adc4850ab50a8e28c84ff024e0a8c4488a25090a279c75c855a8b93145428c85810b92267445f81270545172612f8bc9024e01bc2cd85190546224451289e70cfe2d4c33684c3066e2f1c4a042a386ce0db4371850b0546288228ac5190b6a16fc23e80e30a2a218c14f8a028a2b18dc093858106da142c1b386e30a2a279c3db4515955e28544888988847f08fc164c2ef05d2215a11fc1390a02066c16484fd09e208dc28a8581133a0d9c356895f0a5e15041dc89ef047e21a228ac51903360b2409c84fd0a0213c411b858104be145409385c88a2b26741b6850b0a2a1ad43ba45158a2a24cc43d83651111204e18482cc8f8b2244512851f0a46279c24288af0a161f123bac9e710dd08fe11f8b970a851ad6368842106da142c1b386ad05fa279c57488330a5e1e3a28ac6d108420d9c35682fd182a2afc3c78a12859304e4280819b133a13f411b85810a320d9c3718a210592049c2e486e30a2a0b5c17c89fa8b93146412f82de8ab7156c2c786f5184217222adc9a118d6267a28ac6e305ae163c5ee85ca85af26644d08985133d0b261b6850b0547279c530423782720a8c16b863703362a4c53785190eea204c16482ef10fe222c4228251113a16041b282371bc2229a164c13905460b5c0cd86370eea204c5498a6f0b020d9c1b686d10dc6142c21086b50a5e0b242ad858106ce1b8c4ca858f0b9616b417a8be88593146409c82a305ae066c31b877510261ad4297858115260d9c3718a6f14f625ec2c788410b960bd41648a8903ce14542338bbc8d6b160409c819b15261b4421082a30c6e1dd44098de10d69204e549858111522be417783670dc616b42b68597059a2bcc17a8bca8eeb1dd417788708eeb04e427e84f1054618dc0cd8a930b020d9c36886ad084229a460b86b50a8608f443846b595261ad216bc19b15260b5c1518581027229a431b877506ce0db436886e30a1610845498519102614bc45f89ed0ab6225a45fcbc104be22f66e38837179e131a409c63714d51dd6549813909e213f41b3836d0da21ab4371850b08421dd23c7c23b0a851dd660b86b50a8608f443f855b11391ad65718a9515ea0d9440746378a0224ac5e445c18a62150a27fc813068e2f12151c5810272146409385c114de066c549863709fe0a8c177887f113a21141b28251046e31bc45342a3824e0a8c28ac58106da142c36b866d07a2360c576846d04a212245918a87152216646f984fd178e145227fc58111160bbc1b3836d0da21b8c285842109fd18de2c08ab715c222a41e882ef06da142c236848915a637cc3c745c1824e160409c851905ae066c549836706da1b44371850b084229a427f85c114ba166c12f858107a2360c43f82fd0dda2a422e0c2d70b822a6c50d45c18b020db428583670dc60f4431b8d8308da2bb450289ed0b821ad228ac3d11b060f9c059877489ff2aac53d8d8306ca156c2b083d3101e2ae428a8aa3156a14ac25884ff0c56199c1ad85f8912f286c23889948d6b143435a48418a5e163c2e447f38a5e17ca16fc7f305bd1206364848109ad20ce42e82fd14391afe43e82fd1515141625884c6846f0f4411b81e70d250bf64d88533095e225a09cc13911fa04e40cd850505fa20cc35f82ab117d1afe42088f906ca2cfc35f88fa90830aac45e483382722f6a40fc041035d0bf646082ab125d04e6282819b0a322104480813905de21e417782fd103e0bbc2dc890506ca21d240fc2ef103d04e6498888702720a844cd41398b021b446bf836d0a16279c09c883314ed04e62c08a9f1302133c2c7848504a204e428685c8926324c41528a03940614a42908846940725fc291883e92630a944b482a512c625bc1b28904920329b4152896a908324044208983054a2aca420c90712620bbc4208892926316044988ac517262a0a498c58112620a945c98988920f241c2948521111d241e53f852310f524065118aba8a0b14644808b9b03362f6c28288f490670d946014505979a14145eb8bad17411416400825f06da142c479880113ce141409383371782280a400c801120e20ca5edc51911dd24060cd82b717ae14645ed88870b02097c4808a6d17c62f7c3f9c837002200641a587f297cb01e40b04bdf86da142c5ef4be3910e16041b6850b04be0b7c5efc12713ce29925edc8870b022acc55d8ac511262a0c1778b9297af20ec5c087dd02760c0c5d882930b4205bc07d4bd187a2360a5e7c01100320d2a20fc41f0af5)) (q (ReplayFast.packedGroup 6 0x121429989228beb17d42da832f0bea16d433c806f007601cc1a584b3127e131410b895f8aaa0e9c2a7493f8bea13046e084f1007601cc1a585b50cf20cdc2ab825f065616845d9895f113b23f415789fe8beb261410185f5113a13ec49f4999818236624cbc56d04ae24ac5aa832509d526164c28996927336644958938932f215c15e8878930b227433381a3042e14dc4c249898b3e261e47f857a930b13ec2a983a309d22e540dc48bd910a22f249fc2470aa90bde17b893e92c3258450b4983864a24aa4b0c96113660954519497d84a627a24bdcb7d1691257e58786c30cd6257c1f2c3e5079e25d615e82b711bd257e15b82bd11b925765df89b114e5256e50b82f713a5255614c8951814e15ea49cc0c104ed24ce2d08bf892632c34262491390e210f4435489d913a244c1c68e709257096c12e801a91830d044604913922611f448a48ff84c223fa48ac8d30b7d244e44e8e7092232fbc6fb8b468beb00ec2fa4901883215ea42cc859087d227644e82170982068c7158900920b35dc6b085c71ae524060dd888291ff098c00d48d39c0a0022221cba50ec2110c523489d80e6274444e48c181aa229a45fc1ef0b7d22f64d982fb12c122e611985be9163121c56748af856e0af446c443f887e293a456c2010431227644e82191c5608cc2ff489d807601cc44e8200914f2cdc13c825b0035228e4ae853312b521764f089e28fa31f4442e489d80320c1c004832f0695225e2d083dd04c615ea446c47b1afa006c06183fe911701cc58a488981ea0a4a3c5cb390b4215e414a478793fe27c421e89f68c6f18dc3c584890f0d13fe5d384fe8ebb1d7415382bb0e851d764b082a90eb9221617c82f712a1220e4aa81e503c2074462c487f8b3621fa440c09f014215ea40dc585103521fe131829490db05844a5811f02c1219623e839c90c72e3c53884f714f11f4615787d090bb24bc15e88e28aaf21742ab485f95ae28ea2abcb130aad217615b88b89087210c5254435949e1dbc21a8a5a90b321ac220870e908f292c220876a908b21b421d870e8c17182c52548438ed610d452b484181f210a241fc3651ad515662ac8938906715b42d7482d9a42349c2888d2c903f0c941af47ff8b0a1b0c37187ff0b511b461e883cf143118862978621161d108621086d0903716342c78992901b115c2d7480b87a20f4c554480988f60ffa156c2ad0e411ff62ce857b0fe712dc5c247e191a6006a2b1c33d08051056759841488db158c23647c581ca0a4a3dbcb250d811dd62d08dfe8deb079c10746bf8ce61b0235acb170d551a7e39d85cc8cff12142438acc8cf716343f94637890a121c3c245c9890a2a722c9c2af166906ce25785930a5a06cc26b455b85521c7a2a2c01907bd146e056842f07cd145621383af0851142e40f84c289ff291421c8760895b294c21a876685bf0f6c6cc42a385561cda133c68d0dc60a8a0cdc23d0a85055e1ed857a82730aac4b2406f833601bc09c82590a3216d42df82df02ae09da11bc66d04ce0f9a037c06f046e14040cd8471095a23d2267c8ff121e24541b2880c895b23e447988ed15ce23ea238c5b504b209d413b8dc702ae16fa210c67b08d90b5e06881ad04f1099e0568276846f01bc28c819b046e23d447688f3100223e424283650ffa378447b42379bde049e2d685b30b32116a037c12705de21d409382670a3209a409c806f046e0bbc2dc82d7111212141b287fd1bc2223216bc2ef05ae0d941e88ae710ee300c177867f0a1619f433686e90d1a108443684310545108617785991be616c421783e701661c3a16bc2ef10dd049e133851904d204e40378237024e066c16b8a4b0b022984210852910e91086368867b13cd0a8e2c684870d3d049e28c82690272066c03782a30a3209a409c82670a4201bc5b18237024e3784210847106ca0a8440544718542260a210c5810a421b4433d8d7f17a210844168a5e8843160429086d1084235fc24385ad0ada16644d78ac884cf1464134813900de08dc0cd826714810bf62438c6a84cf37840cd826705af049c151c92b08e1099e5b1858105ae099c177887b107e0a8c43e42d78b0228244838a030a460a8e4f383d10b1e0944656888084cf1604368842104ce24ac35f42678b02099a037c13900de08dc280819b09fa13c4537851905460bbc16b899d09e20bf42568ae70542210a256c8a306ca146a17ecacb114222c442388ad090a163c55242d78b0221ec441883f110a21f444083d104a212bc2968b208547066c28084fd09e22674537858106ce1ab437182a305ae12b41dc82fc895b16045c98a6285af16041b386ad159629d45cb85408547290416b82a285fb14bc2a042d79476258c242884085472a3c4898a98847f0ee4526422597ca00ec0b0406f846e04e428c806f0b720bbc17487e110be2174242819b10b20d946018b3f0ffa19fc43288610cda0894315842f066e2502037c23f05ae1454151823f046e01bc17e4471978222f217ec58105fa26741b386e3095a133c5748997143a14bc23844cf8a6627d42388968895b133c2428365105a281c37a897c85fb146412f88bf024e2674368842106ce1ab425686bf10662b5c17e8ae9113e14bc2a242fd85fa21ba256c99d04cf0db428583670dc6133c24289e706ca20b453e406f8a2a0a8c11f82370ab6) (ReplayFast.packedGroup 6 0x1dd23c3c2bd14311cfe12b88c280cf091c0338154841f07ac107472f89ee2952340c9f1086627ca2afc15500ce02da285c15b01aa2214106834912722302106c34107ae100a105c59d17f108267568462840b08146a68cb90416348a102c209040a083465b4209995e082469044e382aa00242fa8130858f12cc723415d857a07e20adc15b00b2057449289ff1bf207e6153897282bb056c02c89251bf201a20a9c2bd0f0d01a615e88a280b305cc049806908f619bc02c824502a60572043c1a30401016623d85bf0cde05140b78057016e021c02c815500ce192400440679c4a138c104815080b301644c88e370012025c1b083ad07423bb411783ab03d2153402481ed0112130476a81831d0200a403340878ade04c4341842500120c4c2fa815480d3024c04380690cde16fc0fc81a9048a086c2ec816f0d0107e60b7846303f23a8c0f78155016e2164104897902a107e62b385710c4e38dc00481ef07522ecc1d5842280d3021c049855f00d209140a9c1a30402086a034c55f02b611f4034895f09e213ec0fc831501f337e418540698abe05bc23180871d46054c0ad847d0b7a05144c883130e5e0b1c0d682771bf2271c2bc856d04ba03e42858515092218dc6af8d071a8634440348d50858f1cbc56382c68e5f216421f8ba5107e1cfa163c9a108c60b1c349c76f056a23f2285c0f906f10b1e397850b058e1a4a285c6350d220b4c14d88a51c210b4e2bb818f0a150b1e27884fb0a920b1c169472f8c6a03e415b83790e4a1c6c397870704aa1c722afc16f02a6056c3ee8ded00de09144af831509e213ec17a855f13c21dbc15482b511890de61bc810d020e311241fc2e50afa067c11a8847120e07ac6c5473f90e2273a353c1cf1a891a4e27884fb161e381c3608d7f1bfa1a4c549883f10b91a4e2be8485141226ec43782e5162118d600a8634810f024c0ae80870cde16fc0b7846300ae07bc05b813110b2082c0fe8150810f056c13d808685a72a4c41f86a6810f054c0ad816f08fa024c0a289230abe057402b84630cce021c16984c50996257c2bb84b51bae372c18981bb0536221c3498a6d0e7e23d2349c693056e22ec17d88c6910f333c6928cbd18e6353c086820b0bcd0b4e278854903f318bc1694087958e118c3338887098a153c2a684b506260e940fc81bb120a076c0434887934213c416981fd126a0b1c443887911fa06841778d2d0b8e2c6a163cb0f0d96143c24c84850b8e28244dd8d13058e2c4249aca930d4e20fc4cc492381260574037489f937a21c621e89b6907f15f458882e510e11a9e4e489d710ba20fc4f1442586e612cc19384c885a726842128b9b05a60adc4be42d3856e21e416982ef12ba2aca212c9a10d4e2a4c44f8afb13ca22ac212892e913f381c588885d109e274a353c9a1113e1a9c43c489f961e381c3608d7f1bfa12144918a09126a227a4bec87915f62794212cbbb152e2bdc57281eb04a61092427c2ef05c6213a3ebc01100321f5a349c9a110f21a4c353c2d31252277c4be8aee8d27271417d897282bb091410f4093812605640ae8b5f0b7d10961b286928127024c212847b0b7e15bc3538683158e00247158131062638ca353c093084a11ec2df85710d4e0c4c0ac84030982257a353c47b0b7e15c400481590d4e2b1a212c15d0849157e5cd82b7087d0b4e4438879090a27141728e7f0abe162c1698afc93332bec4cc882c93c3381c58786c11afe37f415b892317c1109621280931c5616fc09881731c5627b40f78b9b04de0564075442582ba024c0b980930b7e00e4715842500f209144af815509f638440e48134884b024c2df80391c5601cc0d78015031627b40f78bb3084a0c4c2b3857113c227ee1e28550884b15cc2b38571052a00240b780f9075610924f6c16f08c527861d983b10845274e172882e933322ac0d0892e810f348468d882d1992342c0438d248beb07f45ba43bb8a2207c2049c5f5012611ec1dd80d5110b100c435c57904ed0f8e6be84028777024c23d85f50776155c1f184030aea132401c8403161610142b5857907b235f4229818b101703ec14c43bb812611ec2fa83bb099215d420183e381920ac21ddc09308f617d415880c9080615e401c8557012611ec2fa8403080a15ac1ea8d7d08c2062c0afc1190531024e04985b5124a09640af827685bf221449982de812717d4715853b1016024c4e986790ade15cc26482d7034a26640ff815102b2060c07583bb03de0f8c4db8a4b03d621aa1ddc1e9030611dc249817108be01e42038375072e0d841178319069e368c1dd49d3812626be0b882b0913f2284299889e934316045e64999879201e2049c0930bea24945ae8039127126164cc8df892c306ec3ba495988c607ba451c2ab12a5221612b8b428127006440580130bea12cc26481af098618ac04980790f0e221415e89a10eb922166fd82bd087d024e00c8013035e38ac03c809312b20c12049c019002613c403c81af110a2614049896110cd024e04988a293433ab42b98d94933f32046088d52910b38ac4c282bd110a025c6ca49859c5625666fd846312af07bc6ca48a397060aac45140938556024a14dc29b0525024e4ab848512b1021e0498086901717d45b089248f47202c3d18ab2927f06a4492c92511b20adc4ff4925857a0abc47e4923924a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe116805d01e2000c26985e48007017411680f100920f7c75b86190bf63b742dd85e31ea603bc1a980031916101c026808f020632442f480fe81e301241ef85fb1dba16ec2f18b41099a3d4c07783530006322c203804d020603ec07f8263014e2292054c249040614ac32a834d16820eac2fb8c9d1eaa192c73b85ef030213743008c93045a1444078812903e60b0c17f812f192e3234054897c8c03084c0404181939606ec6498181077708b41dd45f7899a001c61683bf0bcb023c64843bf800e0efa29ac41d191500866488021077d0f7e0468168877f073c61641b5833208020b4c007185903be208835281db0794616408f9c2202060ec8c8e80ff0a342bd832b014e35f41ef4007800e32940ed8627191d00860478c90800f01fc64d800701de329c64b8021192a30943088b91193232840da8c9105020efc0408c8b081e05a407686091dba18021dfc293022e388c00783b30f1603ea0dac4db050501fe047807f192103be0038ca701de008464a40ef86263b6a076c40f021603ba074c53d0bed02960528950811f189c303407f89be03a2027c32b1279008601081c9192100860038ca709b638440ea8c8e800f013c0108c8b000e325402b8103039232446128c990c02193c72f8dc30cca0efc077816b19460e9464f83ab0bca023a003c04f184a3264300864f0ca2397c6e186190cca015c081807f192208c42698285036a001c076407f984a326403f83bf84fa14d203fc0ef00fe05a40b58c9719460c4c1d583a50496327464f853b077d013e2038b911942103c6458117009e03ea29acb5700a50e2611681f1071214d2303c1c5191d110e303842c887f110c21f4a0784ea37e401e80da91d7285c3f480b511d5281647f86988e271c4c50287a901661e72502c0af016220aa389c7130dee02d4383494f929e33521bec5e519b60df464f45e586fe0ddc64e4085810a17922f4c27d0bd1162601f80e0877f0ddc1df42f9811a0f0c749804c8507272c708821c83c7078c68f81e5188d078e0ec81db18c5074e1418b1c839b0be40e98c31039a30ba0e9c1d303c632ca17cccbb0b1230e217bc2f905ed280e17582ed0f4927b622b844f092114761ea851c93c70edc2aa49e1879e10cc1f349df98ae144463249d788f20d0c5bc868293a70d245e949cf80ee08724e4c4b503461a0a4dec17508b126ee08c8296936f0adc5fb49b388821c824d6c80501661f224ccc3b30a9925f62778b55051215ea430c8950372065413a485d853225545a380fa841f0b94107483f84b609d2357c1a916e11a8e23c834307f91a7642e801a8c8f218451581eb135910561e7858d1c76121c218841486d711dc09e433b86360dac323833a8d2b2c2c23984450d0f00fc1fe467b87a62c1a31cc0f50249188e23d84028be30f2431145dd8afe0d9a2c4c1cb1969145e714809889e716242c3896689af19ec53c44d58682006a257c28119d9123625884fd0989064e0c981b88903028c07d446584ae00f413b44098caa38321a7c09b01f90c060db81ae85bb24ac00d80bd04ed0b2e25b835b09d50b1612b883f12c108e606a8df8845715b413a41b18dc2061e17a897c810712bc29785850afa0aac15e85dd09021b84575816d0106150c35686af0d3a1754599851709aa135c115840b0362061c0f583010c72397c1a74187845605b41b382c50be1020e2c2852f095e17743708aeb02da120415e82ab0afa08f411c81c909ae1a542ea869d0d5e2ccc28b84f3092a061c16e840908ca1234343808306020b141b341878596061c2f8c5f11d8d1206257852f0b0a18842d481c909010c7e02086a2811f023c18f434f863a0d3a4cbc1cf1a850a0e141828119e9264605a83ea930b15dc2b482988a9f09142a7497d846a0c524bbcb790991219663c8c188897166422545d780e62192237c46f0bad257604d8b4e9273166c4064935803225da2d8c03f1b96036a225c44b0b6124ce0d4821e924714941b34905807e0d2a46dc25d04ed184e2298b9e82970f4405883e70c26052a462cd01149523064608b010a4a2a7a460c51f0a422a8236fc6df161d22c616082b70e49228e2428df0913b03dc28a488781ee0a6242ec8ff1265216607982988b6f0d7429b85b6909b12cc40bc34109851f5e26584c509660d2a049c3d107d10166049805910b206a46e0827504b6019a329c4b503461312285ce2f001109ae01f80de841321344588ae482bb12d43eb415b87b60cd20abc5a102ad054e6958c83038e3512033c2010439016602c850b10b101660ad805901260574315865300ce054c104833f113a221c3ae42098cce18ac02084b109f6372c348881704ee3ab410486030eba10fc0f7826a902f15cc4cb466180aa07ba329c6670c56010425884fb0aae06bc16bc59f0cc105760ad805901262164033815305ae057444384630eba228c6fc415d82ba37ec21f42d782a60164049885900ce285c433857f00de28cc4d9852310ba0b9432942a3835a24e20a9c09300b221640338153057a024c02c88590546019e33c857305ae3ab402a80b700ce205c00442a390b2056c1518dfb1bf2118c451c603117d22764c286148547016442c815b110e0b0415148879d5a21c62b985be90df0adc46d485980b2216444e485d945e219c4d98533095e2c2242cc059115d211e0d7883f8316) (ReplayFast.packedGroup 6 0x33da1cdc39b077a0e5a33ac073057d174635185750d051736131800a85ab121416a450d8a3e14844844509802e004c07040ab81ee02aa20bc3af16dd0b5609682d4882722dc3e580b512850d7e6e58588850f0f5432240af850e26b405880af12310a1e3c18705016a1cca132c26511d20ad43ad4265855e0aec398424f857a21ba0dac3c90aa906565818270831f15b42b98579036902063ed80810f8102161bd808481031f6c17388ce800f15dc2b6834d085e114c224835f000e096c0c7819504c2099432e84f1049e0a1c5788081082626541c586bf161d104e21784530892001c12d826104ca15dc2b6835f032a1974278824f031e0a1c0408af1069a2c3c360867307160a94490438b87a6122420942878aee15b41af865d09e20ea41d783a3085e0d346e98667050e16142d486c11afe259c1c582fb13710e2e2e688a30b9604442978322850f161c1c485a910be1b046bf867312d2121c71d8417050e35021c4c58707a6120c2d486bf0825093e22483a9000e0d7c130818f04b60e8c22a842f049e374c333838913360a84494438994ee296c53c838b1485093e22a845314d902064c782a51239001e04084530892115405f81030712001c21785d1049e0d341e985870afa122420986750a1219f435b86e916da14346bc4007885e1744529835f07620e8c1d4800714b22b9c6e98a388ba3295c1a68a6907a6161c24185d0871310bc1f0834d0cf60e2457d83d3090616342e8c4130ba21a3c35d467b87520e8c217834d14b619ec104858d0aa6374c54b467b87520e8c52d842f069a120c2c685531ba6290a2a9c3d3126e19ea040c68b089202fc1d483af06be0ec41d1845508a6297434680078aee15b46e9862b0cce016427d834900ee139c2a988ff0102001a346ca6314c214bc6b88dd310bd02e66688d0f017232fa345c44908a604ca05fc0bf019a006a332c5270f1d028e13180a288db0a8423645e18b1a28c2107c523041d064e2ce81928ac711e42b1455f8bc2157a32cc24504310b2e2ce82ca829f053c36e465587aa1a522fac26312a9170e2be8b1089c716d427144ff8b6a17d221ac4ff086904ce528848714b902e609985c30171194601e8dbe877715a42bb856f0775039e0738d048c9f04b44f3464b890e0bec73f45418a621502318cd9f161d0cce29283328c5b12c41d984e4833b06dc0ce46218afe196230cc7b70b51108609684208c0f12c4341460186221ac22fec2f30a4e1b5a226c44d085517ee17986d68bef13f45b145ef8a3e18822acc559056e0af447345e98bd22bfc2998b008bd314bc2988afc8bcb0b740658df884230bcc0318d890421150635a854089ff13fc21d8441148913fe3b084330ec512b627f84ad148d178e31a8ba88bb710a404d8840836713d40d945c78a021312076c5b504be0c0c07687dc8b77065c14c456b906609d22adc4510b65152e335868d0d750b7e12b82de8a6b0c0c12f8676806703d46f4803311fe211a26ec2c50c290e263cc8add08922b120f1c1e3071111b6153855a85ab37f4371862d0cfa11b416a44d18afe17f225bcc7706f631d224ccb1f19fd125624a8739054e1d3224ac2bb0552254a245c011002a036a235c0a10c61119612b873f0fc10f7e31481a909910f0e0d488a6877f00dc03b43bb865a0d7a047c1a9011e1b1c13c43b789321a2c23541e383a2078a1c4c1e3039e07146294379887a19021a9c629098d0cce1dc854085ff0ccc1b940a386061f740518296858709142aa41f3925609e20e3c4c70aee09e20d3c4650c29064e25b835b09c900ce01e80330249060612b877482db095c25882df0ccd05ae00b801301b105a60b480b101661f1a0b4c803015e245a097c0b101661efa083c107198a04346214107820e042461e41299592121c56f41118cfe2b8a085c2b70e6103fe2b58579052d03be48c82b50f0503b62cd8b631bea289c14b865512021202054c3d50d45023e1a0834907f6229a02fc2e5119d01360d380d704f1010e2bb85690529008e1bc810b02222e62010c38d13a1001e44a818b1c22092431580411bf206ba001c0ef000e30b464a80ed194a000c1df8c9109be023a001cc9b004603b4652804d00423b6c2a5824b194e327c29d8003192213ec14140038406001c61681c7191e084c6498003030a010a010c021009a09140768ca50506136c653805f193e0e9409440818326225410e405f809a03b46528007185a02a465180030c02324a026c0ed194a09240038c2d077e3244040804589f63842021c38919461444026402381fe32440768ca5025e3b6c65384d31936008c1d18c9e804704bc07f8c91000e30b401182470426071c647402387be03b4652812f1db6329c07f8c9109a6326c26683a9193a017c1188007185a324c0c2851100463264192835f075e091c65182030776010c30f8ca1008a14d2011c511076e008c1be833a825f03fc64880ed194a04bc2a48ca709a6326c1d78128825f03fc64884cd025e326c2698539194d04be1d781290762329a094cca30626171c64b40ff899a001c0478c2c81db001c07640f18626091a077c1df02d101361d58c9c808712540218b9714c20f0c24585da8007000c0b6816b192e322c189804d099a03ba026c04d01df0f7c5a081770496046429d8ca1081612542688352809b134c648828f037d)) (q (ReplayFast.packedGroup 6 0xe4419f834711fe002c0c884f1098a198c2ba856f0ad217b20c8c6270b4a06441a8845909e22ecc1e28999127b04cc0f28c80926f189c09245e5834a179249ac4f10a9f153c1d382c28f9301fc14c45ed81e616ea1c8c00b0b4a01640bd84f10996130c708804306260f142aa435189e221341a187e1098612d405f419183220cfc1a388ff001613c4144c9610f921dd20c8c4f1098615dc26581910016258203fc7c90375002e2d2805909e2167c315866709620104494807f001611844bd8289109a19740db862703de246a144c9290b4a0164315866700fe002c4bd84610512010427886911b9601540f784650561002e02084b10b3e13c41a8884d0cba23fc0db891b003635f405f8e2900150d4602084b10b3e13c45e7834b08b22ecc1928b590c4e07bc2f68351024901fe2d2828900b205fc315866700820cfc2cf84f1096224a432e81b7003616941a18bb308b2189c0f7888100fe0492144c62b0cce0104258859f09e224a4144884d0cba06dc760891a85130e4431586670082167c278834b0d22372c22c8bb3064a2d6431381ef114a11941448bb905a50e463158667008212c42cf84f106860cfc22c8bb30cba06dc313801b03de22046fc81af05860e442df49298962167c2788928923f14841b2891e8d17269c1d6868a8903120414949298a6e0d7427249218c6e0ae435843ff8af616f41ff491d8466157a48dcd7d13111ae635c86e292330cdc5b349178af20a342164909802624d2480c29904ae03ec04d82769147035c451433d88f224041ff83fd067a02fa480c47907ae35f405f834508091a5612f869505991a1e34383fe91d313c41e489991351239e3288402919f233c392843b1219233e21984410e4d22d612f830319d61f723d0ca07091603dc3d048a78a520842451c0c500352166131885890d703cc00d47e58bea202a34fc4870d3d0ba617487e505e22362164c2c9173921261e782f30c411fb61ed87fc813b027406d423f847e28da143c445050d0b5617382d4826704cc242848914a51aa635487ec85f70bdc4a982f705f62692403c19903fd19ee403867b118d0a76663829c8e9b212446c82b50e99212615782bb0e41211e15582c10e7112de15489728933033c6fc437785ea010a084c499021212dc5b9837706fe30d2419c2b5055222ea40dcc8302123422403c2e305de2122401c43b14711f6e12582188fa7035443547b1816226aa35dc48b04f11aa63fd84330fdd1a8617882f3104d02c605a80b10e410ba617482ed0f711a562408296846f0f3c2198236870f280c3f282f310ad065615b88f481670f440598195070d0ab615682b9054a1ce2156c2ad11750e6e1d5839a8cf70b9417188268a3737d428d8df88ce701cc10e423f847e291a2a2c0150a8910e621c867a82ef0cf47014149862605da0a1c073043a11f40b083c511160eac0a180670d5205220a1c01503ee050a052c0a501f512de25b8c328ac712942df44af8d2a12bc6774553835224c2287c9971901135623f85be88cf1a44350440d81aa1f6a1f0c40d19f90ede039821e8717148c591438981aa21ac311434d8392312a18fc4730955075e2198b6682c7075c62f40f9881a33ea05cc7b105e220d2003cde504ba15e440180cf04f6001c2018041041a006a003c00709aa37942bb83f70985001e6f380cf01f213c426a8449085e033c6f285790c260e242b68b2d04ba37e4401827b1bce040c18a81b9000e0d8418f86231d8a050408c881b01720bec4b58163090a0edc13683d31325058e40d899b131a04b6243826c81731244217834d12d602e4242812d1a1d02e60b183e1026602e2096c485025a1b7c3e9434d963a143c0998489090a04b44034007819e09ec6f2857909e209742bb800709820cd46cc400789aa112421780cf1bca15e430983890ada2cb412e8df91006379c1a680070ac605bc0a08491037204641c5806505f6143c58e84670265143e686828519d10e2e40d838b0412264c4c0899b0aa6268a1c5cb0f12d21b2c28786c10ce61aec1c5898e89d715dc2b685730af22d5427544d5819e09ec6f285790802010426a438982ea37942bc80cf108e1004224842f1066379c6fc856d165a09742bb880304f606b4261801b09e227141c482ab128d0e261c482ab12890e262c385a90d8619f42bb8579071235ec1a68361066921be4da83b91385211e067827b0082379426ac25d10061352419cde7019e37946fc89490ada2cb415589e49007096c6f247e1868611e45bd464385e2190a3edc47b08091f2e0918c2508091f2625a818b09891f0610486b105661722137c26f0d63246c35889208f7f113c6da47b78ba60022321c991016a06521a8c0f500fd0c661bf80290632190c1a847a18b4210a45b785710af2055a34ec23b048222d2207c3190f41055e0ab869c881b103c208840d1ab5103e6ae840f1abd1e860248e628f1f167c3c74799817e10023c7c257052d1d861e98a0e8e7f1794198873e89332c7c24c8cab06fe340a398c09b01f51c160508ba88e070fd46dc45899752162426446e98b362cb236bc39518011afe17382e30f9107c60c2822903e11ade1098dc48d63122448e4695850a2ca220bc4171b6d1a3e17187a08d1b05a438180b50e6110e6203897b14da10e43b7468b88ea0f241cd467b92f6296a1dec40b081a) (ReplayFast.packedGroup 6 0x148c43b42378a3e149c43a417b8d421e9417787b8817302e412782f30f8d04e609c813d801601a209cc00b126a04e433385a500b2002c278817b027a06940dc8537082505ee278800b0cce05ec0d281b90b4a016416984650ada0aac4b7883d0a4608da209c54d074613a2169c4f10016199c0d281b90bc905ee33384b1001613c46f4817b05a610bc21e88e9136d0b4e27884b10cce37a40bd862b05a614ac0cf83370b4a016400582ab08250b4e1e2854c827b18d4169813d1b8d134617982ef0f69104e268857d082513464a688f90ac21f3a209c4d10a46104a268c5fb1071104e20984d10bf720843cf856184a6190a268c2e503d627542b08a84882722dc41c841305de134211bc57d12ca20f44b387cd046e17ea2f2c53706ba13a22f1c35b1255156625884f1098619740db82d48a1b220406d44678a1a23e2232c4b10cb911362bb85ba87cb03d422643c387ba064216ac34105a90ba61a184c2858735f41fe424f84d20bbc05c41b58f2e148c38b41af90620b9417988d100de1f0a027c2ef05c60bc4428806f0f59006617782e3017201bc42a400b801606bc005804f05860064258859f09e22dc442684c3128619740db82d507861abc174401988e613c442681b5003235f412742c3801606bc161800b09f20b043b643c38b6a25e40a884f914ea270c0f58876858713e4005804f05860f0c27884b109860cdc6fd86af149a21dc3fc8a6305e60f4452c843313aa148c53a43c38962185434d82df0b6a05d4183404f8016013c0d7437789861f842b485770ade15d439885ba85d313e4085c2c1021506be2d28b8f09ee29c2027c4f1009e002c35781cc809f0b0c12b81af009e25ec2d284610b3e185475181ef114a0ba419587031bf10ba625884f10985013e0d785a509e20b0c174884d009d0ba62588463087e185475181ef05bd0b5e4ae878e85ab12c41a4891a8587002c0e6c2b7170d06be258859f001613c45b884c3008209243138019035e095c6fd85e5065601d4193855f0011006625882d68017002c2d284f1003211cc42681b5039a194c6be824f05aa119416182b085ab228c1e1424f817e184a0e6c00b09e211942aa8019048e13c42a6855508e605d44a183ad117106d6007834912a213c442684c30aea15bc2b488e68033169402c800b09e2006403e8691036a292449a84650a9a0ddc0d482d5066e0ec41d983e5039a1694127855912ea14841e782e913a90f962d285a108cd0b5600c84f100160ddc0d581a900fa06d449a84f10986169416a82b086ef002c27884650a9a006403e81b5149224d432981bb0d22132c26287d7066e0ec42bb803f07661acc2f181cd06ee1ffc33583e48bc715a42d284679a2e0ac2232c3c70015073652484330e5d06d627884b102f613c431583250a6e2e5203ec9a7036a0eb412288d31b09006627884670966130c00c80130d16169402c807d001611940dd85e3184a13dc0e68873147e018c3fa45e389e2119c00c80130d161f5c0d7800b0b4a016400b824702ea036c6fc446789e2257c278868b02f6119c2f18905097e1a122f1c46709e2002c2d2805908ca1a2c0bd84cb035a178a233c4f10d1605ec233834b097e00d4278800b0b4a016423284b50376078a233c5a500b2119c00584650d1613c40bd82350996067c35184b50376010c35b82f5078e1ffc123883b0cf615f440083668d4716942be860b0d5213dc4398a3f0a460842345c00b0b4a0164278868a88cb18ac33380410d46005c19f8329064e37a459784650c4e1b6e48e80088d4712c4278817b0a6e269a233c46701ea24a44a344678b4a016400584f1078e15341d8868b091e119a2fcca010a52216a2f1c4f1128a0e421ffc0f70b750b56278839101e618a2144c1ef110204920c8c5a1113905ee26185f9098901fe3ea821a80171694005805902f5002e2788191109a002c027c6151bf203146cc400b8b4a016400582890db601fc0c885e3126a13c44a183ff0aee15a425a86a3051e013c31a81e2809f12d42b485770ade254402782d487ff130c262834905a618d406c80fb0b420f541ff45e389e221344a1802307222d2c26188ff12a9064627885a500b20644144807f1286169421f835183de135203fc4f10512250c00581910b4a016423184610b4213c4426893506a203dc20d841d12a2366416982d5008212fc597807f1222274448e829485ab13c442689511b3224d416984c3096a1a8c17a830309ee299c52f87f505aa26fa1a8c7c906a2095c16942898b4e252427885a500b2002c0c885e301e626044a88627126a0a24248893c8f3313c442684c30aea12d43cc49819302044c6fc498189e224d44c68de905a626042fc84c2930313c42b484b513012636262815d0aee15a44c0c6a30626257a2f1c93509e2178c00383910986131449b82d312ab0fec36a87c8872315dc1c845e389e224d42f182570f92159c26a45e38bc6132c3eb835f006a04922f1c5e3126d2526278800b126a0a242d2845902322522400c2b71001254627884cb098a0d243144949800e0d4416987c90ace15a426183f70b7d0d4626584c507de15bc2bb85690b750a2626e82890aee0d420c8c1910016251e16086da928b18a404d8df892873a8c02884ca8db713dc3b446a383760a522f6c3430db61a8a1c8c5690f910d4616984c48323))) (q (q (ReplayFast.packedGroup 6 0xfe27987c309e6108401f85a5086a04e422f871901b6185432e8505037a054a06dc03f035a036c279884681b71c6401f85a509e6117c21a81ef027237e412b80db0142229429c8c1d1aed1cfe26485bf0dae019a38cc03f09e6169428184b108be10d40f787b1108d1c2e173870a8d4f189c38c44f389e61a9c38cc11d04f51a9e31384f38d4e13cc13d803f027216940ba811f1766320c0ec8d2a8d4f1a9c18a8175007e16942798503176609ec08f827504b615dc2b685730af2370430a81b90f5e201c3c146a789e61fd227cc27b019609d412d874a89e700fc09c85a5035206b438c84f3012205d45d98c8309f2271c35344f983be3552279c1750e7e1f3c18a803f0b4a2ecc0d482f5027213cc11b864117b213e23e7c03f0b4a05d45d981a9027208d42c282370c8217bc27c473f8e3200fc2d28175176607bc0d681a900ea140c26081a51bf2095c2cf88090e7e257414c83131b8a16fc26d87cf10420e6423f482182ea0e940ef81331aa51c6601f81218b4a26f201fc121007e24c2090c03f02421c6422f84350fce154c04e87c312f21dbc40d843508be0794634887903d627123f3c34f04ae1eb238cc1750c4e048401f87e70e32220a404c2d71bf11c6638c88608fcf154c124425584ae167c480403f807e09543efce6104f50956313803f84aa09ec3ef8605007e2d723efc12104aa09d412d856d0ae615e413d8dc101961f7c0ba8bb30fce132c404880705ba0cfc597820510f1202613d80cb07be01dc49947e784aa185413d80cb0242140c13a825b0ada15cc6e084b1037213b42df86d700ce18444c184ee8f07184427783a9105a07643c147df84aa1e9608f827a8f071f2c0e287e68e97132c19f82dc84ab04840d488b30e960274281845f086a07bc25887b1069e06a412a474b824206a4459850302ea2ecc22c81a90e961e0c080c277024a09740804783815a296c3fd8a4f109221e23a5c1ef1bf2095c45280ad079a1b743ee87fb149e1e744e247198fbe37e212ac45f0f4a008c3c1874b0e3209543a147a5886a02b452d87fb149e1e944e247df815a296c527874714d9048609087df101216cc2d685670ac6049a404c1210fbe16b42b68277023e16ca3fcc1cf1a9504863e1862702411f7e3ef87f88f4f212c43e87a710f6052c38847ff83be07640e78d148ff315ac13d87f5062a047c3c082488feb18546e0830a8fcf313462a851118911f7e27e87de80d701ac638851118cd1f8622d84a500ea157c2df47df835209240d281bb0fbe14e460e81df039e34e23efc539183a307c63847d39a622cac69947cf98d232142888c7a8f97277c62d47c98abe0c523e3c03f008209ea090c56b024209ea3e1c6031d4609ea33fc895037209d45a8827a822319fc08847b58aee0cd23d8cdf909ee167c44047af96c206a41ef85bf0dae2f3c6e0806682232b5424481108f5b09d413b803d1b4d138627082988f4b0f3c3ce479f800e1884562479d85ce18823c7ca57149610c453446f195f22b6c3788ac287f32d841fc804c8f032d840d4865d8cba09ea3b0ccf914991cde31488ff168d0f8e4eb834308f20afc01c83e3139201d2397c587086e19022a1c3110a851b4629185c28d671acc4bb46bb8aea1002359c1ab07c50f7e0d481f3019602f41ef833f0d7507ce0d4827903e615dc5e141f3835209e40f9857717a90e6e1cd89a888d323c421988ee867b272419e408f88e61f2c047420d8da211a2047c453173e04941ec8100809b023c0d4804d0d6608341a4892a8e2f0b1c6cc86628e070eac00446f585560b0415e87368c7f370431f819f0de91aee4958274899713b426546af88c621021dbc24b076d0e261c4834101a1027621082591b8237b441b81ad01391a3606980c30c5105a634681690f011aa62968332816302c43d887b88d470bb417587a8809b2cdc1ef84c90aee0132350c56d122d020e28f80828cc70b1c33144d185ca1342345c3c91b491a161948702805700ac10e44f784ae281a113c62b09d903a611380e8810713dc04142a3922621e2068c2a301a1197601f8604869f0d3c46d80fc8c87190c17982e50fbd190e42982e70f5d051e06a81468c2712c428e45fb81aa1f4c40445e58cd624622d3c85b05e61f9a2b0c59d0aee158449543f58af60cac1fa89048ac30d6c27744e987520eac21641b18a5e1ab437181b10a8511a63b08a0c887b0f5c451401980de006446a82e5106910860d282ac80f3085c03c43d387a6122421041cd839a1e7417287b4825304a42428ad081a309d413d80d112550ab612d86ba839b0bcc1738822827313dc09c800b039908464b7852310790736155896c80ff01fc10c413d876e087c03687d6827304f409c84f10d5d04f62d2800b0aae04e449a81cc827304f409c800b0ac20844274800b02e20ab2108c211046e13a4037867b087a04e427882e908d113a609c800b09d21586003884689f321dc17987f889d313a40058175055913a6278813904220ba40bd8237087a11a62be85a7054a23d447d8abd11d910f6005821109f225c2209c41310d2148443a44138a4614a4520421189e215f400585a500b204e4174862b066e199c0cf82ab12de20f43e689630a460844234823513c50ba625882e885a70d0412d88a2849f24ac4518276827313e40058139055625c211bc23714ea) (ReplayFast.packedGroup 6 0x18a4140827305a6007a140c50304ea205c6cc404d81ce001c33f828104f609dc12e842b04ee09ec009804d035a0ab630885608503039c009816d050209cc309428184ea096c009828106b6228a140c0c50026167400383d510820fe412440e782da039c13d828101ce09ec44a801301ce09dc2bb827b035a24ac1ad84a10982056c1d6856081cf05b415680e709e6032c1408503002609d42bc856d0aee24ac2638325096d13ce281848b037a220a073c2ad0026039c05e80cb09e609cc6cd87fc89e7032c13a825b05ba09d42bc80130b3a0d6c25bcdab1d8610a2211c1150845039e009859d055a118c21f85b1096222042868d9b007a210407384df029512861ad84ea885721346cc42818a062eac441416d82da276c009416d80260a0430a8df9034e095c2d083e702da108623187ad082e14320b6c16d09b9103612b84630f410f9e2d0825707a70f5406282e6877709ec13b825d1b310e261be82770af215b4379437d9d8636ac21543538b3a1fcc277434f88c61eb421542818502135218cc7c713050a060038028828f051c21f81ee84f3218c6bb42558762153412440e781ce131a127c1a50962082e10587ed0035049e1be894f19a503f61ae83b481cf15dc20b8e2704f1004e07e80e7002609ec0b78ea281fb039c00980c70c05039e0098173002605bc073838908b5039e00980e70b5e159c2b6862504ed039e009825501ce0cfc06840e7802605bc2fd843503de039c1278df881cf004c12a85fb024e05bc21a81ef0cf2372c07e88470796039c3b74255802610340b78435005237e40f7824f8c4a004a073ca5b12e6039c114ca7914860ee45364127802605bc1148501071216b440a81268453016400941c78a0201620c2c4b50991058e3b6875f07721d9a00fc1c701ae0d4a009c013000e1f0c00f41378f8e0c9c127401f80260eec00f827508e621c200fc01305020eec0098473003e1b64322401f8776004c00f800708a200a642380290edd007e0098df9018a04dc0098df9018a095c00f83bb08e6001c2df862b0ace0506708880a803f004c140801e826f0d046cc401f80260eec2398885018a007c32283d71b3102560c5801a8053211c25b401f803e004c1dd845116ee384429c810110c61fe4644401f80260eec228816308e6221471e80c501ae001c2548255069e069444a866f0b7e25e40a0805b0132060c0f480b70236007c09a8151049e12847278029011202541148185062e04da12ac5030b7e133412a818303d202dc18c84df03810eee00982ad800e05e2140c041034a08461a0824e82c7004c0d4827504b63704033827504f6035c2bb868300ed040660e8bdc808b321c0e78d4680270404009804481b7036c5b28c510396348a06dcd3502c6346a022c65d16b9004e0808ea3050204043f3804504220eec2d9843503de004c2aa8313035a271c14980db12e61ce409c82ac8503040402283bb0b6610d40f782808777040422f845b050b16b425286d4842301142a78012808b004c08082110a02011421a83ba850336840bc421182020844009404589e204040098245062601143f382930422140421a81ef01b60a04011803d09f612f42d1850c85031d0c3a086fb0e120bcc36842118a02117a080c6a704220a0413b856d0b5a0402140c211017a05d408f85b3176607bc2df871708fd08463538281050a185413a85790ae615b41088175176611645aa814a84230a14009861504f609d412d828109e209140dc8210850b0a04142817508b22ecc00983bb808a052a142c281050a04066fc817508b20402108c95d04210a164ae828485cf15ec2598650850b004c1228045050213c4108c1750626047c5d9829301b625cc41e87cd12d6259c10882f30e5d0a06280801280d707240e7806a82a71f2c0ef87d28297052c0e481cf18d9052e62f81df1a69036e06d8285050233ea06dc7491a79027631387de8027004c3ef8627002500fe3058a768027004c04e856b0c2a00fc0a9409d807e036c42181a9013a052a156c7e7103504263cb85270e29036e01f8109055a05d43c780db0c2a09d413d857704b6032c17383d31306131a173c03f1b82190c13d80ad09e213e44ce85c315ba2b141e7879e81b70ab401f80db02a5074e1dd881f0985054e4b782ab14ed036e0a9803f0f1e0ab400981d314ee04e406d41d39bf202b401f825700261e3c0f78109114a0f3436e8dc70fee292c11b879d1381054e00982ad0212140c0a98101007e074a0a9c4f1007e1e3c0f78df904ae22941e686dd1b8e190c4048df9015a0bd437882e7158a22440a942e787ce1884283852711661b2c5d78898855b004c01f81750b5e15b413b81d3815a295c525874714d104260d482e681b714e45ee8d76806f06a42b54013807e036c22d87e708421854156865d04ea09ec2b98605002600dc27981bd1b0a12a425087f506e604240e982a90f1212243c644f38842036c22f82750ada1bb20a5ca610fee292c3b5814b1381108621081ad09e61416124831489e7036c18987e08843036c3c041098e8204244bf43d389d606f40f140db81b61e92173c27504b615dc2b98dc10e7d048617383d281b7048406d41538606190c2e140db885e00fc53b87f714ea295c5258457079e15fc53481a910ea08dc17985fd0c4219b4056851b1bda25bc4e085950c95)) (q (ReplayFast.packedGroup 6 0xb3416e8463040b01e406e815d03fe01ec10287131992075466642dd82ba11fc4388960859b097c181867702f109560b9825481730b3405c425584aa0bb426484b50c6622b417682550c6605d403d8425099212d40ff856f00f203742df84a5094e081438981270f4d09560b982e505da01e46e583370272078c2c28b0f0d8619ac12a82dd03990ace03c82b705650ebe02c8502855b16142be8a0b055a39f21d1c3f30b7d0e760b7843e873310bc21f8bb306be18e21c4c83b0fba272c1c1ccc705250e0637f843b0fdd0df6401875e86f301e40ba836b91620d4e15b89b283af168420f8698825f22c458786c30cd625041f5812f03ad0b96600821e83c719bc1b587dc835f16e447c81af05c627320d7c53b07062b2c534405f8ec2078c1c0838300be0d9442f8ae280bf2b2c57c404f80be0b8c177884f009e214c354884a80bf23e402f82e50d5206ba1a7c47b09921a344bb41e383c62a3a196c4b50c5201b40334319911e22a442982e306f10b9641482e51191017e02f882e86170adc45d42dd85ba0bc417789410f550bb603c82b7055622ea066c47300ae30940298453019a1012173c2c10e450b36166831505ea2f6216ec2dd05e20bbc3d442dd90560bcc3de42d385a60bc417786f685a71c1c17986f8859b23e417887d911f10ace5d188f484631a041598468809708c402542c593961f6a161c5030c0602441fa42558c820954483894110fa1484450408385820af43ac875701061d6a03cc61500f10ab60948531022106d65418063112504260da851f02110a062c3861884e706dc3f2425d8dea1d7212dc69d146a1a7412d40cb817a032c00d4079800e01a201cc03900f1096e11e8866837b06f45d5883e83af1e140eb877e84ab241c294852312822a32127c47d0ce908462288df48317062c26441e392822a020dcc3411145062e195860c80eb01d4345418189020b32062c1190525025604a80c510cd05b636e8836818b02540624153885e186c21c40d781ae0b0a0a3c3a1073903562bc87b4818b0bb43d9409d8d46169a04ac2f305d61fa2014c58b0a81007e1b8833480270bcc17286fc800f02740038173003e185400980071bf608e404a802916c637e406285a104ae13f47088313052903160ac87c8812b001c00f86251bf1007e0038173000e004c00f85731d5a09dc13a80d500522da428081a9000e007c2b9827702b209243e4402988c6051a00fc007003e06a4312827a803f001c009801f13b6016200fc00701a212cc0098d9b003e37bc12c857b0b3200a200fc24906160c52003c0950ae609d40d480950ae609d413b803d000e004c71e87c9034a007c06283a9046503162b385711b52110a04ac00702ea004c04a85a104ae069c6fc8615018a0a640c581bb0962147428640c5802605d430a82570f5a0a1c25f8b46812b001c0098b1902ea00a200fc211050d001e003801f0ae609d413b8013035238f40bc869b1c6e157a003c01302f237cc003801f0ae609d413b81a90ace15c471e86db075212da00fc01f002637cc0bc401f8026007c0d38df90c2a02542d08257058a0f4c2104095803e095c0d38615049e004a00fc01f018a02540b683b113f501ae035815282db031400f83a902da09ec13b8ec506320e8c1cc416d812a091400f80c51c2e05b41d183a90732130412a416d818a09d42bb831909910256062801f012a0e8c0b682770aee0c6428184c282db05b401e83a903020c940d282dd02f106061cc81a91c7905b628182750aee0c642614095818a004c1ad83bb018a0254009816d0b3a078a0b6c2750632132a062c095003e004c062818102da0c520c0c01f012a031400981b91d8a060413b85790ada097435783c507120eac4cc84c10731060604a801f0372096c2b48273002606e401e81a505ba0cfc0c0427384e6004c6ce834e84b7025400981b903c709cc6cd82e70af602f404d8463082d06e6009827b04ea15e42b684b682db05b46f6830a82db0df41d989fa818b0314281801f037205b413b41b9818a140c00f8717017a00a20b6c25d0e2d0316009809502da06e413b8275007a225406280150a6e0d4a0dcc0130b3a15e42bb825d0d5e12dc1c4827b112a0ecc277416d8026025400f816d037209dc01e81a5018906e600f809502da004c2bb825d09d613046cc818186e2056a0b6c0130b3a09d42bc825d09f21aba062c59d04e611ac3fe80bd08c6176a04ac60f003f004c00f86151bf2069c12b85a1012a37cc1688b630a1a1eb414c84d91c210256009801f0b42095c0d38df90c2a05b40628095058a0ebc231850d0f5a36da04ac013003e18546fc81a702da031412b85a1065a06e40c080bd012906e612b850d0f5a1382062c257168e0314314416d803e069c6fc8615002605b4162840d003e185400983e71bf105b600f8013034e37e40b6800709a905b620682570c25039e0dc81d9039e346200fc01f00260b4426a404d884610b200fc0e7003e05b402681a904910136281804c803f039c009859d003e09ec13b88950aee078c27383b109d5078e13d8277002622540d681a90559007e00984b1003e00f413981a50415007e00982750052032c2f18013003e167413a8579096d06e662781c518b9013613a81e304b606e200fc16d009a140c00f827b04ee0974215401f82da013428180d7018a) (ReplayFast.packedGroup 6 0x124410483cb045210e42308d6c81f711ec70d80fb0e620f641128622868b21fc5db42e5845235ba0c8c173032105de35686e305c9034e0bb888d068a034c202437994b6135c53b43778d6a19921b5c25f060626ea196c6bf11ae0bc43f143298b221a7a18cc6b90bc10bb62c585310642180450542e58a62150c5e542dd8e3a1c9c37c81210e51004e009870b0ded0b5615b82c10e0d0b364f5809b10150b0e13082b3836e1dd2156c00b1c76121c17a87c505010a8e02f8353030d02ae1ee80aa853b0b0415b872c8537167c47f8295052e06dc4354125984a04920d7c06d035d02862cf825709ee1eb405089eb052e136c26f84d912fa092c2e942919c220a62113cb0513c21e1a0fdc3030d2907c627f815483af0e9c1d6888a830f2c3c3608d7f0b0a1b840c385ee839b187c0f8419d877e019a0ccc2b70e41053615b8902821f043c0a6418f856e233a0a4ce370291061627e822681b712e406d417787ae05da006ce29001905ee1a1837682b31f043e841538a4a39ea05cc23d114d028e00c8079115d01be2ba856f0899010e26481bb0085013e716818f0402005414d4019803210bc17685a5009e028c02c817300de132c1ce851906920d040eb8215111a00540fd406f803210bc05185a500b205cc176813900de07f405c847b02de25ec0a985a10d120d241a080c311fe223431480db058502e62d2839c8147013c00c82ed00f2169405182450996300461280b9073206640eb82830a060c0c0e640b9809e028c2d282450996300417680b90dde16d40eb40b985da013c05182450b4a132c6008bcf1b96078c03340a3814602e40bc40fd86920d0439b40cd903e27441da40a3803202e417680a304aa0aca05cc0a3019a01e4176817508e601ec00c842f027a0e04422837d00c602dc2df40a3803201e41b58079003210bc17685a502ea2ecc07a84170171013e00c842f009e028c23d80fd043e05bc0b9897b02b21a2207ec47b003210bc17685a502de05cc4bd81530d120d241a080c30e6e109402884e281470bb416680a302f2028c027847300ae0672051c2ed003210bc02781750b4a18cc051831505ea03f42658c2505a903f61768255082601e40bd82ac8147192412a831512be028c61284e307aa16fa051c667030a13240dd8575130a2574200404f809e0864176863307cd013e00c85a5009e05cc1ce404f8b4a0bb400c804f00f215f405188c517360a8c44f82530c5e27a205cc4c9184a0e62051c3790031013e12f830310761f745c0804f087e19dc5d9404f82ea10d42d0829c8033028c02782ed0b4a016400c80b901fa14642658349068210940b781d7042a23fc0fd8015111a118407b82910062184a148c503072107ee196801b098a036c28141d78996309410e81990a061fc207ec5a5014603f402741af88f6003c069864c81fb0164124405f856e23e200cc5a501460164027823500f204e400c84cb066e2f3c0b980fd00be019a030cc7d03b234a202fc06103ae170c58786c30b9e19ac02f85ef035d075e15b846681fb1694051805905da132c6e58173079616d412f830313a207ec258859f16e2062c5d881d709b603f20fdc4cb179e06ec28181cd8086131200cc5a5014601644ce804f046a01e409c80b90b8601bc00c85ef0b0a23e41778318817305cc051c04f05da028c25881fb0992300461280b90333087425884c90b3e274c1a081cd00ce109411983a3033102e60fd80a309621324600821d05da2f3c6e582010056078c26a40a3809e0bb42d280b903f60914265850318020d242628653043a15a410080a30c5107ee03c82ed027207ec181883b0fba2e041c140b9809e0bb42d280b9048a0b74281821d050613143f88569145107ee2c281171002190205cc0b900f2045c09c81059002170a05cc2ed107605740fd404f85da013c25880b90522086410f84c900da38ac1728519068238b447f859f02de2174082815485cb2f3c1a583290b56080216ac4b113a2138c16a81fd01b50a460278667052102e602784b10172087c60084c8839b16d40fb891a833b16fc21284e2822f073426882f10d1d02e609c8079009e199c05c899d0b85036e130819c809f169408b80db00b2013c10c851907d5013e2d280db00b205cc4ce804e81b70bb406d82cd8c66086417281850401036e16680db02f10b361dd811701b6192402b84e30ddd036e06d8291933a0bb403c81390c660f4a06dc64905da045c18a895f05220b3406d8c25023a1aec26440db89c616fc1ea81850376036a1eac3f309760fec1458124859b046409184e30b7e0fb41fb86c70b750a462b38569052216fc26483fb184a0fdc092425587aa11242d080f50a2904f61ea86890d0e04f20c8cb0b0caa0f54222813d8322036208bc5a5022e09541d7813c84ab169408b8059133a0954027c079027215f458786c30d92177c1b3806f009e006208bc2ed0b4a045c10c821f059a0b7628184cb00761f5a166c15d177208161818200822f1694176863304aa0b3422c82050b4a0bb43198255059a116416e84c90aea15bc2bb85690b760c547a3811701b50b762d282ed0c660954166845900f20d7c6128125062a3d1c06d42cd84aa0bb416682dd07ce08621f5c5030ca608021f3c15d04010f4e33d85c28777267403c81390172170a1c8c39109890b762d282ed04aa)))) (q (q (q (ReplayFast.packedGroup 6 0x6ac1a484ca8173006405f8117027a0cf425889d3017212440fd807702f61e640998149032a022c21b814c82f712c44e9834113a205ec285898882f715c41d1401f86b2007a09ec019017e12c44e98117023e0f8c03b813d02f60a6a09ec117023e0f8c21780b9092207ec42684f1027a05360a4857d0b0a16a413686c3029a08d4040892282930f2c19682291182306c1bc40bf8172006408b80bf0291061e25a81a3099105ee189818c82930cf42488503079621340e9853906e60ed205fc0b90032045c28180be827b0824096c2b70d6102fe329884d017e07ec08c813f072206ac6be85cd0035045e05c80190922044408b859f08c210e461185591ae604b430380a3044904b625889d30982068c48d816b0cad045e05c8111022e124428184390bda35cc005822482530924129411781721182088c9210411043e31b82b50d61041629c849103ea081c0888483025214b419140b98b362cb40bc40a98b420e0a02fc58d1c762f2c3708af280830d0c1a74019803222bc0204019825a01045c5801902e6010400c805f014618d40f180b905aa002c054813d0b0a190415b852905cd02a605c82d5001615f4082837d070214a4031836f0a26043c15b82dc80bf010405480190172161400585a500be04f40f8864080bf0f2423a805f08be0e6a05cc2c105a502a602080a905aa042c2938585001607ec08b8641017204f6217804100320d4c4588473027902e62be80a3033e0df405c83808153006423a80410cde045c16a810b0a4e161400580a9006622c41a986408153006423a80410cde045c16a810b0a4e002c2d280a9031e170a054c149015101060c38041003205ec58c89ae82f7061c00c817100820ac41eb859b0b5a038c27884fd04ca05ec0d081c909120a420e4c3f3056a0abc3a841a18a62149c63586e70bbe066a0c3c0190082061c49c8924830f11bc15883d70b3616b410880e309e213f415d82650a4e1774356841902f70f9c15783f48293181c1a184731cf20afa096c1750031010600c8175008102ae13180aa8153140c0bd405f87920d0c6d28e1707c50106349801902e6006449c8df501c617dc1088b91094a16fc0068504806711140544029830e017a00cc029124a0104096800b032a0b040cc85350032016412a81c9161e1b0c33e82b70f7223bc463864f11e5006611b812d0052249402082c1033214d433d800b0b8610bc01980190ba20adc5cd412d805224940208a6d11fa1a4c29a89c5025a095402c81c9149e1fec0a48a64825b00a449280410d2614d44e2887911fa0bbc0d0858114f2149c11e8d8b03d629da020c041011606542c3800b086e04b2045c2b711e101060148a6d10f223f452d858105de022c0208a730b1a121c53b85330a4617ca045c02910f223f417781a10b0229e411e85271b160c840f3808b107627141078a768573161421c85a90d8235fc16482b911f623c417e88f685931d8c3b682fd0ed1092615b8be0846b0adc49641f185aa148c02f40418b3e18ac27d866708ca010418041c9885e10fc01980f5082e0f0c26485890249065e05780dd0435052605a865f0c9d03ee3bd82b5121503c64908810805300a407880e307b103c62fb8029059203c420980fb055e209c47b852709ea0bb207dc85713f2149c27a853113b2066a07bc485092e1cd463540f18dd200a43a640cd801e005c07b8307140900a62fb80e3019a00a46fa8df31c220314078853913da01ae08081331aae07246a4402996c603346f48ea301da13c470880fb02f2065c17a814912f214e40f8899d06e601ac47c82b50f2e058c014879483e336540808b3a832f03b45b18df5085e13c418a8a27046a15cc6ca899d0cf610340cb83ed11ea0d342a34197881a126c58d848510bd03ee70886351bea111c1a28f5b1d0a0cbc0bc40cd81c6065c0b78249032e03346fa8b91062a03ec6ca83cb0a72116c2cd81f105fe01bc26442ff883610741cc82ff076907c66fa8b91179e06ec0ea40fb83e204c2066c19701da37d429c84470b36124407d806f0d060f2c06684c881f71cc44eb80fa832f09240bc83150b362cb46f98539083e174c0cb441f9bea2e440ea400d81ba03ac59d81690a5e003220cc23d0b8103160628df4832f06ec2a28196882715fc2c088ee881b15fc2c084ce868f0cfc1a388fe87df166c1a483ef0682261a202cac515ba1d1c57d44019156226c3a3889287f714e41fd42cd8b3e0b321fdc5e91ab10fe640e80b515890e2656080b5103107ee18183890b3e22d20c0c25f03f620ec181859f139606021fbc93b056a1e6a129c92f056a1e4a059c25301650aee1fb82b5055e1d3a090c1210efe0ad4487412185760ad43de88cb0242243215dc7450e0204843be429185220ad415787528523238415d8728822b16bc08a825705210c3e218838f061e1cf21fbc8dd05761c921fac3e705761cb21f9c7270576237a1f6c791056a24b21f5c49103e9013e03985bf0ce638bc02743e78eae0ad447243d991f60abc4fe43d787ae0aec157870687af1c3441243d587aa0aec157872a87ab238c15a875487a7122c1dfc1bb17e6202a0a3c14707950eee2cd8015037617d21cec15b00350d3615a816283ab07543ff834d188d07560ea81c503b231621ccc41905150e0e131888684370824672418d8436087c0c68204844b) (ReplayFast.packedGroup 6 0x11ec06486b280bf17dc00f892516c600441d7859b0b5e006405380c50172007c0c381bb0b36017c0af40c58032004405380e30b36007c26082c502be15cc2ff824b043d02e600883af014e02e42cd85af0232102414940b981c6029c00f801909820b1406240a7803e1d32046c187040a0862016c10d0bcd007e008816f0022007c00c802d0b3e12c404680a71766116402b81ef014a02e42618dcb04d6008e01180d383321dba05cc011003e023400c80a700b213c40948bb3022218c411240a783022ecc22c807100aa255a046c01102de004400f801900b210e42308111092202341e582251ada0b040b1408d88f62724069402d8022007c00c802d02de2ecc22c80590a0604a44a181ef1b2a0f2c43182b905c900b602c85030ca600ec426888d02de118200fc019002205bc6fa818108b606bc02a810f07d60cba008c01f0022038c4924011805a098400c8653003e004404682b10566140a046c5a104c2194c0d184fd058a023459e4011803200b413081a3003e00442cf81b701b6023614a81f7060d004601680190ca6140c2cd85af003200b43298503030e12d4008801f011a2f3c37483ef07aa015408281c8811b00640168653030e09840d184b5002a00444e480e10a06166c22d8c2513da05ec0c5402d811a167c00f802d154e2492016c01f014e00b42278924814f02342cf80a7154e007c49240a7814e02342fb8458814f00b400f86e91249023600f89251bea00b42cd801f023206ec14c829300bf097c183402d8e9a007e00c801f0a9e091427d802d0346061c32c8c2513960752016c019003e2ee4046854f09f62ee40dd8303048a038c1e280710c7a014c1d983b10c9208146e98659098212f401680a9073900b65d984590266267a00fc0190172007c02f80a7003e00b405c801901aa17dc07284cb01ea12c42fb80f107b60d6c19a83ab0dd503c60d5808d140903960c785350bee16841a583db06b61bac07284c10c590396600806681ab02e406e80a7096217dc00f802d0032118c03084cb0356022c1ed835b16720eac19a406188c610fc2d0801900a2372c03081ef0356130430e801b0d220d6c165828d085102ae2f4810b0a620a72053c01f0172006402f801f005a00640dd817911120236102806a811723fc00d81571c5202aa03fc5750ade12cc09e4043835601c41818042803f00b405c801900fe05e416180f5020601fc2588bd5003e0cfc04583c30035007e03f84b10bee132c04683db003d023625884c301ea2f5447f8a050eea082c26d85bd0ba6085c15f408b89622f5426685a1080e09f419f83470036082c1ee84e91b5e077428b811b05b20d7430481c11dba0c741aa407f80fe14d46f980710a06194c16388ff12c101fe03f8503010b118c16383c3010101fe2d08df501da01c402a8035096a09840c3806f0506289c14c800d073101be1c683950b7e0034004403580e206ec054801b0c520cfc1b8835702b500b605c8019005a00d402fcbcf030d00d6016805f0bee12c42cf80b9176611640bc80350a1201bc26589371b62017c05c85f708b200b45d9835080df167c1928327024a01842608b59051e0a34004832a80c30f2c0518c2500c100d601a89050b122204265862703dd00d61e5801900de06ac26580a3006a0186114806080df006c1a580f3126e132a016c05f0962167c2fb80b900322ecc22c806f00fe00b40d18261030e30940f7818a805b006402f84b1017217dc5ea802d092211645d98053010a04b4287408589220824287402d8172017c03785f708b200642588bb300fe16245ea801b067e0b1c0c2893701ca13c41ba859f051a136c31381ef03f6230c4938e2d079a00b40968281011500b624882090436358c6a88d751ace00b4288833a80ff12c42cf80f30512189c61284ca80df17dc22c8bb3096200645ea859f00aa07bc03f88ff04e601ba03fc12901ba0dd418b82c709e21244088812f032e339464080f1021a02340c4406f8bee11645d984b100322f5402a81ef1312006c05380ff0922044417a819700161b7a035c31300fd010e0c3804280bf052405c80190406017c259806b1766116428182c70986131436986270796140c0818c0110c6330c6418d6f010a35a2035c0b91bea01ac5c8849108fe16fc09981f480d7166c02f84b3067e132470881491bea031408c829909220c4c1b880d5076201aa02fc1490172006402f850300de00ec1a586c5029900ee28186530356132c26281bb007615a4514806680df140c329845917660204079839100de047c0dd811d0626052a08fce1105250206329801b0356198a037c9370721017e0a480b90032166c6fa836b023e053400881ab037603140ca82f503760f2c264841300ce01bc71580e501ce08fc0e981a10102294c51e815300bd074e52c841514d506861dc8bb50fd62e2451c41958022063e0d5803b005613520a6c34b031d047e2cd8df506d60064038811f029901c600881ab00e2019a0a6c59b003223fc0a6818f830e006c0dd8858829b12445b184c1184a05340bdc0eb03ea09bc098414d96c612ec260859b0776062a0a4c0b9029104be5bf845d0922065c005812e8293037422d84ad1bea140c0a480af10c6339a0a4cdf50252002c15c40b9817209540bc413d8b4223fc1ff801a822f140c329884d017e006c0dd80a8817f)) (q (ReplayFast.packedGroup 6 0x37ec36e861504ae008c6e3830705ad004e00c800d0022003c011824d0c0617dc009801f01220554005825a803f0064258800d04ae004400988a50d0a130a009c013001a006412b8011059a06dc2fb8603001e008c12684db003e15c42de81ef0f6e10d409b83fc803f003412b801900220b340db8023001e167c452843d014211c4183825712ba0a5a009c00f001a006412b8011059a06dc2fb860300460934217845f0472228c0dc83f1121216ac5bb815509e2096c2c280128033003412b80191bf618546fc80c10282166c02c801f001a00640078dfb0105007e00680191bf6185412b8df9018205042cd8059001a00646fd861504ae37e406081410b36003c011804e80330034011803b002202b400380430032002c2c28035003e16a4361866b044d007e04e82bd0bf2170a00cc00d0046007c003803b008600640cf8f61006600b2021c00d003200440d28257019e0efc2b386ef0085013e281824d04b6218c1fd4043800e033c0bf4013858204240098640807700440068019035a069400f80230086013c05e80cb0e2e0cfc2818075001a00640d28011003e010c01d80070b0a002c0568bb30b521b0c360866b1afe06ec11382bd1422283410682ac8077003400f8011003206940d68043000e02b40118257009e02f40658717067e140c0b687a300ea02542008bb3080a00ec2918620809f001c12b83d30ace36140bf404384ae033c23c86d5077d00ee5608abb1552256c1944035857a1a02014c7fb005221e2019c8790afe290c3fd802913fd00b650b88051506224c0da823b114e091c5a640298476229a011c1a90c29007e00680110b36007c12b83d3022a185200fc59b04ae12646fc83bf034a185200cc615001900466fc800c801f001c006c011001a24e4492801102ea0036008800f16320ac40b98011001e2c6400c800d003e2dc40d582b10a9e250c32984b103f600b406e808b07b60d6c0c9802307662ce2011c0dd1632158c01480eb001602ba00fc00f00222c641588173001a00440078b1909f613c41588019096207ec00f80dd004600cc0c384ed03563a8c04583db06b6056c01483ab167100a606e8b19056210bc2b180eb02d200a40574033934213c415883370982028c1fb80fb015e0cb4292836d06ce141c07783e90aba0f440d88aee80470374158847500e216fc02a80eb02d202bc15188b0803f00cc1438b0b0caa130406c80150339003e008800f16c60ac40b98011001e2d8c006859f003212c4261846516e206ac1588181128600b421a845f01ba007c0f7861d051a008a016c4b109861bbc17487f113a200b2007c00d002213f41588173001a13f415880190022060427d800f086a117c06e801f006a13ec2768ea303de12c42cf80a5004500d64d083370982028c1fb80fb0f460cb429289d50241007e23a80710cc216fa007c2b1030213ec2cf84730dde02fc2b8800f003e273c260840302d60dcc016c06b0011007e2b98e3104020054405400f8ae6167c303834307c6036416682bf0136136c10b85d3052d00360088019001e2c64158801f0ca6250c2a781bb007602a403f801b09860f6c192832702e606442d0802d001a16fc145842d093a10a2016c0090b7e3674252878a803f2c642818059177209140fd8057027e123c1e386490c7a06341d8802d048a14ec186820309821b5c32c85bf1396145c02d8e45026a05540fa81671c96088c121400f80320044007894316c60ac42a7801f086a117c055853904f1007e37780ab0a72081a007c0190022003c158850300b22ee412283c70c9218f40c683b3003e00b604685f10fa9007e25d84c1180226a4341845e801f004400781730e99003e3a680110422166c2d780e3003203b400f818703760d1401a800f1d4600b2007c1870992019c2bb8077001e202a01ac59b0b5e038c10884750b7e010c6d7800c803f08442cd85af01c6014400f8bcf03760d14016c00d0ac5007e10884750b7e01bc006828306890046008801f005a05bc492401f803200d4329802d0562153c00f8943009e12c4261806d0796017c0f4889701fa0182036c2e90109013e01a80190ca600b4158854f003e00ec08b8463087e0f0c00d82c70796017c4318d6e806b0064016801f0022016428184b1006a13b40d58ea3009e0f2c02f806d03d2118c21f889718fa037c66f810d01a501b600c8011003e00b402c803509da06ac0278ea3030e140c258847b0d66030c00d835b02b601b410585a101660eb427740b387561a82036c3cb03d2017e0b182c10451013e039847d028e2daa01ac02d0022016428184b1003e1304028803501460f2c11481e9112e03f45e78060806b11f43038463087e22fa016c01f0b4216b400f8df30e9a006402784fd0022007c076805f097a00b40628766805b007c00c8187037602a400880ed00be06ac00d83db05a2252c751819f01c637d401a83cb085e01b40f4802d0516041c3b6876501ee1da2016c1e90152006c0a28203052617fc20e815b075a040463f8ce3005a3302036c16310de217c11f806d05c602ca036cbb511f5017e0c384c900ce01b403f404f8e9a007c00882d10032130402784fd179e06ec6fa842f00a20cdc07180b900be058c062c2b511e902e60dd805f10be08fc2a5894080bf0f2c073404f81da11f4027401f803e017c49240a7830e) (ReplayFast.packedGroup 6 0x2040e38011002a00345b5833f0176006200ac0c703e50036007800d002e005428083b6802f005c0408011001e01cc23e80bb02c204ec18383a100123652006c47d00b2003c039824b001a2cc200bc011001e01cc23e8017067e12cc05385d709920ea419886270b7e05c42da85671c1219341d2804d10da07d42d78158802301cc00e8011001e092c598812b0cf10076007817c8033003c00d83b68023003c02c850100fa05f2007c00f00220056260824e802311f4039804102de16fc2b7857300563b2413a84c9002a09ac0b0400f88fa1a5c0b7847d1d46003c59882450b7e075c2b3856f0122081c01885ad0752139400c400f80e611f4109800d825616fa001c003000e00346fa800f060a0bec2d786bd076215b402b82771d860042007c007001d00360018007001a27fc00581f8801f09640078dec801b000c00380228007000c2a48049003e26a42558477001a028c3ea831f07620eb429b8e11003a010c09380dd0e0a0b840ba8230808723b451b844108661d7c02b82a507ca258a00ec9a90146189c00e8c3f1996072c666401d895611dc18f80dd02ea008a001c01f135212ac23b800d01460c7c00183b10272010c6b98d6501ba1c1408982e100aa015a001c00d076204e44d4831f095611dc00680a30c4e1f5400f80490aaa14ec249800301ba2ea4089814f02ea027c5c680690a6e0c1c08f40038006335c6708c41003a336419c82f88093007c4d484ab08ee003405187d50c4e0c7c29d849306be0eb400184c1008604e466e8ce1188200741bd82f9088228da021c13919cd007e18f84ab08ee0034005806902ea02c4458400d8d9a23f418f89a1095611dc4d48043066e18ac532800d015e0e240ba8865003e02d43fd401f9506247c1fc400d8956010c53283370c56003423b87fb14e60bc400f86a51352290c53b83650091010e255847700c2010c532406185e21fea021c31f001a12ac23b8043015e05d415788ea8087007c338809300160a844c5401f833e1594138800b04a224940ba801e8023004407c400d801a00d2012c1751249007600e80251881006609c85e88027006400380130086004c00c80070079004e6378019000e002c00988330e4201840ba88f480c300640038013001620cc3908df300ae22ec02f800711ee0bf437285d5036623e2009c01300ae37cc035401398de004a01bc00b054225aa009c05f006e0a8415a84f100161ce44b6853100ce1b8c37385df00c220f403685af0ace004c4b586790dde36143e6896512c60bc429285dc802714c4199896300260cf44b2406d8a62115c22a896b00262592033cc6b091225a201bc067006e01ae00582b505421ce2033c0370032001c00588bb05521c8201bc0190b5a166402b85690b6610bc6f0800700be2b643dd803711ee23bc47a85310c760c6201bc7bb15b216b42cc80570ad216cc2178de10016017c2618337006e2d9c3348d7f054225b417e896a806f002c15089648033006401b800b055e0a844a9403791b2002c15388ba8033002c033803712d6125402f895300d225cc035883d0032149c27884f512da2ac43df845500ae25942bf830e80d7002c4b5805f16c20f7c0d48c250796258c24681bd00d900660058067006e25ac4a9805f048212540348973107a09341758527003225b455884fd085e113c5f6838f00ad006629382eb001614c42c58018806f002c033895300be090424a806912e6115c40685b30ada160c2cb84f11d5a25b401b83870a6220f4293801986ee05dc17a801905ed019e153800b092a01a44ff805f00ce27dc035885716c20f7c0d489ef079612340de8c2500db0ee4073406b801601a44ff849500da113c02b859500d631bc4fc406d801601a44ff858f156227e4035c53109ea08f429382030016125403086ad0d5617146bf85cb05ea0bec6f783870c7d019e005806913fe125458c845718de16cc2d789f909e215b42988ead006e215c1c380610a4e1ab42ee89f1019e023a030c5270335017e005897100be27f400382a111f5017e02f829f11f5017e00389fd00160a9c4b8405780ae23c400582a112cd015e005800713e60a9c4b3405588161044684404f8e360a9c38f40498a42203a021c2b7006b002c01a403d91fa0aac01dc00b117500d64b982a111f9006e0d581a3003500ce02e822d081d00b6005825c8047002c034401f856a1d0a00cc5c50c7d004e21884870e761782008c3bd07c1003e0a78812801b1404367400b801e0044009856f001613ec2db400b801a095c00785a1002618542b78277007a00442da801900aa16f40d2801f005a001c3768023049a055412d800b0122028406080d106b6382404c84c102b63a2c0e0804903fa0544110805d04fa0c1c04b831102ca3b8c16d402d8372111406b401f801a003c00880130b42095c13b8615007a16d400c86ed00aa007c21f8958803f003400780130b6a0064003823902fd006600383070d35004e008800f001a12c416f86148023003c00684dd001a008c0078df9002216d40fe80070c2a00f402a801301c606942de80cd00b213dc0dc80d7088a05fa009c24d0a7205440aa820700260c4404b8e3d0abd004e2da86470a6228b2008c00d001e18540d381a500fe0b7a007c019001e13ec7608019001a095c007862b114a1a1413b400f801e003400c80110026))) (q (q (ReplayFast.packedGroup 5 0x6400ec00702ea005400d4019878e003400a893f001a005402c8e79003a067c02c8018803b00140068627098213ec29d84930d6e152420480390b7e00c471b8f2f030607a404b8151016e04d41d5837f03da017404480470781001600e84a90a9a12940028175075a245200ec01d0946266200ec3c70006153200ac501002a1404466801d1332000a00ec5010509003600685c70a02185a006c01f02ea007403c800b1b8222f418283c7001a048c04b8562801b007400f817500163704182800d004212aa006c01d003e05d403c800b1b8222f4006830502e20024333847508e6127c13a8b5d04f606f40ae8425000615e42b68c25022606742578065084e07fc0ec81c513be00fa010c7030b7d0076012801e8033008c52188790ff627fc031823b169a00a2008c3c9098239e41cf4009801625ca002c00b00321ce400c80110dfe006400e801f0896156c2d68597000a1ddc3b987710afe0f3c004871105e61de44d8827f0715001600f84750009007e00c802d000e034a00ec01d001300642a980090a9e004a00ec0190e1e007c0cf8019054200742d6822b0e41007600e8019005a001c399401f80c60dd400f8011001601ec5ad8b4503a2079444a8ea3164d007e03183750022229c0f081df003e00bc7b08c52803f32c43138c38803b169401680070b4a006e00c80d2802f001c00b4019802e001c0058832802f002c24a40098016002200ac4a90b65004600881730059004640a85ac801f06fc441400d8612003469e800f038a189c692400f9a7a073c639400d801a21842ab400d956206fa004c593009d001636a85ac800315bc5ea800d0002131426180051d8a0e4c715855502aa07a4048853f00bd0016029856f0ace1b6c1d48385075a15342728101040d00062da8005010e16d40028e2d001a15bc1ba82030992309428b8131026a011c004821f016e08cc0138385075a00040f4820702ce012a004c5b51c5a04d410a81c302a900162b78005043a132410c8021006100162de84c1057e1304006837504063b1400783a10c4e0e9400481830a2e05440ee81f5074e174c18d8369000a04d432d85110399003e2de84c1072e003c71583ad040d003e2de84c1072e0d840068ec50a56154400785d30c4e060c28b815102aa025c0f4822f1c960b3c0b28010801f16f4260839707520d840068ec506ea38ac29585670ade13bc7228e2900b616d428b815503d208bc09a800f0a7a0d8c2698e74802317ac019400f81d207a2006c00f00e611f40088015001a2dac58a833f002e058400c801b027617641d68b310496233402c401982860eda00bc011002a00345b5833f0176) (ReplayFast.packedGroup 3 0x5400d844f003b00d4155800b0615006e005801d0616006c01a401d80360a8415588fc8037006c005845713da007400c86b105421214244898e803300840e881c5003234ba010cd4703b6079468e862718c100766f0800b037d006e00e82a111e6001c00d801d801625a200dc2a713e900663138044800b006c0038004802b140400940118d9a004a006c0070e410016005875c800709a4005801300020adc150803500d600dc28085b30b5a277456c842f0ad2015c4b282670bca130a000c00d002a001400184750b7e01640008010800700740068019094e129424f80030aa200840d482468043007400a89248033)) (q (ReplayFast.packedGroup 2 0x378c28085ad0aa615a42618051048e003a001c0090552000c003800c8013002400a800b0032004a00ac01700290066000850112d6277402b848700210056001803a8023002c6f185010b6606fc4f680188013007c0048007800e0042004c0230011004600a801100360adc01e401b802a004401a4015803a) (ReplayFast.packedGroup 1 0x26002415380010556000c4ff4001800a000c0008009054e14044ee80110b9227da002c00300120aac005800508da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28872 : (runProg 6 (evenMask 217) (s28872,get4 s28872 0) p28872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h80 h84 h94 h100 h103 h109 h114 h117 h118 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28872 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5017 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5598,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R Z2186 u122 122),Z6604,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3422⟩,⟨⟨(R u7 Z309 7),Z5263,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u28 Z1346 28),Z5714,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2401,Z6878,Z2401,Z2401⟩,Z3738⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5365 u109 109),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1574,(R Z5869 u117 117),Z1574,Z1574⟩,⟨(R u114 Z2703 114),Z7267,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z4741⟩,⟨⟨Z811,Z5462,Z811,Z811⟩,⟨(R Z1949 u46 46),Z6200,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u62 (R u57 Z2972 57) 62),Z4865⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5193,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R Z5629 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2233,Z6688,Z2233,Z2233⟩,Z3525⟩,⟨⟨(R u65 Z422 65),(R (R Z5288 u109 109) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z5750,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R u80 Z2487 80),Z6897,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3806⟩,⟨⟨Z587,(R Z5390 u109 109),Z587,Z587⟩,⟨(R u1 Z1677 1),Z5964,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2780 62),Z7508,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4787 u36 36) u100 100)⟩,⟨⟨(R u20 Z875 20),(R Z5503 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6280,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,(R u121 Z3060 121),Z4923⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5212,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1200 20),(R (R (R Z5659 u36 36) u100 100) u117 117),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2258,Z6746,Z2258,Z2258⟩,Z3620⟩,⟨⟨Z472,Z5320,Z472,Z472⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5781,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R u114 Z2602 114),Z7030,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3858⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5420,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u114 Z1746 114),Z6032,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2899 u64 64),Z7624,(R Z2899 u64 64),(R Z2899 u64 64)⟩,(R Z4809 u117 117)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R (R Z5528 u36 36) u100 100) u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z2054 u39 39),Z6424,(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R u63 Z3228 63),Z4945⟩⟩,⟨⟨⟨Z247,Z5242,Z247,Z247⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2293 u100 100),Z6815,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3689⟩,⟨⟨Z491,(R Z5344 u109 109),Z491,Z491⟩,⟨(R u62 Z1504 62),(R (R Z5819 u109 109) u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2655,Z7165,Z2655,Z2655⟩,Z3881⟩,⟨⟨(R Z703 u94 94),Z5441,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1871,Z6108,Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z7792,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z988 20) 28),Z5567,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z2136,Z6500,Z2136,Z2136⟩,Z3341,Z4976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5029 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1079,(R Z5604 u117 117),Z1079,Z1079⟩,⟨Z2190,Z6636,Z2190,Z2190⟩,Z3430⟩,⟨⟨(R u7 Z338 7),(R Z5269 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1378,(R Z5725 u109 109),Z1378,Z1378⟩,⟨(R u63 Z2413 63),Z6883,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3756⟩,⟨⟨(R u28 Z554 28),Z5370,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5898,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2723,Z7288,Z2723,Z2723⟩,Z4769⟩,⟨⟨(R u1 Z830 1),(R Z5469 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1954,Z6224,Z1954,Z1954⟩,(R u57 Z3022 57),(R Z4872 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5197,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),Z5636,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2239,Z6708,Z2239,Z2239⟩,Z3570⟩,⟨⟨(R u65 Z431 65),(R Z5294 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R u20 Z1402 20) 28),Z5759,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨(R u80 Z2498 80),Z6909,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3825⟩,⟨⟨Z602,(R Z5395 u109 109),Z602,Z602⟩,⟨(R u65 Z1694 65),Z5980,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2792 62),Z7557,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4791 u109 109)⟩,⟨⟨(R u114 Z908 114),(R Z5513 u109 109),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6352,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,(R Z3092 u64 64),Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5223 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R Z5667 u36 36) u100 100),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2272,Z6794,Z2272,Z2272⟩,Z3642⟩,⟨⟨Z479,Z5329,Z479,Z479⟩,⟨Z1455,(R Z5791 u109 109),Z1455,Z1455⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z7091,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,Z3862⟩,⟨⟨Z658,Z5424,Z658,Z658⟩,⟨(R u114 Z1758 114),Z6052,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2911,Z7631,Z2911,Z2911⟩,(R Z4822 u117 117)⟩,⟨⟨(R u28 (R u20 Z975 20) 28),Z5535,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z2070,Z6440,Z2070,Z2070⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4950⟩⟩,⟨⟨⟨Z270,(R (R Z5247 u36 36) u100 100),Z270,Z270⟩,⟨Z1288,(R (R (R Z5689 u36 36) u100 100) u117 117),Z1288,Z1288⟩,⟨Z2313,Z6825,Z2313,Z2313⟩,Z3707⟩,⟨⟨Z514,Z5349,Z514,Z514⟩,⟨(R u62 Z1513 62),(R Z5829 u109 109),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2662,Z7179,Z2662,Z2662⟩,Z3885⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1893 u39 39),Z6128,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u121 Z2955 121),Z7838,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4844 u36 36) u100 100)⟩,⟨⟨Z1027,Z5578,Z1027,Z1027⟩,⟨(R Z2161 u46 46),Z6520,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3372,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5038 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1102,Z5610,Z1102,Z1102⟩,⟨Z2207,Z6656,Z2207,Z2207⟩,Z3447⟩,⟨⟨Z387,Z5274,Z387,Z387⟩,⟨Z1386,Z5733,Z1386,Z1386⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6888,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3762⟩,⟨⟨(R u28 Z566 28),Z5375,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1611 28),Z5918,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2735,Z7392,Z2735,Z2735⟩,Z4773⟩,⟨⟨(R u65 Z847 65),(R Z5477 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1961,Z6244,Z1961,Z1961⟩,(R u57 Z3032 57),Z4886⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5203,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),(R Z5647 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,Z6720,Z2243,Z2243⟩,Z3594⟩,⟨⟨Z453,(R Z5307 u117 117),Z453,Z453⟩,⟨(R u28 Z1406 28),(R Z5765 u109 109),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6957,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3829⟩,⟨⟨Z620,(R Z5408 u117 117),Z620,Z620⟩,⟨(R u65 Z1703 65),Z6000,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2830 63),Z7567,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4796⟩,⟨⟨(R u20 Z921 20),Z5518,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6376,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,(R (R Z3121 u92 92) u122 122),Z4934⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z5230,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u57 Z1239 57),(R (R (R Z5672 u36 36) u100 100) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2280,Z6802,Z2280,Z2280⟩,Z3649⟩,⟨⟨Z483,Z5335,Z483,Z483⟩,⟨Z1464,Z5797,Z1464,Z1464⟩,⟨Z2630,Z7142,Z2630,Z2630⟩,Z3873⟩,⟨⟨(R u80 Z680 80),Z5429,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6068,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7682,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z4829⟩,⟨⟨(R u28 (R u20 Z979 20) 28),(R Z5547 u117 117),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u57 Z2089 57),Z6464,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319,Z4963⟩⟩,⟨⟨⟨Z292,(R (R Z5251 u36 36) u100 100),Z292,Z292⟩,⟨Z1313,(R (R Z5699 u36 36) u100 100),Z1313,Z1313⟩,⟨(R (R Z2320 u46 46) u61 61),Z6838,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3715⟩,⟨⟨Z519,(R (R Z5354 u36 36) u100 100),Z519,Z519⟩,⟨(R u62 Z1519 62),(R Z5835 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2666,Z7221,Z2666,Z2666⟩,(R Z4353 u117 117)⟩,⟨⟨(R u80 Z797 80),(R (R Z5451 u36 36) u100 100),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u103 Z1898 103),Z6152,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R u121 Z2959 121),Z7847,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4849⟩,⟨⟨Z1046,(R (R Z5588 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2166,Z6532,Z2166,Z2166⟩,Z3382,(R (R (R Z4994 u36 36) u100 100) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5049,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5617 u109 109),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2219,Z6672,Z2219,Z2219⟩,Z3505⟩,⟨⟨(R u1 Z405 1),(R Z5281 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1391 u92 92),Z5744,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6893,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3789⟩,⟨⟨(R u80 Z579 80),Z5380,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u1 Z1663 1),Z5942,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2743 u61 61),Z7496,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z4782⟩,⟨⟨(R u65 Z854 65),(R (R Z5484 u109 109) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1973 u118 118),Z6264,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z3047 121),(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5208,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1189 20),(R (R Z5654 u36 36) u100 100),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2249,Z6729,Z2249,Z2249⟩,Z3609⟩,⟨⟨Z462,Z5314,Z462,Z462⟩,⟨(R u28 Z1410 28),Z5771,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u121 Z2548 121),Z6988,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3837⟩,⟨⟨Z625,(R Z5413 u117 117),Z625,Z625⟩,⟨(R Z1734 u36 36),Z6016,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7587,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R (R Z4801 u36 36) u100 100)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5523 u36 36) u100 100),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2044,Z6400,Z2044,Z2044⟩,(R u62 Z3192 62),(R (R Z4940 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5236,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1268 121),(R (R Z5677 u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2289 u100 100),Z6807,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3666⟩,⟨⟨Z487,(R (R Z5340 u36 36) u100 100),Z487,Z487⟩,⟨(R Z1495 u94 94),(R Z5807 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2643,Z7156,Z2643,Z2643⟩,Z3877⟩,⟨⟨(R u80 Z689 80),Z5436,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u103 Z1803 103),Z6092,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u57 Z2936 57),Z7732,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4834 u117 117)⟩,⟨⟨(R u28 (R u20 Z984 20) 28),(R Z5561 u109 109),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u121 Z2119 121),Z6480,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326,(R Z4971 u109 109)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5256 u36 36) u100 100),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5705 u36 36) u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u126 Z2391 126),Z6869,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3722⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R (R Z5359 u36 36) u100 100) u117 117),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u63 Z1560 63),(R Z5847 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u20 Z2684 20),Z7259,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z4735⟩,⟨⟨(R u80 (R (R Z806 u72 72) u79 79) 80),(R Z5456 u109 109),(R u80 (R (R Z806 u72 72) u79 79) 80),(R u80 (R (R Z806 u72 72) u79 79) 80)⟩,⟨Z1927,Z6180,Z1927,Z1927⟩,(R u121 Z2963 121),(R Z4855 u117 117)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5593 u36 36) u100 100),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2177,Z6584,Z2177,Z2177⟩,Z3388,(R (R Z4999 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5018,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,(R Z5600 u109 109),Z1076,Z1076⟩,⟨(R Z2187 u122 122),Z6620,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3424⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z5264 u117 117),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u28 Z1347 28),Z5715,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2402,Z6879,Z2402,Z2402⟩,Z3739⟩,⟨⟨Z546,Z5366,Z546,Z546⟩,⟨Z1580,Z5874,Z1580,Z1580⟩,⟨(R (R Z2717 u84 84) u100 100),Z7278,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z4748⟩,⟨⟨(R u1 Z817 1),(R Z5465 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1950 u46 46),Z6208,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3018,Z4866⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5194,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R Z5630 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2236,Z6692,Z2236,Z2236⟩,Z3528⟩,⟨⟨(R u65 Z424 65),(R Z5289 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1397 28),Z5754,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u80 Z2489 80),Z6898,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3808⟩,⟨⟨(R u80 Z590 80),(R Z5392 u109 109),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u1 Z1678 1),Z5968,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2781 62),Z7518,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4788⟩,⟨⟨(R u114 Z897 114),(R Z5504 u117 117),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6284,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,(R Z3069 u127 127),Z4924⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5214 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1206,(R (R Z5661 u36 36) u100 100),Z1206,Z1206⟩,⟨Z2261,Z6759,Z2261,Z2261⟩,Z3632⟩,⟨⟨Z473,(R Z5323 u117 117),Z473,Z473⟩,⟨Z1447,(R Z5783 u117 117),Z1447,Z1447⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z7032,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,Z3859⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z5421,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u114 Z1755 114),Z6040,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2900 u64 64),Z7627,(R Z2900 u64 64),(R Z2900 u64 64)⟩,Z4811⟩,⟨⟨(R u20 Z971 20),(R (R Z5529 u36 36) u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z2055 u36 36) u39 39),Z6428,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,(R u63 Z3229 63),Z4947⟩⟩,⟨⟨⟨Z267,(R Z5243 u117 117),Z267,Z267⟩,⟨(R u121 Z1277 121),(R (R (R Z5684 u36 36) u100 100) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2294 u100 100),Z6816,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3690⟩,⟨⟨Z492,Z5345,Z492,Z492⟩,⟨(R u62 Z1507 62),(R Z5820 u109 109),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2658,Z7166,Z2658,Z2658⟩,Z3882⟩,⟨⟨(R u7 Z716 7),(R (R Z5443 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1876,Z6116,Z1876,Z1876⟩,⟨(R u57 Z2947 57),Z7812,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4840 u36 36) u100 100)⟩,⟨⟨(R u20 Z989 20),(R Z5568 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2151,Z6508,Z2151,Z2151⟩,Z3351,Z4977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5032 u109 109) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1082,Z5605,Z1082,Z1082⟩,⟨Z2194,Z6644,Z2194,Z2194⟩,Z3443⟩,⟨⟨(R u7 Z340 7),Z5270,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,(R Z5727 u109 109),Z1379,Z1379⟩,⟨(R u63 Z2417 63),Z6884,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3758⟩,⟨⟨(R u28 Z556 28),Z5371,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5902,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2729,Z7316,Z2729,Z2729⟩,Z4770⟩,⟨⟨(R u65 Z840 65),Z5471,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1955,Z6228,Z1955,Z1955⟩,(R u63 (R u57 Z3029 57) 63),(R Z4876 u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5198,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),(R Z5643 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2240,Z6712,Z2240,Z2240⟩,Z3589⟩,⟨⟨Z436,Z5296,Z436,Z436⟩,⟨(R u28 (R u20 Z1403 20) 28),(R Z5761 u109 109),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R Z2501 u128 128),Z6911,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3826⟩,⟨⟨Z606,(R Z5399 u117 117),Z606,Z606⟩,⟨(R u65 Z1695 65),Z5984,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,Z7562,Z2825,Z2825⟩,Z4792⟩,⟨⟨(R u114 Z909 114),Z5514,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6356,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,(R (R Z3118 u122 122) u128 128),(R Z4929 u109 109)⟩⟩,⟨⟨⟨Z141,Z5224,Z141,Z141⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z5668 u36 36) u100 100) u117 117),(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨Z2274,Z6795,Z2274,Z2274⟩,Z3644⟩,⟨⟨Z480,Z5330,Z480,Z480⟩,⟨Z1458,(R (R Z5792 u109 109) u117 117),Z1458,Z1458⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7103,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3863⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z5426,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R Z1760 u100 100),Z6056,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2923,Z7632,Z2923,Z2923⟩,Z4824⟩,⟨⟨(R u20 Z976 20),Z5537,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z2082 u72 72) u100 100),Z6448,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4952⟩⟩,⟨⟨⟨Z271,(R (R Z5248 u36 36) u100 100),Z271,Z271⟩,⟨(R u28 Z1291 28),(R (R Z5690 u36 36) u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6833,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3708⟩,⟨⟨Z515,Z5350,Z515,Z515⟩,⟨(R u62 Z1515 62),(R Z5830 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2663,Z7185,Z2663,Z2663⟩,Z3886⟩,⟨⟨(R u7 Z723 7),(R (R Z5447 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1894 u39 39),Z6136,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u121 Z2956 121),Z7839,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4845 u36 36) u100 100) u117 117)⟩,⟨⟨Z1032,(R Z5581 u117 117),Z1032,Z1032⟩,⟨(R Z2162 u46 46),Z6524,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3373,(R (R Z4991 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5040,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,Z5612,Z1103,Z1103⟩,⟨Z2210,Z6660,Z2210,Z2210⟩,Z3454⟩,⟨⟨(R u1 Z392 1),Z5275,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1388 u92 92),(R Z5734 u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2454,Z6889,Z2454,Z2454⟩,Z3763⟩,⟨⟨(R u80 Z573 80),Z5377,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u80 Z1640 80),Z5926,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2738,Z7394,Z2738,Z2738⟩,Z4774⟩,⟨⟨(R u65 Z849 65),Z5479,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,Z6248,Z1963,Z1963⟩,(R u57 Z3033 57),Z4887⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5204 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),(R Z5648 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2245,Z6723,Z2245,Z2245⟩,Z3595⟩,⟨⟨Z456,(R Z5308 u117 117),Z456,Z456⟩,⟨(R u28 Z1407 28),(R Z5766 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6960,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3830⟩,⟨⟨Z621,Z5409,Z621,Z621⟩,⟨(R u65 Z1704 65),Z6004,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2836 63),Z7582,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4797⟩,⟨⟨(R u20 Z926 20),Z5519,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6380,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128),Z4935⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z5231 u117 117),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R u57 Z1242 57),(R (R Z5673 u36 36) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2281,Z6804,Z2281,Z2281⟩,Z3651⟩,⟨⟨Z484,(R Z5336 u117 117),Z484,Z484⟩,⟨(R Z1469 u61 61),(R Z5798 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2632,Z7146,Z2632,Z2632⟩,Z3874⟩,⟨⟨(R u80 Z682 80),(R (R Z5431 u36 36) u100 100),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R Z1790 u36 36) u39 39),Z6076,(R (R Z1790 u36 36) u39 39),(R (R Z1790 u36 36) u39 39)⟩,⟨(R Z2929 u128 128),Z7727,(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R Z4830 u109 109)⟩,⟨⟨(R u20 Z980 20),Z5549,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u57 Z2095 57),Z6468,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3320,Z4964⟩⟩,⟨⟨⟨Z293,(R (R Z5253 u36 36) u100 100),Z293,Z293⟩,⟨Z1322,(R (R Z5700 u36 36) u100 100),Z1322,Z1322⟩,⟨(R u126 Z2386 126),Z6852,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3716⟩,⟨⟨Z522,(R (R (R Z5355 u36 36) u100 100) u109 109),Z522,Z522⟩,⟨(R u62 Z1520 62),(R Z5843 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2671,Z7223,Z2671,Z2671⟩,(R Z4355 u117 117)⟩,⟨⟨(R u80 Z800 80),(R (R Z5452 u36 36) u100 100),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6160,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u121 Z2960 121),Z7849,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4850⟩,⟨⟨Z1047,(R (R Z5589 u36 36) u100 100),Z1047,Z1047⟩,⟨Z2167,Z6572,Z2167,Z2167⟩,Z3384,(R (R Z4995 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5051 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5625 u109 109),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2222,Z6677,Z2222,Z2222⟩,Z3519⟩,⟨⟨(R u65 Z415 65),Z5283,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1392 u92 92),Z5745,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6894,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3801⟩,⟨⟨Z581,(R Z5382 u109 109),Z581,Z581⟩,⟨(R u1 Z1666 1),Z5950,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2744 u61 61),Z7497,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z4784⟩,⟨⟨(R u65 Z856 65),(R Z5486 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1974 u118 118),Z6268,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u121 Z3048 121),Z4901⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5209,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1193 20),(R (R (R Z5655 u36 36) u100 100) u109 109),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2252,Z6731,Z2252,Z2252⟩,Z3610⟩,⟨⟨Z467,(R (R Z5315 u36 36) u100 100),Z467,Z467⟩,⟨(R u28 (R u20 Z1411 20) 28),Z5772,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨(R u114 Z2589 114),Z6990,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3839⟩,⟨⟨Z631,Z5415,Z631,Z631⟩,⟨(R (R Z1735 u36 36) u50 50),Z6020,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2878,Z7599,Z2878,Z2878⟩,Z4802⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z5524 u36 36) u100 100) u109 109),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R Z2051 u36 36) u39 39),Z6404,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z4941⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5237,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1270 121),(R (R Z5678 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2290 u100 100),Z6812,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3668⟩,⟨⟨Z488,Z5341,Z488,Z488⟩,⟨(R Z1496 u94 94),(R Z5811 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2646,Z7158,Z2646,Z2646⟩,Z3878⟩,⟨⟨(R u80 Z691 80),Z5438,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1805,Z6093,Z1805,Z1805⟩,⟨(R u57 Z2939 57),Z7778,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4835⟩,⟨⟨(R u28 (R u20 Z985 20) 28),(R (R Z5562 u109 109) u117 117),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u121 Z2123 121),Z6484,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3328,Z4972⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5258,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5710,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2393 126),Z6870,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3733⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z5360 u36 36) u100 100),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u63 Z1566 63),(R Z5848 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u114 Z2693 114),Z7261,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z4736⟩,⟨⟨(R u80 (R (R Z808 u72 72) u79 79) 80),Z5457,(R u80 (R (R Z808 u72 72) u79 79) 80),(R u80 (R (R Z808 u72 72) u79 79) 80)⟩,⟨Z1928,Z6184,Z1928,Z1928⟩,(R (R u121 Z2964 121) u122 122),Z4857⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z5594 u36 36) u100 100) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2180,Z6592,Z2180,Z2180⟩,Z3390,(R (R Z5000 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5019,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1077,Z5601,Z1077,Z1077⟩,⟨(R Z2188 u122 122),Z6628,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3425⟩,⟨⟨(R u7 Z335 7),Z5265,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1349 28),(R Z5717 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u63 Z2404 63),Z6880,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3752⟩,⟨⟨Z548,Z5368,Z548,Z548⟩,⟨(R (R Z1602 u79 79) u127 127),Z5878,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2720,Z7283,Z2720,Z2720⟩,Z4749⟩,⟨⟨(R u1 Z823 1),Z5466,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,Z6212,Z1951,Z1951⟩,(R u63 (R u57 Z3019 57) 63),(R Z4868 u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5195,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),Z5633,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2237,Z6700,Z2237,Z2237⟩,Z3531⟩,⟨⟨(R u65 Z427 65),(R Z5290 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1398 28),(R Z5757 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u80 Z2493 80),Z6899,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3809⟩,⟨⟨(R Z596 u92 92),(R (R Z5393 u109 109) u117 117),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1689 65),Z5976,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2786 62),Z7535,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z4789⟩,⟨⟨(R u114 Z899 114),(R (R Z5509 u36 36) u100 100),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6288,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,Z3071,(R (R Z4925 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5215,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1223,(R (R Z5663 u36 36) u100 100),Z1223,Z1223⟩,⟨Z2269,Z6760,Z2269,Z2269⟩,Z3633⟩,⟨⟨Z476,Z5325,Z476,Z476⟩,⟨Z1449,(R Z5784 u117 117),Z1449,Z1449⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z7048,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,Z3860⟩,⟨⟨Z652,Z5422,Z652,Z652⟩,⟨Z1756,Z6045,Z1756,Z1756⟩,⟨(R Z2902 u64 64),Z7628,(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z4816⟩,⟨⟨(R u28 (R u20 Z972 20) 28),(R (R Z5530 u36 36) u100 100),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u103 Z2059 103),Z6432,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u63 Z3230 63),(R Z4948 u117 117)⟩⟩,⟨⟨⟨Z268,Z5244,Z268,Z268⟩,⟨(R u121 Z1279 121),(R (R (R Z5685 u36 36) u100 100) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2306,Z6817,Z2306,Z2306⟩,Z3691⟩,⟨⟨Z493,Z5347,Z493,Z493⟩,⟨(R u62 Z1509 62),(R Z5821 u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2660,Z7167,Z2660,Z2660⟩,Z3883⟩,⟨⟨(R u7 Z719 7),(R (R Z5444 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,Z6120,Z1879,Z1879⟩,⟨(R (R u57 Z2948 57) u61 61),Z7828,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R (R Z4841 u36 36) u100 100) u109 109)⟩,⟨⟨(R u28 (R u20 Z990 20) 28),Z5570,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R Z2157 u46 46),Z6512,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3352,(R (R Z4979 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5034 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,Z5608,Z1088,Z1088⟩,⟨Z2196,Z6648,Z2196,Z2196⟩,Z3445⟩,⟨⟨(R u7 Z341 7),Z5272,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1381,(R (R Z5728 u109 109) u117 117),Z1381,Z1381⟩,⟨(R Z2423 u39 39),Z6885,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3759⟩,⟨⟨(R u28 Z560 28),Z5373,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1606,Z5906,Z1606,Z1606⟩,⟨Z2731,Z7323,Z2731,Z2731⟩,Z4771⟩,⟨⟨(R u65 Z843 65),(R Z5473 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z6232,Z1957,Z1957⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4879 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5200 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),Z5644,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2241,Z6713,Z2241,Z2241⟩,Z3591⟩,⟨⟨Z440,(R Z5303 u117 117),Z440,Z440⟩,⟨(R u28 Z1404 28),(R Z5763 u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2507,Z6912,Z2507,Z2507⟩,Z3827⟩,⟨⟨Z609,Z5400,Z609,Z609⟩,⟨(R u65 Z1700 65),Z5988,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2826,Z7563,Z2826,Z2826⟩,Z4794⟩,⟨⟨(R u114 Z910 114),Z5516,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6360,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128),Z4932⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5227 u109 109),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R Z5669 u36 36) u100 100),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2275,Z6800,Z2275,Z2275⟩,Z3645⟩,⟨⟨Z481,(R Z5332 u109 109),Z481,Z481⟩,⟨Z1459,(R Z5793 u109 109),Z1459,Z1459⟩,⟨Z2613,Z7124,Z2613,Z2613⟩,Z3866⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z5427 u117 117),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1765,Z6057,Z1765,Z1765⟩,⟨(R (R Z2925 u118 118) u128 128),Z7639,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,(R (R Z4826 u36 36) u100 100)⟩,⟨⟨(R u20 Z977 20),(R Z5538 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2083,Z6452,Z2083,Z2083⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4954 u36 36) u100 100)⟩⟩,⟨⟨⟨Z290,(R (R Z5249 u36 36) u100 100),Z290,Z290⟩,⟨(R u28 Z1300 28),(R (R Z5691 u36 36) u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6835,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3710⟩,⟨⟨Z517,(R (R Z5352 u36 36) u100 100),Z517,Z517⟩,⟨(R u62 Z1516 62),(R (R Z5832 u109 109) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2664,Z7202,Z2664,Z2664⟩,(R Z4035 u117 117)⟩,⟨⟨(R u7 Z725 7),(R (R Z5449 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1895 u39 39),Z6144,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u121 Z2957 121),Z7843,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4846 u36 36) u100 100)⟩,⟨⟨Z1038,(R Z5582 u117 117),Z1038,Z1038⟩,⟨Z2163,Z6525,Z2163,Z2163⟩,Z3375,(R (R Z4992 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5047 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R Z5613 u117 117),Z1105,Z1105⟩,⟨Z2212,Z6664,Z2212,Z2212⟩,Z3458⟩,⟨⟨(R u1 Z398 1),(R Z5277 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1389 u92 92),Z5735,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2459,Z6890,Z2459,Z2459⟩,Z3786⟩,⟨⟨Z576,(R Z5378 u117 117),Z576,Z576⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5930,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2740 u61 61),Z7490,(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R Z4780 u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5481 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1968,Z6252,Z1968,Z1968⟩,(R u57 Z3034 57),(R Z4894 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5205,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,Z5650,Z1182,Z1182⟩,⟨Z2246,Z6725,Z2246,Z2246⟩,Z3596⟩,⟨⟨Z459,Z5310,Z459,Z459⟩,⟨(R u28 (R u20 Z1408 20) 28),Z5769,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6969,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3833⟩,⟨⟨Z623,Z5410,Z623,Z623⟩,⟨Z1706,Z6008,Z1706,Z1706⟩,⟨(R Z2848 u39 39),Z7584,(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z4799⟩,⟨⟨Z943,(R (R Z5521 u36 36) u100 100),Z943,Z943⟩,⟨(R u103 Z2024 103),Z6384,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u126 (R u121 Z3157 121) 126),Z4938⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z5232,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨(R u57 Z1248 57),(R (R Z5675 u36 36) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2284,Z6805,Z2284,Z2284⟩,Z3663⟩,⟨⟨Z485,Z5337,Z485,Z485⟩,⟨(R Z1470 u61 61),Z5799,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2634,Z7147,Z2634,Z2634⟩,Z3875⟩,⟨⟨Z683,Z5432,Z683,Z683⟩,⟨(R Z1791 u39 39),Z6080,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7728,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,Z4831⟩,⟨⟨(R u28 (R u20 Z981 20) 28),(R Z5551 u109 109),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u121 Z2112 121),Z6472,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3322,Z4969⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z5254 u36 36) u100 100) u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z5702 u36 36) u100 100) u117 117),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2388 126),Z6857,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3718⟩,⟨⟨Z529,(R (R Z5356 u36 36) u100 100),Z529,Z529⟩,⟨Z1553,Z5844,Z1553,Z1553⟩,⟨(R u20 Z2673 20),Z7224,(R u20 Z2673 20),(R u20 Z2673 20)⟩,(R (R Z4495 u36 36) u100 100)⟩,⟨⟨(R u80 Z803 80),Z5454,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1924,Z6168,Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z7850,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4852⟩,⟨⟨Z1049,(R (R (R Z5590 u36 36) u100 100) u109 109),Z1049,Z1049⟩,⟨Z2171,Z6576,Z2171,Z2171⟩,Z3385,(R (R Z4997 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5052 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5627 u109 109),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2224,Z6680,Z2224,Z2224⟩,Z3522⟩,⟨⟨(R u65 Z418 65),(R Z5285 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,(R Z5747 u117 117),Z1393,Z1393⟩,⟨Z2481,Z6895,Z2481,Z2481⟩,Z3803⟩,⟨⟨(R u80 Z583 80),Z5383,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u1 Z1672 1),Z5956,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2745 u61 61),Z7498,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4785⟩,⟨⟨Z859,(R Z5490 u117 117),Z859,Z859⟩,⟨(R Z1975 u118 118),Z6272,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z3058 121),Z4921⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5210 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1195 20),(R (R Z5656 u36 36) u100 100),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2254,Z6743,Z2254,Z2254⟩,Z3611⟩,⟨⟨Z469,Z5316,Z469,Z469⟩,⟨(R u28 (R u20 Z1412 20) 28),(R Z5779 u117 117),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R u114 Z2590 114),Z7005,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3840⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5418,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1743,Z6024,Z1743,Z1743⟩,⟨Z2888,Z7601,Z2888,Z2888⟩,(R Z4805 u109 109)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5525 u36 36) u100 100),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z2052 u36 36) u39 39),Z6408,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,(R u126 Z3198 126),Z4942⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5239 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1271 121),(R (R (R Z5680 u36 36) u100 100) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2291,Z6813,Z2291,Z2291⟩,Z3672⟩,⟨⟨Z489,Z5342,Z489,Z489⟩,⟨(R Z1497 u94 94),(R Z5812 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2648,Z7161,Z2648,Z2648⟩,Z3879⟩,⟨⟨(R u80 Z693 80),(R Z5439 u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u103 Z1808 103),Z6100,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u57 Z2940 57),Z7779,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4836⟩,⟨⟨(R u20 Z986 20),(R Z5563 u109 109),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u121 Z2125 121),Z6488,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3333,Z4974⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5260 u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1341,Z5712,Z1341,Z1341⟩,⟨(R u126 Z2394 126),Z6874,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3735⟩,⟨⟨(R Z543 u67 67),(R (R Z5361 u36 36) u100 100),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u63 Z1568 63),(R Z5864 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u114 Z2694 114),Z7262,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z4737⟩,⟨⟨(R u80 (R (R Z809 u72 72) u79 79) 80),Z5459,(R u80 (R (R Z809 u72 72) u79 79) 80),(R u80 (R (R Z809 u72 72) u79 79) 80)⟩,⟨Z1931,Z6188,Z1931,Z1931⟩,(R u62 (R u57 Z2966 57) 62),Z4859⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z5595 u36 36) u100 100),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R Z2183 u122 122),Z6596,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3412,(R Z5013 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5022,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1078,Z5603,Z1078,Z1078⟩,⟨Z2189,Z6632,Z2189,Z2189⟩,Z3427⟩,⟨⟨(R u7 Z337 7),Z5266,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,Z5718,Z1358,Z1358⟩,⟨(R u63 Z2407 63),Z6881,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3755⟩,⟨⟨(R u28 Z549 28),(R Z5369 u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z5890,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2722,Z7287,Z2722,Z2722⟩,Z4768⟩,⟨⟨(R u1 Z828 1),Z5468,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1952,Z6216,Z1952,Z1952⟩,(R u57 Z3021 57),Z4869⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5196 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),(R Z5634 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2238,Z6704,Z2238,Z2238⟩,Z3550⟩,⟨⟨(R u65 Z428 65),Z5293,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R u20 Z1399 20) 28),Z5758,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨(R u80 Z2495 80),Z6900,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3823⟩,⟨⟨Z599,(R Z5394 u109 109),Z599,Z599⟩,⟨(R u65 Z1692 65),Z5977,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2787 62),Z7553,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4790⟩,⟨⟨Z907,Z5511,Z907,Z907⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6292,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,(R u28 Z3091 28),Z4926⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5218 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R Z5665 u36 36) u100 100),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2271,Z6793,Z2271,Z2271⟩,Z3635⟩,⟨⟨Z478,(R (R Z5328 u36 36) u100 100),Z478,Z478⟩,⟨Z1450,Z5786,Z1450,Z1450⟩,⟨(R (R u114 Z2610 114) u122 122),Z7049,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3861⟩,⟨⟨Z657,(R Z5423 u109 109),Z657,Z657⟩,⟨(R u114 Z1757 114),Z6048,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2904 u64 64),Z7630,(R Z2904 u64 64),(R Z2904 u64 64)⟩,(R Z4818 u109 109)⟩,⟨⟨(R u20 Z973 20),(R Z5534 u109 109),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u103 Z2064 103),Z6436,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u63 Z3231 63),Z4949⟩⟩,⟨⟨⟨Z269,Z5245,Z269,Z269⟩,⟨(R u121 Z1280 121),(R (R Z5688 u36 36) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,Z6818,Z2310,Z2310⟩,Z3696⟩,⟨⟨Z503,(R Z5348 u117 117),Z503,Z503⟩,⟨(R u62 Z1510 62),(R (R Z5828 u109 109) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2661,Z7168,Z2661,Z2661⟩,Z3884⟩,⟨⟨(R u7 Z720 7),(R (R Z5445 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1888,Z6124,Z1888,Z1888⟩,⟨(R u121 Z2954 121),Z7837,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4842 u36 36) u100 100)⟩,⟨⟨Z1023,(R Z5577 u117 117),Z1023,Z1023⟩,⟨(R Z2159 u46 46),Z6516,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3353,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5037,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1098,(R Z5609 u109 109),Z1098,Z1098⟩,⟨Z2198,Z6652,Z2198,Z2198⟩,Z3446⟩,⟨⟨(R u7 Z344 7),(R Z5273 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,(R Z5729 u109 109),Z1384,Z1384⟩,⟨(R u103 Z2432 103),Z6887,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3760⟩,⟨⟨(R u28 Z562 28),(R Z5374 u109 109),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1607 28),Z5910,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2732,Z7367,Z2732,Z2732⟩,(R (R Z4772 u36 36) u100 100)⟩,⟨⟨(R u65 Z845 65),Z5474,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1959,Z6240,Z1959,Z1959⟩,(R u63 (R u57 Z3031 57) 63),(R Z4885 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5201,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),Z5645,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,Z6718,Z2242,Z2242⟩,Z3593⟩,⟨⟨Z452,Z5304,Z452,Z452⟩,⟨(R u28 (R u20 Z1405 20) 28),(R (R Z5764 u109 109) u117 117),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨(R u57 Z2518 57),Z6955,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3828⟩,⟨⟨Z615,Z5401,Z615,Z615⟩,⟨(R u65 Z1701 65),Z5996,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2827 63),Z7564,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4795 u117 117)⟩,⟨⟨(R Z911 u84 84),(R Z5517 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6368,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),Z5228,(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨Z1235,(R (R Z5670 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2278,Z6801,Z2278,Z2278⟩,Z3647⟩,⟨⟨Z482,Z5333,Z482,Z482⟩,⟨Z1461,(R Z5794 u109 109),Z1461,Z1461⟩,⟨Z2623,Z7141,Z2623,Z2623⟩,Z3868⟩,⟨⟨(R u80 Z679 80),Z5428,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6060,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R (R Z2926 u118 118) u128 128),Z7656,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,Z4828⟩,⟨⟨(R u28 (R u20 Z978 20) 28),Z5544,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u57 Z2086 57),Z6460,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3318,(R Z4962 u117 117)⟩⟩,⟨⟨⟨Z291,(R (R (R Z5250 u36 36) u100 100) u109 109),Z291,Z291⟩,⟨(R u28 Z1302 28),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6837,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3713⟩,⟨⟨Z518,(R (R Z5353 u36 36) u100 100),Z518,Z518⟩,⟨(R u62 Z1518 62),(R (R Z5833 u109 109) u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2665,Z7206,Z2665,Z2665⟩,Z4197⟩,⟨⟨(R u80 Z796 80),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1897 u39 39),Z6148,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u121 Z2958 121),Z7844,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4847 u36 36) u100 100)⟩,⟨⟨Z1044,(R (R Z5587 u36 36) u100 100),Z1044,Z1044⟩,⟨Z2164,Z6528,Z2164,Z2164⟩,Z3380,(R (R Z4993 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5048,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z5615,Z1114,Z1114⟩,⟨Z2214,Z6668,Z2214,Z2214⟩,Z3501⟩,⟨⟨(R u1 Z404 1),Z5278,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1390 u92 92),Z5736,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6892,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3787⟩,⟨⟨(R u80 Z577 80),Z5379,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1659,Z5934,Z1659,Z1659⟩,⟨(R Z2741 u61 61),Z7492,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z4781⟩,⟨⟨(R u65 Z853 65),(R Z5483 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1971 u118 118),Z6260,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 Z3046 121),(R Z4898 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5206,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1183 20),(R (R Z5653 u36 36) u100 100),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2248,Z6726,Z2248,Z2248⟩,Z3608⟩,⟨⟨Z461,Z5313,Z461,Z461⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z5770 u117 117),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u121 Z2547 121),Z6978,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3835⟩,⟨⟨Z624,(R Z5412 u117 117),Z624,Z624⟩,⟨Z1712,Z6012,Z1712,Z1712⟩,⟨(R u103 Z2857 103),Z7586,(R u103 Z2857 103),(R u103 Z2857 103)⟩,Z4800⟩,⟨⟨Z958,(R (R Z5522 u36 36) u100 100),Z958,Z958⟩,⟨Z2030,Z6392,Z2030,Z2030⟩,(R u62 Z3190 62),Z4939⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R (R Z5235 u36 36) u100 100),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R u121 Z1265 121),(R (R (R Z5676 u36 36) u100 100) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2287,Z6806,Z2287,Z2287⟩,Z3665⟩,⟨⟨Z486,Z5338,Z486,Z486⟩,⟨(R Z1472 u61 61),Z5800,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2635,Z7150,Z2635,Z2635⟩,Z3876⟩,⟨⟨Z685,(R Z5435 u109 109),Z685,Z685⟩,⟨(R u103 Z1802 103),Z6084,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u57 Z2935 57),Z7731,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4833⟩,⟨⟨(R u20 Z982 20),(R Z5559 u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u121 Z2117 121),Z6476,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3324,Z4970⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5255 u36 36) u100 100),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z5703 u36 36) u100 100) u117 117),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2390 126),Z6858,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3719⟩,⟨⟨Z535,(R (R Z5358 u36 36) u100 100),Z535,Z535⟩,⟨(R u63 Z1557 63),Z5845,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u20 Z2675 20),Z7258,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z4734⟩,⟨⟨(R u80 (R (R Z805 u72 72) u79 79) 80),Z5455,(R u80 (R (R Z805 u72 72) u79 79) 80),(R u80 (R (R Z805 u72 72) u79 79) 80)⟩,⟨Z1925,Z6172,Z1925,Z1925⟩,⟨(R u121 Z2962 121),Z7851,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4854⟩,⟨⟨Z1054,(R (R Z5591 u36 36) u100 100),Z1054,Z1054⟩,⟨Z2173,Z6580,Z2173,Z2173⟩,Z3386,(R (R (R Z4998 u36 36) u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5054,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5628 u109 109) u117 117),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2228,Z6684,Z2228,Z2228⟩,Z3524⟩,⟨⟨(R u65 Z421 65),(R Z5287 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1395 28),(R Z5748 u117 117),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u80 Z2484 80),Z6896,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3805⟩,⟨⟨(R u80 Z585 80),(R Z5386 u117 117),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u1 Z1674 1),Z5960,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2774 62),Z7499,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z4786⟩,⟨⟨Z864,(R Z5499 u117 117),Z864,Z864⟩,⟨(R Z1976 u118 118),Z6276,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z3059 121),Z4922⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5211,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1197,(R (R Z5658 u36 36) u100 100),Z1197,Z1197⟩,⟨Z2255,Z6744,Z2255,Z2255⟩,Z3613⟩,⟨⟨Z470,(R Z5319 u109 109),Z470,Z470⟩,⟨(R u28 Z1413 28),Z5780,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u114 Z2596 114),Z7006,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3854⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R Z5419 u36 36) u100 100),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u114 Z1744 114),Z6028,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2897,Z7602,Z2897,Z2897⟩,Z4806⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5527 u36 36) u100 100),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R (R Z2053 u36 36) u39 39),Z6416,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R Z4944 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5240,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5682 u36 36) u100 100) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2292 u100 100),Z6814,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3675⟩,⟨⟨Z490,Z5343,Z490,Z490⟩,⟨(R Z1498 u94 94),(R Z5818 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2649,Z7163,Z2649,Z2649⟩,Z3880⟩,⟨⟨Z696,Z5440,Z696,Z696⟩,⟨(R (R Z1815 u67 67) u100 100),Z6104,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u57 Z2941 57),Z7791,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4838 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z987 20) 28),(R Z5564 u109 109),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R Z2131 u109 109),Z6492,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3335,(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5261,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1342 28),(R Z5713 u117 117),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R Z2396 u109 109),Z6877,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3737⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5363,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u63 Z1569 63),Z5866,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2697,Z7266,Z2697,Z2697⟩,(R (R Z4739 u36 36) u100 100)⟩,⟨⟨(R u80 (R Z810 u72 72) 80),(R Z5460 u117 117),(R u80 (R Z810 u72 72) 80),(R u80 (R Z810 u72 72) 80)⟩,⟨Z1937,Z6192,Z1937,Z1937⟩,(R u62 (R u57 Z2971 57) 62),(R Z4860 u109 109)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z5596 u36 36) u100 100),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2185 u122 122),Z6600,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3415,Z5014⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28872 ok28872)
