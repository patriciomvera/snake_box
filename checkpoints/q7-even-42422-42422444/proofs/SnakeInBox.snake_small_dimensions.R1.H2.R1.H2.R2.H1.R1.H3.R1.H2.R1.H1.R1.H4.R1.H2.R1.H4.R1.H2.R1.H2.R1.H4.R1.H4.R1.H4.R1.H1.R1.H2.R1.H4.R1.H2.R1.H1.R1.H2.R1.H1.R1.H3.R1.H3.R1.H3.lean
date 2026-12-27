import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s26478 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981902375571374166) (lf 90117) (lf 90117)) (node (lf 88521223381137) (lf 9150539935839179931724) (lf 88521223381137) (lf 88521223381137)) (node (lf 14027432139) (lf 1071978770393186374) (lf 14027432139) (lf 14027432139)) (lf 1666395640378834994)) (node (node (lf 81000833945388945089052676) (lf 7822338305145354944536) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 999881588500840470) (lf 26941055131685) (lf 26941055131685)) (lf 14564368533) (lf 3522845)) (node (node (lf 46731190509587) (lf 8265096193911231774748) (lf 46731190509587) (lf 46731190509587)) (node (lf 516135) (lf 8191075021639542636556) (lf 516135) (lf 516135)) (lf 9150593986187843240088) (lf 3514795)) (node (node (lf 972861642219094152) (lf 9150611975841031946284) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11953940561512599404548) (lf 7969849206241004863510) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 6913024067) (lf 837753102634795032))) (node (node (node (lf 1335443) (lf 1117015860944044043) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 963886875604074580) (lf 11476983971) (lf 11476983971)) (lf 16040730831) (lf 2039929)) (node (node (lf 1187975) (lf 8486466127796380549144) (lf 1187975) (lf 1187975)) (node (lf 95119165653132) (lf 7305586267904576503816) (lf 95119165653132) (lf 95119165653132)) (lf 135804653084887) (lf 3424565)) (node (node (lf 117110136316053) (lf 9150611967044938924060) (lf 117110136316053) (lf 117110136316053)) (node (lf 11584834533905444192282) (lf 7010438369321756573716) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1843405) (lf 3441003)) (node (node (lf 33537319477275) (lf 8486421107193269551156) (lf 33537319477275) (lf 33537319477275)) (node (lf 12027736550504384708614) (lf 130851950886934) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13134604255219358924836) (lf 1116976279532273688))) (node (node (node (lf 11074117765) (lf 8412417942723020161048) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 8265123247394833252438) (lf 11611185285) (lf 11611185285)) (lf 15101206735) (lf 3195139)) (node (node (lf 2214731785) (lf 1116976278525526040) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 8191246156226359771144) (lf 12819226791) (lf 12819226791)) (lf 9076798002144061472918) (lf 3211591)) (node (node (lf 118208171532435) (lf 8486340038001930223660) (lf 118208171532435) (lf 118208171532435)) (node (lf 516155) (lf 7969759133148945661972) (lf 516155) (lf 516155)) (lf 123710025162911) (lf 3252619)) (node (node (lf 1302559) (lf 8265123228703135580212) (lf 1302559) (lf 1302559)) (node (lf 14564253833) (lf 8191102056431446442020) (lf 14564253833) (lf 14564253833)) (lf 135805726941351) (lf 1116987274648551468))) (node (node (node (lf 9739988966106397196292) (lf 7527082313574408159256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 1008926170412744794) (lf 96768164659336) (lf 96768164659336)) (lf 14698602707) (lf 3260685)) (node (node (lf 7674638256168252833928) (lf 8264952078723155656732) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170915) (lf 7010429357724455305228) (lf 12148170915) (lf 12148170915)) (lf 119311441764505) (lf 3408215)) (node (node (lf 5972893717) (lf 9150539918246993887276) (lf 5972893717) (lf 5972893717)) (node (lf 13356277955) (lf 7969714098252183502870) (lf 13356277955) (lf 13356277955)) (lf 12986944728738332016672) (lf 3359103)) (node (node (lf 12819095707) (lf 9150539925943575281722) (lf 12819095707) (lf 12819095707)) (node (lf 120410416439491) (lf 999890383721447462) (lf 120410416439491) (lf 120410416439491)) (lf 1630361895557480490) (lf 98965107064884)))) (node (node (node (node (lf 286731) (lf 1035945571099918422) (lf 286731) (lf 286731)) (node (lf 10805780625) (lf 9150548943038434689100) (lf 10805780625) (lf 10805780625)) (node (lf 13758931085) (lf 1071975472529342544) (lf 13758931085) (lf 13758931085)) (lf 1859795)) (node (node (lf 774704907479523460) (lf 918817893981454360) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 24741897609229) (lf 7231754255613330292744) (lf 24741897609229) (lf 24741897609229)) (lf 1761367) (lf 3260709)) (node (node (lf 46732801155093) (lf 8265105201110486532124) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228177943) (lf 7969759128750899150860) (lf 4228177943) (lf 4228177943)) (lf 1558297154224275530) (lf 3424613)) (node (node (lf 50031738724379) (lf 7527109350565335220276) (lf 50031738724379) (lf 50031738724379)) (node (lf 15369543875) (lf 7453367393773962166294) (lf 15369543875) (lf 15369543875)) (lf 15369789635) (lf 954846692946640920))) (node (node (node (lf 1089541) (lf 126450951569419) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 981901274113589332) (lf 15235113123) (lf 15235113123)) (lf 14966972615) (lf 2040054)) (node (node (lf 1302663) (lf 8412697165899917639704) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 675614717875765256) (lf 3288719399) (lf 3288719399)) (lf 135804250415255) (lf 3309881)) (node (node (lf 6641530511650192507012) (lf 7527082324569524437036) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 104466155454634) (lf 1071939184618553364) (lf 104466155454634) (lf 104466155454634)) (lf 1679517) (lf 3285391)) (node (node (lf 10477894764999764770828) (lf 8043735278220454035508) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14430036163) (lf 999883786651680794) (lf 14430036163) (lf 14430036163)) (lf 125909249589412) (lf 918820090991050763))) (node (node (node (lf 13221798021) (lf 6641602569237720039448) (lf 13221798021) (lf 13221798021)) (node (lf 15369281669) (lf 9150566962934502342742) (lf 15369281669) (lf 15369281669)) (lf 1008921229322190992) (lf 3326211)) (node (node (lf 5436088337) (lf 7895981168451274506268) (lf 5436088337) (lf 5436088337)) (node (lf 1369121227842879504) (lf 972852293282758664) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 66526426882133) (lf 3342663)) (node (node (lf 963857191877664902) (lf 7896125292435443646508) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12819325087) (lf 7969786154746709934100) (lf 12819325087) (lf 12819325087)) (lf 1008928926708973726) (lf 3449251)) (node (node (lf 6375612447) (lf 9150566944242804670516) (lf 6375612447) (lf 6375612447)) (node (lf 14564335753) (lf 1071978768111484964) (lf 14564335753) (lf 14564335753)) (lf 1071983720075411622) (lf 954862086109429812))) (node (node (node (lf 1122437) (lf 8264952076524132401176) (lf 1122437) (lf 1122437)) (node (lf 11812520072) (lf 9150621008329054142554) (lf 11812520072) (lf 11812520072)) (lf 14698569875) (lf 3260687)) (node (node (lf 1812127763) (lf 9150395794262824747036) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 7674512144379207122956) (lf 1482805) (lf 1482805)) (lf 16711885015) (lf 3359067)) (node (node (lf 5972893705) (lf 963864885371519020) (lf 5972893705) (lf 5972893705)) (node (lf 13624729795) (lf 7231871356900223533078) (lf 13624729795) (lf 13624729795)) (lf 123710025179297) (lf 3473791)) (node (node (lf 14966841503) (lf 8412724206189379584058) (lf 14966841503) (lf 14966841503)) (node (lf 119860459299010) (lf 1071961176327831594) (lf 119860459299010) (lf 119860459299010)) (lf 16040706222) (lf 1116991671687872523)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117012562409111559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8264866511433774596240) (lf 9150611993433217990732) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5436465223) (lf 1071978771601145944) (lf 5436465223) (lf 5436465223)) (lf 991349)) (node (node (lf 918828892453707908) (lf 8265096191712208519192) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11068316686594672508964) (lf 5903624711100845686792) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 52232641470535) (lf 3195179)) (node (node (lf 99516071190675) (lf 8412697168098940895260) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120606745) (lf 1071971069919363084) (lf 8120606745) (lf 8120606745)) (lf 122610245066907) (lf 3408231)) (node (node (lf 102814874558611) (lf 8486340042399976734772) (lf 102814874558611) (lf 102814874558611)) (node (lf 13758931077) (lf 8191246163922941165590) (lf 13758931077) (lf 13758931077)) (lf 1035953273856082082) (lf 963853888912556043))) (node (node (node (lf 4630585349) (lf 136347495776267) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927599370608674) (lf 1008922871877861460) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 53331750412365) (lf 25502318652)) (node (node (lf 1695903) (lf 8486511163792654336024) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 8191075019440519381000) (lf 4228243495) (lf 4228243495)) (lf 135804653068487) (lf 3506491)) (node (node (lf 7822230220957683957892) (lf 8264952087519248678956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094124085) (lf 8191075026037589147668) (lf 4094124085) (lf 4094124085)) (lf 6510338135) (lf 3457393)) (node (node (lf 10478020867438799912972) (lf 954862084163272756) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 15503909063) (lf 7969876233336327274528) (lf 15503909063) (lf 15503909063)) (lf 56631493189671) (lf 1116978478555529244))) (node (node (node (lf 319495) (lf 7895981166252251250712) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 9150593984532266614870) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5704933443) (lf 3211529)) (node (node (lf 11879456909) (lf 8486276978811053899804) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 130851011362824) (lf 11879686289) (lf 11879686289)) (lf 66526426882073) (lf 3342673)) (node (node (lf 18143619768329) (lf 8486421102795223040044) (lf 18143619768329) (lf 18143619768329)) (node (lf 1556656) (lf 936830093333495828) (lf 1556656) (lf 1556656)) (lf 1843297) (lf 3219847)) (node (node (lf 4228112407) (lf 9150593965840568942644) (lf 4228112407) (lf 4228112407)) (node (lf 118760544960648) (lf 855775195645329446) (lf 118760544960648) (lf 118760544960648)) (lf 66527500755045) (lf 981883683873701940))) (node (node (node (lf 221195) (lf 9150395792063801491480) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 9150612004428334268512) (lf 58827831877675) (lf 58827831877675)) (lf 46734814781461) (lf 3227927)) (node (node (lf 14161191059) (lf 8486340029205837201436) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 1071938084570038284) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 136904298930389) (lf 3490139)) (node (node (lf 119307280507029) (lf 981879283881033772) (lf 119307280507029) (lf 119307280507029)) (node (lf 15235375299) (lf 8191102048734865047574) (lf 15235375299) (lf 15235375299)) (lf 123709622460577) (lf 136348502523915)) (node (node (lf 53328528777233) (lf 9150611983537613340730) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535388921869) (lf 972874283515314224) (lf 44535388921869) (lf 44535388921869)) (lf 24696914000) (lf 1117004866834595916)))) (node (node (node (node (lf 1597573) (lf 1035951068658057312) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 8043744303011894837332) (lf 11208532131) (lf 11208532131)) (lf 6375989319) (lf 16712130791)) (node (node (lf 385055) (lf 9150539907251877609496) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 5903633718300100444168) (lf 97318390243469) (lf 97318390243469)) (lf 12617969311018801217558) (lf 3178801)) (node (node (lf 99516339658901) (lf 8486511165991677591580) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638576050203) (lf 130851279798284) (lf 34638576050203) (lf 34638576050203)) (lf 1794261) (lf 3211625)) (node (node (lf 981871590655615122) (lf 7896125296833490157620) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8412670172895966150788) (lf 972859989864153110) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 57731139018789) (lf 1008889885857349643))) (node (node (node (lf 4630814725) (lf 7822122132363240767512) (lf 4630814725) (lf 4630814725)) (node (lf 15369281699) (lf 9150611997831264501844) (lf 15369281699) (lf 15369281699)) (lf 53331750395921) (lf 25636356158)) (node (node (lf 1140957193) (lf 1026904285038542872) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 1071947979906400264) (lf 16040468655) (lf 16040468655)) (lf 9076798002144061571270) (lf 3547567)) (node (node (lf 5838659603) (lf 9150395803058917769260) (lf 5838659603) (lf 5838659603)) (node (lf 4094074909) (lf 7674584206371291693076) (lf 4094074909) (lf 4094074909)) (lf 6376054863) (lf 3391859)) (node (node (lf 10537361557) (lf 8412679166894570913844) (lf 10537361557) (lf 10537361557)) (node (lf 14564253893) (lf 1071971071261540384) (lf 14564253893) (lf 14564253893)) (lf 1612345298024710182) (lf 918828891043889196))) (node (node (node (lf 1368199) (lf 8486276976612030644248) (lf 1368199) (lf 1368199)) (node (lf 11879637157) (lf 9150621006130030886998) (lf 11879637157) (lf 11879637157)) (lf 14430150867) (lf 3326217)) (node (node (lf 14026940553) (lf 7527082315773431414812) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 6051198665889813790732) (lf 3959857203) (lf 3959857203)) (lf 66526963769369) (lf 3473749)) (node (node (lf 48929945346057) (lf 8043735273822407524396) (lf 48929945346057) (lf 48929945346057)) (node (lf 4765294659) (lf 6272586621870053474326) (lf 4765294659) (lf 4765294659)) (lf 53332287299617) (lf 3441021)) (node (node (lf 10805829783) (lf 1035926877456089140) (lf 10805829783) (lf 10805829783)) (node (lf 58829174317131) (lf 891803992664358950) (lf 58829174317131) (lf 58829174317131)) (lf 58830516477995) (lf 1026919677798285319))) (node (node (node (lf 42334217707533) (lf 8412553050711841521688) (lf 42334217707533) (lf 42334217707533)) (node (lf 95669055742114) (lf 9150621013826612281444) (lf 95669055742114) (lf 95669055742114)) (lf 102762974708232082422267924) (lf 3244315)) (node (node (lf 12013756563) (lf 918820093004709916) (lf 12013756563) (lf 12013756563)) (node (lf 99517749035156) (lf 7674521151578461880332) (lf 99517749035156) (lf 99517749035156)) (lf 16711950553) (lf 3408225)) (node (node (lf 119307817394325) (lf 1008900881645305900) (lf 119307817394325) (lf 119307817394325)) (node (lf 55531042086981) (lf 7969759134248457289750) (lf 55531042086981) (lf 55531042086981)) (lf 7181475939) (lf 810731499300257799)) (node (node (lf 88521357631641) (lf 8043735291414593568844) (lf 88521357631641) (lf 88521357631641)) (node (lf 1495239061920104460) (lf 8191291225207982391364) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 958563) (lf 1035944471588290644))))) (node (node (node (node (node (lf 155653) (lf 1008923973335646294) (lf 155653) (lf 155653)) (node (lf 10805813401) (lf 8043744298613848326220) (lf 10805813401) (lf 10805813401)) (node (lf 112713566560397) (lf 130855172112454) (lf 112713566560397) (lf 112713566560397)) (lf 2023651)) (node (node (lf 81000834017446539126980612) (lf 7896125281440327368728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350187) (lf 130852622082080) (lf 33538393350187) (lf 33538393350187)) (lf 119311307415701) (lf 3244321)) (node (node (lf 46732801122323) (lf 8412670146501176623132) (lf 46732801122323) (lf 46732801122323)) (node (lf 516119) (lf 7969732107153134878732) (lf 516119) (lf 516119)) (lf 1794139) (lf 3539297)) (node (node (lf 972865490711134344) (lf 1035922479409578028) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11953940565911115702276) (lf 8191210135125922136086) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 6913024035) (lf 837753097467133963))) (node (node (node (lf 1597587) (lf 1035953267681312868) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 9150548947436481200212) (lf 12013854883) (lf 12013854883)) (lf 13893198023) (lf 8121032793)) (node (node (lf 1302673) (lf 963853890255241240) (lf 1302673) (lf 1302673)) (node (lf 96768634421388) (lf 7674521149379438624776) (lf 96768634421388) (lf 96768634421388)) (lf 122610110881943) (lf 3473717)) (node (node (lf 99516339626117) (lf 9150620974244193681436) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015911276715) (lf 7674521155976508391444) (lf 105015911276715) (lf 105015911276715)) (lf 1843357) (lf 3457387)) (node (node (lf 33537051025429) (lf 918833287144243252) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027736550504854511622) (lf 8191120065332397817882) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 15369781444) (lf 774704900767711239))) (node (node (node (lf 13221601413) (lf 8486204919017992585240) (lf 13221601413) (lf 13221601413)) (node (lf 15369347237) (lf 8412697199984778100822) (lf 15369347237) (lf 15369347237)) (lf 15101206733) (lf 3252619)) (node (node (lf 3288473609) (lf 6641602571436743295004) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 1071965572092706824) (lf 16040452263) (lf 16040452263)) (lf 9076798001593970114710) (lf 3227975)) (node (node (lf 711652314142883974) (lf 837764095804915756) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 516143) (lf 7231916391796985692180) (lf 516143) (lf 516143)) (lf 122610245099727) (lf 3375481)) (node (node (lf 2214846491) (lf 8412697181293080428596) (lf 2214846491) (lf 2214846491)) (node (lf 14564335813) (lf 7969759141945038684196) (lf 14564335813) (lf 14564335813)) (lf 131407143297191) (lf 837768490630152203))) (node (node (node (lf 1188959098322862084) (lf 7822230218754297856024) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11812520100) (lf 9150593986731289870426) (lf 11812520100) (lf 11812520100)) (lf 14430134467) (lf 3162383)) (node (node (lf 1204243) (lf 8412526031313100505116) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 7231790286609372577804) (lf 12148170899) (lf 12148170899)) (lf 15101272279) (lf 3424599)) (node (node (lf 2214797321) (lf 8043744281021662281772) (lf 2214797321) (lf 2214797321)) (node (lf 13624713411) (lf 8191075027137100775446) (lf 13624713411) (lf 13624713411)) (lf 1585320401054597152) (lf 3383707)) (node (node (lf 14966579355) (lf 8412679170193105797178) (lf 14966579355) (lf 14966579355)) (node (lf 981897982156300482) (lf 1071978768245702694) (lf 981897982156300482) (lf 981897982156300482)) (lf 16040902862) (lf 98963160465419)))) (node (node (node (node (lf 548875) (lf 1117010364392734806) (lf 548875) (lf 548875)) (node (lf 123705863905425) (lf 9150566957436944203852) (lf 123705863905425) (lf 123705863905425)) (node (lf 936861435992506508) (lf 999913473465630800) (lf 936861435992506508) (lf 936861435992506508)) (lf 1859763)) (node (node (lf 918820095555379332) (lf 9150503878454858579992) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33538393350181) (lf 7453115184498247565320) (lf 33538393350181) (lf 33538393350181)) (lf 52232775721031) (lf 3162407)) (node (node (lf 46732801187861) (lf 8412679153700431380508) (lf 46732801187861) (lf 46732801187861)) (node (lf 434201) (lf 7969786150348663422988) (lf 434201) (lf 434201)) (lf 1558297154224275482) (lf 3457381)) (node (node (lf 85231410240267290920763402) (lf 7822257255745224917044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377182403) (lf 7674728322658879438870) (lf 125908377182403) (lf 125908377182403)) (lf 15369789603) (lf 954846689523597323))) (node (node (node (lf 872488965) (lf 1117019159478976519) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 9150566961834990714964) (lf 1351717) (lf 1351717)) (lf 16040714439) (lf 16712122584)) (node (node (lf 1433735) (lf 981868288764755992) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 6125039683181291503624) (lf 4228259887) (lf 4228259887)) (lf 122609976631495) (lf 3359035)) (node (node (lf 7822122132367603810436) (lf 7822230229749414133804) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 104466155454618) (lf 6493974571253223391252) (lf 104466155454618) (lf 104466155454618)) (lf 1826911) (lf 3375473)) (node (node (lf 10478020867438799962132) (lf 8265096207105371308084) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15503777987) (lf 1071978767440396314) (lf 15503777987) (lf 15503777987)) (lf 15369535652) (lf 1008892087498440732))) (node (node (node (lf 1105927) (lf 6862963498122637312024) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 8412724221582542372950) (lf 125906229502117) (lf 125906229502117)) (lf 1728595) (lf 3482023)) (node (node (lf 5436219409) (lf 8043555121041219354652) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 1071975467697504264) (lf 11879702701) (lf 11879702701)) (lf 48934106603545) (lf 3375437)) (node (node (lf 963857191810515078) (lf 8043699245025388494892) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015844126878) (lf 891794097059708948) (lf 105015844126878) (lf 105015844126878)) (lf 1008928926708908190) (lf 3473785)) (node (node (lf 2080595991) (lf 8412724202890844700724) (lf 2080595991) (lf 2080595991)) (node (lf 118761216065732) (lf 130852890411044) (lf 118761216065732) (lf 118761216065732)) (lf 1108012517094375590) (lf 954862082686615563))) (node (node (node (lf 1187977) (lf 8412526029114077249560) (lf 1187977) (lf 1187977)) (node (lf 11812503688) (lf 1117012562409242714) (lf 11812503688) (lf 11812503688)) (lf 1744981) (lf 3293455)) (node (node (lf 10134659219) (lf 7822257242551085383708) (lf 10134659219) (lf 10134659219)) (node (lf 4094074917) (lf 7969660049559096819724) (lf 4094074917) (lf 4094074917)) (lf 14564384921) (lf 3391835)) (node (node (lf 84628054144109948558278664) (lf 9150548925446248644652) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 14161600707) (lf 7305658333195195957270) (lf 14161600707) (lf 14161600707)) (lf 123710025113761) (lf 3506559)) (node (node (lf 8191210140627843104918) (lf 8486511182484352008250) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119860593516738) (lf 972870984980430890) (lf 119860593516738) (lf 119860593516738)) (lf 131407076245678) (lf 1035930175722176523)))) (node (node (node (node (lf 1106053) (lf 1117012563415990362) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 1035940071595622476) (lf 2617548835) (lf 2617548835)) (node (lf 6376005711) (lf 130856380072024) (lf 6376005711) (lf 6376005711)) (lf 958565)) (node (node (lf 139271) (lf 8412670144302153367576) (lf 139271) (lf 139271)) (node (lf 11068316684945203691532) (lf 7674512142180183867400) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 47834326425623) (lf 3391789)) (node (node (lf 117108257235091) (lf 8486484144393913319452) (lf 117108257235091) (lf 117108257235091)) (node (lf 171531867422744) (lf 972854492306014220) (lf 171531867422744) (lf 171531867422744)) (lf 122610245001371) (lf 3424615)) (node (node (lf 120409073885339) (lf 837768493851426868) (lf 120409073885339) (lf 120409073885339)) (node (lf 15369674949) (lf 1071965573032230934) (lf 15369674949) (lf 15369674949)) (lf 1876069) (lf 981868290710913048))) (node (node (node (lf 1409392645) (lf 6346382606463792283672) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 9150593983432754987092) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5436465229) (lf 3129438)) (node (node (lf 1695919) (lf 1008889886529028120) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 720650714149552136) (lf 11879702699) (lf 11879702699)) (lf 122609976533143) (lf 3522875)) (node (node (lf 7822230220957885309060) (lf 8412526040109193527340) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094124077) (lf 720657311219318804) (lf 4094124077) (lf 4094124077)) (lf 6510338127) (lf 3482023)) (node (node (lf 88521223397525) (lf 9150539922645040398388) (lf 88521223397525) (lf 88521223397525)) (node (lf 127008023044291) (lf 8191237162221244547104) (lf 127008023044291) (lf 127008023044291)) (lf 1612345848116297798) (lf 1116978477548142603))) (node (node (node (lf 581639) (lf 8043555118842196099096) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 8486529212276024311894) (lf 15503515811) (lf 15503515811)) (lf 5704933395) (lf 3227913)) (node (node (lf 14026940557) (lf 774704904928591900) (lf 14026940557) (lf 14026940557)) (node (lf 1450129) (lf 5534689831825006821388) (lf 1450129) (lf 1450129)) (lf 66526963769429) (lf 3375445)) (node (node (lf 2214797335) (lf 918828889097732140) (lf 2214797335) (lf 2214797335)) (node (lf 1556640) (lf 8191327227616722354196) (lf 1556640) (lf 1556640)) (lf 53332690018385) (lf 3375485)) (node (node (lf 6375596055) (lf 8486529193584326639668) (lf 6375596055) (lf 6375596055)) (node (lf 118761216065672) (lf 1071961176059396134) (lf 118761216065672) (lf 118761216065672)) (lf 8121032807) (lf 1008905279020367879))) (node (node (node (lf 352267) (lf 7822257240352062128152) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 1035951066711900256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 48933972254741) (lf 3277079)) (node (node (lf 10403111059) (lf 837755299711893532) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 5903633720499123699724) (lf 99517816152213) (lf 99517816152213)) (lf 16711885013) (lf 3277151)) (node (node (lf 88520954929289) (lf 9150566939844758159404) (lf 88520954929289) (lf 88520954929289)) (node (lf 8338874188302428700867) (lf 747680008495218710) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1013431976446263456) (lf 702645113813434392)) (node (node (lf 10625473221738958618640) (lf 9150620990736868098106) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 42336231399437) (lf 1071975470381858864) (lf 42336231399437) (lf 42336231399437)) (lf 24696913968) (lf 963886877550231636)))) (node (node (node (node (lf 1204359) (lf 1035951066443415563) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 8265105231896812109908) (lf 11476967587) (lf 11476967587)) (lf 14027448523) (lf 16712130775)) (node (node (lf 647199) (lf 8043744270026546003992) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 6124994647185017716744) (lf 792728653582860428) (lf 792728653582860428)) (lf 119311441748167) (lf 3211569)) (node (node (lf 117108525703317) (lf 1008892085552283676) (lf 117108525703317) (lf 117108525703317)) (node (lf 32439015923739) (lf 5903633724897170210836) (lf 32439015923739) (lf 32439015923739)) (lf 1794253) (lf 3228009)) (node (node (lf 981886983818403986) (lf 8043699249423435006004) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1630279) (lf 1071975468637028374) (lf 1630279) (lf 1630279)) (lf 13134604255219359170628) (lf 1026904286984699928))) (node (node (node (lf 9463472261) (lf 7895909108658213191704) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565667) (lf 1035944469642133588) (lf 125905692565667) (lf 125905692565667)) (lf 5436448785) (lf 25636356158)) (node (node (lf 2214731789) (lf 9150611964845915668504) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 7453367386077380771848) (lf 11745452199) (lf 11745452199)) (lf 8191327264458147414166) (lf 3178821)) (node (node (lf 84023517438318590189256710) (lf 7822257251347178405932) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094009373) (lf 7231889370199221420052) (lf 4094009373) (lf 4094009373)) (lf 105784551419033653416149022) (lf 3424627)) (node (node (lf 88521223348365) (lf 8486466143189543338036) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277897) (lf 972865487422292000) (lf 13356277897) (lf 13356277897)) (lf 131407143526599) (lf 1008900883591462956))) (node (node (node (lf 1630343) (lf 774702705905336344) (lf 1630343) (lf 1630343)) (node (lf 11208532105) (lf 1117010363385987158) (lf 11208532105) (lf 11208532105)) (lf 14698586323) (lf 3178765)) (node (node (lf 11879587985) (lf 7822230220953321111580) (lf 11879587985) (lf 11879587985)) (node (lf 483379) (lf 6124985642184786214924) (lf 483379) (lf 483379)) (lf 12691900403601495457816) (lf 3490133)) (node (node (lf 5972893719) (lf 8265096202707324796972) (lf 5972893719) (lf 5972893719)) (node (lf 5033730115) (lf 6125039690877872898070) (lf 5033730115) (lf 5033730115)) (lf 1585320401457315920) (lf 3473789)) (node (node (lf 12819112095) (lf 9150620987438333214772) (lf 12819112095) (lf 12819112095)) (node (lf 58829979623499) (lf 8191327237512327004198) (lf 58829979623499) (lf 58829979623499)) (lf 199018786078794) (lf 1026919677798285323))) (node (node (node (lf 24740957888517) (lf 8486340027006813945880) (lf 24740957888517) (lf 24740957888517)) (node (lf 102266125508770) (lf 1117018059967381604) (lf 102266125508770) (lf 102266125508770)) (lf 12544308434414017740820) (lf 3277083)) (node (node (lf 14161240211) (lf 9150503880653881835548) (lf 14161240211) (lf 14161240211)) (node (lf 12148048020) (lf 7969669056758351577100) (lf 12148048020) (lf 12148048020)) (lf 15101272217) (lf 3440993)) (node (node (lf 720660063086346376) (lf 9150593961442522431532) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 46734412128261) (lf 7674638250666331865110) (lf 46734412128261) (lf 46734412128261)) (lf 6778806339) (lf 810731504870522904)) (node (node (lf 10805829789) (lf 8265096220299510841420) (lf 10805829789) (lf 10805829789)) (node (lf 1495237412451287052) (lf 8191327254005001420868) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 811091) (lf 1035944469373550603))))) (node (node (node (node (node (lf 286725) (lf 1008923970718318603) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 8265105227498765598796) (lf 10805813393) (lf 10805813393)) (node (lf 14027432133) (lf 999910174930747466) (lf 14027432133) (lf 14027432133)) (lf 2023635)) (node (node (lf 112711552868493) (lf 8043699234030272217112) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 15972868200) (lf 26941055131661) (lf 26941055131661)) (lf 14295802005) (lf 3277089)) (node (node (lf 29139004497941) (lf 954848890023739420) (lf 29139004497941) (lf 29139004497941)) (node (lf 319511) (lf 738667311682322444) (lf 319511) (lf 319511)) (lf 52232909905995) (lf 3375461)) (node (node (lf 972865490711117960) (lf 9150620983040286703660) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 13758931139) (lf 855766399552307222) (lf 13758931139) (lf 13758931139)) (lf 7181459491) (lf 918817895927611416))) (node (node (node (lf 1597603) (lf 1035953265466703883) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 8265123246295321624660) (lf 15235080355) (lf 15235080355)) (lf 14966972619) (lf 1693419988130267224)) (node (node (lf 1433745) (lf 9150548914451132366872) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 7969669054559328321544) (lf 1433647) (lf 1433647)) (lf 135804250415303) (lf 3522869)) (node (node (lf 117110136348821) (lf 1116978477548781596) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911276699) (lf 7969669061156398088212) (lf 105015911276699) (lf 105015911276699)) (lf 1745101) (lf 3506539)) (node (node (lf 33537051025421) (lf 9150503893848021368884) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217821735768159698950) (lf 882790196339834906) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15369781412) (lf 774704900767711243))) (node (node (node (lf 11074183301) (lf 702645111867277336) (lf 11074183301) (lf 11074183301)) (node (lf 12148056197) (lf 8486484176279750525014) (lf 12148056197) (lf 12148056197)) (lf 14027432081) (lf 3260675)) (node (node (lf 5435957257) (lf 6862963500321660567580) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 7674755336560062316552) (lf 16040583343) (lf 16040583343)) (lf 1777753) (lf 3260743)) (node (node (lf 7895918115861830975622) (lf 9150422824656682041388) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516127) (lf 7453277320681902964756) (lf 516127) (lf 516127)) (lf 122610245099679) (lf 3408249)) (node (node (lf 2214846487) (lf 8486484157588052852788) (lf 2214846487) (lf 2214846487)) (node (lf 14027366537) (lf 7969786163542802956324) (lf 14027366537) (lf 14027366537)) (lf 1108016365720846534) (lf 918833285130780679))) (node (node (node (lf 1188963496369373188) (lf 7896017195049270280216) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 96768164659336) (lf 8486529214475047567450) (lf 96768164659336) (lf 96768164659336)) (lf 14430134419) (lf 3211535)) (node (node (lf 1543675923) (lf 8486313007608072929308) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 7305577262904345001996) (lf 12550824099) (lf 12550824099)) (lf 136904298930391) (lf 3490135)) (node (node (lf 48930482233353) (lf 8265105209906579554348) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161584323) (lf 720658410730946582) (lf 14161584323) (lf 14161584323)) (lf 15101321377) (lf 3408255)) (node (node (lf 12819095703) (lf 9150548933142830039098) (lf 12819095703) (lf 12819095703)) (node (lf 113263389532354) (lf 130853024628774) (lf 113263389532354) (lf 113263389532354)) (lf 16040902830) (lf 1116991671687872519)))) (node (node (node (node (lf 548883) (lf 1008926169741606923) (lf 548883) (lf 548883)) (node (lf 15100813465) (lf 9150593979034708475980) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 130855843201104) (lf 1695823) (lf 1695823)) (lf 1728691)) (node (node (lf 918828891648401540) (lf 7896161310237346398232) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055082509) (lf 7674476113383164837896) (lf 26941055082509) (lf 26941055082509)) (lf 52232775720983) (lf 3309863)) (node (node (lf 46732801122309) (lf 963856089278496796) (lf 46732801122309) (lf 46732801122309)) (node (lf 991285) (lf 1071953477733056524) (lf 991285) (lf 991285)) (lf 1558297154224209946) (lf 3506533)) (node (node (lf 85232590957989897410068490) (lf 8264979113515059462196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295867589) (lf 7969876227838769135638) (lf 14295867589) (lf 14295867589)) (lf 15504007363) (lf 963853888912556039))) (node (node (node (lf 1409359877) (lf 1117019160485757030) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 8412724220483030745172) (lf 55528894341157) (lf 55528894341157)) (lf 16040845519) (lf 2040024)) (node (node (lf 1695879) (lf 9150566928849641881624) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 7231844327605877866504) (lf 3154468903) (lf 3154468903)) (lf 122609976631447) (lf 3391803)) (node (node (lf 7822230220957885309074) (lf 7896017206044386557996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 104466155389082) (lf 7674566191972782178324) (lf 104466155389082) (lf 104466155389082)) (lf 53332690034775) (lf 3408241)) (node (node (lf 10478020867438799962124) (lf 8412670159695316156468) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14430101703) (lf 747685506053357600) (lf 14430101703) (lf 14430101703)) (lf 1892455) (lf 1035913683047514123))) (node (node (node (lf 73735) (lf 7527046284777389129752) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 8486511197877514797142) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5839167571) (lf 3514795)) (node (node (lf 9731940489) (lf 8264916049926136627228) (lf 9731940489) (lf 9731940489)) (node (lf 1450159) (lf 999873891047030792) (lf 1450159) (lf 1450159)) (lf 66526963769431) (lf 3457357)) (node (node (lf 1253401) (lf 8265060173910305767468) (lf 1253401) (lf 1253401)) (node (lf 12819243169) (lf 7969930269934786052116) (lf 12819243169) (lf 12819243169)) (lf 1008928926440472734) (lf 3506553)) (node (node (lf 4228112411) (lf 8486511179185817124916) (lf 4228112411) (lf 4228112411)) (node (lf 972891882010476680) (lf 7969849215037097885734) (lf 972891882010476680) (lf 972891882010476680)) (lf 1108016365720617126) (lf 963869285364187188))) (node (node (node (lf 1253513) (lf 8486313005409049673752) (lf 1253513) (lf 1253513)) (node (lf 1400875) (lf 8486529217773582450784) (lf 1400875) (lf 1400875)) (lf 48933972369477) (lf 3326223)) (node (node (lf 10403094675) (lf 8264979100320919928860) (lf 10403094675) (lf 10403094675)) (node (lf 4094074901) (lf 8191020978444014092300) (lf 4094074901) (lf 4094074901)) (lf 136903762043033) (lf 3440987)) (node (node (lf 88520954929301) (lf 8265123224305089069100) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235342531) (lf 7674593214670058078230) (lf 15235342531) (lf 15235342531)) (lf 15101272225) (lf 3539327)) (node (node (lf 1318945) (lf 9150593969139103825978) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 1071978768514138154) (lf 1679437) (lf 1679437)) (lf 131407076245678) (lf 1116994971229945914)))) (node (node (node (node (lf 1204357) (lf 1117012562409111563) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 9150621000632472748108) (lf 2885984291) (lf 2885984291)) (node (lf 5302214727) (lf 130856782725214) (lf 5302214727) (lf 5302214727)) (lf 958549)) (node (node (lf 385041) (lf 8486457120597125791768) (lf 385041) (lf 385041)) (node (lf 11068316686594672459788) (lf 7969660047360073564168) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 52232641372183) (lf 3457325)) (node (node (lf 99516339626131) (lf 9150566931048665137180) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 1071975467965939724) (lf 1531963) (lf 1531963)) (lf 999919527894007962) (lf 3457383)) (node (node (lf 120409073868947) (lf 9150422829054728552500) (lf 120409073868947) (lf 120409073868947)) (node (lf 14295801989) (lf 7674755344256643710998) (lf 14295801989) (lf 14295801989)) (lf 57731139264581) (lf 981868287690473483))) (node (node (node (lf 2483134469) (lf 6641530511643681980440) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 8486529211176512684116) (lf 11611185315) (lf 11611185315)) (lf 6510223439) (lf 3129406)) (node (node (lf 927837191354318982) (lf 9150593950447406153752) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702695) (lf 7010510420318724866056) (lf 11879702695) (lf 11879702695)) (lf 135804653068439) (lf 3277117)) (node (node (lf 1237015) (lf 8486313016404165951532) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 7231862348601457147924) (lf 4094124061) (lf 4094124061)) (lf 6510338079) (lf 3506545)) (node (node (lf 88521223397517) (lf 8043744285419708792884) (lf 88521223397517) (lf 88521223397517)) (node (lf 8486466157489704943750) (lf 882793494874718240) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1612345848116297766) (lf 810742494416699399))) (node (node (node (lf 1122439) (lf 8264916047727113371672) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 1026938369899003990) (lf 15503581351) (lf 15503581351)) (lf 6107619411) (lf 3260681)) (node (node (lf 10805715081) (lf 9150359765465805717532) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 5682263784414951669772) (lf 1466419) (lf 1466419)) (lf 53332287332377) (lf 3391829)) (node (node (lf 48930482233367) (lf 9150503889449974857772) (lf 48930482233367) (lf 48930482233367)) (node (lf 12752126112) (lf 1071978767037743124) (lf 12752126112) (lf 12752126112)) (lf 53332690018337) (lf 3391869)) (node (node (lf 6375858207) (lf 1026919678201331764) (lf 6375858207) (lf 6375858207)) (node (lf 118761216049288) (lf 7969885243834116915238) (lf 118761216049288) (lf 118761216049288)) (lf 8121032805) (lf 1008905281637974068))) (node (node (node (lf 614411) (lf 7896044216647034552344) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 9150621011627589025888) (lf 102815948431523) (lf 102815948431523)) (lf 12544308436063486623812) (lf 3522841)) (node (node (lf 12013723795) (lf 9150422815860589019164) (lf 12013723795) (lf 12013723795)) (node (lf 12148162724) (lf 7231799293808627335180) (lf 12148162724) (lf 12148162724)) (lf 14564368537) (lf 3318163)) (node (node (lf 119307817394327) (lf 8412724198492798189612) (lf 119307817394327) (lf 119307817394327)) (node (lf 1613893) (lf 1071947980845924374) (lf 1613893) (lf 1613893)) (lf 1859683) (lf 702645106632753163)) (node (node (lf 10625756950164884619280) (lf 1116994970223198266) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535388872717) (lf 1071978769856315454) (lf 44535388872717) (lf 44535388872717)) (lf 24696717360) (lf 1008922873824018516)))) (node (node (node (node (lf 1335431) (lf 123154362876000) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 8412679184486756958292) (lf 12013838499) (lf 12013838499)) (lf 14027448519) (lf 16577781975)) (node (node (lf 647215) (lf 8265105198911463276568) (lf 647215) (lf 647215)) (node (lf 96768634470564) (lf 7010438362724686807048) (lf 96768634470564) (lf 96768634470564)) (lf 119311441748119) (lf 3244337)) (node (node (lf 99516071190661) (lf 9150593952646429409308) (lf 99516071190661) (lf 99516071190661)) (node (lf 11584834534455804051498) (lf 6124994653782087483412) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1794205) (lf 3359083)) (node (node (lf 1286173) (lf 8265060178308352278580) (lf 1286173) (lf 1286173)) (node (lf 12027664488512300269574) (lf 999881587628425238) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13134604255219359170596) (lf 1035911486239457304))) (node (node (node (lf 10000343173) (lf 8043483061248158040088) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436579) (lf 9150621005030519259220) (lf 125906229436579) (lf 125906229436579)) (lf 12396644407632502292496) (lf 3162371)) (node (node (lf 3288473613) (lf 1035911484293300248) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 7674728314962298044424) (lf 12819226795) (lf 12819226795)) (lf 9076798002144061571222) (lf 3195205)) (node (node (lf 118207768879251) (lf 8264979109117012951084) (lf 118207768879251) (lf 118207768879251)) (node (lf 11658617006051033448476) (lf 7453250299084138692628) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 123710025195735) (lf 3473779)) (node (node (lf 10805813397) (lf 963869283418030132) (lf 10805813397) (lf 10805813397)) (node (lf 14564335815) (lf 999887085186564128) (lf 14564335815) (lf 14564335815)) (lf 131407143526567) (lf 1026915279751708683))) (node (node (node (lf 1122313) (lf 9150359763266782461976) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 8412724223781565628506) (lf 11879637129) (lf 11879637129)) (lf 14295916739) (lf 3195149)) (node (node (lf 14027071633) (lf 7896017197248293535772) (lf 14027071633) (lf 14027071633)) (node (lf 417827) (lf 6272559594774731063308) (lf 417827) (lf 417827)) (lf 14564384981) (lf 3539285)) (node (node (lf 2214797333) (lf 8412670155297269645356) (lf 2214797333) (lf 2214797333)) (node (lf 5033746499) (lf 7231844335302459260950) (lf 5033746499) (lf 5033746499)) (lf 1585320401457315872) (lf 3506557)) (node (node (lf 14966595743) (lf 1116991671688314932) (lf 14966595743) (lf 14966595743)) (node (lf 113813212455107) (lf 972868785957175334) (lf 113813212455107) (lf 113813212455107)) (lf 199018786078762) (lf 1035926877187244043))) (node (node (node (lf 42334217805837) (lf 837753100688637976) (lf 42334217805837) (lf 42334217805837)) (node (lf 102266259726498) (lf 1117019159479009382) (lf 102266259726498) (lf 102266259726498)) (lf 12544308436063486509076) (lf 3440925)) (node (node (lf 7748434236364146507923) (lf 7896161312436369653788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516147) (lf 675616916899020812) (lf 516147) (lf 516147)) (lf 136904298930329) (lf 3473761)) (node (node (lf 7969714099905612644488) (lf 8486529189186280128556) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 55531042021381) (lf 7969786155846221561878) (lf 55531042021381) (lf 55531042021381)) (lf 6778806307) (lf 810731499300257803)) (node (node (lf 10805829785) (lf 8412670172889455689804) (lf 10805829785) (lf 10805829785)) (node (lf 1495239061920055308) (lf 130855037894724) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 811059) (lf 1117009264881107028))))) (node (node (node (node (node (lf 548869) (lf 1026938371845161046) (lf 548869) (lf 548869)) (node (lf 15100813469) (lf 963882477557563468) (lf 15100813469) (lf 15100813469)) (node (lf 114912724033677) (lf 130855440547914) (lf 114912724033677) (lf 114912724033677)) (lf 2023603)) (node (node (lf 112711552966797) (lf 8265060162915189489688) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538124898341) (lf 5460866824533992112136) (lf 33538124898341) (lf 33538124898341)) (lf 972894631594852500) (lf 3195173)) (node (node (lf 46731190542357) (lf 9150539909450900865052) (lf 46731190542357) (lf 46731190542357)) (node (lf 3422871575) (lf 7231871351402665394188) (lf 3422871575) (lf 3422871575)) (lf 52232909840411) (lf 3391845)) (node (node (lf 1269787) (lf 1116987273641803820) (lf 1269787) (lf 1269787)) (node (lf 14295802051) (lf 1071961174985654294) (lf 14295802051) (lf 14295802051)) (lf 15504023779) (lf 918817891967762443))) (node (node (node (lf 873787397950718084) (lf 1117018060974129252) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013887651) (lf 8412697198885266473044) (lf 12013887651) (lf 12013887651)) (lf 16040714443) (lf 16712122584)) (node (node (lf 1695889) (lf 8265123213309972791320) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 8191029983444245594120) (lf 3288719403) (lf 3288719403)) (lf 119311441649815) (lf 3277113)) (node (node (lf 117110136283269) (lf 6862999537914772619308) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911211163) (lf 675621314945531924) (lf 105015911211163) (lf 105015911211163)) (lf 1745053) (lf 3539307)) (node (node (lf 33537319477269) (lf 7896161325630509187124) (lf 33537319477269) (lf 33537319477269)) (node (lf 13893165251) (lf 972862188887408666) (lf 13893165251) (lf 13893165251)) (lf 125909249589412) (lf 918820090991050759))) (node (node (node (lf 13221666949) (lf 9150287705672744402968) (lf 13221666949) (lf 13221666949)) (node (lf 15369412773) (lf 981902373625217110) (lf 15369412773) (lf 15369412773)) (lf 15101206673) (lf 3318163)) (node (node (lf 3288604689) (lf 7822194192156302082076) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 8191327221019652587528) (lf 1450033) (lf 1450033)) (lf 53332287348821) (lf 3293511)) (node (node (lf 963853893275631750) (lf 7822338316140471222316) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819325103) (lf 7674638249566820237332) (lf 12819325103) (lf 12819325103)) (lf 1008928926708973774) (lf 3424633)) (node (node (lf 4228128799) (lf 981883681927544884) (lf 4228128799) (lf 4228128799)) (node (lf 14564237449) (lf 972867686445547556) (lf 14564237449) (lf 14564237449)) (lf 1108016365720846502) (lf 918833285130780683))) (node (node (node (lf 1188963496839159814) (lf 8043591147639215128600) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11141415048) (lf 9150612001129799385178) (lf 11141415048) (lf 11141415048)) (lf 14698569923) (lf 3244303)) (node (node (lf 1812111379) (lf 810733701947621404) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 7453151215494289850380) (lf 12550824083) (lf 12550824083)) (lf 123709622509721) (lf 3227993)) (node (node (lf 5972959257) (lf 8412679162496524402732) (lf 5972959257) (lf 5972959257)) (node (lf 15235326147) (lf 8191093041535610290198) (lf 15235326147) (lf 15235326147)) (lf 123710025179345) (lf 3441023)) (node (node (lf 14966579351) (lf 9150566947541339553850) (lf 14966579351) (lf 14966579351)) (node (lf 119860593524939) (lf 7969786166841337839658) (lf 119860593524939) (lf 119860593524939)) (lf 131407076245678) (lf 1116991672695062580)))) (node (node (node (node (lf 548899) (lf 1035947767908483083) (lf 548899) (lf 548899)) (node (lf 15100813457) (lf 8486529206778466173004) (lf 15100813457) (lf 15100813457)) (node (lf 5436465227) (lf 999917871512141912) (lf 5436465227) (lf 5436465227)) (lf 135255098540210)) (node (node (lf 918828892453732493) (lf 8043735262827291246616) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 33538393350157) (lf 5534689829625983565832) (lf 33538393350157) (lf 33538393350157)) (lf 48934106488855) (lf 3326247)) (node (node (lf 86321931657363) (lf 9150548916650155622428) (lf 86321931657363) (lf 86321931657363)) (node (lf 991257) (lf 882782499758440460) (lf 991257) (lf 991257)) (lf 1558295504352788506) (lf 3359079)) (node (node (lf 102815008792731) (lf 8412553066105004310580) (lf 102815008792731) (lf 102815008792731)) (node (lf 15369609413) (lf 7969885235038023893014) (lf 15369609413) (lf 15369609413)) (lf 15504007331) (lf 963853892201398296))) (node (node (node (lf 2483101701) (lf 1117019159478976523) (lf 2483101701) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 8486511196778003169364) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1712209) (lf 958525)) (node (node (lf 1433759) (lf 8412724187497681911832) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 7969714090555602108424) (lf 4228243499) (lf 4228243499)) (lf 118211661586583) (lf 3473723)) (node (node (lf 7822230218758660702340) (lf 8043591158634331406380) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 102816283967642) (lf 7969714097152671875092) (lf 102816283967642) (lf 102816283967642)) (lf 6510338139) (lf 3441009)) (node (node (lf 10478020865789331144716) (lf 8486457135990288580660) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15503843527) (lf 7674728328156437577760) (lf 15503843527) (lf 15503843527)) (lf 57731273252903) (lf 1116978477548142599))) (node (node (node (lf 188423) (lf 7822194189957278826520) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 1008923971389489238) (lf 1368103) (lf 1368103)) (lf 6107603027) (lf 3178761)) (node (node (lf 10805715085) (lf 8412490002516081475612) (lf 10805715085) (lf 10805715085)) (node (lf 1450157) (lf 1071978766232436744) (lf 1450157) (lf 1450157)) (lf 53332287348761) (lf 3490125)) (node (node (lf 1677910037) (lf 8412634126500250615852) (lf 1677910037) (lf 1677910037)) (node (lf 12752126112) (lf 8191291198819703324692) (lf 12752126112) (lf 12752126112)) (lf 1004422578034032798) (lf 3187075)) (node (node (lf 6375596059) (lf 1008905279691817012) (lf 6375596059) (lf 6375596059)) (node (lf 114362498449544) (lf 8191210143922015158310) (lf 114362498449544) (lf 114362498449544)) (lf 7047274597) (lf 963869282075574283))) (node (node (node (lf 106507) (lf 810731502924365848) (lf 106507) (lf 106507)) (node (lf 58826892337187) (lf 1026943867457142880) (lf 58826892337187) (lf 58826892337187)) (lf 48933972369429) (lf 3162391)) (node (node (lf 12013707411) (lf 8412553052910864777244) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 666609717644263436) (lf 33538661720085) (lf 33538661720085)) (lf 15101272277) (lf 3473755)) (node (node (lf 84122774184073) (lf 8412697176895033917484) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161633475) (lf 7969741119849947774998) (lf 14161633475) (lf 14161633475)) (lf 15101206689) (lf 126452897726475)) (node (node (lf 53328528777241) (lf 8486529196882861523002) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535388921925) (lf 130853293064234) (lf 44535388921925) (lf 44535388921925)) (lf 7047094321) (lf 1035940071326973963)))) (node (node (node (node (lf 1335429) (lf 1026943869403299936) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 1117004865827848268) (lf 2886000675) (lf 2886000675)) (lf 6375989323) (lf 958517)) (node (node (lf 647185) (lf 954846691000483864) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 666607518621007880) (lf 97318390292645) (lf 97318390292645)) (lf 12617996333166656897046) (lf 3522861)) (node (node (lf 117110136283283) (lf 8412724189696705167388) (lf 117110136283283) (lf 117110136283283)) (node (lf 33539064422427) (lf 999876090070286348) (lf 33539064422427) (lf 33539064422427)) (lf 1843419) (lf 3178857)) (node (node (lf 837756402579759250) (lf 7822338320538517733428) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 15369543813) (lf 8191327228716233981974) (lf 15369543813) (lf 15369543813)) (lf 55531981545509) (lf 1008889888475185176))) (node (node (node (lf 4630683653) (lf 6862891440528599253016) (lf 4630683653) (lf 4630683653)) (node (lf 12148056227) (lf 1026937270387376212) (lf 12148056227) (lf 12148056227)) (lf 6510223437) (lf 25636356158)) (node (node (lf 1187857) (lf 8486529178191163850776) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8191102041038283653128) (lf 12819243183) (lf 12819243183)) (lf 135804116066455) (lf 3350935)) (node (node (lf 5838675991) (lf 810742498040643628) (lf 5838675991) (lf 5838675991)) (node (lf 4094074925) (lf 7453223277486374420500) (lf 4094074925) (lf 4094074925)) (lf 6376087639) (lf 3359091)) (node (node (lf 86322065875085) (lf 8265105214304626065460) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027382981) (lf 936836690403262496) (lf 14027382981) (lf 14027382981)) (lf 1612345848116068390) (lf 810742494416699403))) (node (node (node (lf 1237127) (lf 8412490000317058220056) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 9150611998930776129622) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5839151123) (lf 3293449)) (node (node (lf 11879456905) (lf 6862999529118679597084) (lf 11879456905) (lf 11879456905)) (node (lf 434227) (lf 5903624713299868942348) (lf 434227) (lf 434227)) (lf 66526426865689) (lf 3424597)) (node (node (lf 1677910025) (lf 7896161321232462676012) (lf 1677910025) (lf 1677910025)) (node (lf 1441952) (lf 130851816669204) (lf 1441952) (lf 1441952)) (lf 53332689952801) (lf 3416479)) (node (node (lf 10805829787) (lf 9150611980239078457396) (lf 10805829787) (lf 10805829787)) (node (lf 1663051) (lf 8191246172719034187814) (lf 1663051) (lf 1663051)) (lf 1621361843598311524) (lf 1008905279020367883))) (node (node (node (lf 1155085) (lf 8264979098121896673304) (lf 1155085) (lf 1155085)) (node (lf 837765199746654370) (lf 1117015860944126048) (lf 837765199746654370) (lf 837765199746654370)) (lf 12544308436063486623764) (lf 3195163)) (node (node (lf 14161207443) (lf 8412634117704157593628) (lf 14161207443) (lf 14161207443)) (node (lf 12148162708) (lf 7453160222693544607756) (lf 12148162708) (lf 12148162708)) (lf 136903762026649) (lf 3375457)) (node (node (lf 88520954912905) (lf 8486511174787770613804) (lf 88520954912905) (lf 88520954912905)) (node (lf 46734412128323) (lf 7674611229068567592982) (lf 46734412128323) (lf 46734412128323)) (lf 6913040483) (lf 774702707851493400)) (node (node (lf 10625756950164750401552) (lf 7896161338824648720460) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1495239061920104516) (lf 130854635241534) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 202317119488048) (lf 1026937272333533268)))) (node (node (node (node (lf 1597575) (lf 1117015861950873696) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 8486466160781729382484) (lf 15235063971) (lf 15235063971)) (lf 14966989007) (lf 136356019618006)) (node (node (lf 81605370723245044590002182) (lf 8412679151501408124952) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768634470540) (lf 7231799291609604079624) (lf 96768634470540) (lf 96768634470540)) (lf 122610110881991) (lf 3260721)) (node (node (lf 117108257235077) (lf 8486529180390187106332) (lf 117108257235077) (lf 117108257235077)) (node (lf 11584834534455804051482) (lf 6493929535256949604372) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1843413) (lf 3391851)) (node (node (lf 18143888236557) (lf 8412634130898297126964) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736546106338197510) (lf 1071978767171960854) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13134604253569890156580) (lf 1035911484024225803))) (node (node (node (lf 10000375941) (lf 8264843990133075312664) (lf 10000375941) (lf 10000375941)) (node (lf 12148121765) (lf 1117009263874359380) (lf 12148121765) (lf 12148121765)) (lf 14027448525) (lf 3187075)) (node (node (lf 5435957261) (lf 9150620972045170425880) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 882780300735184904) (lf 16040452267) (lf 16040452267)) (lf 9076770979996205891734) (lf 3162439)) (node (node (lf 118208171548823) (lf 8412553061706957799468) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564735) (lf 7674611227969055965204) (lf 1564735) (lf 1564735)) (lf 123710025162959) (lf 3506547)) (node (node (lf 720662262378037388) (lf 9150548929844295155764) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14027382921) (lf 130852621975584) (lf 14027382921) (lf 14027382921)) (lf 135805726941383) (lf 1035922479140667403))) (node (node (node (lf 9739988966106397196292) (lf 6862999526919656341528) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 8486511200076538052698) (lf 11879620745) (lf 11879620745)) (lf 14295916691) (lf 3244301)) (node (node (lf 14027202705) (lf 8043591149838238384156) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 6493920523659648335884) (lf 12550840499) (lf 12550840499)) (lf 136903762043093) (lf 3359063)) (node (node (lf 1677893641) (lf 954857686116761644) (lf 1677893641) (lf 1677893641)) (node (lf 6644359235) (lf 7305631311597431685142) (lf 6644359235) (lf 6644359235)) (lf 1585320401457250336) (lf 3539325)) (node (node (lf 10671579287) (lf 9150503897146556252218) (lf 10671579287) (lf 10671579287)) (node (lf 120410282221763) (lf 1071975469710770214) (lf 120410282221763) (lf 120410282221763)) (lf 199018785882154) (lf 98963160465415))) (node (node (node (lf 80999653353768227677749252) (lf 9150422813661565763608) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 666609718516678668) (lf 1417261) (lf 1417261)) (lf 117112149942421) (lf 3490077)) (node (node (lf 1220629) (lf 8043735265026314502172) (lf 1220629) (lf 1220629)) (node (lf 417831) (lf 693631315408535564) (lf 417831) (lf 417831)) (lf 16711884953) (lf 3490145)) (node (node (lf 972865490711134356) (lf 1026915280154820652) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11953868503918561476612) (lf 1071953478404145174) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 7181492323) (lf 837753097467133959)) (node (node (lf 15100813471) (lf 954875278302806092) (lf 15100813471) (lf 15100813471)) (node (lf 114912724082885) (lf 8191327255104513048646) (lf 114912724082885) (lf 114912724082885)) (lf 679987) (lf 1117009263874179083))))))
set_option maxRecDepth 524288 in
private def p26478 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbc630b82f088f3185423c447d8c2a11f223dc61508f511de30a847688eb185423a45a18c2616822cdc6130b351676309859c8e371d2439d47138e921c4a371c7490dc51c263a487088e031d5c3a946938eae1a4a373c7410e351ae63a086e68cc71d3c331463d8e9e18f2359c6b90d651a9635c86a48d2f1ae434b46818d721a0233ac6b90ce91bfe38086fe8de31c0437846e58e021b9236dc7010db51b3e38086ce8cff1c0433f47158e661c8a387c7330e291b3639986cc8e171ccc38546498ec6192237ac7630e391b463b1870e8d6f1adc36846a98dea1aa219ec72906791bce39486f28d4f1ca435346858e521a12320c7510c811af63a886bc8d0f1d4434346318ebe18c23aac75d0c611d4e3aa86308e7f1d4c318473d8eb618c239bc7590c61180639f86008d6b1cf430046498e6e180219ec6b50679004632480108c8b191400846418c82004231ec63d0021017e060804d00bd18ae30d862a984f0164613425780b2095a0a1c0570285052e02b814a828f015c0a3414580ae051260dc059183532e61628cda80bf336402f416d83b2015c0b68cb89a930a4c35186958e661a526a3c0cf011614841084d458c36189a6a1c2ab0d37031c16446918d361a42033c0c300cd0ed602d83b49a8314c44b14d3f80460e6269ec1d9016919a61d884be813f19a404f4d3b83b20d4a69cc0df083a02d269bc0df0cb7107c05a40838cb6020a69ac0d7016934ce21580b48293015c0a44d3181660d2a697c04d198534b635f864e9a5719dc3604d2994c214c45234d2781be349615980b49a47010c0454cc9813e332409d4d2180b20ad405a4d1f8082024268ec42d058617a268dc2bf0bd1346615b834a9a2f111405a4643818610543214cd1881e01346684d15884217a2689c4270bd1344616285e89a1f0afc13e4061809a001c030466d8cda027a686c55103e9342e02681510275190e02686428cc7198c04f4d09809a019a683c491186519ae33582508e731d5c39c86009a0b02c405785e89a0301346804d038ca61a72656ccad00cd3406017805e99ff01340304cfd809a00c40304cfb856e3392338c6710cf132f6008809f197a1902364c6b70d91196e32d809e8ccb199404f4cd999b207ca32fc6530cbd33e622a852d0a1509ce039827299ef1d94356c7570d591b0e06882990d8533d611082bb04f933ce0f6835299e318c43a287570ea933be1d884c28c9b193436d4ced8eca1bae3ab86ea8e8f1d243a34ceb867e0d4a674c6e50e021daa36ac7570da9339e298863699cb07841a54ce384b20d42670c2db063d32ae655835699bf0b6c1a0831e9957033c6554cdd885a17a266dc4210169191e066864699b31a0c329c7410ca51aae3b186aa99af02c41a54c338c0218c4619873699a718dc3b0c63118661d82663cc210e0932d63008cb50e091b0e02080888d1b081c1ab468b80a2334a32dc6630e9e196a323c03b011118fe345868d0c7e191c32786c7198d199e333809e8c87027c33186670c7e190c32786c3198f331c0314cd58e821b0a669c21704a133461ae839e999f0d7424a83a4999b0af413e465d80fe0b2432e869b8ea21a6a665c41b016919c63a08670999319c43a08666998f001c1cf4cab837632aa337c74f0cdd3316027802f01820544661c05f195b027c656864e8cf71ca433d4cc185820d2a65fc74f0d1519de3a886768d7f1d3c35f4cbd8ea2199265dc34b056e0d5a65cc0eb028532de337874f0c9d32d63b187369967191c3464cb18eca1c7e3ab871e8cd71a3404f86470cd532be164809f0d3232b63a78662995700fc0444ca98146329e052834a8e6317cc325c64b0e61329631a8c2398461892651c24705e932863b286348c57137c3154c9f844608943074c9d89e6189a104c20919370b4c1ab464d8c9a1d32623c1ef0ab9157e318855f188e1d5264cc4eb097d325e10f8026992b157430a844d0df61b5c23b4c938232324616f82f6991f156c646c6d5188f1d5c37c46a18c62311c3504c8b889a31d2644c61b09d2189a39dc73b0c011b5e3a486d6990f03741ab4c858c3218a2358c6f10e021ac2641c6d30dd31d8c3744c818a16180437687490e7531fe36986df8ec61b7a63ec32b065a0b9413c4c7b8e921a8263cc0210046164263bc229057e09e263ac4cf18e704dc24b4c71857a09da637c2bb04f131b631985f118d71d843b1872a98d318942ad8c678e8e1d2437d4c65843a086c1974c6386560cbc10d8c61857a09e262ec51f18b9317e2908c5d8422076c1a844c186d2130262dc42306d20faa62cc16d18af03ac0944a0f941e173c2ea8a14941f28442e98a0e98ab028c053854a98a7029c05882108ce71ca43394c5185be0bd2627c1dd0a95313605680269897184c2d08c498c621c24623c7490eb1087e10e821f0c1d311630d8546988710b405a4c418a5e157a61fc0d503b205cc1084c3d81d604aa61dc4f90c59159615c85ea8983108c1f144bb8982181425d454983ba159410845478a9202c42a34c39883e152a61bc3db0a1230d631886e918671d8c3a94c31844209da617c3db0bbd30b63a287078eae1c1a615c6310d2a1ccc3ad4c2987b6143a613c5c31835309622084470169308e3a18c218ec61d8260fc0fb0331307622e845f004d306e11082bb04ad30662968c1788aa1422312c6110c49) (q (ReplayFast.packedGroup 6 0x8a61388cc4844f089c114860e9bd7183c114832e9bd3153405184489bcf15a42a64bfb81be11225d9c2b103aa199a08ec11d05f52ec65d885530ab22eca5d8cbfb0aae2ec26f2c0db1bc7076c05a4de181b6077405a4ddf85660a5c10d82769ba7015c6e94ddd8af2167a6edcc1b04c937662f98dd78c961d2a6afcd5f07390566575815915a53756676850a9ba7016c25d4dd181ba033c5744dcf882235941d14dcd808a04ba6e5c5c304ad372637f87549b8f0af405a40e981ca03a456a4cc9809e3322348c049004d09ce15382c90d2209ca6e2c1df01e6052a6d9c5dd1b4b0cfc13683289b3f03440464be984e22fa26c0c1bd06a535d61f7855a99e714c46cd86d2992b13fc316482f8a621c9c407881b867e33ca407c4c719291fee1818b6e8fd715dc2ce47dd889a131c23b47ad8b6a1b443824727889a1c9a3cfc55d0dfe1daa393c4c719ce11dc36b876682ff13fc0bf44fd847e0bd2278c11905ed08f609082f6826703b40cb412d8266005409641a980de01c440787ad1b021c9c38a86810ed208f419c83350fba1fac16f82f701fe06a40f68dbb06a508f66c08725047a360439286f109fa35d440d423d8cfe01bc40787ad00e206b40d7823d105e13c46d2881a89fb19fc03886f100ea36cc6c48d9f0ff513c640787ad047a20bc27884fd0ff6041c3cf4dc1871e168a6d9c80f0f5a01c403781af01fe042c6d987dd0c0e0bda6d2c1ef1b81203e4078da49b87168c1ba8474901f01d4038851d101e362437787151b01370627f879e9b7f0b1c6dec3511b770cfc31a4db9832636de16f8db598c631426d9c23d0c4e20ba6d8c7090e4136be39e864b0bed361e30185a49883182c2d448298db61d52412c52f0ab908f64148c41104a35bc39087090dea15e411e86111b0e1674115873f05d60bec3ee4d879882361a6d6c6d50e0e166c2fd84749b57113436a84749b0301d40398d809b530b7c17c4da78e7e1bd42ef4d978726363622c8486988308f46208d7f848e0bea3f7c06d03091efe39e87150bc108f66c6880f047a206c07f8d971afe1efc6d387ad06720cd43ee87eb0a42147c6ba87ef0ff61bb422786d708f60de4412824b18a1369e11e8da58a46206a6cbcd8d101e03fc308807100ea01bc39f87550dd219fc28781af1b2e1fea6bfc33b066e35fc3d64d8d847a145c40d4d818bbe20a23b7c33f0e07081c1a9423d81fe1c0c3fd84d300ea01cc6c687030ff6134c07f8d91101e1894187879f1b0211f41ba8da50baa209411e811d188108f611e8111188108f63b780270b16169c11e851d026136961ba851b0fde0de44128da18b12168a6c0c6d90d9a1c0c3fd84d31b0203fc6c8880f00ea01bc1fc851b0fdd366637c855a8e071c0c6cc87ad03de1e7c0908c41861a1f72381cd8101fe01c40378da10d021c0c6208d9e9b470e4c2d14da18352365e6cc87ac9b0336043fd8d971b3f14644074d9d8dee366e61086329b33049408d87dd06221e7a6cbc07100ea14bc286c50d1b2b1bc43b586329b1314bc2864d858a6218ca6c0c0ff00ea01cc2698d811b0a1be26c0cd891b01364e03683d49b2301c403a850f089e1bb46c7c6d708ed362607f8d889b1b36143a24d898aae134c6c48d8b8eca18ca6c4c07500e6361636a871f08ee17ec2f088289b03134c2ae852f101e360407f861100e201bc6c281af0a3a1eb26c3c5d51049361634086309b0336043d6833506760ce43f587bf0fba360e11f8c509b0314bc28e880e9aff1f7408c830f0f3d35f62c58589004d35ee37a873e9af301d403985de9aef042c0d74d7580e201d428b851f101e143c3fd4cf199e218926b9c2df065135c610d82789adf01d40398cb29adb18943a387209ad70b3c1a84ce5886e0fe2659c5790bc11db6359876d0c690c8616d83410641143e227850e8d8f0af41938ce4801301443638cd51966199c00482509ad30d746b3c39f1acb34b4031465b83ba037432d4d638186018a6b0c031073e357e6968cfe9abb00ec04545118a22307a6adc0a7014a17a26acc4fb0ae5128e0a1814b094606122dfc0ed03ae06cc0cb45bb804603bc07883b50b7616fc30745918b22183a1b5c36d06d6183a6abc02f00c9017e0e1805e9aab113c2844d5388520ed26a8c6a105e1197e02b81e50169020667f865f0101353e0f381429a7b015c69e4d4d817200ac67f41f3869202d203fc1f300fd352e15b81e91a6d310e0f48c429a8f04ac09980ef05e934e61ac839c9a17193c6844cd981d6052a65cc1e500ae32e202fc02b033e017a662ccc50639333e2168c5c98870b146214cc58d561cfa62fc3ed0701317616285ea8ec70084126475f822a08dc013475d862a0d2a3adc41d07691d661628d328eaf31242cf4661804203d417b824c83e7198434281f28ea70374108436586ce0d9430747518eaa197637f855a817b02f401a828d0cb91d3e01f81bb1a8d1d260a68d0880cf0134033465d80de1972041c06f010519ae028866a8c8701d4321463f80a618fa3a0c1c51989105e20b8cce8e7714a462f47338a4e3172394c05b1a711c8e0e28d0a80c701340314065809a01922cfc6130b3d062e038818a831b01c40c643a180a60e821cfc053073d01fe037807e873b014c1ce43a580a60e921d1c0530745094602882508277013c09d408180de020238ec43707ed) (ReplayFast.packedGroup 6 0x8ac1ba85a89db317542f94c35986a29aa76bce4713913b5619f8187065537fe2bb85cf1bfd30d661a8ec49da7061c19f871b05aa0caa768c1ef16653b3e39685f09d9b0b3c12182a29d97391c4d54ec98a5a395a763c52f0a622862762c44f1c793b0e01382e71d8311943074c83889e143c64184749d7f14dc5264b2f94ee14bc535447388e62cba747ce8f030527ae61889ea9d6f3adc7554ebd99ce26f275dc7151d731da431a4eb78e361c8275ac6110c2a26ca759c38f0b513ac6198833911d93abe1868a769d5b13143134d6d8ba635b2706c2430b5536c66d8859c97f31d143124baf859e0a8a5a6c4cd11192cbe5978b4d0aae2d4a596c6150672042c7064473898a2cb42a98559176211cc5984b2d965a2fe42aa8bae9ceb134c26389be969f1d1c3124b2d88e62d3c2aa8b2c9cab134c26a88708947079c251475f848a1d7a330c0eb0cc119c62e7867080c303140304bb380a22eca6f4c41f1bd1373e0628dce8b7710ac2dd4de7839e39526f2c2b71bc9144e0ee8de6882f014c20b41e383c6144a6e5c51f1ce933060f28cc09863173c3f546978586372a288c1e30a210aee15d8c3085270cdc14986970c2e18c2755c57f0bc13aa6306832e9d4f10dc2ad4ea58baa308a751c61706621cf26bdc5df0c2e35ea750cc2b05253a7e0848e049d3b0b1c1ab4e9b8a5618ca74cc6130e7d3a5e27584ba9d2b182c2e54e9385be0caa748c35907413a3e0a48cd9030918fe069808e800b001431f4e8d885a07a42a54e8b808a04c24f7c5d50ba627ba744c3791bb91266264844d09313a1e19c833b12712a5658d8aa5029e2a52742cb1b02b62a3e0b08a8e94271fac2ce8579142516862d08e330be535760668d5c9d07163c0134c23984618ca740c4d3198939fe197834a98df08846374513884a144c2a547ad8b8a18740a545e58432095a2f1c5e301661792338c5770f5a1faa0c6c671031939f654a8157164939ee26584cf09a228ca3f9ce7b0fea13343f94e7b89a613244014e79889e11d273bc6f90ac537266e4856280ff02ec03f4e7580ae016c25d80ad015239ce28c854a9cdf074c735c49502752b1602d80590c3a172a546cdd70be102060a880c101011a2e156868a87e705540e281f4833f2b141f98a8c8103067c0404d678b0e1692600c6090c0612fa2e6c5770b3517262e686030b9102060158080800b003c0028d668f031e0473786290c3239ac60084ff0f3939961ba83ce9cc300c467f83810d7a194263fc05700aa3982560c12504211e067378781085e016c02a84e909e60f3c1ba8e6f098a015c31486191cd62b047328e7318fe16bc0ab8b9c98ff1fe4404844d026e31fa739c05700aa2e461828aa69583016c02b80551582055c5c84e6f8f0210bc7374e71889a11d2737c05b00aa0f4a6b0c3591ac139a605680a900b6015c2a68e690a9539b602d805708b212fa735c0ad0152186c2a64ac780b6015c02a8ac7154e123c56047818f0218b2734c461097d399e0ad8a989cc32c6c730815d1cc7054c5474e6180ae2c6c02a8a919532053c5484b1b82c6057c0ab8b1a8f031e0405480ad09d2153427984c500ae01546008e6310321fe44048e23089a07b47304e6580b2015c02a8ab702ae2dc2600c0ad0156016c02c85ad0bd62f8e5f18c010b5e30523c0c4ff0f01398e05680ab00b6016430c85e90b992f5e02d805900ae2e441828bd68f03131405680a90f2e18a4303861b0f1e15343c0833f0f2718dc32ec65d0ed51e063cb80a90142016402b8b8306821e041958353030e07b4108856103261be43c986eb19f139862b08e599cb231d263fc49718fe11d272fc24b1883310417a4e5d80b6016472dc5870b95396636f86f69caf113472b8c7f18e9395e08487dc80c319543628061073918fe31f82509cab141c0c641b5819e06d4044437188c60dc43074e53808e0e6424183d29ca31cf438a85da9c9f1c54377417d80ae0154106817c99030b6c0c48c808eb70f443ad83d49c9b15e42cd4e4b83b6371a723c52f1c8e17ec2ed8e49996218ca723c52f1b2a38f2238c5fb08e2167a722c33b1c81390e2c385a29c8301f471fc73d0d9a0ff271ec52f0a1138ee2bf85da9c73021c14f4e3787120e5c0134d3f802a34fa021c043012138d61a882c70be538ce384872e9c6313dc3134e2f86761c02716c06d04d538ae36986df092d2f4e1068352970f2e1c1828bd29c53041c7024e278afe30ca712c615179f0b6c70d4b8b8aee184c6194af597162be41f78af497170fc41f98b8a97072e0c1828bce997b0d7465e4e23826e2d8c0b18aa69c4337242ae4d4589f2189a272c4e51a89387e10683569c3b308431a4be986822fa270dc341045138661bc859a8c03180436d84749c2f1b7c63a4e1580da13ac1d883d09c2701b40c14e11866a062431886b319bd1a8e38586a29c1f18743344e0d8c621a040d74e0b8af21672704c4d51c0f113c23b4e05889a132c23b4e038e7a380632585f08d5f1c5435747318e621cf26ffc73d0e16166a6fec7150bb935a620a8d689bf735ec2ee4229866608a2354c20d0fdd195e35486569bf305b41a94df788ee1b4c3748df58a5e142a6f9c20306a5193632684769be31c6c3b34def859e0d5a6f6c2c70be9363e6c7873699e320a423a4cc58c2233c2276c61b09da189a650c7011941))) (q (ReplayFast.packedGroup 6 0x134c21b855b1f2a1be44ec83d98daa161c6e1437b8a4e26ac22789cf133a0f6c7df837b1fbe114419f8f4907b227347468eb688a3273c1968c7d065631bc15f82d50c0e171c75589cc87b3273c7a489cd1d5213ac7e7437b939e061c0c781911f721bbc3788d950e2a1dac2958e3b0c6a177c4e6833f04da18741d883778652183425c826f898613ac0a1410d82123822081c61d1db501e6294830d0bc2282c30b8973066e1cdc63d873d0c961d5436d8a630a4e28ac03c84c509aa131c4568a4905ae040c236846f1e3a08ac036826b058e10dc2fa41038e7e30845358e27186629a42ba861d0762172c63786350c660cfc2958fed065101e64b9881314d6040c225844d149201e42c3861d0762183c7d285cb1e1e0b9c71b82c30b4e17a41248fbd189901e653589730c2e0cdc081844d1492114c22885fb0e7e1bd43688c210eaa1b6c3678813102a20447f08a69068a0d0c6d98e3b0c66177417282e707b214ac1378e3700f20dec32086c106020e742dc4079902a204423e8109021a22b432084eb040619945d8807907f9040e16b8617066e1cf432587550db62054408859319e211dc7138c3306f60ddc08185850c821c6421b85d70be117862f0833712f61aec4aa4c3587620f4a35dcfa3130d17862f086bb186a131422786170e7e30847b785270e7e1bd43aa86f1141a3f9c1ed8c37030e3d2c2958ea91eb930d630b873f18421d543788a7709aa23046fa852f030e18dc19f8c7d065a080c7c746bb8bc2185c3aa873f0dea308437886bb1ede3e4450646bb9e861d5437f8a77142e30d42978d748bc3149c30b85e1146518f631e86bb07013fbe2c385a69fd70dd47f581871be93ade1d88f0e9d57113c755826d1d6d3aa67ef83b10c3a172c25c8c6f1d513fb630684b89b6732842bf8db29db70ec42e546458aea3b6a0c5c18b0cf619122f0ca3f0bc228027f5cfdf18c616a27f4c44f0a153f9e5068e8514c630a453b4fe5889e30a26fac44f1be93f8e12485aa9fc3185c4b9833719413f7e305858b18c13a16531844f14652a567428a949fbb3ebc1944fdb8a62395a7ecc05700aa06027ebc05500b209a27eac52f138d3f4e4e484cd13693e862968fa10ab60f6c37d86e31f953bde67c852d1ded3f2e4de886f1f963f4622a8c749f9f0c3c4344fcd8afe17727e5c9c70a5a26f27e4c5cb0b8a09542f44fc7824a0bda7e2c5310a5e26d27e1c33f069d3f06187886c9f7f27044db899d139e3e1e1ed8f868bc30f6c2f04fb580aa016c05080ad1f693ef61d585cb0b8a0dcc12a8d129f773eec43484d1136d3eee26c84cd10c93ee64e0899d1852273a7dbc1ed058e0d3a7dac449079d3b5e4ee89c9134a0f6c76b4fb39b8a05ea7d8c32b1f5f0b9417380269df3316c1f38ef909853eb615982789f5709242d34fa986161e827d3c36307c93e96172858b0c1d3e8e1ed8e469f4314b477b8c18951b2a343124f9f8afe3e766d986349f3713cc3164f998c2e3dc27cbc531099a197632e86329f2b174c6364f938c6a0cfc18583530406229a6f6c30b114d0d566f683549f230f6c61786350bb609b419f85fb065a061c6144f8f85660d3a7c6c5371f17366c39f4e3d8ba617c22f0c73f0dd21cf438a852f1b1238f40c385fb0bc2334c7c4c26d1ead3e1e22a85371b2a14227c2c25b0b913e0e29b863294e732145394f81898e14c42ad4f7f886e01f41fc4f7d84563c9a7bdc531188d3de60bc83529eef1bb43718c749eeb1cfc7b9c5311b353dc639f8c211edf14bc3194f6d8dc61bb27b5c14309853da62978cd29ecf0c3c42d4f65861622ca7b1c33711a53c062978f009ec331ec2fe82f09ebf0cdc46a4f5d8a6e14bc5284c61865e31841954f5b86720cdc4674f59985a18927abc33f06593d5629b8a4a9ea7061c1974f518b1608e42d24f4f8c3a183a7a6c99f00fa24ca7a5ce3b14e93b5676a86369e933aec71d4ef59dea12e2724ce491c753d1e19b87549e770c3c4354f3781fe0bc2755c44f0c2a15fc71d8eab0e421d9438d8f3b0c693aae2bf844f0c2a1bac38f87390a1e3cdc7554f4584da0cba7a1c44f19e13d061bc8dac9e7f11c46194f3d80da0f4a79dc33f05aa0ca279bc26d1e6d3ce606780889e6f061c16a832e9e371254576470d9e361c321cdc39b0b653cd626989cc9e6710bc6e44f318606125a678c61519e13b7676e82f09b4b369431a4f2f8c3a3cb61d884b89e5713242698a4a9e5313143164c7798ee172a793c2d71aa13c9616b82f09d4301f47504f2380fa1d5436783fa9e43010404546a38d460bc278ecf1d05e13c7e121829c9e3b17fc23d4f1b8db611f278cc26b1aba0a8a78bc61b1d593c5620d83e49e2720a423e4f1186f239c2787c61d0b893c36191860e9e170da421183e4921313244844f09865207840cc4f078af23946624859c962315e47284b0d96222c342f78b189e0b05b425d4d6d9ada38ea781c53719a5319e63386249e0314c45214eff8e421c247264efd8c22184c4eb4efb8c22185c3f34ef98162050a77bc6eb1b313bd630485c49de7118c0134ed79dae27420fcc1f901693bc630e84b89d6f15fc75b4eef8db61c32765c9a91d9626c2776c465004d3bae2e986249dd3182430184b89dcf1c5419f8eb89dcb0e3c7214ee38ba63292770c1df01e6066276fc3751c853b762ff84769db7) (q (ReplayFast.packedGroup 6 0x22044a58a1b089e18d43b286d51e5211da4a5c4550a6e375431b4881948218d44538a250eca1b54702476388aa14dc4a54639996237da0dccc8900f218e40dc87630a3a220430b8f011f15220678089c31102080c2938353135a0cfc30a8cd2837318e40dc851d0c261cf438587010eca3aac6c28963045a32146188a4492a70b5c38d41b98c7206e428e8fc50c263e2a4a5c2d7129518e66448638903734941a846398c5e01e431c87630a3a3c0440d895304060d4c19f86370eca1bac4b4833712fe259c22a82d70e7215fc642897c92d326e44ea8c1907b62566294899e92a7220419b830b10ad22064dc886b08aa220240dc9c3066e25ba3b1c07905be324c6db895905ea0bdc0c38193024a06cc2a3835706a6097c19f87631e0218dc3b286eb1fd233e450e47639152290c7808e228c7318bc03c851d0a8e18e40dc85290a5e1d8c40d820306a60cfc31b87650daa2e7c19b895312d2115416b87390aee260c30c8e310c4e257c2628b54973f26f44d185271362131c5aac3791cf11d8e64a89590a4e1d8a3cfc79f0c6d25666e281470042216e1738c609037206c19b830b10b5206e29789bd1f9621bc37286e3099e1dac37d855d10363af24a5cdf10c651d8e3b182eb0a5e18cc3b287670e3e1b8c6fb8287125a3f4442447638a5e252c64285e317920bb45aa8dcd008a1d8a4a5c52f190a178c5e48b9f0c661d943b586eb0dfe18a43168607098a318c2ae818702a633e443246398a3a06e46a086330ece1b8c7cd8639067e37cc4a546399a8218e43b386e3192a252e6a08c8b066e252c4ac4c8b936a26a464588669a83350419b8fc483730b7c6db81b905ed3b2e07f822b05f13b2621b8dc89d5b14bc30a8f8a9d57184c7b84ea984560bd26d8c5790be60a0c1458db11bed39666ce855c9a8314bc6a04e4f8a5e14c444d4dfd9d7637de2bc85dc9bd737ac6304dc38e7a15e46fe4db5832636d26d9c017004204ba6cccf6d092d345e21f8d169aeb143c699ce4f0bb531f602d8d32989b0f6c1fb4bb184563142518c893026e28721b5c36b076928a63098f0693ff1134715499b97f60f4a03cc51d00f125c672c855a884b02c422443779eda306203cc0790c4228c203cc377084a01e450c89ce80f314a4212899b00f20b7c535852f0a4e28fc50b843709e2230426a89711b31266e29383771336271c51482df19120bdc52380ff105d266e29383771336268c4d88437192a322443789bd09aa3e824cdc2df0a4e266c4ff843719120bd43168a2118c613140c38ef693370b7c22782f505ee18b463180ff098a061c6fb442586ee10944cd8a191381266e29484251462149c1bb8a191352266c21b8c951912219c7e284d50cb91096294842514620ddc50c8c891f7d10962948425146301e450cc2df19450dee1bd8e08884b0ddc2938c95191210942378fc5089e391c1ed8861133222063198ce918e9109616f82f505ee18b463181b3098a061c1a9833f0a5e18dc3b287670dd625c43718d8907b622021f3c42507cd281612385a69407106c1f349fb8a5e113c16f84d311121bb43b389f79bea18dc0c3833f1d25222636b888892e3113c36a86eb1fd611d2444c37b08ed11be4cb89a908de26c235dc6e90a150dee07f82f686ef147429382e906ee0dec35d8337111225c44af852f191232544b48e5710b5222635d83371112149c174837706f6322464a89f7109e25644ab852f07b611547bb8c1893ef3e8c4a5c9631fb6214a35dc8890a4e0ba41bb837b129614a430b873f0e021cdc36f86f90dae27dc35d8a2893ef185c39b86d70e021be439f86df191214a44fb86bb8d7618b24fbca47086e3e024bbc6ed0dae39e24a5c8890a4e0ba41bb837b0c2e1cfc61086e90dea252c7ef86290c5a181c6318c61065e169c11083c704cd252e6448187129625dc1ed8d8892ef361450c494b9912061c7f28d850c52181c30c8f9f1489222629382e906ee0dec2948c8911120cdc4a3894b129214bc72b8c951099222664485290c2e1cfc6108f991b0a280a440c9f70e32220235dc4c5191213fc35d8889089e11dc08488a30a5a3a9a444ca21112e1c6622a852d18e91aee4ff8a071d922222332c3db1c7519061cb85a686f70ddc1bd85290a4e1aec3208337129a256c16b86650a3a25b2332c61707b61992320c37706f6185c32046bb8c2e25e419b86418e021d9431486071b760caa2f0c6070c510dee30b83770a4e061c0c985290c820dec2f08337129a25b41ed82d70ccb3aac64289768bc3061c30b87010eca3e4c30b87550de21cdc36b844f1852142c29b8a050c3613b475685e086f7185c4ad83370e021d5439f87650de21bd41bd46418c2e28c45308979089e0cdc3aa86f10a1614dc52784ed1ec917862278c2908ee0424443437b944a3e444fd43778a3a01e2137c3371f15063e71b85a680f314a4293807906f6266c4d489c11392134c21b8f97136a11444e285870c3a0ec42e58f0f18de0b0c2f4842d031e02c41978ea90c1a0b9c137418f8b0e0ec4787842d0c3a063c0c883770c3a161c1d885cb0fa20c94307846304a6313471b8faa88a338f46eb8eea86f701e41bd85291dad0f662c38eb686f714a403c85271d6a0dec22885e11f46134c227852f184618cc2e9876507b226822f0c527132e11be1ed8eca88a326c44d18fd5089e) (ReplayFast.packedGroup 6 0x35161d884e307a1220627188809a4b27dc17a4c939bb21892639c45518e5322e3838ece92d330ec03c46bb8d761cfa3efc06d09f60f5231ccce90c6515f674e85f284df18646a241b988aa06e20c9c53708aa3754319418b889e115451140e78b9e260a03cc0e700f2062c0c98a710afa039c03c818b032629c4137837a8afb0b7c1bdc30d139509be073818b00f2064c53884f1061e22ba0c5c5270afa01e41bd82df03161844073851d0c72134c513895d135a14bc13746398af61f7c3f1852f12d2366c3a1457d81ce01e41bd851d03160b7c2be437b8a4e18e428e818b01ce01e41bd8c8b09a61f7a645c57b0a5e1f7c2278d250fc625a6297830d0c663bac3b289d30daa13ac03683b11cf20dd41e847e3861a3cea3efc30d135918e607380790a3a062c1bd857d9e0215ec18686330eca1bac4b4457b861a270a1bdc51d00f2039c0c584f106f60c3c4fd889286fb133450e437b861e22a217cc30b1175062e073819300f226040c589d7066e185c28e8f7114cd062e16f8c8a81cf064c1bd82df01ce062c75789ce8317149c17c830d05f2039c1bd82df16aa24c2073c5270c720dec16f82f901ce134c18689b081cf0be4186837b05f218e416f82d50c26067418a87e30fbe26c428e89c71faa113c2ea86250e8a1d0c36a86eb0e7236b461084771bea15ec2be837d0c6e039c0e6818a949f293c31246399b62149c31c837b05be324c2698b551255324e28e863906f60b7c5aa8c93125d36de18788489b6b0c3c43043e787ce3be26d8c30d0c7136661d985c486f7149c1bd4d958c3a183c6a0c58d1d050dee17c830d06f5163e2c782530b950dee2938d4106f636544e784f1061e22ca6cacd9506f624c45aa8d409b2b35041bd8d9509e22d544ad84d710a936566a082f504562f026a0c37b0326322c4e84ce999d2125a645cfc705f10dee31c830d06f517fe2ff850a94830c3c427437b8c720dec52084d31916149c4d84c8b8c720dec52084d316aa322a692c7450e861bac6108ed50a1533e6187886e99db0c3c4324a41948218e4649c52f1d49322e293892a9483149c31c837b19160c3428e89a909a614744e3857919260ca41368c6f148218943a2871f0bb929062e889c50c3a2902649c33f0baa3292645c63906f6064c28e830d1fa63f147524bc18baa25ba5d8c2c704c52d9e26684d312ad290e5e0830516cd18e629382f886f73f1c17c837b13f636d42788639061e22aa4fbc237048a009a31cc4d30baa290a1bdc2f909e20dec187889686f736d417c85d50c7213641bd463989e2223c29782f50456382c238cd9b0e090dee754896e85f3064c03c837b14e2260451c82f905be275c19b851d1d5a299a17cc07903260dec51c898114e2147453382f913ae0cdc75642f98a5e13c445d89f70da6382407f8c9305f10dee0c9847112f60dec4e8833714ee15e4309851d1d0a18e2238c37b03262ec430984711272261c2bc851d12e6113c4a98cec8e3737c431b447197620dec64582d50326184c38d8337045a1c0431887650d4a0bc4084851d08e229ac460852f0c6e080c6754471845a184c19b873d0e1618c435282f108e215e4619471b8326184c4ee85790a3a2724227871b19db1d9c7b74c8b97620dec0c986130a3a322c4ee8a6b066e14bc380873f0eca1ba476a8df4991715e43098c8b066e08b4318873d0d4a1c2c16b8f3f05e1322e0c989c90a5e322c2978579185a0cba658c4eb0fdd22061d883ca86f72ec41bd8c5105be318c0c381931b72298c53b85791aea0f6c2948a0c86f70b7c0c98bb109e236e4440885d12e627dc369837a91032ec46dc82df09e2064c4408a6b118214bc26a89f70da61bdc704815d0ab927de2978c210dd227da440cbb105be22042978c511927318c645c1871b2a37d2440c193176236e416f82f705be13c44568c5101fe322c4408a490da614c42268e169917204c4c185cf0ebe29a4231858d1e9d31de2978df519da18da5d8c193146625845d889b3066e14747558a2a9763064c5198db9145614bc51f85791b6e2ec419f8d73185b09b460cc633196217725d8c1870a5e18dc3b286eb1b120f6c2948a00973f0c344dc4b558baa260a539c06d07a129863748fe8949f3d043a24a43976225ba520c3b118ee17224c1c61313061c0439f8f070e5a1bd42f982811bed260e6d8872d0e0e1c7c70582871bed25fe77f8df692f304dc5cc496f8c4a30b4705496d89ae132444e49638e0e1b547058ecb08ed252e371849691031f747048a48837304dc6cc850a832701e40dc81931102149c51648818a3a18540c981b900f229bc4ba8a5d089e22044e5833705ae389c6428a6c9103064c0dc807914ba0b7c6448db714960bdc0c381b31101141670e872a832706e428289790326273c19b822d0c261cf43858c3114e5064e28281b905be32246db8a4f05ee061c0c981b314c222061a9833f12951d8e04f86f30a751416644851d0372220428287628c730b5c61945058c7214123b1c5790c262704520896305ae149c3b18c328a0b15e4309873f18423e344db82d70c6630cc2828b108ec7113451246398af2184c4b18763126226dc4b68537050e18e43194763866e1d8c4b2496d936e14dc31987650e0e321461889cc92c7270419b896c910314740dc82df192636dc17b818701fe04940d98353067e)))) (q (q (ReplayFast.packedGroup 6 0x1f9c3e884cd08aa1fcc5ed47d597b60c145cb449380b6016402b84cd17fe2f6c5cb84930fe5115e405843d861a1f32072c0e508ae125a025c04b061a10f2025c02d00961f3405680a90a9a14c45eb802d00961f3429880ad0152153421e84cd00b2015c02a87f517b62adc5b887cd092613343ea81570ef51f563e6853109ea1f543e447f580ae1fcc22684930f922e5c3cbc4f50f2d1fce2188637060a33a221ec04b005a10f43f387cd09b714c43c0443d805a136c21e804b0872202c3fe844d1abe1f5602d80550c661d943b586d50dfe11d47a5855a887b012c01680a90142006c0098781087a1eec27f812f0ee231fc28e82108f7700b4298852f100110f6054805700aa006c009830b0ee210f474747718a621e3a35cc4370fe1136e025802d015a02a42a684db0f0202a402c805700aa0c2c21887a1170613d40fb8e8e89b73e6c21cc531101510c602c805701570c0c1808b70809700b402b80550c363bec05587bb0fce0c2c3d084e10a4e060c3d881ed06721e842708dd30a561dc42358489009614943f88e210abe334c26d843908620d141a186b90ccd1eee055830d015a02a43cb84e11ce6374a3d5c30306022dca3cbc30f0ef502ae30d802d00ae015400d801301561e5c3f387c909a61eac3bd812f1b351eae02b805508f3006c00984788f2f0c34055861b0f2e3f647d4479780ae015400d8013026204bc176c203030502ae30d80ab0fce0c2c27587a081570c3418784eb0ef500b6055881f005a0bb223cc183087b10f40c0402d8156207c016880300b6015c18787970f7611e43068c9888f302ac40f830f0f2e11e440c86110f551eee055881f061e1e5c23c88190c22181c3d5cca309fa0bd427888170f7608ac3d586b7986217ae19d8c488923137473644798156207c01688030c3a016c02c805700aa2b1472e82671802205c115881d098a2f02016c4790faa016402a802d04ce091c40b8269058e016c055881f060a175476c8bd90e5e123c5a7448d848e099a23cc0ab061a207a17fc2d50c9100b6055881f08f202ac40f82ed05fe00b42468179060235fc17b88170c0e182c055881f00b6016402b805504d2172c1a688190ba22e12246c2ff098a015c02a817b01fe04843fa844d08ee1b6c3a680ab103e016402a86250baa099c123881685ff02ac40f82ff08f30c3c3cb42ff805a02ac40f848900b2015c02a818305fe1fcc18081f7170110f6101813085ff015c02a81810156207c09082ed861a1f520fbc34d04d100b624480ad0152016c02c805716d600b45b7848b0a9a2dc2016c05900ae00b458e82ff029a13d40bc87f516b6113402b805500b22a6c0608d090cb21adc32a86850c9e1afc262805b16d602ac40f8b7304d2099c17683cf16da0dd4208843d08f2174c2ea86d919a2205c366824307f61eec03e81f685db015c02a80591536016c5b580ab103e02b41e18b6906b22fec2ea83ed1cc100b602c805705fe053402d8b6b00aa2a6c055881f015a03fc0168181098a13d403287f50ca2113435e8b7304d2099c17683c316d20d645fd85d518bd0bb6055881f00b2015c5b9805500b60f3c1ba85d5102e33c412382ed0fa90bfe02b80590156207c244879709a22dbc280879700ae015402c8a9b0156207c05480a102be058c1888b1d16b62b043ea40ab891a016402b80ab0f0214ac17f880300b62dac2458b6f09fe1e5c27980551536006c009815f02c62c745ad81bd025512363c0852b05fe200c055805b00b2125424681371eee2f52055c30501550bfe2748dd2815702ac64a879681571e0405680ab00b6016402b805506161f54133822b048e205c30982ff0c52321430d88190bd6200c2bb8c311726124465a464d8c9a18927c0cdf7045609b414e4f7789fe1e5a7b6c2c706a13d961ac8e609e970dd421783ce9dfb0e4c7214d5f89121fcc3fe84c7103d018630b8efc801b184c710400382a201843398723001a000c6af4f3f876213ac1e942d18c261c02165c2d1059602d279dc1071b1d3c762d18f511c6d3c1e17182f69dff037466d4ef9866a1c0277bc52f0c6d3b6e302860701f90336066808c871716241c585a29daf3ecc0df44e789ce300276ac5c10c1d3b16227847a9d8308141ab4e85827e060a11dc58b047616925f3c047025d2f167ae8e8514c52f0e01381911f612c2e2318372961304f407e497792ee3b12581c61d1d810a361468be716160a245e2428d96060a041468b0896072c0c1428bc285670acc13b4e7d84e20c726cdce7d02be053c55241df83be03cc0a14a499492366c52d4ecf86c6009a765c337066224f2763c05703ca03dc779814a9d6b185c75a4ebd86c23a92757c0f70c1d3ab64ca827113b93aae08a80269d4b0b8417180269d3b079c0c1449d895212743074e858a622922512cec714493a0e0a184ba9c9f046417d4a25943614dc51242019c9e229c29b889c81df03bc078860e83f308040fc4e318c2a1d42711c0f5097d07ce1a381f29c2f004c00f805500b60e641e848a38a4601e244bc8970992135c451495792ae132426b885092af255c268884e912f288426888969c130ea41e94e059ae235ca6f9c96112d6132c42e4df188aa0f6c29b8c731eda14226ecc4bf1a9e12e26eac985045a276a6e6c6070c4d36e62bc85da9b63110c1e64d9b87b62822639c53718e5) (q (ReplayFast.packedGroup 6 0x3fd60a6815102862b4a7f9c2a705020b227f8c489092a3f427f6c6bf184e306c5728feb8b5a0e8a7f3c30515b534d602a8d349a5b0e7c6968d089fcb01cc15786669a4f0aa41568adf1a4e2b727f0c4210ace1532348c3650d213f7e1cf8fd58b5e2bba7e9c02f1ad13f460a58ad29e37310c78d4fcb818a018a7e3c5ef15bd3efe5708fbd86062b4a7dcc5ef15be097456d8301069a2b82733c41b15c52d861828ad296870c24569483f907220fc26988469677135c26c8a2c966b2cd459d82811685126e252849b0c1d12ae25584b1193d2abe7338aaf02ae2d82733c1691ccd20662f2826a902f205c40c4b8384b20d3a5aec16302ae2d72024c04907312d3e0238130963719cc32a8064815702ac5c1419781f2065a548cb1b169e2a427dac20d069d3ece1c785aa9f6310dc2b14fab866e01f408581b09f4f113426484769f4b032c1394d3384b60f4261bc339186d14261ed8d330a112c463098b109f43181c30585c49d2b38bc3b24cbd882a32f2561c5af158534ae3038e948b332b642cc8ae2882f105c6958de69f27118428a4f918c2e11541ed89530e42176a7c7c113027a13840c04f599eb239327c6cf8d04ea3f727c6c027032a3ec2150c2a101a2022a7bbc23f05393d2e1bc8e4c9e07155c0e481f49d7322d421b888a9cc7398c4d94e73986216d4115824f04c139b62ea85d313a5398e1bc89a49cc3021c4454e5d859a0d4272bcd2d00c9101e2038d229be724740858a329b8710b42e24a2f945e136444a4dbd90e208b445d4d8789a6135c4584d5f920e04244744d038b9e28f2674c143196b008412b4c9984060612645c4d7113d317e1a083351941315e31a8cc71c1515f6163857c987303bc0134bf99b5a2fe25ffc03f01212f6e12185a497b303541084aa1809a2a825ebc935132209c44ec4aa1809e014c55042c98592340248fc5d5123d03366748636807700ec0664bd58c2a185c4314bc18b9e31b25cbca59117e132c51e4b9387be0dca05cc0b900c51d8675c87150bb618d42fc876096e309b40c38319065a27825b6c6150e012a960a9816302ce2a925b5c0210251106e1ff841a8593340c164465f856e197a5b4c0f70295106e20d8fa6969f05740f68b1b1cc52c7663f877284e708541408272958f21a42988864958b079c61c4951807a315a4a7ca6d146a134c53c494d88460da41da494980120e7c4a3c00b001e19aa299c5330c6521360758146903707940a444f783e6206c6b9418f89ee25540c7830d12511866024824c89ef063c494862d0c32251c27b830b10991866316861909f2253230cc6290c3625240c789290c5a14c472b84ff1099063e0c789551582253c31486190b9e2542560c2470bc3178417a418f831e174c4a8418f831e17544a74ab79d4a009c08882f69233041c23e47b980da3cfa0c7c7b9031d0ece2c683b30b95193622684c90c9923b62ea8cc4903f048427a8486831f161c651824705c60b840c7481d8c1a181c25e4817902e2154269884e903325844bd84d510b9205e26c84d712b51fd64ab8df28fe7322c70547c9867e3db20bbc1770fea23841238917047e08ac3e482c70fe624746428919102719c418087968fe73b642ea88170e591f263e488cd123a17543098819067e204c382870b0dea1fcc47683330e79206648e85d50c6a1d9440bc7071027382c48d480386660b423fac7f5061a24723fac30b192a20fa0bbc177059e23343fa891d0c220c344708c5111da0d041998ca082ef200c48b87f510262474187830d107e238417d8c5102ee0d2c0fe835682ef0d3c0bb826a90271fd448e85d50c2202940578813049e09541608919069e0c342bb821111c216d417a82fb0e221c3c16a81210e0e1ce43a589010b3611b4775481384c21fd448e830f00da20fa401c7f5123a16943058ca3061a2382400c70f0ed11fd63fa89171b0e18a23facc85123215dc2e787f5058e17cc397872b0e2630842da83010c691fd664289190fea1da46de47f58b9e15dc38785b5049e098a3f9cd7304da37dc48d47d183aa0d0c35847cd88ca12fa3e4cc8512320d4419f87978c6a331c6184781990a1dc660d82628d63032c2098cae8afb15e438587151f021672285c353067e18d43b484938c9615f222bc6b10a1510f63098dc280231b240084439882a0d741ce44318a523ed2176c65519fd07de21e8439015a02a42a6802d05da0c3402c805700aa14c4218830f17061dec0fb817a85db10f421c82ed015a02a42a6802d061a14c421880ff0e4e1e5c3e4443d887a10e621c880b05da115c27f878e88af10e418587cc887310e422b84db0059115e18587e688730bb405680a90a9a00b422b849308721e0407f877109ea1ff23b8c4310e4d10e622b82ed005a13fc21c449388ae0bb426280ad01521534016805700aa05ec0f684930872157437b8c210862339a249c4ff05d9115e3b8802c85db02b4054854d009600b402b805505da060422b84930fa21dc63d087710f011f462678d9a8927189c405445780ae01540c084570f1e13646cd445780ae01540c08059099a366c3b887d485db006c0098457025e04c402b805505d9115e28c87bb0f02115c28c87bb0f023bec05680a90a9a00b402b8ac70fa2124c40987f30f42046c3d8833908623c0a3f9c4cf02ae2e5a249c49300591f463c0802d00b2) (ReplayFast.packedGroup 6 0x186c0d485d31041000601181cf076a122404f8ad30386038c10b813b0002332210bc09f0b81073e04f8ad3004202cc12b8fe682ab0ef41db8159044103de0b983c102aa2b5a000c67300020bb2063cfbd013f027c57882c315b60b14063409f95e217a404f8ae501e710ac578409f81ee2b6c2f6856715ba085c206805101e62b5403881c301c629fc578842d084e2bb457381cf013e199c335867b19aa16c46f38439062e0c6c68345ed8b322bc22f3c34d15ad159e0798ad50ace073c576842d15e1159e20680f715b601440798ad500e2070c04f867b15e2038c010842d084e2bb42b38ae68b7b0fac28d83e48b33006c00180b7019202d42108ae88ad30c0456d40f781ee03d4010854f84ae153c57845679bce0c5413e4417800639bc09d8aed0912123c2a68aeb0ad2159c16980e0854b2ba46e880d915ae2a1c0a88d0883872bc433c82a50042095c0e1842b15ca109c573835d085a2bb433c809d01c6008c00a801b0b5a0e7c3608677082e0c547d78de70a9e03ec56a4417854a0084001827d15ba0abc1a58ae0838719e4152801b0042000c05a841704fa2b741538adf0bce070c2cc4417854a006c33c8023002a3ebc20b85ed0a9f16f476a441780460c5433c82a501c6000c07b846901f6119456983eb15aa2b9c2f685ad0b862b9420b854f15d919e61528af10bd22b6c1568add054a008413e8af1084e2b9c2158ae506ba10b457682ad15ba0ac4570809d01c60c541938ad51bce19e466a8fde8d0b2bc400184211a4d198e001866305a63482331c42b02ea2b922ebc02f0b33096456c44ab8856000c239c2b91a690c2615c8cda844333f4571415582aa2baa064c0c501920882112cfd50009019e1848ada8007000c56d806715a60794063c30115c1019e0018fe68017089c13e40038006002c56b817303b21704543400b800607b40058a8704ba054c56981e5069d002e0b180038382002c56f825d04b22bbc54380030eb2019c5708aed0caa1a140638ad7018207d433185510aaa2ba457580b1014611241de83c307da2b9457185991ec9031e0ec8fbc8017002c061c0c70186088656b8173150d000e34c866f038207940f0871715a603a4572813b15e2000c34b400b8d3219bc0e0800b0d3a1a7c32986e70d0a019c543817304b62b5c5778ad903ea0894572822105022b742eb8c1a844b05cc56b871715c2089457685550aae2bac1e48ae8844b079c7de422182e60b1c112825b016202bc12b8c1b004a0a6c1da83bf00da0f041dd84ab1b1a11cc427400b858e08840058ae504d61a6e10c85e58d2e2bc2005c221150e019c329804d0d3219bc0e080af0e2e2b84155869b0bca16b43ac8aed0832199c0058d2c8d370b1c13542218d3219bc057817304b62b5c56c8af10d362b741108c2715ca1c5c5708d4304fe09e238bc1c103ca07840f48ad301d239ac57646998c9e1a6438b8067150e05cc12e825b15ae2b7c56c8cc118362b7434dc2a705021a6a660caef04ba2b7c12d85d78b5a17bc57483c9078a2bac2cc85d680cf019c56f82591aae2b625a1c6730caa34223acc1e703d23efa2e0c15715a50b265438ae1055603042e08ad9059209fc1408add044209e22e0c1ed1705000e1108add04322b6400e80030b86070c78d8ae48007088456e821915b21224012801d0b822b9424a848f15da2bac2168c4303d2000c2898fe101c1170621583b4812b027404a82a500b20d742e085ad1836095c2f28add00422b64153802f15be018c32786bf073a12243a08ad3092a000c6218aec8e8307940a545c1812a17043a08ade8b830d7404e839f0d92196404a82a71ad2342456e80290442306c2e085bd02ae2b4c6608ec71e191d0612c8fd315b105d6578802f1f96193c35f8427085a2b9c5768cd10872122c24a8aeb15a616b4058802f1f96195434282b519d205d456b8663818a058c78145598bde2bba0b9c17304ba1d041a8422386062b820b9caf115b6035402a8b4315d210840b9855915b905ce56d8aef0eb22b942d78af116862ba43318ae301aa015411180af058a2b840b983090d162b4c34786c91d2212240a4475996861d62111cadb0842088c77f4b439f722bba111cd3d03b6088c569466395de0f1433145d78c46175a3acc3bf15d105ce0b98b608e830b040ed80d500aa2bbc05a8af10842198e7dc8ae88ab3392c15f8ae11a7a2d0a1ffc5af15ca1d64578423395b6088e1848ae083872bbc05380a3014a070c54380d91a6a3f1c57441c3842a08ac2e18ae515de16b405b80a7005e018c6b4864f0ca22b9c0e1868715be0a0411985990bde0d8c57483ff07c9070e06f8ae9038610441128ae48387036c56b80df15d202dc05380a3005e16b4039822315ca373c7e584890caa1a140e1809915e216f42e0855915a6054424a8aed1a1a15322acc14b01ea3aba0e1c04d0e82198c56981c31b8a2b52111c0df15d200bc7e585ad0c9e32fc11183f395b608962e18af08447085415682508007037c57480a5060a2b6c0018ff704ad000e1828adb014a000c572822304ad000e06d8ad701ae2a1c0a881c5009a037c57480b7000612546808aed0ca63f945708ccf15e1088e05b80d7150e037c57480db15ae0c1456d8223044a00940a880a7076a126c5758d010ab2195434283f29fef103c208841315ce2b9457684ab1299))) (q (q (ReplayFast.packedGroup 6 0x26000800501b62b7c1538add15e20aa456d809d00062b4c0038ae50012193c7f6848902aa1254575806715d900260028099150e000c56980b7012d001e00082a715ba2bc41548c2715b500060018ad3000a000400380091ba1001e0008099001e00140708ad7000e2b9407d8001000e2b94014869b15b100a60018ad301322a1c0a8800f15be001405b81590002001c5728c2715e1003e000800315a6001406f8ae900133f9c0038ae501322a1c20980e2800f000c56980050132104420c8ae91ba22bc40748aec8003000c5698099150e055c0018ad30002001c0028dd10012018c56d809b001e070a000c00900c62b6c04d800f15be001405b8099150e01346618029006200bc0008ae2813701cc0388add013e2b52031c00316c1003e0018ad3000a036c56b81c5016e0264543804d1959000656c8219000a02940508099150e000412b85ad004e3b3c1b08ae70c862b92004cae11f7a000e00180c315b5000e00180010286001400780db0012026404d80630d7e001400780df15d2002424484111faa0e8a061c00501322a1c0c6800e813706142538ae480c7193c04d400f8012003c57284a701322a1c56f813b0d06018c2ac8ae880c700240078ae509662bb42538aeb15be0264543800501ba2b5c0b281c90aaa074a007cadf00c62b6c15480090912026c32786bf197e3f54128800f0741026e04c8a87000a02dc00080030e92050a031c0010006050c004806315ca12bc25b8c9f0bc9018e0a68005016e02645438d0b0d7e0024244806315da026400280a5013616b440c409b88321afc1d140638012122400280a50132000425684b50946327c6e8825708223faa004c0010006052a002c00501922ba2002caf1000a2b9402d841d000602d416280f315c1001e0e28ad6800b000400180050136035c00384890295001606c8adb1faa018c1548099150e030c002400781ae015c0048415000e2b9a004c06301b22b6c15480c31faa0022003c0f715d2000c665806301b22b6c04c8a8715e22bbc15f85af15ba1a2c3478cbf0d92193c1d080071ac5035e06c80d681ef018c06c8adb0552026454380c308220892079c0d90ad1038e0e78aec81b3038c0648ae900b2000c0f140c98ab2018e56f8aef01322a1c001806315b601640e5825915b203645728af101ee032206cc09901e62a1a031c063000616bc5788ae5057231f206bcfe715a5018e031805915b6015c5b0406380c62bc2064c17515d1018e04c8a87000603dc15c8ae9016a109c573842b15ca3344364865919aa01d42168aed081a032406b8adb00c602642eb8a8681af0264543800100062ecc6848ae11fea179a04cc0d915be000c02a809901922ba407b8af08133036456f825d15b6035c577817315ae01540008003028a34d420681c701321a1415882ad15d22bc45708add0956074421683ff15ca2b9c576835d0aae0e7c36286f31fe214ec28386c715a9071e577800301b22b7c0a28d35081a097456d817315ae2bc4255842d15ca2bb42d781c91291051606c8adf05722bc206cc55915d20efc2ac8ae915ca051406c8aef00aa000c2d78adb15e20b0c66d414595ca085c569855915d2071c06c80550002000c20680b515e20b0c15f8adb15ba01b41e2868b028a2b8c34784890d923a420e3c17315ae088457081c705560364061805500062bc421080b50586252456d422181b232e45784217858e05cc1a7855915d23f9c001805501b20b040f1c0b508422bc20e9c0c303e90746213847281e703cc0e541cf88522bbc7e381cb800634840c6c25915b2037c574866315e105667f98adc82ab00040018489091e3f4209dc0c30002000c3298d09029a050c0ac40fb80b6000c578826901ef037c18440e981ee000c07482b91a6d03de02c8fe681d32b5c56f830515b603a454380fb01ed03a656b8a87060a2b6c20680fb02aa03a40f18ae7082a2b942e18c5c81d3000c07d80e915aa1d7409d41558006309209dc09b081a153474684890a06063439140fb85860b1411940e385862bc204bc1571a11019e21685128003000456a80fb01f200840338adb012e0b042a7409f864e33d2004c009128e0e92000c09f15a600047f340c7856a095a000c09f15a600041608222800332d40c3809f0002031c0aa8ae9030e025c160813b013e2b4c0e5800115ca038c00d800308423bfc05a8ad7054a03643278a870cde054420b415583860554574825904ba2b645788663150d05560c38001013e006c00180df0612031a09dc001013e166406340f782a20b22063cedb1f42171430480fc812f031c570400180020fcc033c09f16c1000604f8ad301c6008c0e783b5091203dc57483bd077e2a1c0ac80010136025c09d8cb702a9000601181cf01ee2ba41df8a87076e2b8c01883bd013e05641da848915a6038c0008aed03a62c6c09d400181ee2ba40e7809f15a6006c001800115be352c06f8ae11a42019a000c0f715d20efc543809f15a6006c0618001038a074456b8ae11ba2310c57840f7839e027c569801b01ee07140e88ad715c237940e140f78046073c1da80f715da127c04f8217150e0564064848915a6038c5a1813a842f2bc425581c38ab22b7a07bc0c9085e008c0e783b508ca122404f8ad30386038c29581d3082600045438173078203dc56b8aef15d612f42b98cc90aaa) (ReplayFast.packedGroup 6 0x2264423810b10e108962e982248b0704f4600456999be33dc31b400b8c0e18340054567861a02122adc0f50e81156630586070c1a089c67a8d0f0b8d153e75888e11d620cd44c640f981f2066a2a6c113023e009a1d1c3390745059630e81648a93091c620446d89ea11b2074c44701d103de30e80f682df05bc4a840b9805602e21d9c61d0765101e2138d1a836713746cb4175836605d2069c0d3080d144e30a86008a0f185c4a944bd867235da247c0150cc111c60678d2288a3184430b89c88873149c28c81988427011464b413586f2134c5fc40cd858e10bc2fb409b8a621e4a042c0cd139e02144de8471026a277406689cf010a26f429884bd1346026c6114135810a26f406689cf0a6204d20bfc5770b0618f2042c17f1362084c2628459019a273c21c89dd0a4a268c21b80851e5e27647ca852f0a32271a21ccf17042505fe10980cd139e134c26a817e8137123c04d421388a2239c294821287ff0b4c76042139346084c06689cf086e114447383ff0e9a1bfc28343ff8a26184406687010c4a10e41ff4513819a273c21b845111ce1be4283c55b0a5e14744e34451819a273c28984ed13ba021428389a3086e12f4228852f13b2271c29dc61d08c213ac7964507819a273c283874318423dbc28d89c68a27144c10986fb0e8e1be43088625087238bc49b4513819a273c43781ef0aba158c2978437138e146c4d1450d8a620d04669431f8a5e1e4a0bfc31f13b902162958085019a273c2388085019a273c28689dd026b04d44d184370ab63dcc37b4135819a273c29289b1089a36143b2876b0c721b5437f81350fba157407f814f03da05fc437450d819a02144e784bd1346141c7b987428a0f3bac312848f13b112f630880cd139e10dc2ad8c690df210e41ff870088e3133426789dd192a21ba05bc1dd016d11b608f8395090d02164de808513aa32244ee80cd139e1f84236809b1846131426984d9136221bc6cb83930226047c6be85a288db18741d884358b0e396c68e85c4810b26f404285d504250c7e276886e845f0b1c7e1421399122772042c21313b226f430e83b1045e15d430980850e7a1c2c2cd8375028a21bc1878c8513b9021610989d9137a18741d8822f0aea03341ff8471059e0212117cdc31f910216066859b0b3a0dd41158145010a137422c851907962b1425f408590de03341ff89cf136238644d182a3010e0214473812d03de041c2a48b328427184c06689cf0b9e18cc2bb8bc1063e1d943b38769086a1c1c389864b0fd6166c2da85f3007234e410986c10d0e1c04145822e819b033461d89dc859718546c740cd99f213ec23680cd137a150429f86110a56083429188e70fc20d4c1ab833f0596334c19d8936819b147c4d8820d019a04d470940cd89921134236852b19d6033225bc1890d7510e604d85d5087112d630e83b11de911ce1218fb288db11cc23689dc88e713e423944af8c6a31ac2fa44ad8c2a3cea239c47308db11b467c44ab8762187422c84b8891f175477289d488db11b428f85230a4226c447389a3041a18541ab82c7059e24dc19d835d1c8208ac1ba83790b562752236c46d041a11b42178d5888db11b428f89b088db21bc235846d0a46145c473812d138e041c2478b530a6e26f4644830f13b9123e26b84738c5a2772236c4c510de13e427189dd137a11cc236820711cd11b62268615020e19346c785d501360cec2364473889a1854235886f0a46145c473812d138e041c29b8d8f166206840c9446d926e10e600389d488570de47888eef0b35055611c8154882f01b41d8861d1e7e10567e484211e1d103619d873687ff24dc199833b132601e447343f3859e3c7a1dbc2c9074b306c19443a3821606aa1d0c61d097d0d862bf85b486bb0cec03e8c2b05290c7e2bb8633100216ca18ec5050be10c6e25f80eb1bb1093e1278bb0861314c463a42ed84c20b261608256857f373417a42b99c3a1c120d3c6f10dd61d5437c81a70ab90ad608c8184854b11b4619425185b61ce2119c5530c6508962bb85f10e5a1cbc38387131ce5088e3b286ad0dd617fc18f422186760cd44a2421980b63af210bc6151e25082e55e83f11575078e57a8b8883a7048c08a8d4083a3033c04741cf9aca10e20e5c075197907261388fcc838f03c477941c38bba1abc18e418d81da06620bac0ed03ae06620b9cea50c1d0596275866882b314bc72c41559afa169a0a5c4370be105162758a7282773c747a88d7d1c6e3f8a07dc5870c8103de2c68d9881e70ec472d40e984163562071c0e311fe04144d440e3820e042446f40e192f610dc4aa40db9cf6036c26b84d91435037e6c38a2e81b739ec5288e7b09aa288a06cc0d91646057c55140d9829e055c54940d7948a14c452f40c9819222d444c84c711490326064896d112103262698b4c8187030c5b181571561030e0b18153154d02de629854c813f0f6c286409d8b9e15dc2f88e330b35026e2e989d881332a94557409786763c8a04ac33b1d41019e1158f3680c7180c6d1404d84e20b6c1a08333063900a6199898c801f07a42a64009978a18ca003c2431acd00166cd815b02d22a3a001c2c51bc500060018ad304460014169806315b6000c5698099150e002456b81510002027400280b715be0384153800715e22b745728c1b012a16b45738d611ccd)) (q (ReplayFast.packedGroup 6 0x136c009401d802613e400dc62d002704a400d84310026007c1cc852900f5006e009817d0252006c00e848d025d007600e8c7f03ee10c4094807b003e004c6bf8529073100767eb805b00b20d3400e8d7f05f60bdc648822b1a56028418787ed06820dfa00ec07b040e00b402b8fd7086202b402a801d071e2fec05481f6803b3f5c167805900aa004c00e80d8886311ac2a48491086201ea235c4791fae05f4163805b00aa1e8423583cf07a210bc26285818bee375c3124549860a11e42a4812900f6015c02a830f0602209c3fe86430b022a7a321cfd7061e01ec02b815f0c860d346c08b208c8704a423c85490ffa209c03d86c10b030de429487f08a0b2aa40b18b648923016402b849102c6055c5ad449180b2015c02a8a9b02a62aaa23cc01302fa04a400d812f00f607dc63f8431840e10c20fbc17d109e1e82094c52700f5036612682668153036418786b8814305f43d0846b0b0101ee0be807b01421e8203dc1291fae0b3c0be80ad00b6015405087770ee611ac19d80a9005a01ec123879b1d0223b43c484c50a4a266a03dc12900f605f400d801305f60bd40958607092102a60be812900f602847eb82cf0eee1dcc19d846b0c22138c6e9852b0c86334a050c07b02fa02a4050805b00ae015400d801303ee04ac26e8dd3013208442b583d2825304a423c41f78152028402b8055000a31fc2718210825305f4427407b80ae004c00d817d00f604a42828c7f00aa00142b681f68a0b14140be807b0ef5141603d84798fce05f47d4407b9fae05f402d805900ae01ec6bf82f71a5611e43d0880b104e31fc09b872f069a190c5c244799fae01ec17d805900b60bdc695822b1afe18443a48479069a160223ccfd7059e05f463f8b1d0eee1e6c35b879c86ff209c3cb882c82d3055c0a98ab280f705f400d8013025602847eb82cf011201ec1bf877308d605a41818fd7058e14142f9416988d605f43c78fd7059e1ddc02d805508f21314266802d0d8a01f40b487848d8b015c57e447988d618943a3817d1fae0b3c3bb8611081911ae0be805900aa175413382470f350dfe187807a82d30e346d8407b82fa3f5c16787a10f821ec4405813702fa006c009812b08d602847eb82cf0112015c02a847902c605a4362870d01322bcc241807d01721bcc32886bd00f60dfa386c17d1fae02a4050805900ae0d3410884ef17020c045b746c58152028402d8057171e1b145af46f38152028402b86c1171a1b16277821088f3016402b805515360c04362834d01322a6427781ef00590dfe1ac837e847b1134165417d88f23f5c16787c100b20154133823d048e1f9c19b8efb04561cdc63d817d01fe3c920bec05900aa099c11e824702fa1c8a11ec4791fae0b3c3e0805900aa099c115805b00260074413824d0c261bcc3d8833b047a131438687170ffa11342068d8f0e1203fc61882f71a5620b211ec01300b201541338fd7059e007411e824c88f31d343ac8479047b08f402d805507a60f442028e1688f31d3423c47598e9a11e4246c05900aa12323a6cfd7118a1e4c01684eb0e1a0b1c02c805504ce091c3ac80ff0fee1d143a586d50c961eec3ee874c8fef00b426286250baa1fdc41788068f773b644034749848e17543a4475980b2015413382470e1a1e4c01684eb098a016c02b801f002605ec17b81ed1a561d642b1855d085e1eec1e7851b07311d66123822b0df61fe43a385d51dd6208a23cc75900ae015423c880103ed1fe637c86fb0e0e1d1c31284d30fee30c43fc48c58f261c8a437c64b0d6217c2427c30f0ef70c343bd480189c2372a3f0c44f095905f627d817c8f2713ec3ac46f380ae015410186f28ebb1134289475980ae01541068182873b10441ce474d9db21fda3a4c5d310451cbe2ea85cf1059021e04382a28e47012c02d805703ee13ac7348e968e2f13fc275880a8e1b13d40908fd88de704640bd46e789d213e40fb46c580b2015c02a8ab5060a2a722c0c6430b011b0602b805516ba2a7c0a98aac8d7f0d0462b464380b2015c3d5458180b2015c3218bd082ff16040bf46bb899239c2357c5770b9e166a356c6131bfd1a7e7ad89330676238a22dc45b183d1a6e199833511a919ae27a823d82423f6411e860d0d3619aa005c2bd00151a761eb83728cd711b455b83870cd51a6e170823c8d3308ac7d9447f8c9e17c2109c0ef08fe084a34bcb6712ca13244ad468f94de09c44f4468b8bde2fca343ccf5053919667e2865913811a16198893a8cf7299c2978a708cf301f4000467780e601c45d140db8c26185451c40c981b60322339ca7114f6391c533466f8a9a121a335cc1d103d199e307846988d2199a334c16508c63bb2333c467004d078e57a81e315ee0fd45ca44098812348a331c335066223a2330c23f05f50c960ca846901f9065e0f08325032d196629b89b68c9f0fbc2ed464d86f21c72027c04f00a22dca321c305170900f602a803d1871190619888c48c6f0c34431460180022d041428b488bff26043cb89848bdb0cec66945e7867624ea2f2c5d50fc5175e49c830b10b9171e69c80311cad170e1bc870d1c31170603683cc8b63184c77c45a7886e17da2ccc0e311bd020e05f808288af0624227845719c10fc611a8241004d038e071888f0216219a041c3f1081e020a082c5991abe041c08289b28b33) (ReplayFast.packedGroup 6 0x147c32c410181a61e24223844102020c341cf88c306661cbc0f9830f06a6083441a439f86760cd449381f3061e0d4c106884882031e242e980d30c7e03dc2178611061a1cfc39e8c210c9604042718a610bc626bc4728935134218d42fa807d067e0b1c58a8fb509ae21b2080c611061a1cf4325873f18421e242178635020217d419f82c7061e3ed441a435989f61aa2080c6110e7a192c39f8c210c6a17d419f82c702020c3c7da8862820302142e980118c221cfc6108635067e1bd46bc8633061e0bf418180111f6a2192008c6110eaa1b6c39f86df089a1aec7d38539093230cc01b810100a60d641cf8585002129861ec80f3058634523c4c5d301ee034c21787b11a2a1e243f683d9118a297419d88e11f2e237252ec92d1f2e24c2462c339066e23247cb81768f131ec468a85d301ee1844186873f0e7a3084325878907b2273442d88c513411e26217878907f2291626987f9899226da3c4c9ab1f2e269a1fcc6110eaa1b6c39f8c210c6a0cfc1fc89b7139a3b7c73843f98c221cf43258f970ff2266207bc0f70a4a03dc06985d50d3e10bc30887550d9e0c34042899f0f120fe41ed8a2f8a32270a07bc5d50ba610bc07b8443061a272c7cb8a1f943e26e207bc0d30baa1a7c21786110e7e1cf4610864b01ee18d42fa833f058e3ed42f240f781a6175431f842f0f62345418689cb135a1e241878f9709a621ac58a84eb1371034e06980f70d6e17924fbc9031f4e242a07bc0f701a738340698ecc81ef03dc4fb85d30baa0c3450fc9d30fc60e4630e839081ef188c4fb85d50ba61ec42178d15061a02144e5899f13a63e8c1d880f71e1e270c78a8609139e286e295865c939f0ec430e89ce93ef10bc4eec5d5061a272c4eccf97137127560bb8f971215273e7c98f2f0986271e27581de87230ec40a2858f070a0e44013813d0cb526f61c98e0c936306140758182934717541be499b89ba36324c9c9cb09a626b24c8c3bf1f09263e1e983d507560e6240cc81904d125b617282568ba313ac1ea8183030a0e5c09e813086fb3cac1be40d781ae14bc75f436b9b2601b4275836a81bf037c2e881e092cb13ac704495b9e16106c1e84941867625f2478c30d1f81234647888d1066a2502478c33b066623c242dcf35135d1e160ca885a864b0b9c19241e196761e12099c19703c204cc17b4953872a0e1c235401d8246091411b801c856b01b415a4951838e0c6a4a4c60d05c63762091c2f505f6048c235480b83d2079425d45119016263c1998932803b11ac00e82f6874318741d8858f18c2077c1d085110975251e16f8c511ae20ca249dc0af04f224de1a48d728d73098c62886b892130cec19a8926920331246ee40f38c3a03ca47fc30f116d1e4e3c9829c8fdb1fb43f848e7819e0a7a462c635067e1fe2427c187035d20be3ac82f6905b34141a54827825a0002411c0af06923812397c33b066e235a088c2df18a2324411b82450222190c397480b86620cdc49f48099a66396a403c0ef025520062e980de8ffb0ce4380475b872601b427a8da10eb51dbe3b786348ff310dc7648fb70be91fde1678e2c86d70f3c4a6836b0a52102c05380888d1b0b3c34647f1926a0ccc19d899100f223923f6c33706620ce44a0807911a11f9e4d08fa313891f061248239004d1eee10681848f63029405984488f432fec64384488f3b138c61a479b921224023c9cf21053d1e3e7c780268e9b1d346458a1c8f133d3447144d18f12287c26888948f13135c26488a085970ce408582ca8f0b22bc26988928ef73d5452e47779b561d921bec37d14591d6609387588ee703b40cd475f89c6055405a83ad1e791d6608b8026895b113425644b788aa14dc25b474d89a21324449411b80da046c27a8c988e9314c43088f8a83a7324416f82f5046e09146c181c70e5e189c0e9811702221c5a397c1c71e9d1c8e2318626841f083c64d471785be0bd41228c63192203b4095470d86ea1bce21b8e448dcf07cc27b4223866a0d0477b852f0312088a362c1db194e0842360c33b05a11ae612a834a8d6f0b3c70f43f585a60b3405a419f83b2052200dc1e302ae006c0cf83ef07ea2a2a348c1e5098519be1318d3504cd084e068808e8027004c10946678026199a234c01308d119a6009866e8cb7004c33443f180260fc22a6c0130a99071e00981c68c87004c6a04627802636520e9c01303a505ce00981728bc3004c34840038026000a2bec0131f1915260098d7c8a5b004c76144f780263f7226dc0131dfd124600984f6891b004c55b413b802604ea23cc013178507e600981f883e7004c0f9446b80263a92218c0131a2d0dfe00989f6857f004c7d7420b802638da0fbc0131c95069e0098de08347004c6e341a18026196a0bec0130ebd02d600980b482ab004c61240278026009a097c013183904a622684c9111103661eb8514815b07b479940a98baa293a050c52d0142381c40786d303422982050c1a3034e3fa203dc07707ae102a02dc64b0afa17ca02cc3331cf9015e21b837901390156088804b8026349200fc01302a9007600981231d55006e1058a888027004c00d801d003e13e415f402d8a0e1d9a00fc01f00250076009801d00961b9c313401d8026178400dc01d002608ac00d86e70026322464288091582204c403401f8dce18b200ec01d005a))))) (q (q (q (ReplayFast.packedGroup 6 0x34c3efc7df11de0cec49f47df86660cd446747ad92ba0cec48144e789ce07e23b7c5d30baa0ccc198897d1cda08fc167826318363dda273c4e70bc9144603c851089cf139c3ce85d50edd1e766c180788edf132405086e7861e174642b833310f1156e12a84f19a0a33747b544e7899202842ea83d9861e210419d88568253149c00840ad876218742c783d8814302b4050812902360042094c0ad0cd6028605085d50fc602b405085d30baa04a418784e7116d04a609480a10baa0c3c4578749113d07e62e985d511fd04a628f80ad825202b405080110baa1844380830d0eca272c7b7851d138504a62e880ad83f204a4278838d0159119e2c683ab070a119c5c944f183f204a42ea80a10c221cfc1878c21115e1d2444f81d310f2128e1a0863487b3252417a82f7048a25421b5c4e306d507e60fc86110e7e30843b741f98252028425185d50c221cfc1878c21108218d462f833f10f235ac38b41298142174c2ea86210c2228d4094894f14da1cfc39e8c210c960c3c45b811d03f2196c2178dc903da094e31a822f0be907e62e985d514da1d2452941298142174c2ea8b6d0eca0c3c45b8dbb17a502862788efd0ab613c40038129014201e4186830f010a1aa437380f380da3b9427587b901e60ec41ec87b10842094c0a281f91362082a373c55b09e2001c09480a100f20c3418780850d5201b407d80071dca043e08786bb84063b5c104808c8d5321244318e2510bd04a609484f18ba613c42ad853901420c344e682030d521d244dd46a980da13ac4d8813a821f043c09d455b8a721742278c5390ba623c21c6ce4f09e200741d58d2b04b20b8c08c806d04060e341a7855b02f5196e275806d1b263cf44b28219091b1234010804a8ba3148c008444389f6110c354456b89f608345e9806d073d15660f48d188a73091c17a84fd8c160b84171820b14090a6614c8d9e89cf116426e84e68293052440d8d3a89cf18741d8831b12920bda255c4dd0955132611f82cf1b0613f42ac829c894713ec036842700da13ec6a2861d07621ee41c88d3f08823f2432184e71dd2011c2b584a280ab01546484427841a2f4c1cfce8f03ca060a056c011015a04a62c380fb140a328c1c4846a815b00442ea8129122e240c1cf84d3015a242a094c01102520e7e1d88391028a34fc1c6c7b907221ec430e83b10b1e047432d8643027e34543d64129802217544d18129146e29bc52a80ad823a01b43088737073e02b41c64129934617540948a2d0e922872094c0110c2218c4359873701a617542138a4b12ea04a416f804d13d1109e30887010eca18c435986810e6e004408e80d300da1754213842f071a259c26482df1922314463180ff030e18cc2ab81aa871b1b5c0948e7108d60dd41c644278c2218c435987370022034c2ea8dc903da0e7c4b38427099301344f1442792ce184439f86f50e021cb431886810e6e0b7c6488c5118c6222407f81870bf617740d782850be90e7e36b811d00da04a43ee846b01fe0eac17d817b1a56156c5c1438d87560f3a08ec2450239034e167823f1c590046186801101a6174c7e040d3861a00440508e6d0a3e034c3ef83970719004618680a101a6109c07d851f00220e7c1c6830f10690e7e003833b1b6e001c27d8f3d04120ebc1cf401181a602842138539061a021428f86110e6e1b5c00888db11ba13241878e71106a0dd43ef40119dca03ec003838d002114e63ce80f304b6359a21ace230c1d004667686110e6e1b5c2d6830f10c6212443086bb06ea3fbc115835d058e00421c6c4fb00da0e32213c0a1084e175434f86b70fc5109e18680a101a61754213851f1359109e30887370dae1f8c3ef87b906ea1aec4dc43f98ba6247a1c6c20d0f7626c409840fb849203ea1b5c4610a7a3cba07bc90911860ccc46b40a1861a034c05080f70726174c1b5830f087e21b21b5c0a11dfa03de18680850142175406989cb06d603dc4cf436b9f4628ba07bc38d087e1f8a050c5d50ba6034c18680a113a603dc3f884730a7103de187886d01ee0e3c7d985a308e60924305860306d503de42d830f10da01b430889af139a268421b8ec903da17441fc40a1861a17542e980f7084e3b944d689cb11c6287c26986110142146c4e14427861a021437385870fce236447084371f463e5c46f88dd08c218741d883d91f9210d421389ce8fcf03dc19d86e70b0e0c340428007031e24c421b8a5d0c3a0ec41ec8fa31f9210d449784270f1311844e740f7861a175407b8ee513960c3c43583910e9226e207bc30d0ba6034c373862301ee236c46c88e1061e10dc41a87b907f103de30887370dae174c003830f01ee26ac434899d12621ee44db8e7106ea3fbc115835d0bde0fe207bc30f000e1e243dc886101ee21223c4c0070f1203dc3a489988f13063c21b8a5c81ef10dc07b46e7861a175406989cb133e0c3c21b886b0f722772354c38f1b25161600385398486126676683f3088f0b3c222cd5d1bb510fe27a8d92820313ec3f740f78c223b7c72240d381ee04041c785a30b1215d47d984431dca111421f80d30c2209242e987ed0e7e1bd418680850bba09b43738bd68203034c07b842f020214642e984470a3e1fb453088c5010a297419d88e111b23e8c46f44478ba6184439f8c21061a02142238a610a3e1f9c4e644478c66) (q (ReplayFast.packedGroup 6 0x24845338e1113e120b64168cc48e8f18443a38624905f20bc261484185ea099c1708256905f05c425c481b98a61a141a743e98d0a314c1a942ad855a2fba1f3c7df198a28420fac3e700460fa20a8cbad03ea2eb40a88b728e472c0c3918026844f2be45bb828516f5046608c8c98831b206c1138deb126e0632416c3d912de1f7a40dc2df18c224ec0c647ef92e621744b58df1130d0b163b882c50b91124653d892513ea1fbc53541e383c623ec4ef8955141609c40c48b58815f09e413d80a5015e02cc2484801914a14dc45647fb8d8632aa3f8c5af0ea51fbe3098e108fcf1f441a7476f88d620ba0afc25d1a55055e0ab815f16511d4e5618ab88b5f05a40b1815716be16bc5ad46839a1235340608b00808f011c403456f8ade1d4a329cbb5174a2c3c02f8abe83eb03040fa86830ca6353467f8031160d10062008f148a0b14141828301170114163fd8bcc82d305a428241b5847e08dc08e814d05d20b7c4118c6319223a3c66c81b517321dbc32a86a70626007418283b717b9134626888bc873f0e7c1a947478e8a1b543a3847d0bce1cda3e8c0a5015e08423d6c2df0ccd1e6e5cc830517b91dc62c685c91a260dca3b7cac91a9a2c4a32bc65706251d66162882c8e5f09a4373c2c906a107d606081f48d770d5c36283508d73295c29b8a6686230c4460946a9826e288a345cb6d08b91a2622684771c3a1b4a0c5c0db120e28e44f08a2b0af2062c64046858166335a007c1e91a62003a06ec0dd0891189e0f283528b870bd417b80451879134640988b8899319ac51f844d19e611da22fc6b905f5105e2e785770b850e862668cc4854b18441528cc4867b0dd470a41d9830a3634243818103b22da2191c2d51e890c5e52289a7099a26aa125c24b1cbe0bd41c4839708d50c261a08ca485ff218c15ac4d310d10a1e00382430ee20a72118cc93194a18cc3e885f0839f181c4a483a908d5015616f80548397185c3fe41c586661cba06dc61101b5002e191800a80a7014c0e541b7867e2dc2088c031039d01fe2688b96803b007408e812f024a01fc262801d0222080c15a411180fe1314088801d0cd6034c03684270d2e0cec094c79b09a6133447e407f803a0474097807f024b163420b407f803a0474069806d00fe033608c84e680ff007408e8111025e0eac069853900da19ac00886250e96192c03f87e707b23d644b7837504560f3c0668e2c80ff004431287450daa009416f8c511922318449d822b01fe063403f846712de1a143138fa70676257a03fc7ad13ee3e9c19d8966803b007426280ad003a1324088862100fe1a2c2918527019101fe00e84c905be3144631807f08be0e8203fcc511922208c092851903190076354801d02521aa435d8523003a0c24264802504f604440088621028e14043ac876f17d601fc0db828712dd06de308830f0c4a21443a282ff0e8501fe5f58b9900fe091c373407f833a0ba417d8bc7050e08541188689067a0c5c5d385bf036e2eec5898153038a00d403f476f94820ccc18788728eb33d9c199830f10f91aee29386a88d73011c6a345e78d720cd42f346b991d60ccc4634147909a3c1c0a346a982221324184868a87b30f6419d833311e51a2e354833b06661a2a354c6a9066a0c3c42546a9861e20ca1ecc943066a234a184c4c91146044416f84c918a2074c1158ca300221c5c31287450e861c1c36f851f07b20044705859d0bf63d9c19d891b121a0c2442243a18c420e8217fc57905fd1a2e18788368d0b1b545108f411c0e281c2338a4685ff113417f89628c4f004447c8a4f120914461b986050b9504462648110891b18741d8845909ba3762088c53902210e8603c84c507420322231c4610c4d117e2918716885b32943e48c92882b1d641bf82fa82530eac2c680230c3a105478784631f9234142168f6a822300440948110882b187420a87b884cb10847e44129823a04bc1d5806d0c221c04662872d098a04a41e941118222099222ec72d0eca36fc2f943c58aea182c754859c84cb004466284c5015a255c3a68b55112d04be235848c825310bc2f8412780223312088c5250096004466284c5024e0bd417b82370eb20e1c088412792a60b8408884868097183422f845d0095044608b81270a321d64097864307560dcc087ca03079502861d8861d08b20c6c6c64011822214e4008812900da03cc29180a081e7090c167826a814304a40888539002201b405085d30fda3b9407d80f3021d04a608885390022148c2e98129022214e405087ed048638341f982cf0726306c4008265078e0f142f183118d163022094c1110a72004429181110a72001c0948011014201e4288833706620c444254511802201e4042830f0d510fe61fc892b0666262a1fcc3370d0904a60888539025104461fc852302210fe600885d30baa028435c876f07f214444f746b98022044405086bb047e0b3c6b5835703fe1ae235dc7df0a3e074c2b5871689cf14a435d411189ce044403680a10ede27bc3f7807904060b3c40c826905820d3a3f7c0a10ede27bc2e985d500220fe4288cd831281044627380a1022217540088511071b080c6f7411189ce0e342ea80a10fce360c08882df18a2324402a823718c624ec0c684670fde1fc419d88f7086e27523f8c5d512ce063c21b8f968fdf245c19d89748fcf) (ReplayFast.packedGroup 6 0xee42058081021e030c091818f113e1c9c449408182d208043298c05173a2b345d48b17177a302c1f7808083c31404064809902e708043ea40f981be003405e80f9190a0fa41da40f98072037c00680bd06fe03b4078823f048e123c11b82450ede0964169825f0a0203243cd85bb01f205cc4a68d530a2905ce1d7851b0892263a07cc0c90a02151c47540df801a00e405e837f01da03c411f8247091e08dc122876f04b20b4c166825f045632241d883ad01b602d412e80f9093e12c40ee81e90a8a02640b988530aea078428280df03ea22ea0f0c0db0f3620fc19d873d0e1616740f088ba81f300e405e837f01da0b34169800d075a02d412e83b1191208fc123848f046e09143b78259058e03e413185bd1f25098e06d8263054f0044146c1f51089098e40b879a81f300e405e837f01da0b34169800d075a02d412e83b1046e09143b782471912036c16382f3047e08ac26284a501f2199c28d8263141e07e613b81f913020d7449042778b9e1754491835d1309098e01c8247047e036c13187df07ce331453884371b5d098e11f83c50e1602da12ec3491d2503e606d822b01f207d442281f98ba623fa0fac5cf0baa248c5348e1113e503e626280db093615d405b870b0b3a1f7c6628844816f1d2c39e86250441003601c80bd048e08dc122876f04be00341e883d3080a0e62006c039017a08dc122876f047e03e400680b706a61c5c007400d807208dc12280bd0ede08fc38b800c831f184c2e788590bda210a091c8af0b9e22c2087c10f01ae173c780410f81ae173c3bd400d807208dc12280bd0ede03e42808c850c4213141bf80ed01e208fc123848f04be03fc11582e91bbe0fa42b2800d079e0dd42de8515021e063c0f6834d02461f7c444821702b2289a091c6130b9e234410b8701144a362a087c2c7021e05a41a681230b423c0460a41238b422222006c5651bbe097c115842f0b7a1454091818f03da0d340fa825d0b9e07e4468800d116109763ef88890ea238c45188a8083f3184c2e788d10e0237243708a4d18e6297a0fac1f51e0222220fac5cf01ad063e361825904be063c10081bb86261a9c32a868317222ae20c7c0c30fe2035a091c2c7021e05a40f6834d0bee1cb439a87070dfe158c0bb88890b6227aa087c201182903e62628039017a0dfc078823f048e123c11b82450ede0964166825f01fe13a407c81230942063c1ba83c31ca6146c38b822b021d063e01c82cd04b208fc12380bd06fe123c07880f9046e09143b780db01da1b0c12f82c705e608ac1e7842f03ea06ec1978e9304da0cfc1a683490862063c2ff81f9141e02540bb831f122907e60b486531176222c1bc8898831f063c2c041bb885e036c16381bb04421c0439685f483eb03b42008f92837710bc0088580824700e41668259047e091c05e837f091e03c407c8237048a1dbc091418f8ba6175451a8a6d13f62992091cc79100d043e06d810f03f2088410b8d031089043e3a38221042e312c51c40f98c3a172466e84c2817b00e412f82f3048a008c095804b070e02f431683d1075200f205ec039048a008c240812a807b0eac1b6861f0c1d002601e801104420022041c33f095d00f62a3882d178a305201cc03918a200f43438262807b03e428e8c510072098c15d80f90a4e0bd43038629021e0324280814702460bec05e808318a2098c15d82fb05ea181c30582e1007a18a4306825507563e846828759003a344c1a783730e9e0e1414687ef031d02f62a3819d17d62e645e38bf1181e0a9c05e82011626054c0dd8bba821f0bd4303803905f6182c1708123007a0b8c1d482630dce181c306825509e23e8207cc03918a21aea004cbc500121d943b582d10dfe1574538404f947e29f420b8a7a807300e429382f502460bec303860b05c200f41f0825d0c52178c02781470a0203245ef83051735020e06485010bc6151c47580c90a02178c609404f80720bd409182fb0c0e182c170803d00d218341d481cf078e0dcc28e852903e900e609180691172051c17a82fb1a8e254c16786470c0e182c170803d07c23144166827704ba18a427e860d11a6149428c80f90bc623bc0878373074e0efc33781c10072004450782210922078c256815b07b622b201cc04f180e2f946068bfd17962fbc58c82ad00720a24041410f929a043a477c547182623ae00888d7978a3042469c12300d20bec2408d46895b1244588867288bf2f941808bf687c30eac0af4123824609aa0d3ca7513e626141998e2082470bd417182cd034e149c091845f10810f761ee83e103e9117e16686070c5218341d58fa109e214041e883d3070a10845fd41a7859a210417a86070c52234c1668c53034e0bec0b681ed18a20b3c27e88d708be036c472850101920f54217801d044237245288177116a12b451948e58c0e183467748d3859a210462882f5059e13f4469814711ae140406d8099003a0884452887f0a1a22d246bc2cd10820bd417082e3082a254c1d583cf1a2a3e82469c2cd10820bd4171860b0c0e18341d884f11e1d214e419884b10aa088c42948cf998a0f646b688d0902f036c40b8731118b1f7c1ec80e711a122e617a82fb039e13746a348b78c0e1834261851d0a95224e449801b13f922264f48a6f17d225d242bc52f01851a6e29f857284431a6c11088f4908b))) (q (q (ReplayFast.packedGroup 6 0x4ac076823f05e6006c1a8835718e2076c73f8081858209a203fc07f10261d3200dc03f048a002428f812b047e1fec17985c3048e08ac1668259003602b4011808103fe05541ea85210731020661d80db058e15441a980990d0a346462e8521038234fc0408011141e09dc45d408195a202040a840ad801230ec166820f018207fc28b80ac818302d40aa83af07a502b6056835301320cfc00e80c2803700fc12280090a3e091c00d84e31876187c0958c7901dd006e01f82450012147c09580ed047e1fec17985c301820cfc34285170012138c61d8ddf058e008c28f8247047e032429083e31a7e007424881e30036030a060c56d06a5017e1108047842e288c4838a2b096e278201fc00905ea181c305851f0a46201c034826b059e0bd4305800918a2147c3038523100e01a402384fd0c520b1c166805f028e00fc078833f069a346404c851703d215cc21780c3003a00442c087f500fe030444b40f1859a0d4c0ff815507a90306073874c807f002462882f50c160b8428f86070a46201c03482cd00be0acc163803f008e03fc060833f032e210426281470012314417a85230a3e13f4303862901e20ef428b8c5b0a42007424881e30036229434488988037006c09b8a0881e30f3c064c42f095d030e1108847100222b444c845710fd030600482f50c16147c3038523100e01a41668047041e0d4c2b881ff016a0f3c1d7884080bf138c05688408073138c0e7400d8c02053c57d8b7d050a2de2004c00d05ee181c3148039048a11ac64880f1028e002434280c318ba017c29385010192030429487a10621017e004800d192200e417b824508d608dc06182c901e2003c0a386070c52183412386c5032e04441b485150d76097c361805f1522078400882010a4a22fc45d8eb9178104460068c910d7600e4122800d19220bdc235823700121a1406181970d8a0b24078800f028e181c314860d04be044428081e107a60f4420d8514822314944a98bfb079d030e342860b0c0e0eac7e44009801a03c40a382f70c0e18a401c80090a4e140406483510183096412f80050185002600680f1028e0bdc303862900720914235860d192208dc08b80090222095c1a8825f02ae001410c83a707aa121c5fd80c90a3603020abc25f07a20e1c06485048223182c30383ab1a563f2412c881a801300346488039047e045c07882f70c0e18a4123822b098a140428c835303da314c2f4800881e3003417b82e3007208fc122846b1922091c0e783a902d203c43428111028622da088c6070c1a07a434840f1807208dc11f8247048a003417b8c9108d60b8c0e781690c0e182c3068e5d02e6178c31484dd01b613141d4822b04ae044412f851d06a605f40f681fb0022050c07887531026055c45d417d8bc6117a088c3a9069e04440fd820516160f7405a41738752172c2ad8f0e82d3181c31484dd01b6182c306816902e60cfc0088221194105ce31484dd01b60ea4115811709e20044787828d0a36283c7b681f882d3181c31484dd01b613140b486c5092602da0b4c62909ba036c26280b70c9638d208bc2cd0fcd017e12f834d00bd04563d083ce80bf151c0b48201162e2b345de805f1751012e26e838707520f42006c04b001a06f41ab404f809e285a088c3c704d1037e21887fb0815012e01c8245009604ac076800d05e608fc63186ba81370f2c2dd83108097037c006803905e608fc025809b090218b428c861f031a1aea07cc0111059026e08b8039046e10541c3804b01be0034123823f048a321432183ab06e60f5c08884c5003a045407c833f058a096c1e7842f02e625ac04d897a82e705f404d817314e105f652d890f06761d820b9c17714ee0cec5884115870e0dcc28c822107ae12b2088c3ab070e012c29283d10796096c3d8877081f30d3c6b987d104f1037e0068039047e037c07c8716821f044431a8797021d044650a80951245043e74a892081f300e411b8117082a13741d4851906ae314c6278f0481bf003435d4081860a2e82006c039047e003403c8080816322843938894810300e4006852704b2097c0408147016218b406481bd0132030e28e80c18a8e05ca058c00d0a3a003404081470182037c01c85270a02091c642825f016207ec2b2810f0c5231143108259048a0ba429480c3053206ea060c039001a149c0408501028e096412f80c101bf34646c040c18c5231140fd816904022e741828be0810300e4006817d022a0b4c12f83a90a3a02041e883d3070a1124058841f1d05020601c8245048e08dc166800d04b205f40e3852705a6097c17980ff0102030406f40f194d229d429781a681bf131464483b307520b1c05a856503f6004406f8367079e10bc2fa872d0e561b5461080f10b9e19ec31940f194d2381c51e40df8c1e127425080df0ea6173c2d788ba81bf29a445f885714e9020601c800d02fa0bcc04080c18d0a360205ec38508620f3a040c4c50072322412c83b305a60b3412f8247047e08ac05a856503f602040b480bd10ba22ec4c188c0817b18943a28707017a174466240bd92de1fac45e408187521224254836506e22efc5fe8ad1180e300c0608110801b00e412c82d3059a097c07f8237048e08fc12286c3017a0dfc3b7848f01e203b400680df01f23a4c12e833f069a07cc3948423075e10a428a81e10c5a) (ReplayFast.packedGroup 6 0x1546288c911046008c16f8c6303320024048802508d2286464a866b00da00bc628822b0046009464882df05d200f430f85e1001e0034262805f0799003607f814d001a013c0bc8039067e17fc62b833b124100be00180051432360c08e879d00aa3144648882300460b7c6318199001219ac0368c85005e13144c7805f885e1ec44a38047867e0c7201fc98706762492017c01d0036000c0028a191b0601546288c9105be19ac07f822b004a01b40da817900720cfc056802f14e21c9c52b402f857200ba01cc3291f5a0d3a017ce0b14ee132452d401d8036000c0028a191b0604743ce805518a2208c01182df18c6066433580250c22188400e861f0f5a00bc094837d0d2e17ac1e2402f800619ac002879d1b062864628811d00aa3244411802305be318c0cc801b003a01b431080250c3e1eb46e28469007a2a8407f86250e8a1d2c3a187070daa192c61083c513ee331419d87bd0461006e00180051b0604743ce805518a23244411802305be318c0cc8009004a01b40e983b70cb609a421787b1058e020c4a3400f81b61cf4385864b001e29c40a58a10801b178c565805f162900261ef8039068e3972002c005059e08fc01f4005801a000c29c811d025e01b400281190012146c33580250c5a036c13d80470456006c110873f0e7a00bc610864b141e18d419f8351058e17d413b843714e1011e006800300da00fc1668840807f0034001811d025e009403686e704c100be06d873d0e161cfc37a8e03001e03844f88a79039229ea00dc5e3002220b40178047067e006a017c0110fbe179c46283d909a61afc49e401b8022036c39f873d008e1b44385800f129e222418084d306c228da007ca291896284c3f5837914750036001811d025e01b400280090a36009423485390cd6003c092898f05ee37a44ad85150b7e0e7a004c003000a18b4335853901b601b408c811d025e0024115823f003600fc006802e808f036c650403f81b60884248884503ea28a2017c0db002220b434b812906fa103401f87090bfa167200dc3ab003a0f441108491108a0dd4480400d800604740978125075214e4004823f045619ac0368005023218b406d8965028a10bc1ba83850f622064163800d044221140fa8dae801b00442d087df1b5d00260028003023a04bc012806d05f60bd4007800d059209841a68009073d003600180d3000601b408e812f000a0bd4007860b0c0e0b5430682fb01fe18b4335853901b604640a6800d054e151c012827b0bc6008c0cd80db003600fc1108bc50cee2f242568e0317da2fd45d58acf081e0abc0e6802f018a34ba01fc12906fa1a5c46286c116aa1d943198d2901ae28942278b8a8037151c2f180db016e006c38788d706ea233c4168cc507ae1f7c46883730b2e0e6a007c60b0c0e0eac044826507a5003603683a9105e12fc5628964800b000c08e812f004a01b4275800508d2003411f80470a3600fc00781330d0a14541b48363022900fe00184ff0a72003411f866b09d6011c002851b01b6131411580f904421cf43258695007e0d4416385f30bea283c0708277086e1a3c148403f800604740978f79007e0bda006c003023a04bc012806d05f60bd404d8f78800b000c27f866b0a72036c27584c500fe08ac11f8047000a03e419f800c808f047403680cc800b000c29c807f047e08ac275854709fe19ac06d84c5000a178c07c8bc5051a3052002c0030cd614e403f823f09d6151c27f80db098a0474097806d0756163400e8221178a12443aa86db000a0bdc3038d2b01123f2412a84211a0a02f425683cf14920dd4738818a800b08fc00184ff003a088408e812f0b1a0eac011819b0a7219ac06d84eb098a03fc0bc8005008e0d3c059837504b214441b7877080ff000c2758547023a04bc012806d05ea01fc04dc6851a220224164826681130eac7d0407f8006393c17d877302f203fc17a866b0a7213fc06d84eb098a0474097806d000a0d3c05983a7059e210400e8fa104421084732804680bf195c05c4039870a037a00dc74700bd00361108bc519a50026303860d075213ac41784bf0ab237e2002c17902e20d3c0f583f48007002410780031afe198417d82f7192208dc12286070072147c23585230c52051c04480af007e178c291822b0a2e03b400d833f00fe17fc061800504be0d5c00681db0ade056c04d407f802201fc41640ed8a2e08ac262856d06a60d5c19f825f152203e4061403f8c16181c1d585c51a561d64671401b86a2006c12f83a708820f4a00dc20f06a20d4c16681ff0169000e0048523001200fc28f823f0e2e002401f851f048e006c12f8357048a04ac011820f00061cec1cc409b96fe2e842f782268007002401f801b04be0d441ab81db041e1a14001823f046e31c428f82471876036c19f8245025603b401187fb05e6170c115809b18f203bc30f84e30a2e0fac2b7840b022217fc24881e30622056c423888b00fa2c32088c351067e004408884d101e2315c3ef411180220c4426b85e701e31c0422e409b801200fc00d825f06a20d5c1078685000608fc11b8c710a3e091c61d833f04b6091409587fb05e6170c4c885c911020f0400e8517013502b651f8c571471026e11080ed18b61244061840b03c61aa404d84cb14921d8200dc03f0012147c11f8717007e091400482370a3e)) (q (ReplayFast.packedGroup 6 0x28a405e843d1f4a380a049c003010a18944b787450e961d0c38f864b184235bc5aa8c931bee08c40498272837b04c400181c1061a0c3c0de80850a4a000c30981cd05fe1fdc02d822b0ed21cf431987f30aa6153a0e6c62500b61d2a0dec0030d6e14940de868b10c5070600181310392149418680850c2607045aa8c5f124d07262908130838303dc46d8e8111c1035e06b833901ae0cdc4654131800617541868085007a08ac0988e0a805f00bc31a41b58a6e06d20c7c7f9135504ce3b2872d046638f2097c30d1cd903c61868fce807b0044057800301e200f4186899e807b02bc078803d059e38b4097403d807a02bc07880030c22063c396812f1c5a0b1c2d3837a825f000c3f140f1825e188c1868133059e00f409780f1038238b426280031f7612ac050851918aa10245d741c1825e04cc0e084d9059e000c0e48e2d10c1072609780f10266070426c8003059e07240368437044a02147d185191389072621b8c6d0a5e146443341c78e5a052a0e0c03d00060b3c1878e2d10d104ce186803d025e03c40018133038203b426c81171c5a0b1c2d3872b18423dbc28c80d68267000c0e484d9038e04cc43041c783921844380872d038e169c1638e2c838f136400181c710910726001803d1262071e5aa8084825f1754476803d0c4a1d2c3a1864b184204bc19c833702ee066c3d487a70461066e312874b0333192c0a5412f8c4a1d0c610874b0c9623b4001812f01da1f143e3827f046104be312874b0c961d14001819881e300440788003007a02bc097830d132504be078812f000602bc66287f70d3d03c618685d5007a04bc07887f70006184409587010e5a38b41638ed881e3000c01e8625198a1d143a5874301e21c1c38f864b184209fc042819b1ade1f14118412f861a000c05785e5000600f408e80af0fc618943a2874b0e0e192c042819b1b69043e319848b0b6503c60e3811881830004107808e807b000c28f80c1015e1794106803d09f615ac0368cb1021e3852060c51f018103a6496833b11b90306001812f01d21adc10680f101ee08241a98347069201b427d80c081e303a43088cc5098a08340018e2d00da0b1c3dd89b11b5e2d3c2178d9281d3000c05787e301e203a46b5833f061a02142bc845d063a1c1c38f830f0b36193c43041c7815203b2097c0af000604bc35b87e3038e1464186808508ba1c7c187886d10c2199443341c7861e18dc186808510c23d2c098c70708b904be28f80af000604c401e87e3025e0c3c31b86110e021cdc3b28709038e18d42bb85cd05fa0a920e3c30d10d904c601e8003026100f6001820d00da13ec01e4131998a03a61878116807b1eec4d8818302622d3c00b80e9007a079c25983cd02aa0b341768fb481d3083403681830f76356407484411bf2197c70f40299d9600a200fc017003d07160318c9c81c7067407141c181f205da0dec835066a217a0ddc931125204d449541b588aa14220d3c339066220da0ccc707010a39342bc819883373d2c0a589aa83331c7c23f4197829621a20c7c69f0e010636220853f1ab1062e101835682fb04c40c24179802a007207bc0f7038a0ce432041738c2232820b4c2a308e20d5a057c0af02af0b3c14340af815e149c008800302d202bc03c830d061e055c6b38f510a3a006c237806d0569055e66286250e96192c0ab4169802202bc103850a82b70e5c1c4847882af00a40a5814682a30dd47f7414792520ccc4c44029805224c2087c9b1169d035e497833b11bd02be0578baf07e6001c22340af861a02bc06b80030022043c095811d026701b413582c7017904ae08c84d301f2238208ec30f05fd043e06b800300223314312874b021e192c0bb814b11b1035e0578003023a131409580d7025f045c26b811982320ce419b88c681af083403680d7073d04ae00880f18c2203c206bc20d00da32c44d880d7024b006c00b8130823b004408e812706720cdc3d287a30c4a324c6118ca50e960d0c1a2886e823b000c0088cc50c4a043c4618c930a160a2c14781d116090466495833b11b503b607688d8822f045c19c83371065045e424833b10690456466833711c103e619d80f88223021419c8f630109043e3a18c210e96192c19d83390f6e1ed411840f9867224c2077c30d131903b619d83391251037e30e852c81af298461a40d3899e3dea051c0a3084903161b280c4819b22b41ed888a819313846c640c79422299c1ed8a7a818b087c2c840c380820a6205ec6110e6102e648e8907098e243a05bca3306f22832057c3930b5502b630987568137295c51c87dd14e1022652c8a3d098e29d2041c59f1bba15dc53e407f8aee16d202fcfa50be5015600b801a809f2fec135403d9d3a3a3a01ccbbf02a62e82017c3010ce10096302860306e5008e2e7805a803b0a8414e401b84d6031c133400f917e1e5c45d400d8aee00263098e50800b10743d040038006001470f8bd3059a13ec036820d0306079408e842702aa196a002c0030cd6001450c8c9501b61e746c1811d00aa3144648882300460b7c631819900120094234822b00da006c01e800d0022003c194833f1942007432183670bfe0f3c087828301910076650803f0c6a1d94383871f003a24847178980803b37746dc83750d39003e7d68c6f04d1003600e801b000a1e740018d83023a) (ReplayFast.packedGroup 6 0x275c0a880850af214944d281b50a2e27220a8c9b3020a04b42658b1f164a2c9c2f78571164503ce1878c3b061626fc29182a70a3e26cc71486d71d6a1032060c22b02a1017661d830f0616148c1538003137e04dc28f89b3020a04b471484cb0dba19d402e80030a4603cc2eb8521134a01f406040f3800637bc079819f051a2c9a02ec003061e0c2c153805d02d607b46f785d70c8e000403e852113490a9e185830f000623a2150c7e305f2275a146ce6d051907c600189ab03e20c2c64a889083e328cc18681f08497076c5ec41f1800626aa0e1c27105b6070a0ebc327199905d618b8174839703ac150412587b61d82019c00313b6092c153892303961cb4019842f01b33db42fa4033854e00cc491800313b6185c06c8a7506721cfc61086330a5e146c534403380660366125800313b60c2c5e988be806704944f9824b054e29f450a800313b6248c19c861714ea10dc39e8715006607b40eb855f06560cb4295860d04da3e8c2ef80d914d100ce1538a150006276c30b892306721cfc610873d0c9629d421b803304fe20ac0d485e30c6a14cc2fa8bb906860d140f88cae83af061c153800313b6248c19c8a150c2e29d43aa86cf0cfe10dc0f681d71d920e8c0d584c5147a03fc22d8519090e29a41ba8c4d14f90a9e1258a7d0e060a9a125c33f14fa092c4918523054f29d428e8a691f4614a450a424b8006276c30b83391941017e31a87690c9637f462b805f063907e60f781f8824b00cc09281d30496276a0e9c33103a3185c159412594f20a9c3098331056502261a08f68806702240198923056a29d44c2833b024a285403e84370006276c30b82d7061622fc0e88a791baa074c17880ff1c7e01b427a837503b1074e4c2803312460cec00189db0c2e1a820e8c00313b60c2c45f808900970e4c3ad806d09ea116403185ab0096087c33441258a4a02261538a3d0066248c15a89850676074c0928a59011208f2092c03303a60b5c51e86151246261419d82b914f2049439b8c7b0d320bc2092c033130a248c50a807d03a60b5c1748a3d0c2a0cec39b8631061631ec34088bf09d60bc47d581d1045607b403680011362049215cc03303a60b5c1748a3d0c2a248c4c2833b1baa354215ac9850066248c19d800313b6185c16b82b514f2375428f81d31aa10ad628b8a69130a00cc491800313b6185c19d851f147a074c39b844f05ae31ec36b850705e2191476242b386823282019c52300650ab630b87368067261453e807913e600cc153c00313b500ce30b8bce805700ac0198a96854b322461d833f068218a464288770c0e0d4c28e8329033e08046228c1b01550a8e00188690c2a18d46508765066e1b5442a8f1117b622ba150c48317cd0a662e789ca852b21ac2e7886c8523132c2638868851b06ec4eb428b83de158a142c01716d50a0e281854682ab05541d684e307a509ee0a98938839f073c74388e884ef125c1818ce684e730843688635060201fa0fcc4d503f1070e1a081c2810f0b3c121808684d30134132c3410ed9098e2c38eb3015d04a641a884906ba218205cc129017106060c0863284c3185c19c873c84bb131c0a7425b8c2a1cf212cc85d04e221fa126c3b10c3a0c6a123c87113a213544d942458e660d5a11fcdbd10b908de01080150499031e06386728467055434d422791ce1e4a112c52f191e381a0fcc1f91049088629585088433090c0fa41f9991a381a043c087015d07d67d980ae83d709b47e641e38c8e084c68f826a811f2174445812d020a023c33c884683a3191c0e881e2822b00a407c8079022904ce3088cc50e0204ca03dc5f5085e10dc4d2838f1f6608ac042829500f638ea0f4c57f1bf501060208f3883cb14c432e41e397fe06120f0c925021628fa0e9ca3d0216248a0e7ce871ebd054e4b0810b11a9002619b8008829f1134298814f02ba054c71587dc829f11342ae880f0df6053c4a540d38fba323406941cd8b9e1fac3cb86710e0a1c1c1588c210e5a18cc2f885f30a6a1ac20e4c6a3186106f615c86ae8377173c4ed41ad8cc6265419c88f48323064449c83331329064619b8331128900362e7822d0019063e3bb8d84830715dc0564181998e1aba0bac9d11cea26ca09fc04b0a9900261168008808b011412641359dc2060c0ba81808013184c004410f8e221d94087413184da3f3404240f183220cba054c0030baa00bc054868d005e04c40c780f0826302a40178203059e0d3c19f830d0fee08ac62b8084815300bc291802f031e02a4078c527061a03c41878637026a2182054c02f0a4600bc29380a880131cdc7b08008815300bc0c7820300f202a43a28625098a051c0368183027e04c2054c30d0151063e294802e828f0c3418b413199760d4a054c1bb10060b440e681bb028e200c054898a8257077c0a182e7065500be2ea802e812707b403b81ac805f00bc2928130805f06f40018093061e0724186808505fe063c095805b0fee1da411586330fe600bc0e7865881270c341848092831f0c3400181d3031e134c1d089a683a7184c3808765061a000c05e82c71c5a08ac0178c4b067a216a0e7c42f0f72216a0e6c98d09a6262a0e0c10b05e106f60988525037a0c5409880030a2e0c34187808501260bfc0e0812b00b61fdc3b4822b048200bc31a885b067e119c2be41c18c26)))) (q (q (ReplayFast.packedGroup 6 0x53403485d7000226540c8834105b603cc042402b8bf2070a000c14d000600ac4eb812300d2011c04080010bae021403c8fa3054e078c4e4807d0a320172023c14d1dca01ec019402b800604a44e8808b01020534059859300d200ac02381bb03be10dc0958c211b0a18d431989bf067e14ac29783b1065a0cac4e48fa1080e1e22095c5d70d961cac74c85f5039e0a3c1fe85271cc5022e094814d000601a429485250a360a9c0e7808b048e1f844e44129829a0002059c003132a0b6c034814d0bae184c0594069829a00041678351029a01a40958003054e055c0308c5f132a0d2402381df0252050a095c33f0006055c4eb826d1bfa0212067c6c7053d01a6001814d02ae275c1678069132a011c0ef8085019e0cfc1a48dfd028609b4094c2e7065d033e1a781fb025501a6001815713ae02141a089d1059e37f41368e3901023e8c28e89c8808f000c09180cf008e000c187830b00c2048c0348437025202044ca8c5f0a520a9a034c099061e000c185807b006604c4123808b024601a454880ff044a272428e812c80d30ec430e858f00d2286c06a4129861e01ec0198003061600ac0918047019e10dc2f780810a52000c098808b07620a9c082812d03de07e45488b2b139201a40af832508c5033e185830f137e04dc26785310c6618e43b584550dfe2724623851d054d011e001830f0616048c0f68047019e26fc26785311b3a1582067c30f00060c2c03d803313ae00ac098804703da0184067812882630ec430e848d09ba1f32094c12300060c3c0f6830b13ae026404582471cc6158c37c86d51cf211f44e4851d0209033e187830b0762187409180990a4a022c12385630df21bdc36a8c210c6a0bf4067844b1d36130a067c6490b2a11d2023c003061e0c2c0918099086e0204292824703da000c0ac851b139100ae001830f025202042928003061e04a4040802b0a5204c2015c003061e0c2c4eb81290102011c2178099048e022c03d803302c2122430e83b10b1e00ac06780690a52084461f81dd01ab0ec430e84c311ca182439140cf87620f3c1ba8dad0e5a17cc163873a8057081406a80cf020a04b402e8b4b152e00ac6e7404781320c3c001830b048e048c02381ed0ac6380437e4161848e26fc0cf850112f1011e001804702630c3c09182a7020a04b47684047861e000c1858047058e0b3c2fb85d70e5a200c4518994808f011c1a7412986160c3c00189d702460264094808b048e3d040e3412980060c3c03d80330252048c185843707da02640b08bb702622ef420f8bfb06ad0586185830f024601ec0198167026205847534131800614ac2558531137d04a6091830b061e10dc4eb81ed013204a40988fb102c3066437e4131861e0c2c0918099098a133c0b089bf0a4e12ac05084850fa206845a841298116091c7a08e7680f716b4185830f000607fc31a87670ed21c4c325807b026204a44eb4131902601fc115824f0be504a6001830f06161da43258123029602043b2871f0132370423985750bae02142f185dd150a3ab4717812880f70c2c18780030b5a07fc31a87650e3e0a340428fcd04da0fcc2eb8ead00060c3c2d6830b051a07fc31a87650e3e02147e6826d07e6175c2f187690c961a4c091809902620d1c1a48079054e073c0f78e2f00f62a0c16381728263000c18585ad051a07fc31a87650e3e08a409881df0bc62e1a098c131065907fe187800306160cfc1818301068226540ff828d0466077c107832a846708a42f18b748453306c194820f85ce04ea0ffc30106060cfc0ff87ab1742306c161896d065107fe0ef832d1836178c5f241238132048c0bb830b061e000c4e84177916a0c340018868824718b427981ff06160264314861b113a32144588891089a05dc0918305060622cc16b86170afe141c35a87670e1e18ec24a85b882ef18a430d8148824707fc18580990c52186c44e88910c5a13143018c8502ee221c6e081230bc62e820bbc44d05460a94165817683ff0264001816b90d218a430d862d098a13cc0b541f7990a02640edcd6b059e37bc0ed87d102e72f6440c416b936e04dc0f88615089a18e432c851d02ee38a436986d71842103431a8931067e35aa0aac4cf0a6239620a8c0a90fc504a603c82a6816b27fc74f40998132000429180b51876211a05acc3b0002026405a8521111503ce3b68e7c816b02d40ab80011876026445d80b5000635ac438833f0672184c65040b58132000405a8c3b10b902d629183ed03c630ec00180990a4601f428f805c8133000c1868521013102ce1a08229010902660008523005e1f8c01e8243022e08ac3088129058e0d4419f817281170c2c4d940818616269202ec105104d0006187805d09ca000c1078523054e0c2c0408099000214ac29f853d07ea27241a8833f03e606b44ca81890ad1000602e84e500060c2c0408099041e148c28f8eb5000211041fa835103e606b415989948003148c001805d09ca147c09681050616020404c80b300d2138c10782a70a422694045800100fa24e46b582cf050e0a7c0fb83ad079612ec69f81428167138c1ab82cd04660fd204cc4e303fe15042b98353077e202a040c4e3041e026405980b507ea02041a8409983fe189c04c40b38166055202ec003061e01742918c3b061626fc09b80f3127237bc1678007033e) (q (ReplayFast.packedGroup 6 0xc2c18780010c5a1314013855100ae269c49689990c2a10dc32e865901060a2c03540838df238bc035c51d11b9015e013855106160c3c000862d098a0394013830b00d500e6185830f000218b401c805709d226e202bc02706160c3c000825d09e626b201cc30b061e0004642862d029a020c01c8c8909e607dc02b89bb01d2047202bc0270c260c2c18780010c5a13140a781191ee900e6041830b061e0004642862d191213cc01385e3061600e40aa852900ad020e013830b061e000431684c5190a173c64484f31376053c4d7406b829e265a02bc9bb1332015c4d3402786160c3c0008c3b00d10086067834e801f003c29384ab004a147c28c848d026205042a58c531bdd003e293862b02d602a401980a10726000c0308395070e0dd428f8519004208ac007802702c605b2010c527014214941678168801f116429284dd004a02841c98387000618ac0b580a90a4e147c28c8485072a008430382cf04560dd4062824501061c1437a803300d6003c1368df702e1003e11384f7065e0cfc0ef8a95001d0316115803300c205b2010c2cf0042051c06280fd01ea207462a879282db06b40b64171965e06020b5c0a107260094001862b054103f614b8ccd0fce09f2050c2cf1336149c01280a10a3e000c142816b0e5d009607e852509ba266c28c81710226116440f846d0a4e1fdc6f783f118b20ea401284be82e3280c26085c081fb03f46b5416d830602265388a67011227c207ec52709ba149407e880b02da05cc342817082e70e1c26e80fd101605b40b9838708b211b429385250a9a09d400e417388b211b42938525003a1b1c00582bd069609d4584802682db03f41c3816d1d2e04f41f8416d8a32147c26e880b0a96107c79e40fd81fa0eec1c3823508b211b43c740fd8a4a149c1d6816d02e20e1c22c846d057e05cc2a68027027a03f40eb801c82e711642368387057e008413a8439065d05c66548d191a46068c14d416d8776137405e416b86a2092c1ab416792d602a44b34163843a086c7848c6482bb119421a41478042005463c852c823b09cc74c404788aa011a08ac11d0ad6045208ec11d0006051a08ec00302ba133408e415d822a05741c98e430eb503a60748337067223220aec0a900062e7a08ec30d00d1045604c8003061a3eea07cc5d5006503ae2668eea81cb01a4267812a808f133c4b8403983da053401c815d16ae048c42680eb02da12246a78bbf182a155c2aa8c0d18260f242538ad11806058c20c80030b8e011c5fe40bd83fa3a1201bc037190a045201bc87b023a03e40778115006e14c42748874806f047426280f901de02f408a87830efe18cc3b287670ed21b5437187130c96052c06684e910e621d430a87dd089a39c407280370c7205fc39c83070b690476316811481f330ec08a40bd822a03e405e81c510f103e6001808b023a03bc07c887d10e6059c2268615022a1cdc137887b0afe141a08ec87302ce02f443c844d098e154430a811502d60dd46788095023905ae2a88e0d023a3dd20b3c167022902f62e780bd0229059e6448874822b03cc43f40f98a46069a05ecc8510f5007e010801e815f184c31840a189ba028204bc8091fdd01a6042802900d2272c04b821913a1025e01480691396025616783f304861e02034c0a913a201a44db80950a4a26742bc81b50a32270204ac0af136e025404b899c815f164c14c8c851399025e4db81f10a36270464a808b0522025c3708c72812f07c436a85291c52238204ac1f10af23ca42154069815232244e840298052274464a816a805301a401489cd0ba60c3c4348203022a1844650822f017901a601489cd0ba618443e987d711c203e439f8ca1198a380c05e8f8b0da20aac0ea80cb082619b418086c90b6a16dc1af848b073900a603480291c8501a605489ca80530e3c498806900f203bc01480850c2218c4359804c80d302bc115899d126202141ba861111c2025c04a83db04e22704077823900d2082a0b0c6171e8d03be001898d01de27b464a816081df000c0774161861621da0afc22b045a3ecc53341598616272209cc3770e3102b62bc80ac819b149c06684f309de13d426e8847116a2294001808b0c2e04a619c8f74819b13bc27984f5019a05da08ec08b066e212c03c8116819b131406680110c4a1d0c6108d8509ba13d4292888281e7000c186808a819b1314059c43700222a32045c0b3019a21c408e886b0116147c29380f2819b3e6c059c0b30132131443188690c5a3952059c0b3187602cc6448128816721c40088871016618943a5864b019902ce1f680b3027232241f680b390e20474059886a827330ec094c15910c621941488ac717aa21a409c811d025221c209cc3ed089a1df43bc886b1dca370443685751b0a02140c786390eca392409c86d50e720d6c3ee82dd006e18f20acc86310ca0a444348861025710dc0f241298b26218c5ea8869191221945638291089a321443682950aee361431c87650ece1ce4389830700fd043e1bc85770b9e1abc2158707021d04762c9815081e702bc121801110c221a421b8611022e380a066c8610132065a059c8610117022c05986250e8a184423988491c5e14a441a40b38a4a026408e408b8ba617544368ee510d502062d585a30b121f0203dc0cd118101a60108784808f05c40e540018006) (ReplayFast.packedGroup 6 0x35c007808f019f2f147c5406780f601cc00189c9002e299c48a8a2b01ae114408582d70e6e0c2c63d801905e208ac11687f712e5005e039807b002e282c06789730006272416b891508a2035c0af87370a4a31ec0e08a2a802f01ec03980cf12e6245400189c908a2035c00b8a630616006421b82d70e6e391463d8375003e28ac066806d0b56019c0ec401f82160bc4115806d1fde007c00d401780e601ec48a800313920b5c22880d70e6e31ec0ac8019041a147c515810b05e208ac27d806d04d603f413382cd002e03ec12b40cf88e6161203dc011019e000c06b807b0272331400084c5061a022c0fa806d041a092407e413980220c3400180d700d23a044d440cf80f6000c06b851f00220c3403481331dfa271203dc02f000615ea039c62d09e613e464a84e9019e01cc001807b098a04e40a0c001113504e622684770da61b7c6f685311e621c9a067c003019e237a06bc00302720ce406b81411386025410c89c8828304e419c802f1392033e3168c9509e613e4274808b135201a406789b48273035c46f8139122a02544888141190a244a0a0c2eb102504e618688de81f3173c07c4107883e10a479e40d385be35cc197833f030e31da067c10701a501fe39b8ca105a2380c7c587130e5a075403f85f30562033a09ac7210ece36946fb4131800e0fcc0f58032823b022c19c8838821b020c00c410393e208b44ca40fd936205f207ac7c100da26c2079c00100e1020603480110fda0e84072830f198a022c42d81b30726044c04040e5800603940008c9511410396072800313750396186803280270e2c2a6858b0b46004c2d240e38c3a38541d8858f0c31009e01381cc81bf009c11840d1804e1d8a067c0270d6103160138cae817f11841d685430971029e27581030762160c32140a180020282052c001111d01ee03d8598811f000435b801880f7038c185883c80e70c2c447407181e6006202ec1f1086e27e202bc0010031010e00180431cf2113c36986e91aaa015c0428b2f0596148c49240579cf21b6436683fb0dae320c30a897700ae01a439b8523034a23a202bc9771cf21b4c36c8c210e2a320c0c380570a463d0c2ef8635066209b419f832d01dd015e73c86d90da6308438a86d71906061c30a85df04da1cdc31a8f570359010e02186cd0e3a1c545358a631392176c2fd82cb0a462452021c6d908ea39c473c85fb14d6009c40887690c6a176c319872503aa1b3c1fd83f70e3a0d0c05f84330ec5006600c85191182010c4458099116a3e8c45640438a4a006602180190006022c02b88470672041430b86310d4a3c9411580708087000c0458057108e0ce408286171efa000c0458057108e0ce4460815711760b3c14e826d0879006602b8043003221741678f188087000c0458057108e0ce408286171ef90066445800300ae04b40828847003209fc03e808f00ba029406880430c7e347c048801704f22cd41f78b39168e0a0459f40578a52006428e807a8033015c13680190132226445a8003011601cc39287150d9e098442380a71d9a22ec294864d1115029e04c88b500ee33947304073918232cc7e688bb000e00ca02bc01907e622ec4608099116a000c0458e47162222b419c851d108d006604c88c10006022c30b885d066e006402b8259051201ca02bc8c110ba000c04583371af5006642e88c1003208ac053825900ad029e115885d0006022c19b80990c2e01ce03c81051e4d015e001829301150066001808b10ba0cdc04c88c10c2e006403c82591b4d006642e8003020a04b402e805700e6023c0488213014e00641f28b3705022d12039c003020a2174038800301160cdc037c6171e4d015e001805d020a2174045833700de01cc20180571a923c9202bc8c110ba000c04583370c2e08fc02b85a880e7000c0968105166e01c67d9823e80df000c0968105011e024405280a7002e006413c83e5167901ae19b82ac80832694474807d1271009e013830f061a01ac05480c50006022c0678243027601b40728073004e01c403784c50c4626c41018041026a2bfa067c1f5004d01ce013830d00e6009c054800300d61f6c28b8069019e06a413182390492037c3e784cd01cb004431240df8b0e168c1c480de819f009c77584d30a321f2a039c003019e1f0c1328072819f0c34013407380e201cc19040c5804e000c18687da80eb000c042406b8e8a1c7c03a80730bbe009c001856680af15d43df4039801e07c2013c0271876009c01c883100ea01cc39285de807300e428f87fe8073009c03880750de2143c28b8814804f00e40138057102a01c403a8d890dde1c5403985df1061015e001862d192a015c035800109e61e2a035c06b011618b403a84e902721f3a035c07500e2143c37786cd0dda1b5c31684c51b2201bc086810b0eea14a4672878680af32540008794804f00e4410880d0c5a13140018069004e201426f84ed03e21e640848d90804f18b426280710a6e06e4013403980d618b404180270106000c31680390a3a015a01cc62d0a32028401c862d00e201bc08584bd0cfa1b5c3ee84ff09d21e42050c62d09fe022a041c003000101ae035851d0f6501ae03580030fd101ae19c861700ea01cc6d3883080af13fc3ba403989fe1e2a013c4ff0f310006185830f000218b401c81570c52180c30d8dc109e6))) (q (q (ReplayFast.packedGroup 6 0x1c222403f88e600f601e8523007a001401f808f0006021430b898713ea0ccc669851d165d00f6002803f13ea000c04289870666249401e8a3f03c201940028987124a01ec50b807d007a28fc01f89f50006021459681890103145c00b407b8a4200140018085007a078451f8925007e27d44c3833300cb01ec53b403d800a00fc4fa851f0a3200f201fc003000a00fc53b8987010a0cdc02ec0050c2e328419f805c807f01d4002855100f2249401f8065147e078403dc00505ae185c4c38737061631ec00c82f1045608b4010807b1f66285a03dc6170de60dd400f4065800a0b5c30b80650aa201e401f8925130e020c00c86310d4a01ec07f8113023e0bc4115822d004214942a48a170e1a16a203dc005019214941ba86f3142d019603a80050aa201e452d8617007e3dd202ecbd300f500f60028a77002e088c492403198f63c92017c6170e6e1b5c63d821701823b72015c0050042185c39b86d718f6000c10b823d1dba015c1ba822d1c2a059a014c0050219009628e8016802b01b41018c9902f613ac2738015005500461ed8c290bf6176a002c00300020c340458011000a1adc034400580220864017830d0152267c21b89d9000a0674017803d00220904000830d011601b42758025001e03f2008c005033a00bc01e830d0002022c05486110022267c499869f046e1c04396802900d21bcc3a4803106ea26e470a89d280530674106851f1d160402008c30d005e00140ce803d0002022c008802909f6083403682490a3e03f2008c05d061a15440408065000a00bc0ce8011024e2a3421b80ec80cb15442628587000a0674017803d00020c34045862100da0924032817501fa02243dc80bd1d6e095426d40658726385408a405d800a0c34017819d007a000404585d300ba189407584d302660464074806d047204fc0d9405d861a0014017819d0e96192c018c5d30266052c076402f861a000404580a907da1484034806d00ba00bc772838f010200442f1808517fa2b4401880650ca21af41c0838306b6134c6b6402f80ba0c34000808b0a4201a42928005033a02a4308802f12661a7c7178e811b160294736405d80220c3429080690a4a02a410c802f09a61f6413f86250e961d0c3258c2101bd001600080a9061a022c002852300d2017408d8437010e00bc26980b2814b14ac2978531002e14ec4dc40878002022c08d852300d218440438079002202941fc8e02814b00442698a8c80bb0004186808b0a46046c18680a912b20c34042808700f214a449489891c4a265a002c001061a022c05488e30432001446c8dc11dca110c292860b0102004401488db0266134c02e8624800b0c34000808b00da0fb400880a5014e147c27a843f000a0f42053c0a911c607d41248001011601b410c88db085a131426980fd041a00a2052c30d002202a4471821903ea000404583890726029446d802909a6066a052c20d09f603d2044c08b10b6029c18b402f800626b2012c20d040600bc04480250a4a00f4335869f01c604bc1bd830d0266274a044c003040600bc1bd8003040600bc0f6830d135a134c04489d3025e1894771874b06021c3c1b080848113134c3dc842f0ac6004463340218112148c010409b8a32005a044c0890043248401089f1014a185c62f4089804227c405283310c2e0222010c09b0006146c010409b821a000c04d89d7016a248419c80610cf63e2a05ac5230a52031a04dc20d013608245e9818d03e5026e04d89810006275c19b80cf016a1ae47c540b5816a033e06d80610cd6043205aca570a2e29c4298809b13021474490833b1f15026e52b800300c2275c04d851d0a2e24840948a70813729ec00189d700c2295c00b86b908aa026c05a852912420ce406740b594f6005c35c8a5708aa031c04dc5210d1a284461b892080ef15d41108ee88043015c28e892113ae0ce40308a110a2e29c428c8a39021618c43fe82610eaa1a0435287650d9a1b6c04d802105ae0bc411587f713023dfc1eb8e9b1f25008619c8187035e06ac03b807d03da260416780208113147404440a58006275a047c34113e901ce26a81090449015e0a8805680bb1d0c61087450e3e148402e40678a36005a02ec0f702223e7c3f6402b8e820d4a00bc02b191200ac00b8067038a14a43168c95098a13e4039805d00060c2c4da405d805618b426280730246097402e81e480e7229c44d812b1109019e0158c3b000600ac64a80670002022a033c02b0c5a13cc64a8067028201cc000820080e700ac31684c500e607c44538137016901ce015862d098a02947ed82d7002e14a444283790eba15e445540678056325404188a8805700ac001830d002e000404582030022142a015c01700e6299c309800300560004167801904060d3c19f8ca1000600ac0008019002e080c167834f067e27240398a6700ce282c1758a6b0c6a1d9408d87071d1228aa039c02b00ce282c00b8a6b0a46298c21b82431d9a04c403b87250d9e0ff41ba85aa805725cc03989e714d600ac001808e805729ac4b9807313ce0ccc015408f93920b6470d407b86160062039c8a3002d019e29480178006035c039845100f6272448a82d7002e299c033808f12e608b407d8a630e6e31ec0ac82f10032033407f806d0a4a07643868a0a81f7147c033408f80e601ec033800308a2) (ReplayFast.packedGroup 6 0xbc4115808300e201b400d82e51f3901262bf803585aa3e72015c01900820ba40808617001e029c0458105005600cc2bf82d704c21d5439b81e91c4e02dc7c58ca10e1e1c5433f8c7b08a6061c0ea8343060238ec17884bd074616e410a80bb006a014a015c00f0082041404582e90202185c02e802b011213147c5852f076214ac0218ef08083000c020800f02023ad439f8c21009201a43198eb50e7a192c39f8c2103da155c1294049801e3ad4080873d0c961cdc36b804103da023c03b80811c0e013c262852b00b615cc19f842f06a901060078eb500820404024806900c6003c75a87550dfe01942b18067018d01960078eb50e7a192c39f8c210aa618d43e485f480c7003c027ceb51f150126034800f1d6a3dc2023c0ad0031004e0328e45008d003e28f84dd002618741d8800f0726025a007c04909ba1164009824d0242149c707816f0956003c29287b901c6041c0274013809218ac00180c100c6004c07940c1800618ac00780db004200cc02480ff0a4a0034019802101b6018439e864b01f2052c06040db8212027c08040498c56003c26e81b31b1a149c01083750006040402486ad0065012626e809b08b2147c70784ab03ce036c083804881b718ac00181b300ad034601981e90031032603d810b00f9031e0938068816f07a47c48ca0813f148c03cc03900f10036044800d00d100e634680250a5200e406380210032027c05a83db1f0e36e458880d70e42003c38486d7016e07c47448ec5045603fc1778da90021027e00c80c7004215e4309852f1f46027c05e800f0192113c616852f065a0cbc19f82d50e35027e22a8d850eca1c7c39c83230bb900e60638021030e034429480b5003215e404f83db01da35d401c40d1830e14a400c852f1f4618cc0c98765017a1bac0078fe90191031e0638007800e00ca063ce0d003215fc11d815b04160cfc078826d1d761772048c44d08f5023604883ff01190306063811301820cdc16b81c8817f0f6c00c402f8ad60262015c02f0055013603a804d01b50276094806480ef000c291851f01fe30ec1ac80f68083016c19f80110202011c29080410c621a040d8851f17a603da02dc01102023282024c5030a95005e0ca80168087118400b4023812a0442008c01100c20084021873d0032008c07c805a8047010c00880610e021d9401184a3014a146c02440238032010c00880610e021d9439e801700422c447c183db019e030401180330722015a021c09d002e010c07e868d01a1010e07580c1013a005c0088061004202fc04780fb003204bc227857902320f6c7c380330a1201a402180cf0a56131430e83b1096a01dc25d815d0b96356c68282550ebe050a075c09d002e1484068c11f00d1027604e851b0181027628183ed013a0124092409d8066004401080f9018203ac05f808f01f60064087809d030206f44bf8437086610ec0ea82af01a102fe0608011004200642bc800f019e06d404d40498a320044010808f01f6006402480cf089a04ac26581750d6e01c2024c0c1011e004401080fb0c3a0dac1d88069086e14740998131098a395405f81451f920d9c024413386d601a404781310fee3952098c36b00d20ec4230861d011e011c098807109d605940a2806d1e7e02fc09e8b4f01ba0612098c28b191a2462095c57908ea144c36b82d502690046003801108e600cc00c857f018204ac06781b5002e04c43b48d850a2e01a2098c57f036a005c12187151f9a09b409d851d02f104ae00c8033025604c439e87010e2a1d947cf860b17b504c64de8eb4825700cc060862f0262005c097812a8263090c28e8498825f15fc33283db089e1c846ba8ed31e91049628e80fc8023049475a80a50022317c02340118a3a0042092c5190023005c008811f0a3e01a2008c017023e01a4008852301f900460478eb508e6030400b80a504b61d5438a86f1003204940088319185d04ae007808e8253006413480a4824f10dc060411f8032046608f8119011e113c75a852f004215e43198c190eca09b4375873904a237d416a8f530149047e00c852f0c661d9438f811082333e8c29280c0804f009c0194115810e3e4406d4113818208b406340f185ce03c2002c0051be500860028020820700140814111800a04c2020c0050081010e0028042821b001413d4033800a00ca084c005032104160028152820300140e740fd800a06b207dc0051cc502de00280b681ef001408240e1800a038207ac005036d03b60028f5c81d700143f240e9800a1eba06fc0051445036e00289e481af001452840cf800a26fa064c0051401031e0028954818300144d240bd800a282205ac005141902ce00288fa8153001448e40a7800a2352052c0051329023e00289b2811700144b04089800a25ea043c00513bd0216002894480fb00144f0407b800a23d203ac00512d501960028938808f0014474403f800a243a01ec005120d00660028075142e00fc00b803d00ca1a3453b8b2f0006021403d8019086e01cc51f800f008e296a03dc03d071a019203ac52900cb001403a806514ed01d60028003010a249430b8339007e005c7b4833f1ad600f2032c00500060194042403f800a043401e87f70a320014115803f0042184c28e8075000a249419c81e11e4d0196492833900b900fe01f803d059e1474766824307e6)) (q (ReplayFast.packedGroup 6 0x140098c951912003c00380110c2e0054072883b0f1a042c006889f0b9e002403f400d800a00440098c951912001c41d810b0c52180c001800d025a02546e0885103c619e444140158022185c7ba4013800a3254644800d0016001c0088617000607c4041811d1eea2232007cc850009001e00780070406048a007c0051912321400780070406067c10381ed0c5a13143148607002a1e7c19f8013074a02aa00ac52f0049004e1418024801f001c10180030002004401b83310c2e1c041858765094600da003c0050a520d5c6428def000e00ec06180550119001e0028c89187637bc00a8025050618a43018c95029232141a98357056e0cfc008862d000606fc07f800f04ae00040918007002e006c02285a30772178c00940178c2e097c52182eb1ed100561ab82cf000a25a41a98cfb06ad004e001800d0002048c0038be30161004600280030141003e0018db3001b3e6c00240078a6e001a005cc3b0009001e297889c800b001428f80050a4a004c006800b000e003c00c801500223bf40108579002e0cc408a40178c2e0014007801e802b0064002800f01da042404e86170c621cfc00a86b30dd20f6c60b804c8027026c002400d800e004c008800d000e0074009400d8c2e0014007800d1f15004e0028525002e01e4003806102021c043b28005001e008c1ba801300ea36140444013800e0084080804700c200841168113018e004a011c029000a009c0a68022804f001c002843f00ad008e00780a3019a01b41e88e8f083a037200bc00b1dfa001200ac005001e02f405a850d010d002e0148015000e009c030802b1f16001c011801500f2005c013800b003b004419c801c80570014007800d81da026a005c061004200cc080800b1eea0032013c04b0009008e002800f0eb60054002800f000e018408d809b01fa007e0768f8a802f149400240158a3e0012005c005001e02f406b843701f2380a003c0050cd600a2002c003000e00540058005020200bc03c4005800600540178005019e3ad47ba8068802b000c002800700560272005c0070006001404e4007800a000c0084005803e074c002808505d2005407e861700321cf438a82cf004600847c08026800b001419c802d002e0072002c02d002e185c39e86310e6e1c5435286d7000e00140f882d705e208ac005844f1d8a006428380230b2e0082003c6170c621a94340873d0e2a1c043b28f99005a006401a8017003a002c11582f10216001c1368635059e0cfc07a829f01260d3a016c01f002e005430b82e90202022401588290071007e19b8017002a185c3808765007e007c6c280a8803f00fc13f801f005600c4115822d0042058436d83370c2e1c043b2803d021600b41ba8fef008100fe13f801f005600c4115822d0042005419b86170e021d9401e803f0216359c020403d802e07c46c280de8063007c13f802b066e005c30b803103e23dd406f4031802a09fc00f802b006200fc2268017017202a419b861702c21c0437287650a6209da018c3370c2e042c018840c803f0cdc00f802783a60054064806e803f074c00b80ef002a01ec19b861705d21cf4366803d010e009c00f403d83a60ba434c8102802f005c174801502020172002c01500ee001201cc01505d2022c08687dd00e9005600a82cf0072062c0384039802a00e401e807d0a521a3402180ef00e6009201ec0151d461c5401e82cf05d2062c02b403d8046006200ac52305d203cc01e8015045600647d9861705d201e4084873f0d561c04396820300da09ac16385f501c2010c16c8ceb00b1010e0778437010d005630b82e900f2042431886a5002a0ba4079403d85d200f402b82e901b6008405786a5002b0b5c79b8014807b027c010822d010a0ba406d81d0805b042c0484027817e3dfa00fc087014a01ec30b86f306ea01ac63d800105ae01c40168021003e009a016c379004f026c03e401d807202a400c801d007e36143b287670e3e009c0108df700863e8c01680b30a4a00f2021c5790072000c0088507089a026c01e40279b0a1d9438f8022803b00e40548019001e00f400e8027005a090c005402d84da391c297844f01a617640164027803200e400e826d001e00f40108579004e14bc22780d3005b18cc016811e804f008400c8039003a09b4074827f001608ac0138043004215e430e821f04560084001824100921d94383859f06ea385402b40498c6618d4295833f1e5e03544e3832c803b00e4007803d000e1c8438a87090ed218cc297800b0456090c0108e8900ce02ca003cdf71f9a001c0104017859e387c04c400b802e0b3c14e800b1ad5005e62880171ace1fdc02b4017803200e413f80330092008411d8fb30b560e5c105801d002e09b41958ee71f990126019857f00920c5409a80f90e26017c1b085f10be616cc02882a9019610441a280c480931cb4395871f18423e72015c8a30055010600c87550cfe00cc06880b70512213a015c02b0082012400c40418032010400782e901ee041408086170e021cb40278ca100660cfc06c842f0f71013e30b873f0dea1c043b280e70042083c7cf40498082185c17481010e021d9439f86f5006a01240278032806b17f401a404f8082185c17481010e6e31ec178822d004208ac6b340498082185c17481010e6e31ec39f86f50e021d942d6857f0092) (ReplayFast.packedGroup 1 0x3000200140058c95000e000c08b80090245002e0028c950016003c00381da8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26478 : (runProg 6 (evenMask 217) (s26478,get4 s26478 0) p26478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h54 h55 h56 h63 h64 h69 h84 h94 h96 h100 h110 h116 h117 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26478 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4590,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z795,Z5715,Z795,Z795⟩,⟨(R u110 Z1952 110),(R Z7831 u55 55),(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,⟨⟨Z269,Z4849,Z269,Z269⟩,⟨Z1077,Z6221,Z1077,Z1077⟩,(R u110 Z2175 110),Z3458⟩,⟨⟨Z447,Z5014,Z447,Z447⟩,⟨(R u28 (R u27 Z1346 27) 28),Z6943,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,Z2291,Z3763⟩,⟨⟨(R Z596 u92 92),Z5301,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1735 u36 36),Z7261,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z2521 57),Z3994⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4667,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z5757 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2013 71),Z3071⟩,⟨⟨(R u71 Z319 71),Z4871,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6757,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2221,Z3566⟩,⟨⟨Z482,Z5045,Z482,Z482⟩,⟨(R Z1473 u61 61),Z7044,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u126 (R u110 Z2388 110) 126),Z3805⟩,⟨⟨Z655,Z5368,Z655,Z655⟩,⟨(R Z1789 u36 36),(R (R Z7292 u55 55) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2586 u54 54),Z4042⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4745,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),Z5789,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u100 Z2061 100),Z3319⟩,⟨⟨(R u7 Z339 7),(R Z4899 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z6866,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2240,Z3644⟩,⟨⟨Z532,Z5230,Z532,Z532⟩,⟨(R u63 (R u27 Z1566 27) 63),Z7114,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,Z2434,Z3854⟩,⟨⟨Z705,Z5390,Z705,Z705⟩,⟨(R u100 Z1853 100),Z7498,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2657,Z4246⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4788,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5819 u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u121 Z2121 121),Z3376⟩,⟨⟨Z386,Z4945,Z386,Z386⟩,⟨(R u121 Z1270 121),Z6892,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2272,Z3718⟩,⟨⟨(R u28 Z562 28),Z5275,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1689 65),Z7198,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2479 u64 64),Z3880⟩,⟨⟨(R u71 Z745 71),Z5549,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1908,(R Z7630 u116 116),Z1908,Z1908⟩,(R (R Z2744 u54 54) u61 61),(R Z4298 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4602,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z801 96),Z5723,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u110 Z1968 110),(R Z7845 u55 55),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z294 u69 69),(R Z4855 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1082,Z6723,Z1082,Z1082⟩,Z2189,Z3493⟩,⟨⟨Z456,Z5022,Z456,Z456⟩,⟨(R u27 Z1358 27),Z6978,(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R (R Z2316 u46 46) u61 61),Z3778⟩,⟨⟨Z609,Z5329,Z609,Z609⟩,⟨(R u100 Z1741 100),Z7266,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2541 121),Z4010⟩⟩,⟨⟨⟨Z35,(R Z4695 u117 117),Z35,Z35⟩,⟨(R u65 Z856 65),(R Z5764 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2021 71),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z327 71),Z4877,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R Z6762 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2225,Z3586⟩,⟨⟨Z487,Z5197,Z487,Z487⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7052 u55 55),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u126 (R u110 Z2394 110) 126),Z3823⟩,⟨⟨(R Z674 u46 46),Z5374,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u100 Z1793 100),(R Z7395 u116 116),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R Z2611 u118 118) u122 122),Z4079⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4768,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z906 84),Z5794,(R u84 Z906 84),(R u84 Z906 84)⟩,(R Z2080 u120 120),Z3327⟩,⟨⟨(R u7 Z343 7),Z4928,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z6879 u116 116),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2245,Z3651⟩,⟨⟨(R Z544 u91 91),Z5259,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1582 96),Z7124,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R Z2450 u127 127),Z3861⟩,⟨⟨(R u7 Z714 7),Z5395,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1862 100),(R Z7565 u55 55),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R Z2662 u116 116),Z4274⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4792,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5830,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,(R u121 Z2128 121),Z3386⟩,⟨⟨(R u1 Z398 1),Z4950,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,Z6896,Z1288,Z1288⟩,(R u100 Z2276 100),Z3733⟩,⟨⟨(R u28 Z566 28),(R Z5281 u117 117),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1698 65),Z7219,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2487,Z3884⟩,⟨⟨(R u71 Z751 71),Z5566,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7659 u55 55),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z4307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z806,Z5741,Z806,Z806⟩,⟨(R u7 Z1984 7),(R Z7850 u55 55),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R Z298 u69 69),Z4861,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1098 u54 54),Z6733,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2200,Z3519⟩,⟨⟨Z469,Z5030,Z469,Z469⟩,⟨(R u28 Z1410 28),(R Z7030 u55 55),(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2334,Z3786⟩,⟨⟨Z631,Z5335,Z631,Z631⟩,⟨(R u100 Z1751 100),Z7275,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2556 u117 117),Z4015⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4715 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z886 u20 20),(R Z5770 u117 117),(R Z886 u20 20),(R Z886 u20 20)⟩,Z2032,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z331 71),Z4884,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),Z6790,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2232,Z3595⟩,⟨⟨Z491,Z5201,Z491,Z491⟩,⟨(R u62 Z1507 62),Z7079,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u63 Z2407 63),Z3829⟩,⟨⟨(R Z678 u46 46),(R Z5378 u117 117),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u100 Z1799 100),Z7464,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2629,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4775,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),Z5800,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u57 Z2091 57),Z3352⟩,⟨⟨(R u71 Z363 71),Z4932,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1222 96),(R (R Z6883 u55 55) u116 116),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2252,Z3696⟩,⟨⟨Z551,Z5263,Z551,Z551⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R Z7165 u116 116),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,Z2454,Z3868⟩,⟨⟨(R u7 Z722 7),Z5401,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z7603 u116 116),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2668,Z4282⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4797,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z5841,Z1032,Z1032⟩,Z2145,Z3425⟩,⟨⟨(R u65 Z422 65),Z4974,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1313,(R Z6900 u55 55),Z1313,Z1313⟩,Z2280,Z3739⟩,⟨⟨Z576,(R Z5288 u117 117),Z576,Z576⟩,⟨(R u65 Z1704 65),Z7224,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2498,Z3967⟩,⟨⟨Z773,Z5575,Z773,Z773⟩,⟨Z1928,(R Z7728 u116 116),Z1928,Z1928⟩,(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z5753,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1995 7),(R u121 Z3046 121)⟩,⟨⟨(R u7 Z314 7),Z4866,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,Z6749,Z1114,Z1114⟩,(R Z2213 u59 59),Z3545⟩,⟨⟨Z478,Z5037,Z478,Z478⟩,⟨Z1461,(R (R Z7036 u55 55) u116 116),Z1461,Z1461⟩,(R u126 (R u110 Z2380 110) 126),Z3794⟩,⟨⟨(R Z647 u69 69),Z5364,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1763,(R Z7288 u116 116),Z1763,Z1763⟩,Z2576,Z4023⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),Z5777,(R u84 Z894 84),(R u84 Z894 84)⟩,Z2045,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z335 7),(R Z4890 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R Z6817 u55 55),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2236,Z3620⟩,⟨⟨(R u27 Z509 27),Z5206,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u62 Z1519 62),Z7090,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u63 Z2418 63),Z3835⟩,⟨⟨(R u110 Z685 110),Z5384,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u100 Z1846 100),(R Z7482 u55 55),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R Z2639 u55 55) u59 59),Z4210⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4779,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),Z5809,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u121 Z2112 121),Z3359⟩,⟨⟨(R u71 Z367 71),Z4941,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),Z6887,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2261,Z3712⟩,⟨⟨Z555,Z5269,Z555,Z555⟩,⟨(R u1 Z1663 1),Z7176,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2472,Z3876⟩,⟨⟨(R u71 Z736 71),(R Z5408 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1874,(R Z7616 u116 116),Z1874,Z1874⟩,Z2738,Z4289⟩⟩,⟨⟨⟨Z263,Z4820,Z263,Z263⟩,⟨(R (R Z1072 u69 69) u117 117),Z5855,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2160,Z3445⟩,⟨⟨(R u65 Z430 65),(R Z5008 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6912,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u100 Z2285 100),Z3759⟩,⟨⟨Z585,(R Z5294 u117 117),Z585,Z585⟩,⟨Z1729,Z7234,Z1729,Z1729⟩,(R u57 Z2512 57),Z3985⟩,⟨⟨Z785,Z5709,Z785,Z785⟩,⟨(R (R Z1948 u46 46) u54 54),Z7809,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2935 57),Z4570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4594,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z796 96),Z5717,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1957,(R (R Z7832 u55 55) u116 116),Z1957,Z1957⟩,(R u121 Z2955 121)⟩,⟨⟨Z270,Z4850,Z270,Z270⟩,⟨Z1078,(R Z6345 u55 55),Z1078,Z1078⟩,Z2177,Z3471⟩,⟨⟨Z450,Z5015,Z450,Z450⟩,⟨(R u28 (R u27 Z1347 27) 28),Z6955,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,Z2295,Z3764⟩,⟨⟨(R Z597 u92 92),(R Z5303 u117 117),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1738 u36 36),Z7262,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u57 Z2522 57),Z3995⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4674,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),Z5759,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2016 71),(R u28 Z3091 28)⟩,⟨⟨(R u71 Z320 71),(R Z4872 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6759,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2222,Z3568⟩,⟨⟨Z483,Z5049,Z483,Z483⟩,⟨Z1484,Z7048,Z1484,Z1484⟩,(R u126 (R u110 Z2390 110) 126),Z3806⟩,⟨⟨Z658,(R Z5369 u117 117),Z658,Z658⟩,⟨(R Z1790 u36 36),Z7340,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z4053⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4746,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z903 84),Z5790,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u100 Z2067 100),Z3322⟩,⟨⟨(R u7 Z340 7),Z4921,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z6868 u55 55),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2241,Z3645⟩,⟨⟨(R Z540 u91 91),(R Z5231 u117 117),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z7120,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,Z2438,Z3858⟩,⟨⟨(R u7 Z707 7),Z5391,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1855 100),Z7508,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2658,Z4259⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4789,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5821,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,(R u121 Z2123 121),Z3382⟩,⟨⟨Z387,Z4946,Z387,Z387⟩,⟨(R u121 Z1271 121),Z6893,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u100 Z2273 100),Z3719⟩,⟨⟨(R u28 Z563 28),Z5277,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1692 65),Z7199,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2480 u46 46) u64 64),Z3881⟩,⟨⟨(R u71 Z746 71),Z5553,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1919 u69 69),(R Z7631 u55 55),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4614,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z802,Z5730,Z802,Z802⟩,⟨(R Z1973 u118 118),(R Z7846 u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z295 u69 69),Z4857,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1087,Z6725,Z1087,Z1087⟩,Z2194,Z3498⟩,⟨⟨Z459,Z5023,Z459,Z459⟩,⟨(R u28 (R u27 Z1397 27) 28),Z6988,(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,(R (R Z2318 u46 46) u61 61),Z3780⟩,⟨⟨Z620,Z5330,Z620,Z620⟩,⟨Z1746,Z7267,Z1746,Z1746⟩,(R u121 Z2542 121),Z4011⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4701,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,Z5766,Z864,Z864⟩,(R u71 Z2022 71),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z328 71),(R Z4879 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),Z6780,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2226,Z3589⟩,⟨⟨Z488,Z5198,Z488,Z488⟩,⟨(R (R Z1496 u94 94) u125 125),Z7071,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2401,Z3826⟩,⟨⟨(R Z675 u46 46),Z5375,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u100 Z1794 100),(R Z7396 u55 55),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z4094⟩⟩,⟨⟨⟨Z88,Z4770,Z88,Z88⟩,⟨Z908,Z5796,Z908,Z908⟩,Z2083,Z3335⟩,⟨⟨(R u7 Z344 7),Z4929,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1210 96),(R Z6880 u55 55),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2246,Z3671⟩,⟨⟨(R Z545 u91 91),Z5260,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z7156 u116 116),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R Z2451 u127 127),Z3862⟩,⟨⟨(R u7 Z716 7),Z5397,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u100 Z1865 100) u116 116),(R (R Z7566 u55 55) u116 116),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R Z2663 u116 116),Z4275⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4793,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5833 u117 117),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,Z2136,Z3388⟩,⟨⟨(R u65 Z415 65),Z4969,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1299 28),Z6897,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R u100 Z2277 100),Z3735⟩,⟨⟨Z568,Z5283,Z568,Z568⟩,⟨(R u65 Z1700 65),Z7220,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2489,Z3885⟩,⟨⟨Z754,Z5567,Z754,Z754⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z7683 u116 116),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R (R Z2876 u120 120) u127 127),Z4403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R Z5743 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1986 7),(R (R Z7851 u55 55) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z303 7),Z4862,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1101 u54 54),Z6743,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2204,Z3528⟩,⟨⟨Z470,Z5031,Z470,Z470⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),(R Z7032 u116 116),(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,Z2336,Z3787⟩,⟨⟨Z635,(R Z5336 u117 117),Z635,Z635⟩,⟨(R u100 Z1752 100),(R Z7277 u55 55),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2560,Z4018⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4734,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z887 u20 20),Z5772,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u56 Z2033 56),(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z4885 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R Z6791 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2233,Z3596⟩,⟨⟨Z492,Z5202,Z492,Z492⟩,⟨(R u62 Z1509 62),(R Z7080 u116 116),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u63 Z2409 63),Z3830⟩,⟨⟨Z679,Z5380,Z679,Z679⟩,⟨Z1805,Z7465,Z1805,Z1805⟩,(R (R Z2634 u55 55) u59 59),Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4776,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),Z5802,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u57 Z2093 57),Z3353⟩,⟨⟨(R u71 Z364 71),(R Z4933 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z6884,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,Z2254,Z3707⟩,⟨⟨(R u28 Z552 28),(R Z5264 u117 117),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z7167,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,Z2459,Z3873⟩,⟨⟨(R u7 Z723 7),Z5403,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z7604 u55 55),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R u56 Z2671 56),Z4285⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4816,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z5843 u117 117),Z1044,Z1044⟩,Z2151,Z3427⟩,⟨⟨(R u65 Z424 65),(R Z4975 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,Z6902,Z1322,Z1322⟩,(R u100 Z2282 100),Z3754⟩,⟨⟨Z577,Z5290,Z577,Z577⟩,⟨Z1706,(R Z7225 u116 116),Z1706,Z1706⟩,(R Z2505 u128 128),Z3974⟩,⟨⟨(R Z779 u32 32),Z5579,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1931,(R Z7729 u55 55),Z1931,Z1931⟩,(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4655,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z5754,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2007 71),(R u121 Z3047 121)⟩,⟨⟨(R u7 Z315 7),Z4868,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),Z6751,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2217,Z3546⟩,⟨⟨Z479,(R Z5038 u117 117),Z479,Z479⟩,⟨Z1464,Z7038,Z1464,Z1464⟩,(R u126 (R u110 Z2382 110) 126),Z3795⟩,⟨⟨(R Z650 u69 69),Z5365,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1765,(R Z7289 u55 55),Z1765,Z1765⟩,(R Z2581 u54 54),Z4026⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4742,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z897,(R Z5779 u117 117),Z897,Z897⟩,(R u56 Z2046 56),(R u63 (R (R (R Z3237 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u7 Z336 7),Z4892,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z6857,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2237,Z3632⟩,⟨⟨Z515,Z5225,Z515,Z515⟩,⟨(R u62 Z1520 62),Z7110,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2423,Z3837⟩,⟨⟨Z689,Z5385,Z689,Z689⟩,⟨(R u100 Z1848 100),(R Z7484 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2651,Z4226⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4780 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z999 84),(R Z5812 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u121 Z2115 121),Z3372⟩,⟨⟨(R u71 Z368 71),Z4942,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6888,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R Z2266 u36 36),Z3713⟩,⟨⟨(R u28 Z556 28),Z5270,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u1 Z1666 1),Z7189,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2475 u46 46) u64 64),Z3877⟩,⟨⟨(R u71 Z739 71),Z5410,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1879,Z7627,Z1879,Z1879⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),Z4291⟩⟩,⟨⟨⟨Z264,Z4821,Z264,Z264⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5858 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R Z2161 u46 46),Z3446⟩,⟨⟨(R u65 Z431 65),Z5010,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6913,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u100 Z2286 100),Z3760⟩,⟨⟨(R Z593 u92 92),Z5296,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1730,Z7243,Z1730,Z1730⟩,(R u57 Z2515 57),Z3986⟩,⟨⟨(R u96 Z787 96),Z5710,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7812,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2945 57),Z4571⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4595,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z798 96),Z5718,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u110 Z1961 110),(R Z7840 u116 116),(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u121 Z2956 121)⟩,⟨⟨Z289,Z4851,Z289,Z289⟩,⟨Z1079,(R (R Z6709 u55 55) u116 116),Z1079,Z1079⟩,(R u110 Z2180 110),Z3472⟩,⟨⟨Z452,(R Z5017 u117 117),Z452,Z452⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z6957 u116 116),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,Z2306,Z3775⟩,⟨⟨(R Z598 u92 92),Z5305,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u100 Z1739 100),(R Z7263 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u57 Z2525 57),Z4006⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4675,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z5761,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2018 71),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4874,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,Z6760,Z1129,Z1129⟩,Z2223,Z3570⟩,⟨⟨Z485,(R Z5052 u117 117),Z485,Z485⟩,⟨Z1485,Z7049,Z1485,Z1485⟩,(R u126 (R u110 Z2391 110) 126),Z3808⟩,⟨⟨Z660,Z5371,Z660,Z660⟩,⟨Z1791,(R Z7375 u116 116),Z1791,Z1791⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4055⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4747 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z904 84),Z5791,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u100 Z2069 100),Z3323⟩,⟨⟨(R u7 Z341 7),Z4923,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),Z6869,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2242,Z3647⟩,⟨⟨Z541,Z5233,Z541,Z541⟩,⟨(R u63 (R u27 Z1572 27) 63),Z7122,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,Z2440,Z3859⟩,⟨⟨(R u7 Z710 7),Z5392,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1857 100),Z7518,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2660 u116 116),Z4269⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4790,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5823,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u121 Z2125 121),Z3384⟩,⟨⟨(R u1 Z389 1),Z4947,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z6894,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2274,Z3722⟩,⟨⟨Z564,Z5278,Z564,Z564⟩,⟨(R u65 Z1694 65),(R Z7200 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u110 Z2484 110),Z3882⟩,⟨⟨(R u71 Z748 71),Z5557,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z7632 u55 55) u116 116),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4623,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z803 96),Z5736,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1977,(R (R Z7848 u55 55) u116 116),Z1977,Z1977⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z296 u69 69),Z4859,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1088,Z6726,Z1088,Z1088⟩,Z2196,Z3505⟩,⟨⟨Z460,(R Z5025 u117 117),Z460,Z460⟩,⟨(R u28 (R u27 Z1398 27) 28),(R Z6991 u55 55),(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,(R (R Z2319 u46 46) u61 61),Z3782⟩,⟨⟨Z625,Z5333,Z625,Z625⟩,⟨(R u100 Z1749 100),Z7268,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2547 121),Z4013⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4702,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,Z5768,Z882,Z882⟩,(R u71 Z2023 71),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z329 71),Z4881,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z6785,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2228,Z3591⟩,⟨⟨Z489,Z5199,Z489,Z489⟩,⟨(R (R Z1497 u94 94) u125 125),Z7077,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2402,Z3827⟩,⟨⟨(R Z676 u46 46),Z5376,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u100 Z1796 100),(R Z7421 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2613,Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4773,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,Z5797,Z915,Z915⟩,(R u57 Z2086 57),Z3337⟩,⟨⟨(R u71 Z361 71),Z4930,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z6881 u116 116),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,Z2248,Z3675⟩,⟨⟨Z546,Z5261,Z546,Z546⟩,⟨(R u96 Z1640 96),Z7163,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R Z2452 u127 127),Z3863⟩,⟨⟨(R u7 Z719 7),Z5398,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1866 100),Z7601,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R Z2664 u116 116),Z4278⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4794,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1023,Z5838,Z1023,Z1023⟩,Z2138,Z3390⟩,⟨⟨(R u65 Z418 65),Z4972,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1300 28),Z6898,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2278,Z3737⟩,⟨⟨Z573,Z5285,Z573,Z573⟩,⟨(R u65 Z1701 65),Z7222,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u110 Z2493 110),Z3886⟩,⟨⟨Z758,Z5570,Z758,Z758⟩,⟨Z1924,(R Z7686 u55 55),Z1924,Z1924⟩,(R (R Z2877 u117 117) u127 127),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4643,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z5745,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1990 7),(R (R Z7852 u55 55) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z305 7),Z4863,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1102 u54 54),Z6744,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2207,Z3531⟩,⟨⟨Z472,Z5034,Z472,Z472⟩,⟨Z1447,(R Z7033 u55 55),Z1447,Z1447⟩,(R Z2347 u125 125),Z3789⟩,⟨⟨Z644,Z5338,Z644,Z644⟩,⟨(R u100 Z1753 100),Z7278,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2563,Z4019⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z891 84),Z5774,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u56 Z2038 56),(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4887,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1161 71),Z6809,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2234,Z3602⟩,⟨⟨Z493,Z5203,Z493,Z493⟩,⟨(R u62 Z1510 62),Z7087,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u63 Z2411 63),Z3831⟩,⟨⟨Z680,Z5382,Z680,Z680⟩,⟨Z1817,(R Z7466 u116 116),Z1817,Z1817⟩,(R (R Z2635 u55 55) u59 59),Z4189⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4777,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),(R Z5803 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u57 Z2095 57),Z3355⟩,⟨⟨(R u71 Z365 71),Z4935,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,Z6885,Z1235,Z1235⟩,Z2255,Z3708⟩,⟨⟨Z553,Z5266,Z553,Z553⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z7171 u55 55),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,Z2461,Z3874⟩,⟨⟨(R u7 Z725 7),(R Z5404 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u100 Z1870 100) u116 116),Z7614,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R u56 Z2677 56),Z4286⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4817,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,Z5845,Z1054,Z1054⟩,(R Z2157 u46 46),Z3439⟩,⟨⟨(R u65 Z427 65),Z4977,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6909,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R u100 Z2283 100),Z3756⟩,⟨⟨Z579,Z5292,Z579,Z579⟩,⟨Z1712,(R Z7226 u55 55),Z1712,Z1712⟩,Z2507,Z3975⟩,⟨⟨(R Z783 u32 32),(R Z5582 u117 117),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1937,(R Z7795 u55 55),Z1937,Z1937⟩,(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4658 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z5755,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2010 71),(R u121 Z3058 121)⟩,⟨⟨(R u7 Z316 7),Z4869,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6755,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2219,Z3547⟩,⟨⟨Z480,Z5040,Z480,Z480⟩,⟨(R Z1469 u61 61),Z7040,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u126 (R u110 Z2384 110) 126),Z3801⟩,⟨⟨Z652,Z5366,Z652,Z652⟩,⟨(R Z1787 u36 36),(R Z7290 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2582 u54 54),Z4030⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4743,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z899,Z5781,Z899,Z899⟩,(R Z2052 u36 36),Z3317⟩,⟨⟨(R u7 Z337 7),(R Z4894 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z6858,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2238,Z3633⟩,⟨⟨Z523,Z5228,Z523,Z523⟩,⟨(R Z1521 u32 32),Z7112,(R Z1521 u32 32),(R Z1521 u32 32)⟩,Z2428,Z3839⟩,⟨⟨(R u110 Z691 110),(R Z5386 u117 117),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u100 Z1849 100),(R Z7486 u116 116),(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2652,Z4231⟩⟩,⟨⟨⟨Z141,Z4782,Z141,Z141⟩,⟨(R u84 Z1002 84),Z5817,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u121 Z2117 121),Z3373⟩,⟨⟨(R u71 Z369 71),Z4943,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z6889,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,(R u100 Z2270 100),Z3715⟩,⟨⟨(R u28 Z558 28),Z5271,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u1 Z1672 1),Z7194,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2477 u46 46) u64 64),Z3878⟩,⟨⟨(R u71 Z740 71),(R Z5413 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1898,(R Z7628 u116 116),Z1898,Z1898⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),Z4295⟩⟩,⟨⟨⟨Z267,(R Z4822 u117 117),Z267,Z267⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5864 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R Z2162 u46 46),Z3454⟩,⟨⟨Z436,Z5012,Z436,Z436⟩,⟨(R u28 (R u27 Z1342 27) 28),(R Z6915 u116 116),(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,Z2287,Z3761⟩,⟨⟨Z594,Z5298,Z594,Z594⟩,⟨Z1732,Z7244,Z1732,Z1732⟩,(R u57 Z2516 57),Z3987⟩,⟨⟨(R u96 Z790 96),Z5711,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7817 u55 55) u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z2946 57),Z4582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4598,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z800 96),(R Z5721 u117 117),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1963,(R (R Z7842 u55 55) u116 116),Z1963,Z1963⟩,(R u121 Z2957 121)⟩,⟨⟨Z293,Z4852,Z293,Z293⟩,⟨Z1081,Z6713,Z1081,Z1081⟩,(R Z2186 u122 122),Z3489⟩,⟨⟨Z453,Z5019,Z453,Z453⟩,⟨(R u27 Z1355 27),Z6963,(R u27 Z1355 27),(R u27 Z1355 27)⟩,Z2310,Z3776⟩,⟨⟨Z599,(R Z5308 u117 117),Z599,Z599⟩,⟨(R u100 Z1740 100),(R Z7264 u55 55),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2535 121),Z4007⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4686,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z854 65),Z5762,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2019 71),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z322 71),Z4876,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z6761,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2224,Z3585⟩,⟨⟨Z486,Z5194,Z486,Z486⟩,⟨Z1487,(R Z7051 u116 116),Z1487,Z1487⟩,(R u126 (R u110 Z2393 110) 126),Z3809⟩,⟨⟨Z664,Z5373,Z664,Z664⟩,⟨(R u100 Z1792 100),(R Z7393 u116 116),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R (R Z2610 u116 116) u122 122),Z4077⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4749,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z905 84),(R Z5792 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u100 Z2074 100),Z3326⟩,⟨⟨(R u7 Z342 7),Z4927,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z6878,Z1182,Z1182⟩,Z2243,Z3649⟩,⟨⟨(R Z543 u91 91),Z5258,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1581 96),Z7123,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R Z2448 u127 127),Z3860⟩,⟨⟨(R u7 Z713 7),(R Z5393 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1859 100),(R Z7562 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z2661 u116 116),Z4271⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4791,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5826,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,(R u121 Z2126 121),Z3385⟩,⟨⟨(R u1 Z392 1),(R Z4948 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z6895,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2275,Z3727⟩,⟨⟨(R u28 Z565 28),Z5279,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1695 65),Z7212,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2485,Z3883⟩,⟨⟨(R u71 Z749 71),Z5564,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1921 u69 69) u117 117),Z7639,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R (R Z2874 u117 117) u120 120),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4631,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z804 96),Z5738,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u7 Z1981 7),(R Z7849 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R Z297 u69 69),Z4860,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1090,Z6731,Z1090,Z1090⟩,Z2198,Z3506⟩,⟨⟨Z467,Z5027,Z467,Z467⟩,⟨(R u28 (R u27 Z1404 27) 28),(R Z7014 u116 116),(R u28 (R u27 Z1404 27) 28),(R u28 (R u27 Z1404 27) 28)⟩,(R (R Z2320 u46 46) u61 61),Z3784⟩,⟨⟨Z628,Z5334,Z628,Z628⟩,⟨(R u100 Z1750 100),Z7274,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2548 121),Z4014⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4703,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),Z5769,(R Z885 u20 20),(R Z885 u20 20)⟩,Z2030,(R u62 Z3190 62)⟩,⟨⟨(R u71 Z330 71),Z4883,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),Z6789,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2230,Z3594⟩,⟨⟨Z490,Z5200,Z490,Z490⟩,⟨(R (R Z1498 u94 94) u125 125),Z7078,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u63 Z2404 63),Z3828⟩,⟨⟨(R Z677 u46 46),Z5377,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u100 Z1797 100),Z7463,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2623,Z4113⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4774,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R Z5798 u117 117),Z917,Z917⟩,(R u57 Z2089 57),Z3351⟩,⟨⟨(R u71 Z362 71),Z4931,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z6882 u55 55),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,Z2249,Z3677⟩,⟨⟨(R u28 Z549 28),Z5262,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z7164,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,(R Z2453 u127 127),Z3866⟩,⟨⟨(R u7 Z720 7),(R Z5399 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u100 Z1867 100) u116 116),Z7602,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u56 Z2667 56),Z4279⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4795 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1030,(R Z5839 u117 117),Z1030,Z1030⟩,Z2140,Z3422⟩,⟨⟨(R u65 Z421 65),Z4973,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1305,(R Z6899 u116 116),Z1305,Z1305⟩,(R u100 Z2279 100),Z3738⟩,⟨⟨Z574,Z5286,Z574,Z574⟩,⟨(R u65 Z1703 65),Z7223,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u110 Z2495 110),Z3955⟩,⟨⟨Z771,Z5572,Z771,Z771⟩,⟨Z1925,(R (R Z7687 u55 55) u116 116),Z1925,Z1925⟩,(R u56 Z2897 56),Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4650,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z5748 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1992 7),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z306 7),(R Z4864 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R Z6746 u116 116),Z1103,Z1103⟩,(R Z2212 u59 59),Z3534⟩,⟨⟨Z476,Z5036,Z476,Z476⟩,⟨Z1455,(R Z7034 u116 116),Z1455,Z1455⟩,(R u126 (R u110 Z2377 110) 126),Z3793⟩,⟨⟨(R Z646 u69 69),Z5363,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u100 Z1754 100),Z7287,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2570,Z4022⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4737,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),(R Z5775 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u56 Z2044 56),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z334,Z4889,Z334,Z334⟩,⟨(R u71 Z1163 71),Z6815,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2235,Z3613⟩,⟨⟨(R u27 Z503 27),(R Z5204 u117 117),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u62 Z1518 62),Z7089,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u63 Z2413 63),Z3833⟩,⟨⟨Z683,Z5383,Z683,Z683⟩,⟨(R u100 Z1845 100),(R Z7481 u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R Z2638 u55 55) u59 59),Z4191⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4778,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z969 u91 91),Z5805,(R Z969 u91 91),(R Z969 u91 91)⟩,(R u57 Z2099 57),Z3357⟩,⟨⟨(R u71 Z366 71),Z4938,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6886,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2258,Z3710⟩,⟨⟨(R u28 Z554 28),Z5268,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R Z7172 u55 55) u116 116),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,Z2463,Z3875⟩,⟨⟨(R u71 Z733 71),Z5406,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1871,Z7615,Z1871,Z1871⟩,(R (R Z2690 u20 20) u36 36),Z4287⟩⟩,⟨⟨⟨Z247,Z4819,Z247,Z247⟩,⟨(R Z1070 u69 69),(R Z5848 u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z2159 u46 46),Z3443⟩,⟨⟨(R u65 Z428 65),Z5006,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6911,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2284,Z3758⟩,⟨⟨Z583,Z5293,Z583,Z583⟩,⟨Z1717,Z7233,Z1717,Z1717⟩,(R u57 Z2509 57),Z3982⟩,⟨⟨(R Z784 u32 32),Z5708,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z7796 u55 55) u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R u56 (R Z2904 u54 54) 56) u64 64),Z4566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4666,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z5756,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2012 71),(R (R Z3069 u91 91) u127 127)⟩,⟨⟨(R u7 Z317 7),Z4870,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6756,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2220,Z3548⟩,⟨⟨Z481,Z5042,Z481,Z481⟩,⟨(R Z1470 u61 61),Z7042,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u126 (R u110 Z2386 110) 126),Z3803⟩,⟨⟨Z654,Z5367,Z654,Z654⟩,⟨(R Z1788 u36 36),(R Z7291 u55 55),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2585 u54 54),Z4031⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4744,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z901 84),(R Z5784 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u100 Z2057 100),Z3318⟩,⟨⟨(R u7 Z338 7),Z4896,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R Z6861 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2239,Z3642⟩,⟨⟨Z526,Z5229,Z526,Z526⟩,⟨Z1553,Z7113,Z1553,Z1553⟩,Z2432,Z3840⟩,⟨⟨(R Z699 u94 94),Z5388,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1851 100),(R (R Z7488 u55 55) u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2656,Z4235⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4785,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),Z5818,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u121 Z2119 121),Z3375⟩,⟨⟨(R u71 Z370 71),Z4944,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1268 121),Z6890,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2271,Z3716⟩,⟨⟨(R u28 Z560 28),(R Z5273 u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u1 Z1675 1),Z7195,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R Z2478 u46 46) u64 64),Z3879⟩,⟨⟨(R u71 Z742 71),Z5540,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1902,(R Z7629 u55 55),Z1902,Z1902⟩,(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z4297 u117 117)⟩⟩,⟨⟨⟨Z268,Z4824,Z268,Z268⟩,⟨Z1076,Z6029,Z1076,Z1076⟩,Z2171,Z3456⟩,⟨⟨Z440,Z5013,Z440,Z440⟩,⟨(R u28 (R u27 Z1343 27) 28),(R Z6930 u116 116),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,(R u100 Z2288 100),Z3762⟩,⟨⟨(R Z595 u92 92),(R Z5299 u117 117),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1734 u36 36),(R Z7247 u55 55),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u57 Z2518 57),Z3993⟩,⟨⟨(R u96 Z794 96),(R Z5713 u117 117),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1951,Z7827,Z1951,Z1951⟩,(R u57 Z2947 57),Z4583⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26478 ok26478)
