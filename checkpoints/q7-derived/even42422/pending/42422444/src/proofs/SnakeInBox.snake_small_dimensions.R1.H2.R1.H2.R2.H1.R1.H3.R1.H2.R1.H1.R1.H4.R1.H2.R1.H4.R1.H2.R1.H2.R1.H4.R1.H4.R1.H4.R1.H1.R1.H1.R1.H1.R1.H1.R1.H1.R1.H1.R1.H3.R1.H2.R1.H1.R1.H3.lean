import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s13856 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 12819325103) (lf 141303956185273) (lf 134701315031078)) (node (lf 14161191059) (lf 42336231399437) (lf 3424599) (lf 999881589775319048)) (node (lf 11208532131) (lf 136903762026697) (lf 1523770) (lf 7010438369321756573716)) (node (lf 7449468971) (lf 7047274569) (lf 134702523547656) (lf 936859785516154954))) (node (node (lf 11074084997) (lf 12953526449) (lf 2007277) (lf 134701986119728)) (node (lf 5972877333) (lf 1695947) (lf 3441003) (lf 828759097586614280)) (node (lf 125355399856260) (lf 6241820749) (lf 136354743648356) (lf 999889287296352278)) (node (lf 4362477613) (lf 1630363545496207402) (lf 1130493675819008012) (lf 999913480042184778))) (node (node (lf 112711552835717) (lf 13826064578) (lf 3195149) (lf 138003609010238)) (node (lf 10537361557) (lf 1008921229322158224) (lf 3416479) (lf 7969930263337716285448)) (node (lf 7046733833) (lf 17248821465) (lf 8265096218100487585864) (lf 8560081973902582349860)) (node (lf 12416606359) (lf 131407076245678) (lf 1130514567077117972) (lf 12416606359))) (node (node (lf 3288473609) (lf 14564270217) (lf 3211583) (lf 6272523563778688778248)) (node (lf 14966579351) (lf 6510288981) (lf 116558702215196) (lf 999880490532110348)) (node (lf 97318390292645) (lf 9003074085041039229092) (lf 126459138850916) (lf 936842186350690346)) (node (lf 9224227824150620029098) (lf 9224480056518695862450) (lf 1130517866014703642) (lf 9224227824150620029098)))) (node (node (node (lf 1335443) (lf 175926223028272) (lf 9445854497302812360888) (lf 138003608813606)) (node (lf 12013756563) (lf 114362968260748) (lf 3440987) (lf 828752500516749320)) (node (lf 11476983971) (lf 136354006204616) (lf 1638472) (lf 6494001592850987663380)) (node (lf 11879702699) (lf 8121032777) (lf 137997836648456) (lf 1044949475108126800))) (node (node (lf 1122313) (lf 1663171) (lf 3129454) (lf 138003608895536)) (node (lf 1269787) (lf 16040845519) (lf 3252619) (lf 101164197117960)) (node (lf 11745419427) (lf 123160269275294) (lf 109963645616186) (lf 7969849206241004863510)) (node (lf 864788446912544912) (lf 893005) (lf 138001058463756) (lf 864788446912544912))) (node (node (lf 918828891648401540) (lf 1646665) (lf 3293455) (lf 134705744511044)) (node (lf 12684861589) (lf 116562394103954) (lf 3359103) (lf 1044957168468295688)) (node (lf 10994520702001000833058) (lf 827491) (lf 136352864600136) (lf 1044957170347343908)) (node (lf 16577405079) (lf 2007267) (lf 138001058545686) (lf 16577405079))) (node (node (lf 1187981) (lf 1044953874766045320) (lf 3522881) (lf 7674476113383164837896)) (node (lf 12953297041) (lf 6510288969) (lf 102266124582956) (lf 6272568601973985820684)) (node (lf 6936768500368374268044) (lf 1892455) (lf 1130480481410842632) (lf 972878686393663536)) (node (lf 12953559227) (lf 2040053) (lf 1130496975964553252) (lf 12953559227)))) (node (node (node (lf 872488965) (lf 12953575613) (lf 2056379) (lf 138001058709546)) (node (lf 117108525670547) (lf 1695823) (lf 3408225) (lf 8560027915313891016712)) (node (lf 15235113123) (lf 190221686226970) (lf 136353133035596) (lf 936849887495585812)) (node (lf 11745452199) (lf 136904835899593) (lf 1103500665089097736) (lf 1071984267011932264))) (node (node (lf 109960827576452) (lf 15235375299) (lf 17249018049) (lf 138002669437008)) (node (lf 102815008792731) (lf 114912858317001) (lf 3449251) (lf 1044936277747367944)) (node (lf 3288653861) (lf 14966964382) (lf 126456320278586) (lf 6494001601647080685604)) (node (lf 105564995944592) (lf 15906676941) (lf 1103509461450686476) (lf 105564995944592))) (node (node (lf 1695889) (lf 48933166948361) (lf 3440925) (lf 1103509466014089296)) (node (lf 4228112407) (lf 12544308438262509764628) (lf 3473791) (lf 6124985642184786214924)) (node (lf 102266259734699) (lf 15369789603) (lf 125358016593996) (lf 972878685722574886)) (node (lf 1107989974287270038) (lf 2023635) (lf 1130534358420930582) (lf 1107989974287270038))) (node (node (lf 11879456905) (lf 647243) (lf 3178833) (lf 828743704423596040)) (node (lf 105563720745104) (lf 991321) (lf 123156845821996) (lf 7674521151578461880332)) (node (lf 8707709974640019669132) (lf 15638257831) (lf 1103472077786349576) (lf 972874282441408560)) (node (lf 12953559197) (lf 2040055) (lf 1103500666968145956) (lf 12953559197)))) (node (node (node (lf 2483134469) (lf 12953575601) (lf 2056381) (lf 138003608846378)) (node (lf 116558232961156) (lf 14027448523) (lf 3391845) (lf 7969741112153366380552)) (node (lf 125905692565667) (lf 761885) (lf 136353669906516) (lf 972858889278619668)) (node (lf 16040452263) (lf 136355080077512) (lf 1130531058946473992) (lf 1071971067906097220))) (node (node (lf 9887797121270329483268) (lf 55531042086981) (lf 3318163) (lf 138004280049768)) (node (lf 102265185853586) (lf 123709085556881) (lf 3187075) (lf 972852292208853000)) (node (lf 7046832167) (lf 1585320401323098192) (lf 125357211287616) (lf 7969759141945038684196)) (node (lf 1466515) (lf 909415) (lf 1103478675661520916) (lf 1466515))) (node (node (lf 113261375897744) (lf 14564335817) (lf 3195179) (lf 138004683014254)) (node (lf 1826975) (lf 134154714497172) (lf 6862963500321660567580) (lf 7010429357724455305228)) (node (lf 26941055131685) (lf 1876069) (lf 125358553464916) (lf 7969930279830390702118)) (node (lf 16711688377) (lf 2056371) (lf 1130500273828397082) (lf 16711688377))) (node (node (lf 14027202705) (lf 13826089154) (lf 3424597) (lf 6051207670890045292552)) (node (lf 123158188490896) (lf 6510288969) (lf 8412634126500250615852) (lf 101164465553420)) (node (lf 4228259887) (lf 9076870068535266394278) (lf 1103475376321282056) (lf 114361557975108)) (node (lf 11732417495893935505438) (lf 206716307144808) (lf 1103478676869480486) (lf 11732417495893935505438))))) (node (node (node (node (lf 1204357) (lf 12819325087) (lf 141303956054201) (lf 1130514568285077542)) (node (lf 10403111059) (lf 44535388872717) (lf 3490135) (lf 6125057697579801018376)) (node (lf 11476967587) (lf 136904298930377) (lf 125357211287616) (lf 6125057704176870785044)) (node (lf 4228243495) (lf 66527500738633) (lf 138001058430984) (lf 1044946176573243466))) (node (node (lf 10000375941) (lf 17248559281) (lf 2007229) (lf 1130514568956166192)) (node (lf 5972877321) (lf 14966972619) (lf 3457387) (lf 792708305771692040)) (node (lf 1026915284114751620) (lf 6241820701) (lf 1884262) (lf 6494019608349008805910)) (node (lf 11215908654132681342992) (lf 1630362445313294378) (lf 1103473177566429196) (lf 1044957173300133968))) (node (node (lf 112711552966797) (lf 15436677314) (lf 3326221) (lf 1103509464806129726)) (node (lf 10537361549) (lf 1008921229187940496) (lf 3441021) (lf 999913475612999688)) (node (lf 7046832137) (lf 17248821457) (lf 116561655005256) (lf 972878685588357156)) (node (lf 12819308711) (lf 203417436569650) (lf 1130534358286712852) (lf 12819308711))) (node (node (lf 5435957257) (lf 15638012041) (lf 3350935) (lf 6493884492663606050824)) (node (lf 14966841503) (lf 5973385289) (lf 123155772080156) (lf 8559955859918876213260)) (node (lf 97318390292621) (lf 1099005867797004452) (lf 136354743648356) (lf 972870983906525226)) (node (lf 9224227824150620029082) (lf 991349) (lf 138003608715290) (lf 9224227824150620029082)))) (node (node (node (lf 1597587) (lf 21475369022) (lf 9445854497302812229816) (lf 1103509463195516966)) (node (lf 14161240211) (lf 1062963875027697804) (lf 3490139) (lf 738665110243147784)) (node (lf 12013854883) (lf 136354476007624) (lf 116561923440716) (lf 6494019607249497178132)) (node (lf 11879702695) (lf 136904835916005) (lf 1130514566271811592) (lf 122060287705176))) (node (node (lf 598025) (lf 1728707) (lf 25636487230) (lf 1103509463866605616)) (node (lf 1946378259) (lf 1712209) (lf 3375481) (lf 936849886690279432)) (node (lf 15503515811) (lf 15034212510) (lf 7822338323837052616762) (lf 909809593067536406)) (node (lf 105564995961004) (lf 892973) (lf 1130507969470382092) (lf 105564995961004))) (node (node (lf 1216014783430770704) (lf 48933703852101) (lf 3490073) (lf 1130517869235929162)) (node (lf 846763051944411276) (lf 51133264076869) (lf 3383707) (lf 5534689831825006821388)) (node (lf 102816082665643) (lf 843875) (lf 8265096220299510841420) (lf 828759099599880230)) (node (lf 12819161239) (lf 2007219) (lf 1130514567211335702) (lf 12819161239))) (node (node (lf 11879456909) (lf 1663051) (lf 3547567) (lf 6051198663690790535176)) (node (lf 15100780689) (lf 8120967257) (lf 105564659515436) (lf 6493929530858903093260)) (node (lf 8707709976289488486564) (lf 15638257891) (lf 1130484879457419272) (lf 1044936280431722544)) (node (lf 12685107373) (lf 2007269) (lf 1103478676735262756) (lf 12685107373)))) (node (node (node (lf 2483101701) (lf 106115691389105) (lf 208914994790492) (lf 1130507971483648042)) (node (lf 117108525670533) (lf 5436465227) (lf 3440993) (lf 6494001586253917896712)) (node (lf 8338730055520019054755) (lf 794717) (lf 123159530176596) (lf 7969849205141493235732)) (node (lf 12819226795) (lf 1117020816129425608) (lf 1130522262853320712) (lf 936859778536783940))) (node (node (lf 13422952585) (lf 46734412161093) (lf 141303889002688) (lf 134704671424600)) (node (lf 102814874558611) (lf 123709085573325) (lf 3473785) (lf 7969849198544423469064)) (node (lf 2617548809) (lf 1585320401323098192) (lf 112163071557696) (lf 828753601907441700)) (node (lf 1466419) (lf 15906676909) (lf 1130534357749841932) (lf 1466419))) (node (node (lf 1433759) (lf 57729259970569) (lf 3227943) (lf 134705074339928)) (node (lf 1302683) (lf 119311307530389) (lf 3506559) (lf 6272559594774731063308)) (node (lf 102266125508770) (lf 15504007363) (lf 136353133035596) (lf 1044936279760633894)) (node (lf 1107986675349635222) (lf 2023603) (lf 1130493676758532122) (lf 1107986675349635222))) (node (node (lf 14026940553) (lf 113263389532354) (lf 3211601) (lf 7010429355525432049672)) (node (lf 123155906789520) (lf 53332287332425) (lf 1409068) (lf 7969732107153134878732)) (node (lf 8707709976289488437388) (lf 15504007335) (lf 1130493675550572552) (lf 7969930285327948841008)) (node (lf 12684992669) (lf 2023655) (lf 138003608797220) (lf 12684992669)))) (node (node (node (lf 4630618117) (lf 17248559295) (lf 2105589) (lf 1130534359763107882)) (node (lf 116558702747780) (lf 1712335) (lf 3424613) (lf 8560036922513145774088)) (node (lf 125905692565637) (lf 6510321749) (lf 125359358771296) (lf 7674755343157132083220)) (node (lf 16040583343) (lf 7449976907) (lf 1103512759717183496) (lf 122060286918724))) (node (node (lf 95118293082253) (lf 97926681079912863791333380) (lf 3514795) (lf 138001460527166)) (node (lf 1286173) (lf 1008921229322191048) (lf 3219847) (lf 122054918045704)) (node (lf 7046750217) (lf 15101321433) (lf 126456722931776) (lf 828759099465662500)) (node (lf 12550824099) (lf 16040902862) (lf 134702523645972) (lf 12550824099))) (node (node (lf 1140957193) (lf 15638077641) (lf 3309867) (lf 1103512766159634536)) (node (lf 10671579287) (lf 134154915848340) (lf 7527046286976412385308) (lf 666609715228344332)) (node (lf 26941055131661) (lf 107598678076773038304280644) (lf 136353669906516) (lf 828759099868315690)) (node (lf 16644571321) (lf 1859795) (lf 138001058578458) (lf 16644571321))) (node (node (lf 1812111379) (lf 1679437) (lf 3473749) (lf 6124994647185017716744)) (node (lf 1335331) (lf 8120967257) (lf 116559775957036) (lf 909828289194442764)) (node (lf 7449485359) (lf 1908841) (lf 1130496974085505032) (lf 118759604551748)) (node (lf 12953575611) (lf 206716307144792) (lf 1130500274633703462) (lf 12953575611))))) (node (node (node (node (lf 1335429) (lf 864796144299262110) (lf 136904835801273) (lf 1103496269055787046)) (node (lf 12013723795) (lf 100344827939109294114947140) (lf 3359067) (lf 6272631650169745866760)) (node (lf 12013838499) (lf 123159866671304) (lf 1572928) (lf 6272631656766815633428)) (node (lf 7449468967) (lf 8121032805) (lf 1130507969201946632) (lf 972891881070067792))) (node (node (lf 11074117765) (lf 9445602264933595545776) (lf 1941693) (lf 1103496269726875696)) (node (lf 5972860937) (lf 1827023) (lf 3482023) (lf 7969786148149640167432)) (node (lf 125355869642884) (lf 6241755165) (lf 136354877866086) (lf 828759098526138390)) (node (lf 106114751783085) (lf 1941613) (lf 1130496974353940492) (lf 1044957173837004888))) (node (node (lf 774704907479523460) (lf 15436726472) (lf 3162383) (lf 1130534361105285182)) (node (lf 86322065875085) (lf 14295916739) (lf 3506557) (lf 999917873659576328)) (node (lf 1333122667527831560) (lf 1153045214564909264) (lf 125357748158536) (lf 1044936279626416164)) (node (lf 12416508055) (lf 2023669) (lf 1130496975025029142) (lf 12416508055))) (node (node (lf 5436219409) (lf 128107668971721) (lf 3408193) (lf 630578719186059272)) (node (lf 12953313437) (lf 8120901717) (lf 125354795368476) (lf 8781316788803793485836)) (node (lf 95119232770189) (lf 1099008066820260004) (lf 136354877866086) (lf 909828291610361904)) (node (lf 9224218816401005428890) (lf 958565) (lf 1130534358689366042) (lf 9224218816401005428890)))) (node (node (node (lf 1597603) (lf 21475369008) (lf 9187586568371679461560) (lf 1130534359494672422)) (node (lf 1220629) (lf 129756131049612) (lf 3318163) (lf 7969732104954111623176)) (node (lf 15235080355) (lf 23220420682) (lf 123158993305676) (lf 828759098391920660)) (node (lf 12819243183) (lf 128108608659657) (lf 1103496267042521096) (lf 1044953873154637912))) (node (node (lf 9664798852) (lf 1859779) (lf 3129406) (lf 1130531061630828592)) (node (lf 3959660571) (lf 53331750395977) (lf 3408249) (lf 972878683709308936)) (node (lf 15503581351) (lf 123160269275294) (lf 112162668904506) (lf 936831191234412566)) (node (lf 97318457409680) (lf 7315693645) (lf 1130514566540247052) (lf 97318457409680))) (node (node (lf 1302673) (lf 57729796874309) (lf 3522841) (lf 138003609108554)) (node (lf 2080595991) (lf 12544308438262711230532) (lf 3408255) (lf 5682263784414951669772)) (node (lf 102816082649251) (lf 15504023779) (lf 116561923440716) (lf 7969786164642314584102)) (node (lf 855785096216887446) (lf 2056439) (lf 138003608682518) (lf 855785096216887446))) (node (node (lf 14026940557) (lf 5167996995) (lf 3195205) (lf 6124985639985762959368)) (node (lf 15101075613) (lf 794713) (lf 112161729380396) (lf 675616914483101708)) (node (lf 8707655931444491223180) (lf 128108608643239) (lf 1130485978969063432) (lf 1071957878195994672)) (node (lf 12685107357) (lf 2007253) (lf 138001058660388) (lf 12685107357)))) (node (node (node (lf 4630585349) (lf 12953575609) (lf 2105595) (lf 138000118349866)) (node (lf 85771907383428) (lf 7449747535) (lf 3490145) (lf 828753600028393480)) (node (lf 1351717) (lf 761941) (lf 125358553464916) (lf 909808493555908628)) (node (lf 16040452267) (lf 136355080093924) (lf 138003608567816) (lf 972888576092618820))) (node (node (lf 1155085) (lf 55530505183301) (lf 3187075) (lf 16846143672)) (node (lf 86871888846994) (lf 123709085556937) (lf 3506553) (lf 909801896486141960)) (node (lf 7046750245) (lf 193520556802136) (lf 116561118134336) (lf 7969741127546529169444)) (node (lf 1532083) (lf 15906480301) (lf 1103473178103300116) (lf 1532083))) (node (node (lf 1695903) (lf 48933703852041) (lf 3309863) (lf 1103509466550960216)) (node (lf 1302679) (lf 134154915848402) (lf 3539327) (lf 6493920523659648335884)) (node (lf 102266259726498) (lf 15504007331) (lf 123159530176596) (lf 936839987327434790)) (node (lf 1107989974287171734) (lf 2056419) (lf 1130494776270176282) (lf 1107989974287171734))) (node (node (lf 1450129) (lf 113263389532354) (lf 3342673) (lf 7969660047360073564168)) (node (lf 123158188507292) (lf 6510288981) (lf 136350985551916) (lf 7969759128750899150860)) (node (lf 3288719403) (lf 16040911015) (lf 1103473177297993736) (lf 8781623053369664536624)) (node (lf 1564735) (lf 2039929) (lf 1103509463061299236) (lf 1564735)))) (node (node (node (lf 9463472261) (lf 12953559225) (lf 2105581) (lf 138001058758704)) (node (lf 10604437650) (lf 14966989007) (lf 3506533) (lf 6494019600652427411464)) (node (lf 94569074278532) (lf 6510321741) (lf 1835104) (lf 6272631657866327261206)) (node (lf 8781505959783715651750) (lf 7449698347) (lf 1130534357481406472) (lf 1071975465952673860))) (node (node (lf 112710479126669) (lf 15503794371) (lf 3383707) (lf 1130514569895690302)) (node (lf 15944730714125) (lf 941365585509941392) (lf 3375485) (lf 1071931485487398920)) (node (lf 3288637449) (lf 15101321425) (lf 136352327729216) (lf 792723698934480932)) (node (lf 12550824083) (lf 16040902830) (lf 138001058529300) (lf 12550824083))) (node (node (lf 3288473613) (lf 14027399305) (lf 3244337) (lf 5460866824533992112136)) (node (lf 12819095707) (lf 2801752) (lf 105563585773596) (lf 7453151215494289850380)) (node (lf 24741897609229) (lf 107598678076773038304280612) (lf 125359358771296) (lf 7969786166841337839658)) (node (lf 34638576050203) (lf 1859763) (lf 1130507970409906202) (lf 34638576050203))) (node (node (lf 10134659219) (lf 44535388921925) (lf 3490133) (lf 6493929528659879837704)) (node (lf 2885984291) (lf 123709622493385) (lf 125355869110316) (lf 936849886958714892)) (node (lf 3154468903) (lf 7047274597) (lf 1103478674856214536) (lf 14899675204)) (node (lf 12953575599) (lf 136905775456441) (lf 138001058676774) (lf 12953575599))))) (node (node (node (node (lf 1597573) (lf 1581121) (lf 9445854497302812360920) (lf 1103500667102363686)) (node (lf 14161207443) (lf 129756332400842) (lf 3391835) (lf 6493992579054663139336)) (node (lf 15235063971) (lf 136354476007636) (lf 112163608428616) (lf 6493992585651732906004)) (node (lf 7449600047) (lf 7047258185) (lf 134699301765128) (lf 122059750834256))) (node (node (lf 11074183301) (lf 5033730115) (lf 1153058959936815292) (lf 1103500667773452336)) (node (lf 153937533632520) (lf 1958095) (lf 3359091) (lf 8560081958509419560968)) (node (lf 1324114368627269666) (lf 15034212558) (lf 2031736) (lf 936849887629803542)) (node (lf 106114751766673) (lf 893029) (lf 1103478675124649996) (lf 106114751766673))) (node (node (lf 918820095555379332) (lf 15436726466) (lf 3211535) (lf 138002265882692)) (node (lf 10537312397) (lf 14295916691) (lf 3539325) (lf 8781623031379431981064)) (node (lf 1400875) (lf 6913040483) (lf 126457259802696) (lf 999917875538624548)) (node (lf 16577405095) (lf 2056437) (lf 134702523662358) (lf 16577405095))) (node (node (lf 9731940489) (lf 128107132035209) (lf 3506497) (lf 7453115184498247565320)) (node (lf 15100797085) (lf 729173) (lf 1277980) (lf 6051207673089068548108)) (node (lf 130304007577765) (lf 1099008067021611172) (lf 1103458883646619656) (lf 936849889374634032)) (node (lf 9224227823600260169882) (lf 958549) (lf 1103473179177041956) (lf 9224227823600260169882)))) (node (node (node (lf 106663500726404) (lf 106115691421881) (lf 9445854496202495295672) (lf 1130500274902138922)) (node (lf 5704491029) (lf 129756332400780) (lf 3375457) (lf 999889286356828168)) (node (lf 12013887651) (lf 23220420634) (lf 1671244) (lf 8560081965106489327636)) (node (lf 16040468655) (lf 136904835915977) (lf 1130517864806744072) (lf 1071975470918910040))) (node (node (lf 109960827576452) (lf 14161633475) (lf 17249018081) (lf 1130534360165761072)) (node (lf 10404224882845128286226) (lf 12396576851988690042896) (lf 3424633) (lf 122058139828232)) (node (lf 126455515504802) (lf 123160269275294) (lf 125356808634426) (lf 7674755344256643710998)) (node (lf 105564995960976) (lf 7315693613) (lf 138003608600588) (lf 105564995960976))) (node (node (lf 1433745) (lf 44535120437257) (lf 3195163) (lf 138003609157712)) (node (lf 4228112411) (lf 12544308438262711230484) (lf 3441023) (lf 6051198665889813790732)) (node (lf 95669055742114) (lf 15369789635) (lf 123158993305676) (lf 8560081975002093977638)) (node (lf 1107989974287270054) (lf 2023651) (lf 1103509462121775126) (lf 1107989974287270054))) (node (node (lf 1187977) (lf 630859) (lf 3457357) (lf 6493920521460625080328)) (node (lf 15101075601) (lf 729161) (lf 116559775957036) (lf 7453160222693544607756)) (node (lf 8707709976289488486540) (lf 16040927463) (lf 1130488177992351752) (lf 936845484885573680)) (node (lf 12953559213) (lf 16712130791) (lf 1130507971080994852) (lf 12953559213)))) (node (node (node (lf 1409392645) (lf 141300197744825) (lf 2056429) (lf 1130514568553513002)) (node (lf 116558702747794) (lf 7449731147) (lf 3514795) (lf 747672309497905160)) (node (lf 6778363941) (lf 761933) (lf 1736788) (lf 936830091722784788)) (node (lf 12819226791) (lf 128108541542600) (lf 1103509461182251016) (lf 122059749982276))) (node (node (lf 9887652997286160605188) (lf 55531042054213) (lf 3195139) (lf 134705745166440)) (node (lf 102265185861787) (lf 114912724066449) (lf 3539321) (lf 936823494653018120)) (node (lf 3288653833) (lf 193520556802128) (lf 123158187999296) (lf 8560036937906308562980)) (node (lf 1466531) (lf 130307430383788) (lf 1130496974890811412) (lf 1466531))) (node (node (lf 1695919) (lf 57729796874249) (lf 3457321) (lf 1103512765085892696)) (node (lf 1564831) (lf 1098997070630109332) (lf 94568469331996) (lf 828743704692031500)) (node (lf 1417261) (lf 1035953273856082082) (lf 9150593983432754987092) (lf 972868784883269670)) (node (lf 1107989973884518550) (lf 2056403) (lf 1130496975293464602) (lf 1107989973884518550))) (node (node (lf 1712273) (lf 13826097355) (lf 3391829) (lf 999880490263674888)) (node (lf 123158188507280) (lf 66526426865737) (lf 7527109346167288709164) (lf 7969786150348663422988)) (node (lf 3288719399) (lf 16577781927) (lf 1130494775062216712) (lf 111063023042628)) (node (lf 4362592315) (lf 1693419988130267224) (lf 1130534359360454692) (lf 4362592315)))) (node (node (node (lf 10000343173) (lf 12953559217) (lf 2105533) (lf 1130507971886301232)) (node (lf 1543675913) (lf 16040730831) (lf 3391851) (lf 765686708007419912)) (node (lf 125355869642914) (lf 6510321693) (lf 1867876) (lf 6493992586751244533782)) (node (lf 1450033) (lf 1630363545496207434) (lf 1130488178260787212) (lf 127558247841860))) (node (node (lf 112710479093893) (lf 15503843529) (lf 3178765) (lf 122058542325822)) (node (lf 1279072873654419468) (lf 1008921229322190992) (lf 3391869) (lf 7674755336560062316552)) (node (lf 7046832165) (lf 15101272273) (lf 112163608428616) (lf 7969786163542802956324)) (node (lf 12416606375) (lf 16040706222) (lf 1130507970007253012) (lf 12416606375))) (node (node (lf 5435957261) (lf 15638143177) (lf 3309873) (lf 6051162634893771505672)) (node (lf 12819095703) (lf 1777753) (lf 112160655638556) (lf 7674512144379207122956)) (node (lf 26941055082509) (lf 1099008067021611234) (lf 136354475212896) (lf 1044936280029069354)) (node (lf 105015911211163) (lf 1728691) (lf 1130514567479771162) (lf 105015911211163))) (node (node (lf 10403094675) (lf 44535388921869) (lf 3539285) (lf 7010438362724686807048)) (node (lf 2886000675) (lf 136904298930389) (lf 136350985551916) (lf 6124994653782087483412)) (node (lf 4228243499) (lf 8121032807) (lf 1130500272620437512) (lf 127555697705028)) (node (lf 12953575583) (lf 141303956185305) (lf 1130507971215212582) (lf 12953575583))))))
set_option maxRecDepth 524288 in
private def p13856 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17162fe80b9001201fc0aa87d10522167c1ce85c38b96027c2e0459f8ba210e604f85c2852300a4407401380c60a4402b8001082217943e885d70bbe20a400881510ba6167c0ab804b002609fc21c8038888b0e742e24435809610d422245fb831e21222eec075030d0496000883b0822177430981250171173606885cd0bfa178a2f9c2a7102512e615380aa887f0a9430c443783120162136c06b030f062c02c4163826e04ec30640fb80a2015c0d640ab83320efa000c00110761fa2030c179030617ea02dc2a9066100063e8884b0cb21934000806100b618a42d78841002306240b140019096196432680010c8221042088817032617ca000c84b0cb2210c4258659108218244258659052e033c0c3804b000204dc3144001888e12ec21b8445097210fc208818902c605440aa85af02ae03ec008884f006e09b405580008c8b1fac322484f802200e2426c051035d212e424818f033218a409b860890930a9c1df45f382aa182408181330be5211e0348058908b06541df4843902e21061ce8618907720ec40b80d90c3220e43e88659073a193241fc04d00a606b230dc5d70bc905fe0bf861a8c5b05d40bc86128c1b0dbc31645ff8fa218f20c2c60d030a061c2ff460d8c1a060c322483d8fa2193241dc0d500a60f641e6845f03ad07e60ee81f89073015402983be82eb05fc0ba861e8c37061c30d448d80a606ba22dc18d039d11262248149091a116a41bc09d01be073a414c103105120d602b82c09067040c0b7483180fa20be06a809c82c710440b18150905b10e40254165804a0594081811c905708840ed4829882205840a94811804e204240dc0750bfa0f641e687ff1036075a410c05310410fe61f183f8904f0684106482583ee0822411c17302e206240aa48178822205a410c04d035d207e00f87c6865b036419d832c903b01d40d7481b831606ba40cc0210f8d205e084819102a91fd61fc87f3882612b426084be88af129422b432d854a0cb2243c4c1090d1fb612d82bc8f6b028c050856a895f12c425745db8bfa176a23bc4c108ed18e6208815302a2002402987ec8bfb036c3fa45ed80d21fca2ebc5d7073a177a254c19f0f6a033425485fd026204dc09c85ed0b0618e4037802104c600c23dac4a90336205c2fe8131026e17b42c180210f69205e0cd83750779205614f80589027066c1df4811820204723dac02d00a20efa30ec055077d12a6254819b0ff917a600187c68953067c25445a18bd216842d244a98c3a1fac3da87d1102204dc2c544538952114a408c7fd0326015c06b839d0b51203e2e285b7013e15ea404c06100ba15a2400c131026e15ca2f4c15f02b617a23dac0d7042a01bc078802d0302000c3f6461d819a035c3fe805706621822308c0650095172603b833f01ed16a619886188b4305642d044a7803e00ba22fc3d9079a1ff40e943c38786104c3da84a6887b10f42164439888a12e421f41818832007400f80ca824b00240aa40cd88be200409281c30c2218743f5845f038620040cb841101ae08140e585a90b922024066805d02b6081c0c0880f00b20a4421c480f80a203bc19686349013176c3f680b700060024074802d023a202230ec1c30c39202e14c805888bf070c06b819700d2202c08080250fd610441028059040e072c403880f02ae04bc409861d05220a6c11f803102f6204421cc04b0892068c21c845e9027172406685da90230194030858e901f0404406c02502391fce06387f29017070c405801d1011202e0e18069005a20262f6861d027a160a403c0c3016d20163ff88018832105c208816f02e6064c400480382e6200608181548fff035c2088219831a086410240b7882202da3fec41101ae085410247fb80ce00b2092c41102491fe600e802c8fef133424fc4c1093d115622a804b087211223fac4110fe904960c98150823f047c00281248feb020c05c47f3804601123f8c1970fdf040409747af88561ebc1fb44c9800e003408e443d899210f425ec4bd08251fb620880b88fd7196407187e9854a0cc216ac055040904361f682d48217042c08683e08fcf0fa4180838f080d1f961f684268fc70c7c19a4471807a0a3a21ac43508e20aba3f0c0e3040a11e602b832e866f104c19b8479097d1f7e1f883e908620764205446788ce082a3eec105001d132e23b8479898212421fdc3e307f5112e2588478887710ec2254485899612121abc00900160d5a3dcc3d507921ee2249c191029d0cce1d8828685870fdc19984af0962124a15dc2bb00a20b0a3edc3eb05a91f660f181e502061f5e0c9814e8fab01c401647d3845209ca3e8c2a1045209e2207c42f081d079620881e481e7014402a80f2805f01bc01741078826126c25884c2820b041408383e08f9f0a8412047cd854609e23e5c06f01aa03c2194c0d906511f261f7840c8f8f01bc01640f98f7e165207ac0f9009a03d214ec33d053a0b023e2c07100611f0e03a87c1844206ba1a1c18f078109ce150827286570d0c21343278656015419347bd85361ef23dfc0d9067a0a7419647bd84ba0b023ddc1f3084d1ee60f884268f6f0c5c13783a9061b0c3420984850f6b132c25e47b3895a126626084988f630c4c18747af89561eb626584c88f570f8c17883fa816b022c05a47a9858a0b1c00747a786260c321fbc3e307ed) (q (ReplayFast.packedGroup 6 0xd3c007448383d6109a240c315062111f607580e700b111d6172846c88df07d4105446d8fe60fea235c003023908b621282868457009c090405f87d6048201cc3b50519006e02f801b050600e20e4c48d01e107060e081c9044708b411583e0843f088c10f842688d301e40d742d786260b5a231c05301e1084e109818d035d1186152824688bf0a941224459854a0902227c29b0481113603480f0842f085c213419b83360f020b6c29b048d05a60b6842502d111260cd8204888f0024091444587621ee40fc4441881a082a0eac07d013907360e683d303a910fe20887d88873009c08e42d187ce0b42167c3e7059d0b361f382cc86b70f941ad435d87ca0d72209c4b10901103e258849a85b3130416c440d88d611a2205c46b0899102624b8494880f125c24543c7892e120a1b3c49708f90d9625284a286c71294237436188c611d21afc4bb08d90cc6263841285b7131420942d9897e104a16bc4c308250af61f787e6853b0fa4207429787d21f22148c0730f790a2e03b829c84e30fac1b041e38822078a133c3e9080d07e61f5835e83cf0fac1b341e187d60d8a0eec3eb06c906761f682da832b0fb416b418587da0b620c1c3e9081106061f4840c82ff0fa420541798822079a0bac41103c1058e11487ce82a300843e240018002164a0a4c0010b1d0496000858881fb00042bf40f9800215da05ec0010ad902ee0008598816f0ec421340af876a0a1a02ec33f01e900de03b82bc802f1ffc008c05d0022000420880d30172000c3e3858b0b0a034c05b80c10176201c2fe80010afe15b440485690ad605e40688017017a00dc22084bb088e02bc07c858e817b00040ab815b0c7215ea02ec0110bfa0f641e681d10442206a02dc17100d606ba025c0010b0500460088817009612e430d404b8096004402d861f0002161403788170c2618f420c8417103200b42f7816b003e00740c081590b7e16ac0a8863a80b700042c2806f102e106420b805a80970f641e6804b00ba02f40bf81d0817b01bc1e383cd082a00cc016818101ea03c40ed830301b2101c133834480bb012c037816303ba004440b8149024a033c20c84170822081c40c802d02d6007c00e818102ea07e423084bb00ba188c2e085ad0b4202f426c405d873a18bc2fb80fd00b905d625c80108097004440b84b90002162c025859c82c7004440b8149000215ec03786170c1e106420b8819005a05ac00f801d030216dc2d285a10c2a054614680bd0502136a0a4c011102e106420b80750292016e40c805b00ea062c0d6414980ea062c03f81ae8157035402c407f800208842c1405b8ff205c200cc0210fa9004600c80110baa1764000856f103204c42e940198032016c320407b804200c200cc01900b703643f4404b80020e742bd40198c9a004400c804b0052060a025c419082e1044030804f030620640b9816302a5006600c805b0cb2012c034805b0022067402c839d000215ec14d80aa8097004403d8001009615ec055829b0b5101ee000857f02ea02aa030c419082e1044401815080bb077422c839d0292056c2d9405b80ba016c0ca861c80bb105c20c801100b60654208815102aa040c0b9806900fd016e41c80110002016c2c5861703ba00a430b86230832105c208816f0b5a056c32687bf0c960a2c27b82830c8d016e008805b0f7e01ec0ba804b00521efc0c1404b83ba004403080cf0b5e056c02e82710c12012c07f8448830700042ca41758f7e18a203dc7bf0c31016e008807b00b602aa057c2930c2102ae0148419082e05bc145861903ba16bc327841104fe13dc0ad862880f7018406780010aee163c2bd857f00ca0a4c0ee80ff0096111c25d844f08b205240ab815b02b215a42b980250bda01a42b5804500f602ec057401987b20f3406a81d680230f341ec81d701aa004400081830add0046008800103061612008c175082202ac0c4815102ae004441480cf030a060c00080190b15061603c829b00b1060e05584110312060c0aa40198002167414b8018830701c40b1417581560a9c0c483be82c700140164019800215dc2c785730ad2060c00c827f00be20b401c40ab87b20f340eb80ab02c605d40c2417f82fe1f2a0c2c0010b160e742ce417f83021f1a0bac5e90139058e03a818f07b20f343e081ce815710fc2d4407f854e0162014c01d0ff5004e0c781ae80031f440098001005203342f9801280531ffc00940018002004c014807f0326066c05587eb02ea0e74148407f8bfa117c009402986620006009800110760f641e68411031a081410985db03a5004e3e8801302fe205c0c28411107602e403f85fd0b86004c0bf8817030a104441d80b900fe17f440b8163005210e41ce880e866300042ec81370ba9058e22285d08157188c307839d0c5d004e15380ab054e20ec1988609054e167c41d84110172002c0098163048d167e41d83310002178a148c1370c0505d6208883b017201fc2fe8290824b05d4316860e802717ec0098645024a0e742ff4125802604940c48612802720ec00985dd02ff0f641e6817f000220ec3f485e2830b000430d40138002004c02b85fb107610442e2829b0bc105fe2fe81d6802717ec000883b08220a942e68185102e05fc00985fd017201fc40b86190b3e0e7441e418580020a942e685fb030a015c41d84110026) (ReplayFast.packedGroup 6 0x6ac1dd85cd0a120bcc3ba84f30342141213dc47504e709cc28680c504e6142c1f380c506c609cc28382f309da12f416d848506ce06d42e04273818a147428b827b09da09ca142c431024e147428784ed06c6142428b82f3050909ce13783e704e50266002809885d30ba42a1454b838605d228cc34d0a270ec40fc447587620534238c47103f10b6616c84cd08510d2e06284750696144428c87b688eb0d2c06285190c7a03141b1851309da11d223dc34d03c10d8e18a854a850b09bc11982ad059a0a141b1847a8b8307b418782cf0152023423680050093032c03480488a970c4c18b854a88e30d441a7864a829b0ec4003803f0be5026600480988227044c0a68058878f01dc238434b87620d2c1e34433813a07321e3c12708660ec42f9803f094a17540a6864a86970034003834f078d031628e82ed018a0d2c1bd85fb06021704246c10d083a12322fdc0c50bf6147419382bb0fa2143c284826f0c710d2e062832706960c041c887a4869703142fd851d09da0c9c15d86090716143c1a585228c13143c28482ad0f4517ee1d881270c32024c304810d07fe17ec0fc463d89da18f428745f785f61472062c0c50a4e13b4185c3e30a3a0c4c16c84ad0f5507a61c48508818b07b41d885f703d207e40f383dd069e03120f4c127086617dc304810d06160ec413281e9050d18261d881ed07b60f7c16281dd018b10fc06285f28bef0ec40f6819d030a0c2c16f83db07be0b1426f81dd03f210fc2f9837b04ca00fc1438609020605d40fa85f70a4d06ee0dd81e28c9707b40dd800f037b02cc23641bb837606f40074647897a12143d84645819601a407b45f38be60a32320c06d058118f613782728b830c041c885c08c770e2c0c0427784ee10b231cc2ad0f410d2e137834a8c5f02a40f14209841210aa2fdc3db06a20d3c2fd81848c3306740c283ff0919137e1d88568824f0fac1d8812684ef07d42b94273862612f424287a68463041408e41e9894a07a413b861904e507a61d881e9094a1754027805704f208bc118810d09be07e413282c0862302a4188457387e206d4232c1ed0ae5083616c84650419124617084908ae7078c0ba80b1016615ca23fc3b103b907ee25281fb08fd15ce24985728c5b0fcc1aa83e08c53124c0ba44e3807e0a3a26fc28f018a0612236c1e50fae078a192c3130632138a18fc3e308d90c7618e850d064a138a18ec31d063e137a311c027030911ce21680a908e5186e1f48411036a0fc41f045d58baa053a1a5c34b0fee186a30fc3af05b11876083856c8bab0d442ea41278822049a30dc3b90851186602b800d029d185e0da84a503f60fc40ec8493039d18560da861387e6074a292c40d104d12561f3849488ff124c2e1440b88fe102c05344f98772149226ac3a709a90d2e1a583b9073d13b61d583a909d907a60f481b503f6078a26ac3ab075213e2248c491092d110622084d48c2306d4307c20302e918361a483a706bb041c1ae4609845e022c00744838822120a301c221005a012a2ffc299058117f602882788bf7024400745f78b9a1eba1c1c3830a1117ce13c8299051d17be005827883270f8c1f2852081bb064c06e82048bd30adc02c45e587d210bc21345e3846209e224ec36709391786088810304e1174e2e984ce8bbf01dc16045a9871616a221ac0650869176e00381208bb3069c0b945d780a603da2eac10303b913461bc838f04810d961b284d10855174e25783f88a330f8c1f385188ba306240d745cd8772148a228c4af08a1172e1d3851e8983063426040db831e1f0a041c08301b5125e18d84968b8b0bf41a245c3836a073a2e0c10d07a2099a07fc00900060482033c0ff00cd16fe3c18791073a1d7a2dbc3a9074e1542249c10909250ef60d5818902e10eee1dd80570779155e17382ed05e2155a2d9c033005e01442d7c00704810d6e1d6835a89630c54166433989620ce21e3c11d03b90d7e16e83c706bd16b60fc85ab87b606122d4c34d03f116963fe80108b431afc14086688b3f0c54167459d86920e9c1ae45858b0a1a6a2ccc3b500860a3a2cac1f70859164e1e883df03ad124623b849106360cd2262c3f103b213122c7c13102661a922c5c137014a1c1a24dc67d014219ba247c49b091d08261048589881a13522c2c1310d4d160e09b81330e7515fe0f581e281b7036c04e4031821a026200ec01d006115ee1b887ee8aef015402880f6824f07b4213406782fa049a018c067006115ce04e81d6894b07a4252416d82da09a22b7c301021915b61a4835a81370c6c04d4569869a15a22b5c1f3076a010c0b744c58862060a191c323011e13122b4c38d03f113de27b86f104fa1bb227bc27f05021cb226dc4b10669136617e810c898f0d241ae44c585ce0b3a24ac495059906460c88109025d130e0c587ee821f043c08883e0835301d411081a8898301d406b8058897f08840d544bb8ec606243b844b984fe09f436d44b5804e0262258c40905b50d4e0c9805883630d4c1f983e0835706c402781aa894b07ec0da81748947149c250c3850a3d126e3d68428892f0b84167444b885a0cd420484d281370b8421682cf0896133a04bc09b0006025a154c2a90781103e20784a0892b0d9c16d448d87b607e2239c1f503c50d7e25a83fa847708ec1af8472816f0fac05b448b86a2))) (q (ReplayFast.packedGroup 6 0xe7436e45c1801a091c2d5c2a50dc1162e12d844e819f1b6406886cb019e162a1dec18f1029036e06d86d6873f018c1cf410f821e05521cfc0190cb9071e1b8812e82b70364370406f82c206b200cc019073e1b8c03786d7103200cc3678261027e1b5411081c7077a076a00cc6d1073e1b8c0ad80190da9056e0ad839f84c616ca042c085073d162e04186cc8a1b003412044ef83162074151c2210dad0576151850c82b704e4371413582c61b7200cc13500321b3a0acc15b02ba0564375415b8dce056c38f44d789ae023c27744b989721c5a2c2c5850e360a0436f4585850609f436e4581860e18ca2b0c3e907da0c1a149c27d05250a9e153824686630fa40ed8580837b06f419845078a0e162c2b085850a0e162c2b086868b17141c09f8141026a1a4a2c2c1390d05160e0388032859f0b94167457385fa06722b6c15d02b61c1a2b2c3b50f75158609d814302821cc22afc55f0ac2197c0ac86628ac3056c0ae86868abf1984342815f0d391576180819c861f16ac23f406b80d6011a08cc351023211fa105c1f7061e082a03dc06f00f5146e1278648830f061c1bc44f18a36045c278455b87d60fa41cc4537874e1872292c3f303ad14861f687ba8a1b08bc13c450b839e074c06f83a30139141e28385850d21141e283813702661d02283c737027a1d3a27cc3b103cd0ba61e882e889db0a6c12244d580ee0d12267c42f05fe099a263c4cf098d134e08b8520899f0dfc1c285608463008411844c78ac60df42b244bd870e158a115c105045512de17f87de89570ecc0fc43bd84ce107420f83bd035d12a603780d501ed127606a8644891f01bc07b4343854208a412342af831e21341a1429385260aba242c42f0606099a10dc0d300ee202a108c21b0422109a23ec58904150d6e0f681e2820f041c1ad44758b56077201cc04300710d7e1d3835e88e70e9c2b64271876609c2238c1330b1511be1f2861e834f069c0d28058807700ec2ec427186a20464138446d8bc20552235c04f0bad06ee06980b88167003c05981ba888f12a407e443d858a06121c9c0d7072603da214c4290eba1bdc0ae873e885310a40ac815f0de910a6379815b0e71054e081815288270024235440d84f20042203c83703a50ffe3568769026e1d42105c1f704150b8e1718712876f0fcc1a083e085a70b4c34485830e650e8e0e9839f810e0f821c9c04f009a08121a0c1b707250b4e1a082d2872706e40074383833204ba1a0c13d02621a52198c6b10ed604dc3a942e987be073a171c729013e1aca16ec2f505d10b4e3a585830d41080e06b8204837b06f43a5813b0d4106f609c81430d2906ce28781b1855a14220bac5d30851031605882f1015202c416f8175028e03141778548818b02c416f80c482eb0d4c0da83e503da06cc28b411385ce156a088c2e30a1102c605480ed036a0444058811302ea0f943db850e82eb02a40a383830a0a0fdc25b840d021a0f442378464828f0ad4086819d058a051c20e80c7051d051e1a280c70f9a0a22088c111022602a417e80b107060fdc25b840d030a0f4423281f504161412088c0b10152044c17e838307ea02a4169809305fa0fb40d883bb0726076c2e6879081d7051c1a040b18a4e06d40588113023e02a40f684110bca0edc2b98203085e0fc40bf80eb0fd202a40f68345073e0acc08840c58ae602a40f684110bca0edc1008203085e031423e82a5068902c60ba811305ba07b4054833102260bfc0de80b103c505d60da8174868309ac1d1417583da02a408982ff0662078c04880b1816202740ba849303b60732198c1b501520d0419841b1882206c2198c1ed02260ffc19881e501820612198c20103ea02a417f83a707da10440a3814f0c5a13e419843ff8822044c1f681ed084e0edc054811305fe0f441ff80b10b92030c3e8828887ff06f405481ed03ca124c073809d03b6074a1cfc0c103390d7e1a4839e85bb0f7c0c2411386be044a13bc3f306f1044e0da82768223078c23681e503860444089427784ee0e9c1f281ed0ab606ce18a81b284ef0b7413b430f8b1210aa15cc38f04cd031615c82b300b102a605480c5036a0c4c22381ed05d611c216ec4cf08260b720d9c2db087a101c0fa862f061d02a60d985f7015106ce05481b307fe13c2238c3fb05f712b425584870f5a11cc18741b3888e0bec1d3831307ca136a0d8c1b10c5a192a054c1b30152157a223c1b30a4d02a61d380a8818b03142ae444180ca0aba1ffc3a7022e0e141fb87b3098d0f0e11c82370a7d0e860da86290b8506ce30b81b30ae607d429b8365888210b20dec1ed001206f21b1c3150aa906ce30b81b285a3009c22341b3818a147c06282d109aa02a60f6831307ca0d2421e8647078607d405481b303c50d4e1d583a709f90d2e247833485a30b4405487b1080e134c13b42d1836a07b423681e502220b4430d433186ca0d2a168c1ed08da003416883d1048607b423681e50222124c006857706610d2e1a483a08663211426842d18aee07b4236800d03c6079410182d085e70ac42f442d184f20d4c01e82b705110a16168849d0ad909ee1118246829b0f94306412780ee03dc02a82be818b147409380c5029a0ec41a5839108e109ce2928330818b031428b83e70c79049e1a580c5050a09ec1c580c504e6049c1ff851d0a2e) (q (ReplayFast.packedGroup 6 0x44e2468455013e0e7a078c2f10225036606c80f0897b17fc14644b9809e01441e044a1885e05fa1aec3e506b912362c284b90e2911d633581310cd901f61a6807c889b11342c7868d026e1cfa226c74d09ee1cd21fac75b097a1db21f1c69f0d7a0e7435a411982320f8c12b824d0d510f8e358824f0efd0f761d887e482331e2435582530ef101b618783b1087a17cc012843502320114028806d04f20cca1dbc0d908990c6618c831509c10d262cf8311811a0c42075c34901d616721d5c42508e90e261d584f286ff0c64273426f875a157c137435581260244245434f822e13aa075c11501d508b615a84d9083e08b40ae85c485d716b4121418d83160632161c2eb058509de1aa8276852b0d3c289417b82f60a5214fc3b1053d0d4612b851a81d709bc0758038860f001c2e8421782c600420f4c41d083e05aa0dcc0270339065e1da87e482db0644183410b86f606e4085819703d215cc17e84d9058a207c0b641978942042c0dc83510766105c1bd82170ae6136423d83df1022065a10bc4a106a20ec41f183890f6e14fa085c21709420d441d283b10a2e143c172810a86a31824250431d896a07820cbc34d07e60fac1bc823f07e9037e289848d00fb0f3c1ee83d507b60fac0cb807d013a014c06f8350837306e410b4307825e062c0b5421786fe148a0f4c38906fe151a0dcc4a106f60d342fd81e903c2206413482df094207a41838569082e0dec1a681e107e60fac11f823d063a0de41fa83df0372085a18ec1e909420c1c1bd823d069a07842b483b3084a105c1d284df07e604ac24983b70006009401382170a4a06ec18e831e8a4b0f7c30885e887eb0fcc41c8813010a1492183c4a10bf607a41a683f506f60784183881904d1085e1f5837b03f2105c2a0420f841e085a2fdc4a1053617ec26f82bf80ee0afa304c34d06f607e22fdc37b0a320aea1a8c351025e00622fbc3430511042e190831e81c7038c08545e9887e02a405a43b787da1ea41db45d1808217ca2d6c2c5021905e60da85c301b605e22d0c16b058205ba2a0c54103090f0e14d8222831b0fcc0c6818f0785020e04181d6893b07fc02c410582de04141604273875e09ca140c05100aa03c213fc281093a09fc13e86f8893b1ddc14186fa88ab11542d0827d0506199a140c6fd0f020a043bc41bb8376032a161c313058509be0f9826e80b7016c0b5435f81061272062c4830189086e02185990072086c065431183e6010c01c80cb04d60c42137c3b5008605c204ac26f06bd02060638095012e0204086455f80ea174213bc12b04ed0216042809c88ab11543324549826215d22a2c7090cde04cc383452d86061f7a294c2e7059910a633d81310cf105662af84290146056227fc3b30a410eb60f98043076a05ca083c3ad068e041a27bc13d0d310ab629482ad0a5912361d885ac88e70e44180848d04cd103e1e883010fb50d7e239840f06bd12f61ce8764819b03342064385897a0e141c48544897b12f42a44469834213fa21ac7a90309022611e8089001d0e7e27b839f0dde0a0c39740218042048203cc46900ae01e206cc0d906890b060128120809b013402a82c0852b0a5421a456d8ada004a03cc07905810f4e1e983dd06f1178602183b50be5176616380948b9304341ed847e8a6f0f9429b45c18ce6028c38045ab8752143a2c4c0d509ab1354078457f87ba065a2a6c1ef03b5150e0aa816888830a54220403b83e200ea216c3b1051d03161ac80c481630d64058414785fa051a1d3c3c9085908960638224816707b405943a383720e8a142c3a7050913461f784d08a83009c3ee44ef85fe10bc1a2442d879e0f741ea8212832b07dc41285890859021e04e807d010e0652241c3b509050e0e1c584c485bb045c28f421d85ba0b9c17785408193032410e80f482b30e0c0ac86e8898701d407b419783a2074c0cb810a853b0bfc14e446387c61fd21e1c01906f108d61e18543046a153222ac6b704fe1ad21cfc4f70e550e0e01a81590e3a057c391422384460902197c04f08c50a8e013802501950a7e0fc834f0be5089603480478046011a109c2230485073e1a6838d03c1071e00580070129066628b808f09cd05f620e84250449056e0718184826b1c9c388809f0d55038e1e883df03a1036e04181d081170a9404540cf84720c84166408b81c60cba037c06d008900661ee83cf039d004e03786d10026013c00c865d01161b540a1813d0dc615ec367408b80ea004a037c0130032197403a81370da9004e009806f0da200642bf406f8032197400981430dc60dc40cc86e08027006432e86d5053e1b8c00986d103160dc40e3401381b61b7c36a815b0b56004c14a86e5031e0162009c0cf00de1b4c0be80db0dbe0e7c36a80130115033e36b86d50426033a037c0190cba04cc03740db8daa056c14f86e3053610dc369825b01b61b941ce813480270a8c00986e50b56056c21b86d306d20d0c2e4429f8032197409d84ef0da1042e085812e80df1b54367818900dd071e26186cf038e050437141c78b82071a0ccc2a5048e003411486dd03220e0c369839d0dc9036e06d86d5053e056c00c80770cba04dc368819900b10ef603c83bc8117115403340898112022c1bb45d5858e06122e9c00b048d15fe09b865c86ef0dcc1bb83e082f315fc24981788b93) (ReplayFast.packedGroup 6 0x109425583f30742018c0e58379047e204a031c34d071a07e40e783f3095607ec00a842502ce06d421f8417083a13bc08583eb03a604ac40c8063004e0222031c107013d00561c6806306ea08fc00a8261037a06341df4015871a0a5c00a806309be1f4c3c1821f0f121dfc13e8552843f0dd41c6834d04ba12ac0de883f0779018e1f9838d069a0de426f87d3071a0d3425584930b7d00561c684df047e08f410f878905e209241ac878d04c21dfc3588275002a018c1138782843f0964178878c843702dc1cb4197808e065a056c0ad0d4907be16884b4804307bc010421183ea036a0aec15d099100c601884ea813f1c34392809f0d4107f60fe849c820b04140b541f3876a0c1a0f7c83302e5079e31181208233046428441dd822e13f20bac5bb0b7a109a0b4c1010581056e12d85f682ab0b9c176855481ff058c227828881b3013c41a40ab81fe12d2023c1ef083e109420c852101ea011c17e82810482109420f84190a42142a023c19d083e1064212852102ea107c21284190a4207bc14080f5008e0bf42d780f505fa0a042868435038e0902023c0ab008e107c21284190a4207bc19780f503d6036426c8075000a150a055c047083e109420c852103de0cbc07a81eb067e0cf426c84d5000a0554410816880d308ec2674047883e109420c852103de0cbc14080f500d2211c05580d703ba1534023822d0a16010413c81e6808f01a4023815a83cf07bc20f84250832148414380bf09b107760f7841f084a106429080f505fe067426c8307044906ee22681dd08e206ec050842883bb151423a813d026e1c0a0ddc4710935069e1f782b882eb009c26c415d89fe0ecc25a81dc828f01b40c24145879e0512015c02b0a4d037e28c80de828b0f242704129837e11a208ac2330a1103ae1c5847a819f0ad40ae85ed0a0502fe19f855e815b1a8420286a6811b0ed41474031871600c2036c3d107be0b1c203402b8056145c18a806d07120c6a036c06d021605d2036c10b07f212b423b806d076600ac28b83150b9a15a428482f7096208cc2878017011a0e6c18f408d811a1404015851709ce02b42408489095e1eaa046c10b0056145c18a81b5011a07ac17d83f8811b042c0158517062a0e24231406d8a3e00ac28b82e507f612b423b80cf0a1e04a418a846f09e60b3c0cc403583ee1402015c2f10056143c18b85ab063d00ae01a802b0b9603aa01ac02b0b960452015c035031e00aa01ac2f1021600d422883f6806b0dfc036808d0762139c28585f3006a02fa08ac37f063503ae08583f9095a127c24c802b0a3e167407581168057042c1fc84b308ae005c1aa847f022a0c2c0a385090056051425e80ed0a09063e2e580170711061e03d848c82c3147c08b811f0356141425e81db0e75052e027818f030d046e128850881d30a6c3f640b98bda02bc11240b380561422030c2570a1100e62188391088900c61f78266802f010c0f983b307d6005c030800b000e166401c832b067e08bc20880310375018600b804303e60ecc1f5859905660cac402840c802f005c2bb803904f2005c01c80430766002c0038295045e16641e3815f01ee11cc02980310435005e02181f3002e018408d80390b320a6407480ed01ca069c02c856b029602e406585e1001608bc01884730bbd01861d683b307d6087c1eb83cd07aa0f6425c40178766079c1f583b301ca01842b5821f034e0a8400b406180860a5408d827107660584030805704f200e2030c3eb00c211b410880b289730fac0ee841707c1125e25c803286231d643b981370d810b3e18a83fb095a11dc2438311059d0e7e1f284968027004c1cf448b8916144a27ac11f0bea134e26984f48a8f0fbc31d44ef87de152a23ec47d0b2913ae2a3853887870f7c1e884ea85270a4c1c782c507be0f5c1e883ed0786090415284ef0aed0a4e0ce83d1099e15dc1ef83d707da0c04111423b87e2076a113c27d0526089c11d4503883a0a3a21bc3f103010d3e1a785028697107c20e81ab104210dc0b8431b8216118a170c2e106360d2a1e0c5770972175c1e04471814a11c405186fe89f713ec0d085348aff0d14152827a82cf059c0d5456d80ae2132171c2e30b820294050867e89872084261448d80521234019455f8aee177a250c3f10941155e20f80cb01a6123a27bc3d109ed152e1c581828a8f068427e454181da155a29fc3010fbd14f642381728a4b0e4426244cb87e210bc0c141e3868613b414340db836a036c0f1449787ce145222ac4970996115225ec1a109e5045e08b84f2880f101c3f887ef03a2014c04e415f897a0aea071c3f107d2038c0e64013802615b40af870a8a3707541af4357810a0d5c04e450b838e10f227bc3db07be142a037c3e5064201ba146c16305190a46148828889b304342ec819c817317bc05c447384ca1662223c00d0bb5057615a85c509b215cc0ae840f8bda0a221d7c3af09e5086e0f9821a82db103c23940818022005c223402380460202041c1b50106078a02dc05b02d90b5602b82d489d704ac0eb435587b60d540c244e187b60f542bf40038006024c0dd44b18962145a246c07102e504a62cf851680b70644094805a88d306442a5445585da1f8a083c4690a790126151804880df08e408340458be6008c0378045050e01442f1439f8ada1c121b1c31306c5)))) (q (q (ReplayFast.packedGroup 6 0xec0c241238f0e04763be80fd0d5d042e1c7810b021f16cc025410b87ae101408641018b4204040f440fb81f60aea084c7270f0a028c25386aa820b03b40cc84b7005501a625b806881fb093c28440f98702142207bc3870a1103ce126850881cb094c28440df84aa142206ec2ef0a1103160c785aa81830c541a4409383be037203fc411036a007a010c01d02a2008201dc3d70125004606b84c10a790016008841703e200140b980290022105c0f8800502d6205c07e880101f1001620b8011007607c4208807f10460014301407f805201fa008c819009608543e88010809f013c002814e8037006c08240af803615fa049c01b09ed024600d8356810f006c10940858036021202fc01b0189016600d810e80a3006c0e040458036088a020c01b06ed00fe00d822a807b006c2b2402d80360e8a012c01b04f5008e00d8426803f006c1f0400f87ca09ca001c00f0006007c15a80f4801f007c007816d03b600fa007c03d0006007c0d582b5056e0aac0b0811f0aba15bc180809101260f7c162802d064e008c060883101ee003c06b835b0b2604241a98159004a13c41a784e9062607dc31f8336804b0c9c08f868f0e8e028c390401f807a000c15a82ab0a7e009400f819d103e047c193804109a61a3c3a380a310621c82020c10b05861472012c003008a010401281b904ca0a7a022c5c904ca13e2020c003056e0ac40fe803d023a104c080848b04ca04342c980d5010d00fe26f800301be0994086806d0b9100f60018259007a16b42f0403d83e6136200fc2590007000c1da828f008202bc2cc850b09b20bf407982788007006c028801f0006137c1d8842d066609e402b8055020600f43f785ed030a0f5c27b8593041e076a01ec3b108fe0c3c1aa804480071f4400f805f051204cc001837b024608fc163816100b200f401f81fd0f520f0c072809c80b30d4c192831b09a605342b1400382660a24001801f00b209a409182df04ee0d4c02f87a9007e064c192813985b6102419a851c82670d4c028801f00be0e542638461023e064c09987ab09a61d22091c5ed03090146091843c8007007c02f8029051e10b414483a5084a09ac0018029051209e440f843c800700a402b8051005a00140a781610326129400183250619007e2ae856f058a04e400f8029005a17f4144413986021574134838f0bda056a02cc05906de0eea099c4af05ae147202cc05902471f4420740598036061421e83d107ae0f6c153823f06ea204c02c8592820707542ea809c81f70a3414d864081e30fc40c140d186061282067c2f90a11019e11b850880cb006c241405f819e15ca00dc3ed00360fa4078401b87d60fa402f801b00ca0e1432a40658ab6006e00d826300be03ec31386550036206409f85f080bf017c19d856080bf194c02f82610035017e1f483ed0611009e12585088037006c09d80d1024604cc013805f0b1a15d42bc817700ca0fac08f815706d20cc4103806708a611740d1405f87d60fa41f68143026e182c1cc80ab0b6a029412f8606804f03ec1f580d102660fa42be85f9027218ac1cc80fb04be189c07d83eb07da029405585b88037034409180fb0282040c02f8027003618942be85f90c4216e409c824f0c561424052825f0c4d006e0a0810300be009c1f5811f02ae059409d80d102460fa40a58143026e18142d186010b6a182c00d8283049e0e642218361014a11041b7825f0cad052e091814102ca0fac08f8157027603441f4858d0aea159c2c3813900360a0c2cb844307320d84124844106de166a0a0c0d1026704cc0a08571026e179a0a0c13d0a9104ce07d857d0bd604cc2fc413b81a203ec1f583e9072a131c2cb862b026e182a068c0fb07d60fa40688395098e06442cb862b027604f42fa413b81f60fac21184210202052a068c1410276048c1f5837106ea165c328865b027a18dc2fa835102d2070c0e286490b62190c2e7828301a205ea0a0c13b01f60dc4315413b824603ec1f5842102a618940a081690c420a3c09d85a6828303ec0a981410af9054e0a181230b1a0fac210813f0ae205a414785670b0e04ee141810b02a5048e07d81230276059c2be813f0ae1059e09d812301f6059c0a0c1410bd5059e0a1813b824604ec1f583e904b60e6209dc5970bea03ec09e862a827303ec09d81390af9048e0b38175024609642c880fb0286189a0bac12304b6096432a816787d20fb4078414b8b42047a091c3eb0536041e223824081f703ec2ad842308360fb42108107012e01d4110819902e901d603a81c8820f03ec083826307d2076c198825f0c66108c20d8421014602942e3883102e9041e1f483ed0442048a07dc3e91056041c07d412381da15042c04107821618da07dc3e900ea0fac07d8107035e08842518636820f0fa40c581a503b6048a07dc07507d60f241e283e9107e03ec0d681070296131a0a9c3e90aa5048e1e283cb08b5041e1f583e909e903be047845480d301a414e409f83661472044c2a30245018e1c8848480b30de441c8084802b073c1a6838d0956018c0a981f9083a13bc00a810b09be0224095812d047e1f4c1ba880d013e041c0ff805901de0afc13f8510820f05f441f85dc813f041c0b383f481130e341a681f9082e12ac0e783eb07e60de411f8813077e0ba40c682310379018e1a6838d03f2) (q (ReplayFast.packedGroup 6 0x2d2029c51d000e0164182851f02b6014c0878141013a06c40a3847d055a06d404340598a3a147c0038153020a0d8c0a5800702a601640a683b905c101660ad800705be11f422581f502f21402029c4110c6a05b410b402582f60912010c029103e071200dc2dd03b9001e003815902d6048c03c80f2800f0084076817b02b603d408280ed000e02bc1a9839f06c6173416c4007800e01540ad80f50042041402980f3082a01c400d81e9036a02440e9401b82b603cc00381cf00ae03d40108105083e105420e80710b860ba402c801a800f056c07a8021004a096c00340258042056c13180f4800f001c010805300e203ec123400782b603d4010810500a603cc20f8415083a01c407681c90686091c0128287001a001c22381b51046086403581b903990086076802081f706f41698105088d01c607d80710392073c136407181fa056c079841f083a03d40768071020103f60ad80f501da0644091802081f7056c07980f5083a107c07d8371032103ee0b8816f031615ea067c35d068e148a03cc161004101c60828020805b00b42194053824605aa010c053004201c415d801d02c609fc067854e80e3014c00e81630521014e02984ed01fa0272029c15901e6107407e80788043014c038802080f303ec04e402182b203cc20f841d02d6048c0e3802106e20ffa010c769003a00843a18173022e0762038c05302d6048c0ac80f3039e01e404e80fd00e2054400e81e280a71e2c02985cd0f1d014e02982a881fb03f401380df0d5103f63bd80fd0d59079e0e981cd036a06b20aec15d03cd01060df8040815f16b4123407d815e05ec1234005800a01f20a5c0050295042e00284dc8057042c01541f1800a0eda078c0f10055018e031802a80d301a401540ad815a00aa0f4c00505a9024e002809280bb001402e41e5800a11aa0d3c1a7005502fe00280be81d703ac01541e3800a0d2a0efc02b000a0a4a0edc0050475076600284ea83ab00141c94127800a049a0e7c0050ad9072e00283c08393001441041c78a8e00aa0e2c0050aad01e600280788387132c01541c189de00aa0dcc0050a35038e071802a8367001413741af800a0a020d6c005040506ae0028588834b001419741a3800a0aba0c9c4cf0055063e00284a8831b00142474183890a00aa0c0c61b005505fe268802a82fb1794015417b800a15da0bbc005089105d615e802a82db00143f0416b852e00aa0b4c3030055059e133802a82cb10040154161885e00aa0afc3fd0055056e1f8802a82b30fbc0154153860200aa0a6c0050a69051e0028532828700141024135871600aa091c38f0055042600281aa820b0e4401540f7880a00aa07ac181005503ce0bf802a81df100c01540d185fe00aa052c005098500c60158005006101d60028074814700ac1bd848501ed016e002805a8043008408f409d814602740688135021203bc002857706521e1a04ec0050056035406886ab014620c404e8711001602943c280f305fe15dc12040f381460c14077c33b0f0d028e01580050146034435588310e22029407740a38056001406886ab0e4e028c077c7850606130c3b3825f02861e22068c02b0c6216cc0688005005616cc40f802901ea11ac24784a90aae035c078838f01c503b6250802a81cb0014059807d0d61036e0028504806b001401a850481730904003802f00c102de00284fa807303d4002c0050a1e00ac05b80390a4a147a05bc0b90a2e00ac3ef82df007214b411c83a901720d8c24a40398056076401580b90072025c3ef8305020a02cc2d98670807300ac05c87df01da0c12002c02b00721f7c0a6802b0072039400281f1086202dc28f80db09e500e601580e5000a02e401c839f06a600ac296851d01720d8c3ef82df09b500160158431000a00f2072c02b01ca03cc292802b0a5a147405c851501de1392079c0e501e6147c1c1802a81e702e428b80b3005602e43ef830501ca03cc19184e5021f0ec40f140f3805604143ef82df0815039601580b901ca14b428e851701de139a072c0f7005602e43ef8305020a0c6428b80670509036e01587df016603dc16e811f0b661a44202868880e7105c0258631003a01cc0af40b980561f7c18085b30056036c3ef8405060212dc193812300561f7c06d840501ca02e40a3802b0fbe036c2028301009612dc07280b908620e5c15d83ab07b9039601587df01b60c0405c80e5038e090a072c02b021e131205dc0bb024a03cc0a4406182a6039403080f30d75039636180e50f2d054e364879f01fa1e8a087c02b03e21f7c18084b70862101405c810f02a6086c15d415380561f7c18085b3080a02e422f802b0602048a087c02b0fbe0c04087414d81b6101408740db898a00aa03ec02b06f601f420e80f080fb00ac1bd80db02960df428f81f9079e060c20f807d028a0d7c07a40db81b60d8c28e802b06f60fbc0c1841f052e0b7c282847d0896084428040db80560dec0a6814b07de0a5c0c18301083a107c07b814f0a7211f406d852e829f16a4015414d80560dec07c8301086d052e015853b08fa14c41f880f1083e036e06d81f506c90506015816d057502d61ef860f016a0792029c05308f104fe08a82cc827703f438c40b9871e12dc05c81338536177a05cc7df080a0cb43c3838f096e027c1c787df080a058c1b882890172) (ReplayFast.packedGroup 6 0x54c0124003821a002c00c841100060f441ef816702a60004043400b802e000c0ba800700160064208810d07be0b1403e80070029006600c800302ea148c1dc801d81b6082c280401982b6000400b81930049005e000800705d5000e0b0817b000600040574013897a036a002c129000900460b280048017057c002400781ee0012001c0ef00090006002800301ee000408682c5003100060028001000e000c09185b306de0dc40058011002e004c00e87c303121f4c1f180df0f321d841ce8792803b1a8c06f876e802f1d5406f869680270014008800b000603dc09185b3000e059409b81310d16004c15283450439004e0018123026a041a008c0050016000c07b81230b660dc435c8757002204dc3b84011800a000c000836f001603dc3ce819f0f8612ec3e9839d0f29002e00181350246002c000c005000e000c09185b301ee00440008149004e0492008c0050022005c00181230b6603dc04b8075001a007426b8012803b001400180f7002200740b2800703e2023200ec0390023000c091800702c60a2406380050006048c07b85b3003201440084019800a001c001812302ca03dc22c8241068a05ea00bc0050006048c07b85ad002e06742f680fe802f0014001802b02ca065a003c005000e000c07b80158b5a162a003c003000e01dc074400b846a154408a8558800f0a6c00a800b000d00560028003097e048c2d9813501ee005400b811f00361cfc08d8686802f001400a8003097e04d408f80170e7a0b7427e4017800a000c09a8015023e12fc08b873c802b02dc00280030246059407b803100ce0a2c088879a8017001400181230b6604d40b2803d036602042238278800f0014001812302660a2c2d9816501ee06ac04b80108007000c0038259017d001e0058039003207b40ea81e5002a001c0bd8159002e00740eb83bf07a50076002811f03ca06a40c78506802f001400580030032032400a8419000e0b7c02081df06a6005a00cc0050006002c0f2817b01de006401187fd0b4a08a420640198032001400a8007023e002c0f281a90072141c014881f031a034c0654019800a06fc20b8003001605ec0ac801902a6011200cc015074a002c0038363073e007406d401786c60e7c09c40158006002c0bd801502a616cc1948060802b002c01c85990006002c00382df073e0d8c01f400b800605640c185b306760182003c01700060d340058007024e054c1b1817b002a15a40f084ab074a10942648819082602a413a831d105e01240618113028e00641f3801d897a083200cc0b7032a14aa005c0050006005c0bd81e5002a0d3407780bf0b66006405d83bf048209dc0f0800b058a057421e401980060c1400bc01502b201a40c180c50a2e0c541f382db06ce14a40a781150762143a00ac00302b200e402e81af03060cec05c4003803205640b38161083e00e40f28003002a00740d980170086166405580cb01a60bca00ec01502b2059c0b080390042049c134400382b2059c0b08002803305640b381610032000e00a8003024e067440f8268802b05640b3801502c200e400e84a7038900660ac816702c200e4010801502b2059c0b0803902b2059c20e8569073e0584010826905560d8c28e835302aa0ce200ac15b02ce05840bd832902660182009c0b30cea19bc08880b6802304d4008811f02120dc40dd4011833a00140918165005a00440d78037002a056c1b88013034a01d40d6851705c6044400c8311027619d2016c015007a0ed401c81a502fa01940d6804705c6037428b8019016619d200cc501011e07dc085401580021ed405e4011800a00440b280e7024600543df80b30cee1b140508680802b1fa41a24011824604cc2cc819d02460dc40084013836a0112008c21d0266029404f8310801b001404b81db02ae066406d803902120684004811f00361c1a004c15700c602cc337801d005e00cc03d804f0025001e0828512800b001400381690b66001c0028169038600241cb804b02b60dc41b5836f007601fc006817f088e0b4c0e48219005900360ad803b00fe01540f4802c8013012c002800702d205840ad81c1001209140438055036a0214006400982c207040038169074d001601c800500a6012c004801500320164026801100ae0db4078841f0371016604e805901c2047202cc04b00220dcc02bc15b010900460ad80108033002400a8053000a07341b880e4802b002409180f1083e005406a81b8802b001c00281530012048c078801902b6107400a839f06c60b7c0e8823d0682138c01fc5b70271006612c8006802300640424005801200fc09180f1083e035c0dc80570c2a04ac100841d002a014c0bd80a500b2024c002801105460482002c0f1083e022400286b10ed604f43a24059883e107408080a880af050c0bb812d07a6184a01fc007017e014c01f808b00c100fe004803f06e200ea01fc03f000e0614182403f8012014c1b8803b026a0dc4025815b007e02941694053801200e42d98123004203c200fc1e90335003602b81e901c500260ad81e500b2079c02981cb02f6001c0a98145014a04bc004800d036e0334164801e80b305ec2e9882e80a7014c1ac8059072e16cc08c4059800e0c14155807301b20134029835902b60b7c081839701c605140788143083a107c0da818103a601b40c8805b0162))) (q (ReplayFast.packedGroup 4 0x1e007801502120d6408f80db097a0014008800700361cfc00b81a70221005e002800701b6005425e810906b2047c00d873f001e0ebc1bd80cf05961cf200ac0030a2e00541dc8523062a000c28b8005000e00440d3806706f614da00ac01d0006145c002801106f60054291806f00ca143a00ac0030a2e0014008800706f6069c03385370632000c28b80050022017c287823906f60252007c0030a2d003608280048017001c002400983d600140038105076602cc088818707761b1a002c00302b600240fa80050332036c0fb850103da002a004c00300120d8c28e851705ea112a004c00901b612f400682088003000429140098006145c004842b001b00042e6400985ce001426684770012056c0c1850f064204fa004c003099a0664243847701810016002850108fa036a002c00302b6145c00280090306026c28e40098006001406d851701660444053843b08cd001600481eb02b607d4041800903d60012005c083000b000400240098026000c004810900161c3c0f7801b0e81002e004800b00060d8c27980db001e147a005c00902b6028c28f40098006002428e84910a2d0026001800b02b606d42798009001a07d4232400b81b614040fb80098006036c279815b0212068410480090772026421c80eb0a45000e000800301a2) (q (ReplayFast.packedGroup 1 0x145c00985b301660024363801f006a1aca007c0f906d200141dc80b3001e068c2c186c6801f1dd424b80ac800b00140078003020a044428b400f8a3e) (ReplayFast.packedGroup 0 0x10016001c001800d0a3d000e1dc8003001e0da400280070a3e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13856 : (runProg 6 (evenMask 217) (s13856,get4 s13856 0) p13856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h99 h107 h109 h110 h117 h120 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u12 := (R (R (R (R (R Z4796 u26 26) u56 56) u76 76) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u45 := (R (R (R (R (R Z5394 u26 26) u56 56) u90 90) u109 109) u120 120)
  have u53 := (R (R (R (R (R Z5412 u26 26) u56 56) u90 90) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120) u127 127)
  have u41 := (R u57 (R u45 (R u43 Z2095 43) 45) 57)
  have u47 := (R u63 (R u45 (R u43 Z2413 43) 45) 63)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s13856 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u91 Z1590 91),Z3115,(R Z6418 u98 98)⟩,⟨(R u65 Z422 65),Z1931,Z3719,(R Z6761 u47 47)⟩,⟨(R u65 Z840 65),Z2282,(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120),Z7044⟩,⟨(R u7 Z1145 7),(R u20 Z2676 20),(R Z5990 u28 28),(R Z7754 u28 28)⟩⟩,⟨⟨(R u65 Z64 65),(R u80 Z1649 80),(R u126 Z3204 126),(R Z6502 u98 98)⟩,⟨(R u12 Z550 12),(R u99 (R u71 Z2016 71) 99),Z3805,(R Z6829 u28 28)⟩,⟨(R (R Z914 u84 84) u90 90),(R u62 Z2365 62),(R (R Z5406 u26 26) u90 90),(R Z7212 u47 47)⟩,⟨(R u20 Z1193 20),(R (R u53 Z2741 53) u61 61),Z6048,(R Z7834 u47 47)⟩⟩,⟨⟨Z292,(R (R u99 (R Z1813 u67 67) 99) u107 107),Z3373,(R Z6592 u47 47)⟩,⟨(R u80 Z679 80),(R Z2081 u120 120),Z3875,Z6874⟩,⟨(R u20 Z986 20),(R u80 Z2499 80),Z5665,Z7520⟩,⟨(R u91 Z1370 91),(R (R Z2876 u120 120) u127 127),Z6148,(R u91 Z1370 91)⟩⟩,⟨⟨(R u7 Z340 7),(R u99 Z1853 99),Z3608,Z6719⟩,⟨(R u71 Z749 71),(R u43 Z2243 43),(R (R Z4942 u26 26) u90 90),(R Z6898 u47 47)⟩,⟨Z1103,Z2608,(R (R Z5854 u56 56) u120 120),(R Z7662 u98 98)⟩,⟨Z1495,(R u121 Z2964 121),Z6276,Z1495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3119,(R Z6440 u47 47)⟩,⟨(R u65 Z430 65),(R (R Z1972 u98 98) u110 110),Z3737,(R Z6796 u28 28)⟩,⟨(R u65 Z849 65),(R (R Z2292 u76 76) u107 107),(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120),Z7096⟩,⟨(R u71 Z1158 71),(R u20 Z2686 20),(R Z6000 u98 98),(R Z7761 u28 28)⟩⟩,⟨⟨Z141,(R u99 (R u65 Z1698 65) 99),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R Z6524 u47 47)⟩,⟨Z599,(R u71 Z2023 71),Z3854,(R (R Z6840 u28 28) u98 98)⟩,⟨(R u91 Z954 91),(R (R Z2449 u107 107) u109 109),(R (R Z5529 u56 56) u120 120),Z7261⟩,⟨(R Z1229 u84 84),(R u62 (R u53 Z2780 53) 62),(R Z6064 u28 28),(R Z1229 u84 84)⟩⟩,⟨⟨(R Z296 u69 69),Z1818,Z3388,(R Z6622 u98 98)⟩,⟨(R u80 Z690 80),(R (R Z2131 u107 107) u109 109),Z3880,(R Z6881 u47 47)⟩,⟨(R Z1044 u5 5),(R u57 (R u53 Z2512 53) 57),(R (R Z5705 u56 56) u120 120),(R Z7564 u47 47)⟩,⟨(R u91 Z1377 91),(R u121 Z2951 121),(R Z6196 u28 28),(R u91 Z1377 91)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z1870 u98 98),Z3619,Z6726⟩,⟨(R u80 Z798 80),(R u43 Z2247 43),(R (R Z5194 u26 26) u90 90),Z6905⟩,⟨Z1123,Z2613,Z5956,(R Z7693 u28 28)⟩,⟨(R u126 Z1530 126),(R u126 (R u121 Z2992 121) 126),Z6356,(R u126 Z1530 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u80 Z1635 80),(R u126 (R u121 Z3157 121) 126),(R Z6456 u28 28)⟩,⟨Z473,Z1977,Z3759,Z6804⟩,⟨(R u65 Z856 65),(R (R u45 (R Z2320 u41 41) 45) u61 61),(R (R Z5371 u26 26) u90 90),(R Z7132 u28 28)⟩,⟨(R u71 Z1167 71),Z2706,Z6014,(R Z7768 u28 28)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u65 Z1704 65),(R u126 Z3303 126),(R Z6552 u28 28)⟩,⟨Z628,Z2057,Z3861,(R Z6846 u28 28)⟩,⟨(R u20 Z971 20),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R Z5578 u56 56) u120 120),Z7490⟩,⟨(R (R Z1234 u84 84) u120 120),(R u126 Z2815 126),Z6094,(R (R Z1234 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),Z1833,Z3454,Z6682⟩,⟨(R u7 Z722 7),(R Z2161 u41 41),Z3884,Z6888⟩,⟨(R (R Z1073 u69 69) u117 117),(R u121 Z2542 121),(R (R Z5740 u56 56) u120 120),(R Z7593 u28 28)⟩,⟨(R u91 Z1390 91),(R u121 Z2956 121),Z6232,(R u91 Z1390 91)⟩⟩,⟨⟨(R u71 Z366 71),(R u53 (R u45 Z1885 45) 53),Z3689,(R Z6738 u28 28)⟩,⟨(R u80 (R Z805 u76 76) 80),(R u43 (R u12 Z2252 12) 43),(R (R Z5201 u26 26) u90 90),Z6912⟩,⟨Z1127,(R u99 Z2649 99),Z5974,(R Z7708 u98 98)⟩,⟨(R u126 Z1542 126),(R u121 (R u91 Z3048 91) 121),Z6386,(R u126 Z1542 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u80 Z1640 80),(R u126 Z3199 126),(R Z6484 u47 47)⟩,⟨(R (R Z490 u76 76) u90 90),(R u71 Z2007 71),Z3776,Z6814⟩,⟨Z897,(R u62 (R u45 Z2358 45) 62),(R (R Z5380 u26 26) u90 90),(R Z7148 u98 98)⟩,⟨(R u71 Z1174 71),(R (R Z2718 u84 84) u120 120),Z6024,(R Z7811 u98 98)⟩⟩,⟨⟨(R Z270 u5 5),Z1729,Z3326,(R Z6564 u28 28)⟩,⟨(R (R Z651 u69 69) u109 109),Z2071,Z3866,(R Z6859 u98 98)⟩,⟨(R u20 Z977 20),(R (R Z2480 u16 16) u64 64),(R (R Z5640 u56 56) u120 120),Z7508⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u63 (R u53 Z2836 53) 63),Z6126,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u99 Z1849 99),Z3519,(R Z6708 u47 47)⟩,⟨(R u80 (R u71 Z740 71) 80),(R (R Z2187 u98 98) u110 110),Z4923,Z6892⟩,⟨Z1077,Z2560,(R (R Z5776 u56 56) u120 120),Z7623⟩,⟨(R u91 Z1427 91),(R u121 Z2960 121),Z6252,(R u91 Z1427 91)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1923 u69 69) u109 109) u117 117),Z3710,Z6750⟩,⟨(R u80 (R Z810 u76 76) 80),(R u12 Z2260 12),Z5262,(R (R Z6993 u28 28) u98 98)⟩,⟨(R u7 Z1137 7),Z2661,Z5982,(R (R Z7743 u28 28) u98 98)⟩,⟨(R Z1574 u27 27),(R (R (R Z3093 u28 28) u59 59) u64 64),Z6406,(R Z1574 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u91 Z1591 91),Z3116,Z6428⟩,⟨(R u65 Z424 65),Z1937,Z3722,Z6793⟩,⟨(R u65 Z843 65),Z2285,(R (R Z5346 u26 26) u90 90),Z7082⟩,⟨(R u7 Z1146 7),Z2680,(R Z5992 u28 28),(R Z7757 u28 28)⟩⟩,⟨⟨(R u65 Z66 65),(R u80 Z1652 80),(R u126 Z3206 126),Z6512⟩,⟨(R u12 Z555 12),(R u71 Z2018 71),Z3806,(R Z6831 u98 98)⟩,⟨(R Z915 u90 90),(R u62 Z2367 62),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120),Z7227⟩,⟨(R Z1206 u56 56),(R (R u53 Z2744 53) u61 61),Z6050,(R Z7846 u47 47)⟩⟩,⟨⟨Z293,(R (R u99 (R Z1815 u67 67) 99) u107 107),Z3380,Z6594⟩,⟨(R u80 Z680 80),(R Z2082 u120 120),Z3876,(R Z6875 u47 47)⟩,⟨(R u20 Z989 20),(R u80 Z2500 80),(R (R Z5669 u56 56) u120 120),(R Z7527 u28 28)⟩,⟨(R u91 Z1372 91),(R (R (R u57 (R Z2948 u41 41) 57) u59 59) u61 61),Z6168,(R u91 Z1372 91)⟩⟩,⟨⟨(R u7 Z341 7),(R u99 Z1854 99),Z3613,Z6720⟩,⟨(R u71 Z751 71),(R u43 Z2244 43),(R (R Z4945 u26 26) u90 90),Z6899⟩,⟨Z1105,(R Z2610 u98 98),(R (R Z5860 u56 56) u120 120),(R Z7663 u98 98)⟩,⟨Z1496,(R u62 (R u57 Z2966 57) 62),(R Z6284 u47 47),Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z3120,Z6442⟩,⟨(R u65 Z431 65),(R Z1974 u110 110),Z3739,(R Z6798 u98 98)⟩,⟨(R u65 Z851 65),(R (R Z2293 u76 76) u107 107),(R (R Z5363 u26 26) u90 90),Z7107⟩,⟨(R u71 Z1161 71),Z2694,Z6008,(R (R Z7763 u28 28) u47 47)⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),(R u99 (R u65 Z1700 65) 99),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6526⟩,⟨(R u45 Z606 45),Z2030,Z3858,(R Z6843 u28 28)⟩,⟨(R u91 Z958 91),(R (R (R Z2450 u107 107) u109 109) u127 127),Z5532,(R Z7266 u98 98)⟩,⟨(R (R Z1230 u84 84) u120 120),(R u62 (R u53 Z2781 53) 62),Z6068,(R (R Z1230 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1829,Z3437,Z6656⟩,⟨(R Z703 u110 110),Z2147,Z3881,Z6884⟩,⟨Z1051,(R u57 (R u53 Z2518 53) 57),Z5710,(R Z7578 u28 28)⟩,⟨(R u91 Z1384 91),(R u121 Z2953 121),Z6212,(R u91 Z1384 91)⟩⟩,⟨⟨(R u71 Z363 71),Z1871,Z3620,Z6734⟩,⟨(R u80 Z799 80),(R u43 Z2248 43),(R (R Z5195 u26 26) u90 90),Z6906⟩,⟨Z1124,(R u99 Z2642 99),Z5960,(R Z7695 u28 28)⟩,⟨(R u126 Z1535 126),(R u126 (R u121 Z2996 121) 126),Z6358,(R u126 Z1535 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1637,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6460⟩,⟨Z484,(R u7 Z1981 7),Z3760,Z6807⟩,⟨Z859,(R u62 (R u45 Z2351 45) 62),(R (R Z5375 u26 26) u90 90),Z7141⟩,⟨(R u71 Z1169 71),(R Z2713 u120 120),Z6016,(R Z7803 u98 98)⟩⟩,⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z1723,(R (R Z3315 u120 120) u127 127),(R Z6554 u28 28)⟩,⟨Z631,Z2058,Z3862,Z6852⟩,⟨(R u20 Z973 20),(R (R Z2475 u47 47) u64 64),(R (R Z5605 u56 56) u120 120),(R Z7491 u28 28)⟩,⟨Z1235,(R u126 Z2816 126),Z6100,Z1235⟩⟩,⟨⟨(R u71 Z330 71),Z1834,Z3501,(R Z6690 u47 47)⟩,⟨(R u80 (R u71 Z733 71) 80),Z2166,Z3885,Z6889⟩,⟨(R (R Z1074 u69 69) u117 117),(R u121 Z2547 121),(R (R Z5750 u56 56) u120 120),(R Z7595 u28 28)⟩,⟨(R u91 Z1391 91),(R u121 Z2957 121),Z6240,(R u91 Z1391 91)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1919 u69 69) u109 109),Z3690,Z6739⟩,⟨(R u80 (R Z806 u76 76) 80),Z2253,(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),Z6955⟩,⟨Z1128,(R u99 Z2655 99),Z5976,Z7723⟩,⟨(R u126 Z1546 126),(R u121 (R u91 Z3059 91) 121),(R Z6392 u47 47),(R u126 Z1546 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u80 Z1642 80),(R u126 Z3200 126),Z6492⟩,⟨(R (R Z492 u76 76) u90 90),(R u99 (R u71 Z2010 71) 99),Z3778,Z6816⟩,⟨Z909,(R u62 Z2360 62),(R (R Z5397 u26 26) u90 90),Z7158⟩,⟨(R u71 Z1175 71),(R u53 Z2722 53),Z6026,(R (R Z7812 u47 47) u98 98)⟩⟩,⟨⟨Z287,Z1735,Z3337,(R Z6572 u98 98)⟩,⟨Z652,(R Z2077 u120 120),Z3868,(R (R Z6860 u47 47) u98 98)⟩,⟨(R u20 Z980 20),(R u80 Z2487 80),(R (R Z5644 u56 56) u120 120),(R Z7512 u28 28)⟩,⟨(R u121 Z1279 121),(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6130 u28 28),(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 Z335 7),(R u99 Z1850 99),Z3524,Z6710⟩,⟨(R u71 Z742 71),(R (R Z2188 u98 98) u110 110),Z4926,(R Z6893 u98 98)⟩,⟨Z1079,Z2581,(R (R Z5786 u56 56) u120 120),(R Z7633 u28 28)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R u121 Z2961 121),(R Z6256 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩⟩,⟨⟨(R u1 Z392 1),Z1924,Z3712,Z6751⟩,⟨Z811,(R u12 Z2261 12),(R (R Z5274 u56 56) u120 120),(R Z6995 u28 28)⟩,⟨(R u7 Z1139 7),Z2666,Z5984,(R (R Z7744 u28 28) u98 98)⟩,⟨(R u91 Z1580 91),(R (R (R Z3094 u28 28) u59 59) u64 64),Z6408,(R u91 Z1580 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1603 u127 127),Z3117,Z6430⟩,⟨(R u65 Z427 65),Z1945,Z3733,Z6794⟩,⟨(R u65 Z845 65),(R (R Z2290 u76 76) u107 107),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120),Z7083⟩,⟨(R u7 Z1148 7),(R u20 Z2681 20),Z5996,(R Z7759 u28 28)⟩⟩,⟨⟨(R u65 Z67 65),Z1654,(R u126 Z3208 126),Z6514⟩,⟨(R u12 Z561 12),(R u99 (R u71 Z2021 71) 99),Z3830,Z6835⟩,⟨(R (R Z916 u84 84) u90 90),(R u62 Z2368 62),(R (R Z5410 u26 26) u90 90),(R Z7238 u28 28)⟩,⟨Z1210,Z2772,Z6056,(R Z7849 u47 47)⟩⟩,⟨⟨(R Z294 u69 69),(R (R u99 (R Z1816 u67 67) 99) u107 107),Z3382,Z6600⟩,⟨Z683,(R u121 Z2117 121),Z3878,(R Z6878 u47 47)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z2501 u110 110),(R (R Z5695 u56 56) u120 120),(R Z7529 u28 28)⟩,⟨(R u91 Z1375 91),(R u121 Z2949 121),Z6188,(R u91 Z1375 91)⟩⟩,⟨⟨(R u7 Z344 7),Z1861,Z3615,(R Z6723 u98 98)⟩,⟨(R u80 Z787 80),(R u43 Z2245 43),(R (R Z4946 u26 26) u90 90),Z6900⟩,⟨Z1108,(R Z2611 u98 98),(R (R Z5866 u56 56) u120 120),(R Z7691 u28 28)⟩,⟨Z1498,(R u62 (R u57 Z2970 57) 62),Z6292,Z1498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z3121,Z6448⟩,⟨Z440,(R (R Z1975 u98 98) u110 110),Z3756,Z6802⟩,⟨(R u65 Z853 65),(R (R (R u45 (R Z2316 u41 41) 45) u47 47) u61 61),(R (R Z5366 u26 26) u90 90),(R Z7118 u28 28)⟩,⟨(R u71 Z1163 71),Z2695,Z6010,(R Z7764 u28 28)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R u99 (R u65 Z1701 65) 99),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),Z6528⟩,⟨(R u45 Z609 45),Z2041,Z3859,(R Z6844 u28 28)⟩,⟨(R u91 Z961 91),(R (R Z2451 u109 109) u127 127),(R (R Z5539 u56 56) u120 120),(R Z7267 u98 98)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u62 Z2789 62),Z6080,(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),Z1830,Z3439,(R Z6664 u47 47)⟩,⟨(R u7 Z716 7),(R Z2157 u41 41),Z3882,Z6885⟩,⟨Z1060,(R u121 Z2535 121),(R (R Z5714 u56 56) u120 120),Z7584⟩,⟨(R u91 Z1388 91),(R u121 Z2954 121),(R Z6224 u47 47),(R u91 Z1388 91)⟩⟩,⟨⟨(R u71 Z364 71),(R u45 Z1876 45),Z3633,Z6735⟩,⟨(R u80 Z800 80),(R u43 (R u12 Z2249 12) 43),(R (R Z5197 u26 26) u90 90),(R Z6909 u98 98)⟩,⟨Z1125,Z2643,Z5964,(R Z7696 u28 28)⟩,⟨(R u126 Z1536 126),(R u126 (R u121 Z2997 121) 126),(R Z6364 u28 28),(R u126 Z1536 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u80 Z1638 80),(R u126 Z3195 126),(R Z6464 u98 98)⟩,⟨(R (R Z487 u76 76) u90 90),(R u7 Z1987 7),Z3762,(R Z6808 u28 28)⟩,⟨Z864,(R u62 (R u45 Z2354 45) 62),(R (R Z5376 u26 26) u90 90),(R Z7146 u98 98)⟩,⟨(R u71 Z1171 71),(R (R Z2714 u84 84) u120 120),(R Z6020 u47 47),(R Z7804 u98 98)⟩⟩,⟨⟨Z247,Z1724,Z3318,(R (R Z6560 u28 28) u47 47)⟩,⟨(R (R Z647 u69 69) u109 109),Z2067,Z3863,(R Z6857 u98 98)⟩,⟨(R u20 Z974 20),(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R Z5614 u56 56) u120 120),Z7497⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u126 Z2818 126),Z6118,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u71 Z331 71),Z1836,Z3505,Z6694⟩,⟨(R u80 (R u71 Z736 71) 80),(R (R Z2183 u98 98) u110 110),Z3886,Z6890⟩,⟨(R (R Z1075 u69 69) u117 117),(R u121 Z2548 121),(R (R Z5771 u56 56) u120 120),(R Z7607 u98 98)⟩,⟨(R u91 Z1392 91),(R u121 Z2958 121),Z6244,(R u91 Z1392 91)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z1920 u69 69) u117 117),Z3696,Z6744⟩,⟨(R u80 (R Z807 u76 76) 80),(R u12 Z2255 12),(R (R Z5206 u26 26) u90 90),Z6978⟩,⟨(R u7 Z1132 7),(R u99 Z2658 99),Z5978,Z7729⟩,⟨Z1553,Z3071,Z6394,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u80 Z1644 80),(R u126 Z3201 126),(R Z6496 u28 28)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R u71 Z2012 71),Z3782,Z6818⟩,⟨(R (R Z911 u84 84) u90 90),(R u62 Z2362 62),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120),Z7203⟩,⟨Z1177,(R u53 Z2735 53),Z6028,(R Z7814 u98 98)⟩⟩,⟨⟨Z288,(R u99 Z1794 99),Z3341,Z6580⟩,⟨Z657,(R Z2079 u120 120),Z3873,(R Z6862 u98 98)⟩,⟨(R u20 Z982 20),(R u80 Z2489 80),(R (R Z5650 u56 56) u120 120),(R Z7514 u98 98)⟩,⟨(R u121 Z1280 121),(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6132 u28 28),(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 Z337 7),(R u99 Z1851 99),Z3547,Z6713⟩,⟨(R u71 Z745 71),(R (R (R u43 (R (R Z2210 u35 35) u41 41) 43) u47 47) u59 59),(R (R Z4939 u26 26) u90 90),Z6895⟩,⟨Z1082,Z2582,(R (R Z5840 u56 56) u120 120),Z7639⟩,⟨Z1461,(R u121 Z2962 121),Z6260,Z1461⟩⟩,⟨⟨(R u65 Z415 65),Z1925,Z3713,Z6753⟩,⟨(R u1 Z817 1),Z2279,(R (R Z5300 u56 56) u120 120),(R Z6996 u28 28)⟩,⟨(R u7 Z1141 7),(R u20 Z2670 20),Z5986,(R (R (R Z7745 u28 28) u47 47) u98 98)⟩,⟨(R u91 Z1584 91),Z3106,(R Z6412 u28 28),(R u91 Z1584 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1606,Z3118,Z6434⟩,⟨(R u65 Z428 65),(R (R Z1971 u98 98) u110 110),Z3735,Z6795⟩,⟨(R u65 Z847 65),(R (R Z2291 u76 76) u107 107),(R (R Z5352 u26 26) u90 90),Z7084⟩,⟨(R u7 Z1149 7),(R u20 Z2682 20),(R Z5998 u98 98),(R (R Z7760 u28 28) u47 47)⟩⟩,⟨⟨(R u65 Z69 65),(R u1 Z1666 1),(R u126 (R Z3210 u110 110) 126),Z6518⟩,⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R u99 (R u71 Z2022 71) 99),Z3833,Z6837⟩,⟨(R (R Z943 u3 3) u27 27),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120),(R Z7252 u28 28)⟩,⟨Z1222,(R u62 (R u53 Z2777 53) 62),Z6058,Z1222⟩⟩,⟨⟨(R Z295 u69 69),(R (R u99 (R Z1817 u67 67) 99) u107 107),Z3384,(R Z6608 u98 98)⟩,⟨(R u80 Z689 80),(R u121 Z2119 121),Z3879,Z6880⟩,⟨Z1023,(R u57 Z2509 57),(R (R Z5699 u56 56) u120 120),(R Z7561 u47 47)⟩,⟨(R u91 Z1376 91),(R u121 Z2950 121),(R Z6194 u28 28),(R u91 Z1376 91)⟩⟩,⟨⟨(R u71 Z361 71),Z1863,Z3618,Z6725⟩,⟨(R u80 Z788 80),(R u43 (R u12 Z2246 12) 43),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),Z6903⟩,⟨Z1115,(R Z2612 u98 98),Z5954,(R Z7692 u28 28)⟩,⟨Z1499,(R u62 (R u57 Z2971 57) 62),Z6350,Z1499⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1633,Z3123,Z6452⟩,⟨(R u12 Z453 12),(R (R Z1976 u98 98) u110 110),Z3758,(R Z6803 u47 47)⟩,⟨(R u65 Z854 65),(R (R (R u45 (R Z2318 u41 41) 45) u47 47) u61 61),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120),Z7126⟩,⟨(R u71 Z1165 71),Z2700,Z6012,(R Z7765 u28 28)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u65 Z1703 65),(R u126 Z3302 126),Z6532⟩,⟨(R Z620 u5 5),(R Z2053 u56 56),Z3860,(R (R Z6845 u28 28) u47 47)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z2452 u107 107) u127 127),(R (R Z5574 u56 56) u120 120),Z7278⟩,⟨(R (R Z1233 u84 84) u120 120),(R u62 Z2790 62),(R Z6092 u47 47),(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z1831,Z3443,(R Z6680 u47 47)⟩,⟨(R u7 Z719 7),(R Z2159 u41 41),Z3883,Z6887⟩,⟨(R (R Z1072 u69 69) u117 117),(R u121 Z2541 121),(R (R Z5735 u56 56) u120 120),Z7586⟩,⟨(R u91 Z1389 91),(R u121 Z2955 121),Z6226,(R u91 Z1389 91)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R u53 (R u45 Z1879 45) 53),Z3675,Z6737⟩,⟨(R u80 Z804 80),(R u43 (R u12 Z2251 12) 43),(R (R Z5198 u26 26) u90 90),Z6911⟩,⟨Z1126,(R u99 Z2645 99),Z5968,(R Z7707 u98 98)⟩,⟨(R u126 Z1541 126),(R u121 Z3046 121),Z6368,(R u126 Z1541 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1639,(R u126 Z3197 126),Z6472⟩,⟨(R (R Z489 u76 76) u90 90),(R u7 Z1993 7),Z3763,(R Z6810 u98 98)⟩,⟨(R u20 Z877 20),(R u62 (R u45 Z2356 45) 62),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120),(R Z7147 u98 98)⟩,⟨(R u71 Z1172 71),(R (R Z2715 u84 84) u120 120),Z6022,(R (R Z7809 u47 47) u98 98)⟩⟩,⟨⟨(R Z268 u5 5),Z1726,Z3319,(R Z6562 u28 28)⟩,⟨(R (R Z649 u69 69) u109 109),Z2069,Z3864,(R Z6858 u98 98)⟩,⟨(R u20 Z976 20),(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R Z5635 u56 56) u120 120),Z7499⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z2821 u117 117) u120 120),Z6124,(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨(R u71 Z332 71),Z1837,Z3512,Z6698⟩,⟨(R u80 (R u71 Z739 71) 80),(R Z2186 u98 98),(R (R Z4921 u26 26) u90 90),(R Z6891 u28 28)⟩,⟨Z1076,(R Z2556 u117 117),Z5772,(R Z7608 u98 98)⟩,⟨(R u91 Z1393 91),(R u121 Z2959 121),Z6248,(R u91 Z1393 91)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z1921 u69 69) u109 109) u117 117),Z3708,(R Z6745 u47 47)⟩,⟨(R u80 (R Z809 u76 76) 80),Z2256,Z5224,Z6988⟩,⟨(R u7 Z1135 7),(R u99 Z2659 99),Z5980,(R (R Z7742 u28 28) u98 98)⟩,⟨(R u63 Z1557 63),(R (R Z3092 u59 59) u64 64),Z6400,(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u80 Z1646 80),(R u126 Z3203 126),Z6500⟩,⟨(R u12 Z548 12),(R u71 Z2013 71),Z3803,(R Z6821 u98 98)⟩,⟨(R (R Z912 u84 84) u90 90),(R u62 Z2364 62),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120),Z7204⟩,⟨Z1182,(R (R u53 Z2740 53) u61 61),Z6040,(R (R Z7815 u47 47) u98 98)⟩⟩,⟨⟨Z291,(R u99 Z1797 99),Z3372,(R Z6589 u47 47)⟩,⟨(R (R Z678 u16 16) u30 30),(R Z2080 u120 120),Z3874,Z6869⟩,⟨(R u20 Z983 20),(R u80 Z2498 80),(R (R Z5660 u56 56) u120 120),Z7518⟩,⟨(R u91 Z1369 91),(R (R (R Z2875 u117 117) u120 120) u127 127),Z6136,(R u91 Z1369 91)⟩⟩,⟨⟨(R u7 Z338 7),(R u99 Z1852 99),Z3550,Z6717⟩,⟨(R u71 Z748 71),Z2242,(R (R Z4941 u26 26) u90 90),Z6896⟩,⟨Z1088,(R Z2607 u98 98),(R (R Z5850 u56 56) u120 120),(R Z7650 u28 28)⟩,⟨Z1487,(R u121 Z2963 121),Z6272,Z1487⟩⟩,⟨⟨(R u65 Z418 65),Z1928,Z3715,Z6755⟩,⟨(R u1 Z823 1),Z2280,(R (R Z5310 u56 56) u120 120),Z7040⟩,⟨(R u7 Z1143 7),(R u20 Z2675 20),Z5988,(R (R Z7746 u28 28) u98 98)⟩,⟨(R u91 Z1585 91),Z3114,Z6416,(R u91 Z1585 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13856 ok13856)
