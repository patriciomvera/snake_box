import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s32713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 55528357437477) (lf 8412580083304722071596) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 1103509465208782916) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 7969930299621600002122) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537246853) (lf 3449251) (lf 10537246853) (lf 10537246853)) (node (lf 95119232770189) (lf 8486403099391829803072) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322158224) (lf 936849886958714892) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1076488969238724782)) (node (node (lf 14295408787) (lf 136348770959446) (lf 14295408787) (lf 14295408787)) (node (lf 105015911276715) (lf 8634058127770183745620) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 7969786155846221561878) (lf 16711885013) (lf 16711885013)) (lf 16577847487)) (node (node (lf 87971467526284) (lf 9150638988642703196188) (lf 87971467526284) (lf 87971467526284)) (node (lf 117111478853827) (lf 1103472078591655956) (lf 117111478853827) (lf 117111478853827)) (node (lf 1153045214162190496) (lf 8560181053094384680996) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3178789))) (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 11678310562) (lf 8634031084182186917932) (lf 11678310562) (lf 11678310562)) (node (lf 13624713357) (lf 5534689831825006821388) (lf 13624713357) (lf 13624713357)) (lf 128108608659657)) (node (node (lf 1433745) (lf 774704900767711243) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 8634085138372831739968) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 6272586620770541846548) (lf 1744981) (lf 1744981)) (lf 1859763)) (node (node (lf 1319061) (lf 15704612970) (lf 1319061) (lf 1319061)) (node (lf 106115691405487) (lf 1026940568519524438) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245001371) (lf 7010483408616565243930) (lf 122610245001371) (lf 122610245001371)) (lf 3195139)) (node (node (lf 10671579287) (lf 1026922976333217832) (lf 10671579287) (lf 10671579287)) (node (lf 43435608825923) (lf 1103503964563554326) (lf 43435608825923) (lf 43435608825923)) (node (lf 8634112179769926238370) (lf 1044936279760633894) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326251))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 8486529189186280128556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 8781316788803793485836) (lf 5302214727) (lf 5302214727)) (lf 109412288176133265261412394)) (node (node (lf 1187981) (lf 327691) (lf 1187981) (lf 1187981)) (node (lf 35737416622125) (lf 8634031099575349706824) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098997070630109380) (lf 7674584206371291693076) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2039929)) (node (node (lf 85232590957989897410068490) (lf 8265006121918684200988) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691323553) (lf 8412724223781565628506) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690001999) (lf 7674584212968361459744) (lf 53332690001999) (lf 53332690001999)) (lf 3162383)) (node (node (lf 12953329823) (lf 116554004594728) (lf 12953329823) (lf 12953329823)) (node (lf 126457663258823) (lf 134702523777060) (lf 126457663258823) (lf 126457663258823)) (node (lf 13134568226422339960868) (lf 891817192172601406) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3408183))) (node (node (node (lf 614411) (lf 3162479) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 8412697184591615311930) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 6272613637970259607564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 15906726061)) (node (node (lf 10403094675) (lf 13422911560) (lf 10403094675) (lf 10403094675)) (node (lf 102266595197074) (lf 8634103157169387765832) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526426882133) (lf 7969930269934786052116) (lf 66526426882133) (lf 66526426882133)) (lf 1007675)) (node (node (lf 15944730714125) (lf 1008892084881113116) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 9150621011627589025888) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 7969876233336327274528) (lf 53332287299617) (lf 53332287299617)) (lf 3326231)) (node (node (lf 2885984291) (lf 15301640232) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147973) (lf 972874284790382640) (lf 128106595147973) (lf 128106595147973)) (node (lf 108203214782563297027211302) (lf 7674728344649111994430) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3547567)))) (node (node (node (node (lf 155659) (lf 3260753) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 7822320301741961707564) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698537163) (lf 1103509465343000646) (lf 14698537163) (lf 14698537163)) (lf 57731273498697)) (node (node (lf 139275) (lf 3187075) (lf 139275) (lf 139275)) (node (lf 792728653582860428) (lf 8265096213702441074752) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 7969876222341210996748) (lf 6107619411) (lf 6107619411)) (lf 1007715)) (node (node (lf 14295408773) (lf 14630469643) (lf 14295408773) (lf 14295408773)) (node (lf 104466155454634) (lf 8486511196778003169364) (lf 104466155454634) (lf 104466155454634)) (node (lf 16711885001) (lf 1044936278686892054) (lf 16711885001) (lf 16711885001)) (lf 140753999085758)) (node (node (lf 4228128799) (lf 900814488306286632) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 1103489670777962516) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806307) (lf 8560262117887677497380) (lf 6778806307) (lf 6778806307)) (lf 3227943))) (node (node (node (lf 873787397950750852) (lf 3227993) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 126455515504802) (lf 1008900880974135340) (lf 126455515504802) (lf 126455515504802)) (node (lf 15906513037) (lf 6124985642184786214924) (lf 15906513037) (lf 15906513037)) (lf 136355080093924)) (node (node (lf 1695883) (lf 954848892238331932) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 8634103152771341254720) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 7305604288900155785236) (lf 46734814781461) (lf 46734814781461)) (lf 2007269)) (node (node (lf 1777813) (lf 774704900767809564) (lf 1777813) (lf 1777813)) (node (lf 12953575583) (lf 1026943867054456918) (lf 12953575583) (lf 12953575583)) (node (lf 122060489179290) (lf 6272631660065350516762) (lf 122060489179290) (lf 122060489179290)) (lf 3318163)) (node (node (lf 14966579351) (lf 954868679756480552) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 1103509462390210586) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139264549) (lf 909828291207708714) (lf 57731139264549) (lf 57731139264549)) (lf 3178801))) (node (node (node (lf 13221666949) (lf 3391845) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 126455380754476) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 7969669056758351577100) (lf 7449731143) (lf 7449731143)) (lf 131407411765419)) (node (node (lf 1319057) (lf 981879282806915083) (lf 1319057) (lf 1319057)) (node (lf 11215841098488869093392) (lf 1008916274136924232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098997070629994644) (lf 7674593213570546450452) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 206716307046488)) (node (node (lf 120407060603027) (lf 900805693153017884) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197695665) (lf 8634103167064992415834) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025195727) (lf 7305658338692754096160) (lf 123710025195727) (lf 123710025195727)) (lf 3293455)) (node (node (lf 12953329821) (lf 14227767336) (lf 12953329821) (lf 12953329821)) (node (lf 48933166964805) (lf 1103509463061299236) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041039229092) (lf 936856486981271620) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391803))) (node (node (node (lf 1663115) (lf 3342703) (lf 1663115) (lf 1663115)) (node (lf 59926403964965) (lf 123157785346106) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396644407632502259728) (lf 7305631306099873546252) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1957999)) (node (node (lf 12013723795) (lf 981901276328181844) (lf 12013723795) (lf 12013723795)) (node (lf 20669825044) (lf 128656283091016) (lf 20669825044) (lf 20669825044)) (node (lf 53332287332425) (lf 8560262109091584475156) (lf 53332287332425) (lf 53332287332425)) (lf 208915397443676)) (node (node (lf 10478164982626875818004) (lf 8265123215508996046876) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15235342531) (lf 126459138850916) (lf 15235342531) (lf 15235342531)) (node (lf 12986944727638820388896) (lf 7969903254934091546656) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3277083)) (node (node (lf 12013838499) (lf 1117021358502264872) (lf 12013838499) (lf 12013838499)) (node (lf 128107668906183) (lf 134704134553680) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407277777063) (lf 7969930293024530235454) (lf 131407277777063) (lf 131407277777063)) (lf 3260741)))) (node (node (node (node (lf 548899) (lf 3375445) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 8486403088396713525292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772377291) (lf 1103503968455868496) (lf 15772377291) (lf 15772377291)) (lf 57731273269289)) (node (node (lf 647179) (lf 3416479) (lf 647179) (lf 647179)) (node (lf 1062946280693858444) (lf 981890277923536960) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107586579) (lf 8560262104693537964044) (lf 6107586579) (lf 6107586579)) (lf 2023669)) (node (node (lf 5838725143) (lf 1053965467436007520) (lf 5838725143) (lf 5838725143)) (node (lf 855786745484361882) (lf 8634103163766457532500) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 51133398278171) (lf 7674737329858134196246) (lf 51133398278171) (lf 51133398278171)) (lf 2105593)) (node (node (lf 6375596059) (lf 1026915279751708712) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 1103469879702585366) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772459235) (lf 7969786164642314584102) (lf 15772459235) (lf 15772459235)) (lf 3408169))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128485) (lf 1116987273641639980) (lf 57727649128485) (lf 57727649128485)) (node (lf 129756332376204) (lf 7010429357724455305228) (lf 129756332376204) (lf 129756332376204)) (lf 136355080077512)) (node (node (lf 927837191354318986) (lf 10469212171) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11745452199) (lf 126456722931776) (lf 11745452199) (lf 11745452199)) (node (lf 51132995510293) (lf 6272613642368306118676) (lf 51132995510293) (lf 51132995510293)) (lf 8121147479)) (node (node (lf 14564139169) (lf 8412490002516081475612) (lf 14564139169) (lf 14564139169)) (node (lf 1581121) (lf 1117015860944044118) (lf 1581121) (lf 1581121)) (node (lf 6241869909) (lf 6494019610548032061466) (lf 6241869909) (lf 6241869909)) (lf 3547567)) (node (node (lf 53330676293661) (lf 1035933474257109032) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 1103489671583268896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930430971973) (lf 936849889374634032) (lf 59930430971973) (lf 59930430971973)) (lf 3326257))) (node (node (node (lf 581639) (lf 3539301) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 8265006138411358617658) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966989007) (lf 6493947545257412608012) (lf 14966989007) (lf 14966989007)) (lf 1062978719843958954)) (node (node (lf 14027071633) (lf 1116987274916986924) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 1117002666804428872) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106488855) (lf 936849887495585812) (lf 48934106488855) (lf 48934106488855)) (lf 136904835801273)) (node (node (lf 6862900449933387776138) (lf 109961632350236) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1153027619828400288) (lf 128657491050586) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14967070927) (lf 7305703374689027883040) (lf 14967070927) (lf 14967070927)) (lf 3227925)) (node (node (lf 123708011454621) (lf 704552) (lf 123708011454621) (lf 123708011454621)) (node (lf 57730333745223) (lf 1103500667102363686) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 1044943977549987910) (lf 1892455) (lf 1892455)) (lf 3522875))) (node (node (node (lf 9887580933094851559428) (lf 3424627) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59926403915789) (lf 9150611983537613340730) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513262256791027728) (lf 828753600296828940) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 13503516619794991923246)) (node (node (lf 7748434236364146507923) (lf 14227767307) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 170432221462550) (lf 1008922871206690900) (lf 170432221462550) (lf 170432221462550)) (node (lf 12691792317210438565960) (lf 7305631311597431685142) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 17181868268)) (node (node (lf 88521223397525) (lf 8412724189696705167388) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734143692867) (lf 128658296356966) (lf 46734143692867) (lf 46734143692867)) (node (lf 141302345490641) (lf 828753601907441700) (lf 141302345490641) (lf 141302345490641)) (lf 3440925)) (node (node (lf 15235080355) (lf 8264979109117012951084) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906181) (lf 134705745166440) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407143526567) (lf 7969930296323065118788) (lf 131407143526567) (lf 131407143526567)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 954857684774584364) (lf 1368103) (lf 1368103)) (node (lf 14027415749) (lf 1044953869060997208) (lf 14027415749) (lf 14027415749)) (lf 66527500509225)) (node (node (lf 647215) (lf 3539325) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 1116998268757917760) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 7674521155976508391444) (lf 14295916691) (lf 14295916691)) (lf 2023651)) (node (node (lf 1319063) (lf 15301959780) (lf 1319063) (lf 1319063)) (node (lf 4362592287) (lf 128657088397396) (lf 4362592287) (lf 4362592287)) (node (lf 104576584825608357357961290) (lf 6051252716781923729434) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 17249018049)) (node (node (lf 10805829787) (lf 1116987273641295912) (lf 10805829787) (lf 10805829787)) (node (lf 15369543813) (lf 1103489670912180246) (lf 15369543813) (lf 15369543813)) (node (lf 15504007363) (lf 909828290939273254) (lf 15504007363) (lf 15504007363)) (lf 3195179))) (node (node (node (lf 1155205) (lf 3211615) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 9150566939844758159404) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 7674512144379207122956) (lf 5436465227) (lf 5436465227)) (lf 61030076801099)) (node (node (lf 5435957261) (lf 119856096297000) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 954873077937373256) (lf 16040452263) (lf 16040452263)) (node (lf 12544200349672429617172) (lf 7305631310497920057364) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 974935)) (node (node (lf 50029859676187) (lf 8412553052910864777244) (lf 50029859676187) (lf 50029859676187)) (node (lf 1441187619047604256) (lf 15435874390) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6241820701) (lf 7969930273233320935450) (lf 6241820701) (lf 6241820701)) (lf 3244301)) (node (node (lf 10625756967207516225552) (lf 1008916274136809512) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127007486189767) (lf 1103503965234642976) (lf 127007486189767) (lf 127007486189767)) (node (lf 13134568226422340206660) (lf 7969876242132420296752) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3473717))) (node (node (node (lf 1138699) (lf 3359083) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 116560715481146) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 7305604284502109274124) (lf 16040714443) (lf 16040714443)) (lf 7315742765)) (node (node (lf 1812111379) (lf 12483387450) (lf 1812111379) (lf 1812111379)) (node (lf 105564995960976) (lf 8634085142770878251080) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038939215151174) (lf 7969876226739257507860) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9187586568371679461560)) (node (node (lf 1286173) (lf 8412670146501176623132) (lf 1286173) (lf 1286173)) (node (lf 5570601027) (lf 8634103170363527299168) (lf 5570601027) (lf 5570601027)) (node (lf 53332690018385) (lf 1044936279357980704) (lf 53332690018385) (lf 53332690018385)) (lf 3211543)) (node (node (lf 123708011454609) (lf 1026943867054456872) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333810761) (lf 1103509463463952426) (lf 57730333810761) (lf 57730333810761)) (node (lf 65428391780423) (lf 1044953873154637912) (lf 65428391780423) (lf 65428391780423)) (lf 3408193))) (node (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532859376786243596) (lf 7822320312737077985344) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15101206729) (lf 828755799320117260) (lf 15101206729) (lf 15101206729)) (lf 16040943823)) (node (node (lf 5704491029) (lf 123154631229526) (lf 5704491029) (lf 5704491029)) (node (lf 34638576050203) (lf 14227783764) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 828753600967917590) (lf 136904298930389) (lf 136904298930389)) (lf 17248936159)) (node (node (lf 720662262378037388) (lf 125354795368476) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940559313576148996) (lf 1103466580496564236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1153045214564909264) (lf 891813892295540772) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3211553)) (node (node (lf 1351717) (lf 7822284272944942678060) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 1044939575409836094) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394310) (lf 8781623064364780814404) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457353))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (node (lf 6778331173) (lf 8486367059599694495788) (lf 6778331173) (lf 6778331173)) (node (lf 12175256455500754599946) (lf 1103496271203270726) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076870067985174806694) (lf 8191327257303536304202) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11610988677) (lf 3473785) (lf 11610988677) (lf 11610988677)) (node (lf 130303739125901) (lf 8633977051981774651456) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 1044936278015803404) (lf 1728595) (lf 1728595)) (lf 1007735)) (node (node (lf 117108525670547) (lf 1026940568519524363) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911276699) (lf 119860995244116) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930377) (lf 855785094336987158) (lf 136904298930377) (lf 136904298930377)) (lf 16577716415)) (node (node (lf 1302559) (lf 136349911810076) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 1103473178103300116) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859683) (lf 7969930278730879074340) (lf 1859683) (lf 1859683)) (lf 3227941))) (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 126455515504802) (lf 116559775957036) (lf 126455515504802) (lf 126455515504802)) (node (lf 15906463885) (lf 5682263784414951669772) (lf 15906463885) (lf 15906463885)) (lf 136904835915977)) (node (node (lf 1695889) (lf 837755296490422283) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 123158187999296) (lf 4228243495) (lf 4228243495)) (node (lf 48933972369429) (lf 828747003763834900) (lf 48933972369429) (lf 48933972369429)) (lf 1728691)) (node (node (lf 12416458901) (lf 1117021359777448042) (lf 12416458901) (lf 12416458901)) (node (lf 106115691405471) (lf 1053962166686400598) (lf 106115691405471) (lf 106115691405471)) (node (lf 120410684874907) (lf 7231844337501482516506) (lf 120410684874907) (lf 120410684874907)) (lf 3227907)) (node (node (lf 12819095707) (lf 1053944574500093992) (lf 12819095707) (lf 12819095707)) (node (lf 47833655337027) (lf 1103509462121775126) (lf 47833655337027) (lf 47833655337027)) (node (lf 1876069) (lf 1071957877524906022) (lf 1876069) (lf 1876069)) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 8634103141776224976940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 5682272791614206427148) (lf 6375989323) (lf 6375989323)) (lf 109412288167125515646877738)) (node (node (lf 10805715085) (lf 1138728) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622121) (lf 116561655005256) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098997070630109332) (lf 7969732111551181389844) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1693419988264484952)) (node (node (lf 102815008792731) (lf 8412580074508629049372) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197744817) (lf 8634085152666482901082) (lf 141300197744817) (lf 141300197744817)) (node (lf 52232909938767) (lf 7969732118148251156512) (lf 52232909938767) (lf 52232909938767)) (lf 3211535)) (node (node (lf 15100813471) (lf 1008922871206674472) (lf 15100813471) (lf 15100813471)) (node (lf 126457663250626) (lf 1103490771363348516) (lf 126457663250626) (lf 126457663250626)) (node (lf 130307766132933) (lf 936853188446388286) (lf 130307766132933) (lf 130307766132933)) (lf 3424567))) (node (node (node (lf 1155211) (lf 3244399) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 8634058113476532584506) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 828750301761896460) (lf 1712209) (lf 1712209)) (lf 1941733)) (node (node (lf 12013707411) (lf 116554004594695) (lf 12013707411) (lf 12013707411)) (node (lf 2523172) (lf 125357748158536) (lf 2523172) (lf 2523172)) (node (lf 53332287348809) (lf 8191291198819703324692) (lf 53332287348809) (lf 53332287348809)) (lf 1007725)) (node (node (lf 51129237069845) (lf 1026906483659030556) (lf 51129237069845) (lf 51129237069845)) (node (lf 15235326147) (lf 128657893703776) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517712) (lf 7674737335355692335136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162395)) (node (node (lf 2886000675) (lf 1117018059967332392) (lf 2886000675) (lf 2886000675)) (node (lf 13490512069) (lf 134703329247300) (lf 13490512069) (lf 13490512069)) (node (lf 128108608643271) (lf 7969876249829001691198) (lf 128108608643271) (lf 128108608643271)) (lf 3178821)))) (node (node (node (node (lf 286731) (lf 3293521) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 900814489246040108) (lf 125905692565637) (lf 125905692565637)) (node (lf 15772278987) (lf 1044943973456347206) (lf 15772278987) (lf 15772278987)) (lf 57731273498665)) (node (node (lf 139271) (lf 3219847) (lf 139271) (lf 139271)) (node (lf 1062946280693907620) (lf 8412670166292385923136) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839151171) (lf 7674737324360576057356) (lf 5839151171) (lf 5839151171)) (lf 1007699)) (node (node (lf 117108525670533) (lf 14630871130) (lf 117108525670533) (lf 117108525670533)) (node (lf 104466155454618) (lf 8634085149367948017748) (lf 104466155454618) (lf 104466155454618)) (node (lf 1117015867454554312) (lf 7305793441184017317910) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 140753998954686)) (node (node (lf 6375612447) (lf 954857684640038952) (lf 6375612447) (lf 6375612447)) (node (lf 14295834821) (lf 1103490770289606676) (lf 14295834821) (lf 14295834821)) (node (lf 7181492323) (lf 8781623046772594769956) (lf 7181492323) (lf 7181492323)) (lf 3260711))) (node (node (node (lf 1089541) (lf 3277145) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 1026915279752052780) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906414733) (lf 6272559594774731063308) (lf 15906414733) (lf 15906414733)) (lf 128108541542600)) (node (node (lf 1433759) (lf 981870490002604060) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (node (lf 51133264076869) (lf 7674539170375017906196) (lf 51133264076869) (lf 51133264076869)) (lf 2007253)) (node (node (lf 14564139157) (lf 1026906483658653724) (lf 14564139157) (lf 14564139157)) (node (lf 12819325103) (lf 1035951066443415638) (lf 12819325103) (lf 12819325103)) (node (lf 120410617757850) (lf 6493992588950267789338) (lf 120410617757850) (lf 120410617757850)) (lf 3326211)) (node (node (lf 14966841503) (lf 981890277923356712) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 1103472079396962336) (lf 56630687883331) (lf 56630687883331)) (node (lf 59930162520133) (lf 1044936280029069354) (lf 59930162520133) (lf 59930162520133)) (lf 3211569))) (node (node (node (lf 13221798021) (lf 3424613) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 128654404042796) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 6051225687487578062860) (lf 7449862223) (lf 7449862223)) (lf 1071986469458690250)) (node (node (lf 1450129) (lf 1053936877918584843) (lf 1450129) (lf 1450129)) (node (lf 11215908654132681342992) (lf 1026930672914841672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106587207) (lf 7969741118750436147220) (lf 48934106587207) (lf 48934106587207)) (lf 141303956300009)) (node (node (lf 120409073885339) (lf 8043681221830785957916) (lf 120409073885339) (lf 120409073885339)) (node (lf 1153027620231119024) (lf 125358956118106) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321435) (lf 7674593220167616217120) (lf 15101321435) (lf 15101321435)) (lf 3326223)) (node (node (lf 15100813469) (lf 1117009263874179112) (lf 15100813469) (lf 15100813469)) (node (lf 57729259987013) (lf 134702523793446) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003056068993060733092) (lf 972885284000301124) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440955))) (node (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 9150593969139103825978) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513254010252492816) (lf 7674566187574735667212) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 61030076833839)) (node (node (lf 14161207443) (lf 1008922874092453972) (lf 14161207443) (lf 14161207443)) (node (lf 4228177943) (lf 9150639012831959007304) (lf 4228177943) (lf 4228177943)) (node (lf 66526963769429) (lf 8781695095570539806740) (lf 66526963769429) (lf 66526963769429)) (lf 2105589)) (node (node (lf 10478164982626875817996) (lf 8412697168098940895260) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161633475) (lf 128658162139236) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179345) (lf 8191264183819008819232) (lf 123710025179345) (lf 123710025179345)) (lf 3326235)) (node (node (lf 15235063971) (lf 16643981352) (lf 15235063971) (lf 15235063971)) (node (lf 14564270279) (lf 134704671424600) (lf 14564270279) (lf 14564270279)) (node (lf 135805324288199) (lf 7674737355146901635140) (lf 135805324288199) (lf 135805324288199)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 8633977040986658373676) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314800843) (lf 1103509466014089296) (lf 129207314800843) (lf 129207314800843)) (lf 66527500738633)) (node (node (lf 385031) (lf 3441021) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 1008911876090413120) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 8781623033578455236620) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2007267)) (node (node (lf 10256777031044682629126) (lf 15033524320) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 125358553464916) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 7969885235038023893014) (lf 51133398212635) (lf 51133398212635)) (lf 2105569)) (node (node (lf 4228112407) (lf 1035922479140667432) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 1103472078725873686) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789635) (lf 855785095410728998) (lf 15369789635) (lf 15369789635)) (lf 3457321))) (node (node (node (lf 2483200005) (lf 3440987) (lf 2483200005) (lf 2483200005)) (node (lf 10920940892388331929636) (lf 8265123224305089069100) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 129755929673868) (lf 7231790286609372577804) (lf 129755929673868) (lf 129755929673868)) (lf 1925227)) (node (node (lf 1187857) (lf 10470121500) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 128655746220096) (lf 12819226795) (lf 12819226795)) (node (lf 12544200349672429731908) (lf 828750302298767380) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 991351)) (node (node (lf 1777849) (lf 8633850931400998748188) (lf 1777849) (lf 1777849)) (node (lf 35738356162593) (lf 1053967664244621398) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241869853) (lf 828755800259641370) (lf 6241869853) (lf 6241869853)) (lf 3383707)) (node (node (lf 53330676293649) (lf 1053947873035026472) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217821732469624815622) (lf 1103490771094913056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930430971941) (lf 999900284157935664) (lf 59930430971941) (lf 59930430971941)) (lf 3375413))) (node (node (node (lf 1187973) (lf 3457383) (lf 1187973) (lf 1187973)) (node (lf 129204361715875) (lf 105565599039546) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040730831) (lf 828747003226963980) (lf 16040730831) (lf 16040730831)) (lf 1071985919098699946)) (node (node (lf 14027202705) (lf 954865381221548043) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 119860189937736) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 47834326425623) (lf 1044936278552674324) (lf 47834326425623) (lf 47834326425623)) (lf 9445854497302812360920)) (node (node (lf 8043492070650799079562) (lf 9150485866255372320796) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 9150639022727563657306) (lf 1597507) (lf 1597507)) (node (lf 14967070879) (lf 7674638256163890004000) (lf 14967070879) (lf 14967070879)) (lf 3277077)) (node (node (lf 12953329809) (lf 136347495612456) (lf 12953329809) (lf 12953329809)) (node (lf 48933703852101) (lf 1103509463195516966) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616135) (lf 1071965575314260038) (lf 61029942616135) (lf 61029942616135)) (lf 3309887))) (node (node (node (lf 9887652990688889487364) (lf 3473779) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11068262641749675245580) (lf 126456320278586) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448521) (lf 7453232280287582666764) (lf 14027448521) (lf 14027448521)) (lf 16040943847)) (node (node (lf 1220629) (lf 14228217940) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 1026937269984608340) (lf 16711688377) (lf 16711688377)) (node (lf 12691900403601495457864) (lf 7674566193072293806102) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 17249001711)) (node (node (lf 88521223397517) (lf 123155772080156) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042054213) (lf 136354877866086) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025113761) (lf 7969741127546529169444) (lf 123710025113761) (lf 123710025113761)) (lf 3490077)) (node (node (lf 12013887651) (lf 8412553061706957799468) (lf 12013887651) (lf 12013887651)) (node (lf 14564270277) (lf 127555697860712) (lf 14564270277) (lf 14564270277)) (node (lf 135805726941383) (lf 8560226106682844512324) (lf 135805726941383) (lf 135805726941383)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 2751782947) (lf 8043735273822407524396) (lf 2751782947) (lf 2751782947)) (node (lf 15906513099) (lf 1103509466953613406) (lf 15906513099) (lf 15906513099)) (lf 13282196222757368004680)) (node (node (lf 81605370723245044590002182) (lf 3383707) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 119859653066816) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 7969669061156398088212) (lf 14698569923) (lf 14698569923)) (lf 2023635)) (node (node (lf 14563942551) (lf 15435874315) (lf 14563942551) (lf 14563942551)) (node (lf 4228341807) (lf 9150639019429028773972) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961242) (lf 6125039693076896153626) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17248821441)) (node (node (lf 10805829783) (lf 954865381221548072) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182341) (lf 1103490770423824406) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 936849888703545382) (lf 15504007331) (lf 15504007331)) (lf 3244331))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (node (lf 32438747504683) (lf 8412724198492798189612) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465223) (lf 7969660049559096819724) (lf 5436465223) (lf 5436465223)) (lf 61030076604459)) (node (node (lf 3288604689) (lf 125351036780555) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 8043735289215570313288) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 7674566191972782178324) (lf 119311307530437) (lf 119311307530437)) (lf 2040055)) (node (node (lf 50031738724379) (lf 102265050841116) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926222913568) (lf 15704342614) (lf 175926222913568) (lf 175926222913568)) (node (lf 12839366271999406669852) (lf 8560262112390119358490) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3260685)) (node (node (lf 10805829789) (lf 1035937872303685672) (lf 10805829789) (lf 10805829789)) (node (lf 113263121064130) (lf 1103509462792863776) (lf 113263121064130) (lf 113263121064130)) (node (lf 13134568226422340206628) (lf 7969885249331675054128) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3506485))) (node (node (node (lf 106507) (lf 3391851) (lf 106507) (lf 106507)) (node (lf 8633859947400709554314) (lf 9150539925943575281722) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 7674539165976971395084) (lf 14966972615) (lf 14966972615)) (lf 7315693613)) (node (node (lf 5570207763) (lf 981890281211904064) (lf 5570207763) (lf 5570207763)) (node (lf 105564995944592) (lf 123158724870216) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777753) (lf 7674737328758622568468) (lf 1777753) (lf 1777753)) (lf 9445854496202495295672)) (node (node (lf 18143888236565) (lf 116558702215196) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 125359358771296) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 7674701306558673305632) (lf 53332690018337) (lf 53332690018337)) (lf 3227927)) (node (node (lf 8265006124671624773776) (lf 15033172008) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12101532535098593321030) (lf 134702523875376) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 61029808136231) (lf 1044957171689521246) (lf 61029808136231) (lf 61029808136231)) (lf 3440961))) (node (node (node (lf 10537279629) (lf 3375481) (lf 10537279629) (lf 10537279629)) (node (lf 97318390292645) (lf 900825484362317888) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399313) (lf 828759097855049740) (lf 14027399313) (lf 14027399313)) (lf 16040943791)) (node (node (lf 5704425477) (lf 125353654517846) (lf 5704425477) (lf 5704425477)) (node (lf 1414197357364863018) (lf 1117009263874195540) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 15101272277) (lf 8560036930209727168534) (lf 15101272277) (lf 15101272277)) (lf 17248936127)) (node (node (lf 87971467575444) (lf 9150611967044938924060) (lf 87971467575444) (lf 87971467575444)) (node (lf 97926681115941660810297348) (lf 1103472078054785036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976446263456) (lf 936849888569327652) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244321)) (node (node (lf 3020202019) (lf 864785692227010604) (lf 3020202019) (lf 3020202019)) (node (lf 15638077641) (lf 1103490773510832196) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 7969930297422576746566) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162443))))) (node (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 6778363941) (lf 8633941012189639344172) (lf 6778363941) (lf 6778363941)) (node (lf 12175328513094792527882) (lf 1103500669249847366) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1908841) (lf 8560262142076933308496) (lf 1908841) (lf 1908841))) (node (node (lf 11611119757) (lf 3506553) (lf 11611119757) (lf 11611119757)) (node (lf 97318390243469) (lf 109964048269376) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 7674701295563557027852) (lf 5839167571) (lf 5839167571)) (lf 974947)) (node (node (lf 10537312389) (lf 1026940571136852058) (lf 10537312389) (lf 10537312389)) (node (lf 105015911211163) (lf 9150566961834990714964) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272265) (lf 936849887629803542) (lf 15101272265) (lf 15101272265)) (lf 16040845503)) (node (node (lf 2214846491) (lf 837764092583575592) (lf 2214846491) (lf 2214846491)) (node (lf 14295802051) (lf 1103478675661520916) (lf 14295802051) (lf 14295802051)) (node (lf 6913040483) (lf 8191291207615796346916) (lf 6913040483) (lf 6913040483)) (lf 3162407))) (node (node (node (lf 1597587) (lf 3178841) (lf 1597587) (lf 1597587)) (node (lf 15436406946) (lf 9150539918246993887276) (lf 15436406946) (lf 15436406946)) (node (lf 15906513093) (lf 5903624713299868942348) (lf 15906513093) (lf 15906513093)) (lf 136904835899593)) (node (node (lf 1302667) (lf 900805696709787676) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 9150593972437638709312) (lf 7449468967) (lf 7449468967)) (node (lf 51132995625029) (lf 7010456383720266088468) (lf 51132995625029) (lf 51132995625029)) (lf 1108019663920054450)) (node (node (lf 14563942549) (lf 16643981323) (lf 14563942549) (lf 14563942549)) (node (lf 12953575611) (lf 14630469718) (lf 12953575611) (lf 12953575611)) (node (lf 122060489244874) (lf 7305631313796454940698) (lf 122060489244874) (lf 122060489244874)) (lf 3260675)) (node (node (lf 14966579355) (lf 12482723880) (lf 14966579355) (lf 14966579355)) (node (lf 47834058006599) (lf 1044917585177280534) (lf 47834058006599) (lf 47834058006599)) (node (lf 59930430972003) (lf 7969885243834116915238) (lf 59930430972003) (lf 59930430972003)) (lf 3457325))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 125355869110316) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 7305586270103599759372) (lf 7449731147) (lf 7449731147)) (lf 131407411962059)) (node (node (lf 11879456909) (lf 837764092583575563) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605737) (lf 9150539933640156676168) (lf 35737416605737) (lf 35737416605737)) (node (lf 9002984002601856041108) (lf 828753600833699860) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 206716307161192)) (node (node (lf 120407194837147) (lf 105563585773596) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197744801) (lf 123159932829786) (lf 141300197744801) (lf 141300197744801)) (node (lf 105784551419033653416149022) (lf 8191093047033168429088) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244303)) (node (node (lf 123708011454623) (lf 1026937269984591912) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 1103496268921569316) (lf 1646665) (lf 1646665)) (node (lf 128108474179749) (lf 972881985465417790) (lf 128108474179749) (lf 128108474179749)) (lf 3522871))) (node (node (node (lf 1269899) (lf 3285391) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 119859250413626) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412361) (lf 7010483400919983849484) (lf 53331750412361) (lf 53331750412361)) (lf 15906676909)) (node (node (lf 14161191059) (lf 116554004594699) (lf 14161191059) (lf 14161191059)) (node (lf 2523156) (lf 9150611991234194735176) (lf 2523156) (lf 2523156)) (node (lf 66526963769431) (lf 8560226080294565445652) (lf 66526963769431) (lf 66526963769431)) (lf 1007709)) (node (node (lf 18143888187405) (lf 10469687324) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 9150639026026098540640) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517664) (lf 7969885240535582031904) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3195163)) (node (node (lf 11208532131) (lf 15435874344) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013063) (lf 134703463465030) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108608643239) (lf 7674737351848366751806) (lf 128108608643239) (lf 128108608643239)) (lf 3195205)))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 94569074278532) (lf 8043681230626878980140) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698504387) (lf 1103509465611436106) (lf 14698504387) (lf 14698504387)) (lf 66527500755017)) (node (node (lf 385041) (lf 3375485) (lf 385041) (lf 385041)) (node (lf 1062946280693907596) (lf 116561118134336) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839151123) (lf 7969885229540465754124) (lf 5839151123) (lf 5839151123)) (lf 811091)) (node (node (lf 954848892909928580) (lf 1117012563684425818) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466155389082) (lf 123159530176596) (lf 104466155389082) (lf 104466155389082)) (node (lf 1794139) (lf 7674728322658879438870) (lf 1794139) (lf 1794139)) (lf 140753462083774)) (node (node (lf 2080595991) (lf 94563771711528) (lf 2080595991) (lf 2080595991)) (node (lf 15369576645) (lf 1103500665894404116) (lf 15369576645) (lf 15369576645)) (node (lf 7181459491) (lf 828755801064947750) (lf 7181459491) (lf 7181459491)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3342681) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 1053936877918928940) (lf 57727112241189) (lf 57727112241189)) (node (lf 129756332376260) (lf 6493920523659648335884) (lf 129756332376260) (lf 129756332376260)) (lf 1117020816129425608)) (node (node (lf 1695903) (lf 1026906486276390940) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 9150611986836148224064) (lf 12819243183) (lf 12819243183)) (node (lf 51133264076821) (lf 7969687075554907602964) (lf 51133264076821) (lf 51133264076821)) (lf 2023543)) (node (node (lf 1515681) (lf 1053928081825529884) (lf 1515681) (lf 1515681)) (node (lf 12819325087) (lf 1053965465221333078) (lf 12819325087) (lf 12819325087)) (node (lf 999919527894007962) (lf 7969732114849716273178) (lf 999919527894007962) (lf 999919527894007962)) (lf 3449251)) (node (node (lf 1318945) (lf 1008911876090232872) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 1103475377931894816) (lf 56630687948871) (lf 56630687948871)) (node (lf 59930162520101) (lf 7969930282029413957674) (lf 59930162520101) (lf 59930162520101)) (lf 3244337))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 9150638997438796218412) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 6125012663782550487052) (lf 14027448523) (lf 14027448523)) (lf 1071986469458690218)) (node (node (lf 1712273) (lf 11543085067) (lf 1712273) (lf 1712273)) (node (lf 11215908654132681310224) (lf 1053952271081717832) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232775721031) (lf 7674638249566820237332) (lf 52232775721031) (lf 52232775721031)) (lf 136905775456441)) (node (node (lf 120409073901723) (lf 8265042150715703230492) (lf 120409073901723) (lf 120409073901723)) (node (lf 1153027620231119008) (lf 126458467762266) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101321423) (lf 7969741125347505913888) (lf 15101321423) (lf 15101321423)) (lf 3178773)) (node (node (lf 106113677893777) (lf 123151745466408) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852103) (lf 101166210834470) (lf 48933703852103) (lf 48933703852103)) (node (lf 9003074083391570215076) (lf 1044942878038360132) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473723))) (node (node (node (lf 24740957921293) (lf 3359091) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 8634103149472806371386) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791076880) (lf 7969714092754625363980) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 13503516619794991923246)) (node (node (lf 12013756563) (lf 1026937269984591883) (lf 12013756563) (lf 12013756563)) (node (lf 170432221659174) (lf 136352864600136) (lf 170432221659174) (lf 170432221659174)) (node (lf 66526426865737) (lf 5903651740395191353366) (lf 66526426865737) (lf 66526426865737)) (lf 2105581)) (node (node (lf 10478164980977407000588) (lf 119857237147676) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235375299) (lf 9150639028225121796196) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490649) (lf 7969930276531855818784) (lf 141302345490649) (lf 141302345490649)) (lf 3375389)) (node (node (lf 11476983971) (lf 7084387488397454164012) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 118759604838488) (lf 15638012103) (lf 15638012103)) (node (lf 128108608413863) (lf 7969885260326791331908) (lf 128108608413863) (lf 128108608413863)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 109962706092076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314768067) (lf 1103503968992739416) (lf 129207314768067) (lf 129207314768067)) (lf 66527500738601)) (node (node (lf 385055) (lf 3473789) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 1026926274868330560) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 5682272796012252938260) (lf 14698586323) (lf 14698586323)) (lf 2007251)) (node (node (lf 10604437650) (lf 1117015862219309152) (lf 10604437650) (lf 10604437650)) (node (lf 4362592315) (lf 9150611997831264501844) (lf 4362592315) (lf 4362592315)) (node (lf 52232909840411) (lf 7969930271034297679894) (lf 52232909840411) (lf 52232909840411)) (lf 2105537)) (node (node (lf 6375596055) (lf 1053936877918584872) (lf 6375596055) (lf 6375596055)) (node (lf 15369674949) (lf 134702523662358) (lf 15369674949) (lf 15369674949)) (node (lf 15369789603) (lf 882806693175001126) (lf 15369789603) (lf 15369789603)) (lf 3522857))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 1333122667058085924) (lf 8634058105779951190060) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 129756332327052) (lf 7305577262904345001996) (lf 129756332327052) (lf 129756332327052)) (lf 61030211084363)) (node (node (lf 2214731789) (lf 1116978478823964700) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 9150639008433912496192) (lf 16040452267) (lf 16040452267)) (node (lf 12544200349672429731860) (lf 7010483405318030360596) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 7986798679)) (node (node (lf 972878685320429716) (lf 94568469331996) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 175926223028272) (lf 15301640278) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321749) (lf 7969786158045244817434) (lf 6510321749) (lf 6510321749)) (lf 3178765)) (node (node (lf 10625612834976808796176) (lf 12885426216) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768226848774) (lf 1103496268653133856) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139018789) (lf 1044936280431722544) (lf 57731139018789) (lf 57731139018789)) (lf 3391797))) (node (node (node (lf 1646737) (lf 3228009) (lf 1646737) (lf 1646737)) (node (lf 129205167055019) (lf 109963645616186) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 7010456379322219577356) (lf 13893198023) (lf 13893198023)) (lf 1941613)) (node (node (lf 1204243) (lf 1026922976333217803) (lf 1204243) (lf 1204243)) (node (lf 105564995961004) (lf 9150566955237920948296) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232641372183) (lf 7305793440084505690132) (lf 52232641372183) (lf 52232641372183)) (lf 9445854497302812360888)) (node (node (lf 8043618172539944263818) (lf 954848888681562140) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4765294659) (lf 136354072559706) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708908190) (lf 7969786161343779700768) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326229)) (node (node (lf 15100813457) (lf 14630469672) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874309) (lf 1044926381270302758) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616103) (lf 1044946176573243466) (lf 61029942616103) (lf 61029942616103)) (lf 3350935))) (node (node (node (lf 9887652997286160605194) (lf 3506547) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11068532859376786292772) (lf 9150639005135377612858) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15101206735) (lf 7674593209172499939340) (lf 15101206735) (lf 15101206735)) (lf 131407411994831)) (node (node (lf 1946329107) (lf 1117009265149542484) (lf 1946329107) (lf 1946329107)) (node (lf 16644571321) (lf 1035944469373567060) (lf 16644571321) (lf 16644571321)) (node (lf 12691900407449987481672) (lf 7969714098252183502870) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 17249001695)) (node (node (lf 86322065875085) (lf 9150593952646429409308) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910847266882) (lf 136355146301546) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 141302345490593) (lf 8560054952304818077732) (lf 141302345490593) (lf 141302345490593)) (lf 3522845)) (node (node (lf 15235113123) (lf 8633913990591875072044) (lf 15235113123) (lf 15235113123)) (node (lf 15638012101) (lf 1103500668712976446) (lf 15638012101) (lf 15638012101)) (node (lf 135805726941351) (lf 8191327254005001420868) (lf 135805726941351) (lf 135805726941351)) (lf 3293511)))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 6912548903) (lf 8265096202707324796972) (lf 6912548903) (lf 6912548903)) (node (lf 14027415693) (lf 1103512766159634536) (lf 14027415693) (lf 14027415693)) (lf 13282128667113555558440)) (node (node (lf 1187979) (lf 85771235328007) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 8412724209487914467392) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 6051225691885624573972) (lf 14698569875) (lf 14698569875)) (lf 2023603)) (node (node (lf 1515671) (lf 15436177510) (lf 1515671) (lf 1515671)) (node (lf 4228341791) (lf 136353669906516) (lf 4228341791) (lf 4228341791)) (node (lf 104576584816600607743361050) (lf 6272613645666841002010) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162371)) (node (node (lf 12819112095) (lf 102260353220648) (lf 12819112095) (lf 12819112095)) (node (lf 8412670170696942895236) (lf 1103496267982045206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442819) (lf 972878685722574886) (lf 15772442819) (lf 15772442819)) (lf 3260715))) (node (node (node (lf 1351813) (lf 3342687) (lf 1351813) (lf 1351813)) (node (lf 58826892337187) (lf 8634085127377715462188) (lf 58826892337187) (lf 58826892337187)) (node (lf 6376005711) (lf 8191020978444014092300) (lf 6376005711) (lf 6376005711)) (lf 109412288176133265261609034)) (node (node (lf 5436088337) (lf 128652189450280) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 8265096218100487585864) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117112149942421) (lf 7969714097152671875092) (lf 117112149942421) (lf 117112149942421)) (lf 16712130791)) (node (node (lf 85231410240267290920763402) (lf 7822284264148849655836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 1117021358502264918) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826911) (lf 7305649331493499338784) (lf 1826911) (lf 1826911)) (lf 3293453)) (node (node (lf 106113677910173) (lf 13422362664) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035941177416278210) (lf 1103475378200330276) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 13134550210374361710628) (lf 7969930285327948841008) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3522869))) (node (node (node (lf 221195) (lf 3457387) (lf 221195) (lf 221195)) (node (lf 8633913991695816810634) (lf 12482953274) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714439) (lf 7969687071156861091852) (lf 16040714439) (lf 16040714439)) (lf 15906726117)) (node (node (lf 1812127763) (lf 12885426187) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 9150593976835685220424) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348821) (lf 7969885233938512265236) (lf 53332287348821) (lf 53332287348821)) (lf 1007723)) (node (node (lf 18143888236557) (lf 9150539909450900865052) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 9150612004428334268512) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 7305793446681575456800) (lf 53332689952801) (lf 53332689952801)) (lf 3277079)) (node (node (lf 1335331) (lf 1117015860944044072) (lf 1335331) (lf 1335331)) (node (lf 114912455614661) (lf 1103489672657010736) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214782563847118798886) (lf 1071984267011932264) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506497))) (node (node (node (lf 11611021453) (lf 3408249) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292621) (lf 8043681241621995257920) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 7305703363693911605260) (lf 15101206673) (lf 15101206673)) (lf 16040911055)) (node (node (lf 10182981046450943836164) (lf 128652189450326) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414197357364863002) (lf 8265123246295321624660) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 136903762026697) (lf 828755799991205910) (lf 136903762026697) (lf 136903762026697)) (lf 17248805055)) (node (node (lf 87971467575436) (lf 126454307012636) (lf 87971467575436) (lf 87971467575436)) (node (lf 11953940565910645915652) (lf 1103509461450686476) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1153045214564909216) (lf 1044936279626416164) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3277089)) (node (node (lf 6778298403) (lf 8043645201829859950636) (lf 6778298403) (lf 6778298403)) (node (lf 15638143177) (lf 1103496271069052996) (lf 15638143177) (lf 15638143177)) (node (lf 8781695141208057757862) (lf 8560226107782356140102) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3195211))))) (node (node (node (node (node (lf 548871) (lf 3244369) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 105564659515436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198019) (lf 1103503967784779846) (lf 13893198019) (lf 13893198019)) (lf 66527500755045)) (node (node (lf 6346382602072256233604) (lf 3539321) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 954868679890862144) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 7674728317161321299980) (lf 6107603027) (lf 6107603027)) (lf 974931)) (node (node (lf 14295474325) (lf 1053962168901124186) (lf 14295474325) (lf 14295474325)) (node (lf 102816351084699) (lf 8412724220483030745172) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711950553) (lf 972878684648833046) (lf 16711950553) (lf 16711950553)) (lf 140753999085790)) (node (node (lf 2214846487) (lf 864785690750451752) (lf 2214846487) (lf 2214846487)) (node (lf 15369543875) (lf 134702523645972) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 8191327236412815376420) (lf 7181475939) (lf 7181475939)) (lf 3211559))) (node (node (node (lf 1597603) (lf 3211609) (lf 1597603) (lf 1597603)) (node (lf 15436464295) (lf 981879282807259180) (lf 15436464295) (lf 15436464295)) (node (lf 14027366541) (lf 6051198665889813790732) (lf 14027366541) (lf 14027366541)) (lf 1117020816129425608)) (node (node (lf 1433739) (lf 954848888546885643) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 8486529200181396406336) (lf 7449600047) (lf 7449600047)) (node (lf 51132995624981) (lf 7231817312605183361044) (lf 51132995624981) (lf 51132995624981)) (lf 2040053)) (node (node (lf 1515669) (lf 16644137080) (lf 1515669) (lf 1515669)) (node (lf 12953575599) (lf 1117012562409111638) (lf 12953575599) (lf 12953575599)) (node (lf 122060489244826) (lf 7969714100451206758426) (lf 122060489244826) (lf 122060489244826)) (lf 3293443)) (node (node (lf 12819095703) (lf 1116994970222805032) (lf 12819095703) (lf 12819095703)) (node (lf 56630151028807) (lf 1103469879971020826) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139264581) (lf 8560262118987189125158) (lf 57731139264581) (lf 57731139264581)) (lf 3522861))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 9150611975841031946284) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 7674521151578461880332) (lf 6375989319) (lf 6375989319)) (lf 131407411962027)) (node (node (lf 14026940557) (lf 954857684640038923) (lf 14026940557) (lf 14026940557)) (node (lf 91880723694654925561987088) (lf 981894675970048072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098995421161226388) (lf 7305658332095684329492) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 206716307161176)) (node (node (lf 102814874558611) (lf 7822320292945868685340) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288670369) (lf 9150593986731289870426) (lf 106115288670369) (lf 106115288670369)) (node (lf 12913153249393756454942) (lf 828753601639006240) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260687)) (node (node (lf 10805813393) (lf 1053958868151468072) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453701) (lf 1103500666968145956) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041039229124) (lf 1044939579503476798) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359035))) (node (node (node (lf 1400971) (lf 3309935) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 8412724206189379584058) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750363153) (lf 7231844329804901122060) (lf 53331750363153) (lf 53331750363153)) (lf 1941677)) (node (node (lf 10403111059) (lf 116557561380948) (lf 10403111059) (lf 10403111059)) (node (lf 20669825044) (lf 126457259802696) (lf 20669825044) (lf 20669825044)) (node (lf 66526426882121) (lf 8781587009179482718228) (lf 66526426882121) (lf 66526426882121)) (lf 893021)) (node (node (lf 51129505521685) (lf 1116978477548617756) (lf 51129505521685) (lf 51129505521685)) (node (lf 14161600707) (lf 136354475212896) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600452128) (lf 8560181050895361425440) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3244315)) (node (node (lf 11476967587) (lf 15704342568) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 108864000188486) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777095) (lf 7969885257028256448574) (lf 131407277777095) (lf 131407277777095)) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3277139) (lf 548883) (lf 548883)) (node (lf 125355869642914) (lf 8265042159511796252716) (lf 125355869642914) (lf 125355869642914)) (node (lf 15772246211) (lf 1103500669920936016) (lf 15772246211) (lf 15772246211)) (lf 66527500754985)) (node (node (lf 385035) (lf 3391869) (lf 385035) (lf 385035)) (node (lf 1062944631225090188) (lf 9150539929242110165056) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107586627) (lf 7969930265536739541004) (lf 6107586627) (lf 6107586627)) (lf 1666398940256026706)) (node (node (lf 1237015) (lf 1026943869671735392) (lf 1237015) (lf 1237015)) (node (lf 102816283967642) (lf 9150593983432754987092) (lf 102816283967642) (lf 102816283967642)) (node (lf 51133398278219) (lf 7969876227838769135638) (lf 51133398278219) (lf 51133398278219)) (lf 135255903944894)) (node (node (lf 4228112411) (lf 1008900880973791272) (lf 4228112411) (lf 4228112411)) (node (lf 13490495621) (lf 1103509461987557396) (lf 13490495621) (lf 13490495621)) (node (lf 15504023779) (lf 828759099599880230) (lf 15504023779) (lf 15504023779)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 11543429164) (lf 57727649128487) (lf 57727649128487)) (node (lf 114362766885004) (lf 828743704692031500) (lf 114362766885004) (lf 114362766885004)) (lf 136355080093896)) (node (node (lf 1695919) (lf 1053928084040663068) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 8634112159970596012096) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 6051252713483388846100) (lf 48933972254741) (lf 48933972254741)) (lf 8121147495)) (node (node (lf 1777825) (lf 10469310492) (lf 1777825) (lf 1777825)) (node (lf 864796144299262110) (lf 15033172054) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510321755) (lf 828753601236353050) (lf 6510321755) (lf 6510321755)) (lf 3514795)) (node (node (lf 53330676293663) (lf 1026926274868150312) (lf 53330676293663) (lf 53330676293663)) (node (lf 98530627489893313900199942) (lf 134702523744288) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 55531981545509) (lf 8560262121186212380714) (lf 55531981545509) (lf 55531981545509)) (lf 3309873))) (node (node (node (lf 319495) (lf 3506533) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 136350985551916) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 6272586616372495335436) (lf 14027448519) (lf 14027448519)) (lf 1071986469458493610)) (node (node (lf 11879587985) (lf 11543863340) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 13422477384) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775720983) (lf 7969786154746709934100) (lf 52232775720983) (lf 52232775720983)) (lf 141303956185273)) (node (node (lf 120409073868947) (lf 8633977032190565351452) (lf 120409073868947) (lf 120409073868947)) (node (lf 1153027620231053472) (lf 9150621008329054142554) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15101321375) (lf 828755800662294560) (lf 15101321375) (lf 15101321375)) (lf 3195157)) (node (node (lf 123705863938193) (lf 125351037157416) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729796874311) (lf 1103489671985922086) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041038983332) (lf 936857586492899398) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506491))) (node (node (node (lf 80999653353768227677749252) (lf 3391859) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 125356808634426) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396644407632502259728) (lf 7969732107153134878732) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1648378493358686254)) (node (node (lf 14161240211) (lf 1053958870366240852) (lf 14161240211) (lf 14161240211)) (node (lf 170432221659158) (lf 981901273039814740) (lf 170432221659158) (lf 170432221659158)) (node (lf 66526963769417) (lf 828747003898052630) (lf 66526963769417) (lf 66526963769417)) (lf 2007277)) (node (node (lf 10478164982626875768844) (lf 9150566931048665137180) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1613893) (lf 136354743648356) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 8560262115688654241824) (lf 123710025179297) (lf 123710025179297)) (lf 3391773)) (node (node (lf 12013854883) (lf 7822257251347178405932) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 122058139721822) (lf 14027399365) (lf 14027399365)) (node (lf 131407143526599) (lf 8560181070686570725444) (lf 131407143526599) (lf 131407143526599)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 9150485875051465343020) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058124478159274122) (lf 1103509466550960216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 57731139051561)) (node (node (lf 647199) (lf 3506557) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 12885606464) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 7305586274501646270484) (lf 14295916739) (lf 14295916739)) (lf 2007219)) (node (node (lf 1237141) (lf 15301640203) (lf 1237141) (lf 1237141)) (node (lf 4362592303) (lf 126458065109076) (lf 4362592303) (lf 4362592303)) (node (lf 50033349713947) (lf 8560262110191096102934) (lf 50033349713947) (lf 50033349713947)) (lf 17249018081)) (node (node (lf 6375858207) (lf 11543085096) (lf 6375858207) (lf 6375858207)) (node (lf 14295801989) (lf 101165137092630) (lf 14295801989) (lf 14295801989)) (node (lf 15772475619) (lf 891813892429758502) (lf 15772475619) (lf 15772475619)) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3178845) (lf 4630814725) (lf 4630814725)) (node (lf 1333122667527872548) (lf 119858310889516) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 1695823) (lf 7453151215494289850380) (lf 1695823) (lf 1695823)) (lf 59930565173291)) (node (node (lf 3288473613) (lf 116553870016523) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 136352327729216) (lf 12819226791) (lf 12819226791)) (node (lf 12544200348022960848916) (lf 7231844334202947633172) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 974951)) (node (node (lf 1269787) (lf 9150359765465805717532) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 1117018059967332438) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510321693) (lf 1044936278955327514) (lf 6510321693) (lf 6510321693)) (lf 3195149)) (node (node (lf 10625756950164884652048) (lf 109956934729768) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821735768159698950) (lf 1103500666699710496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930162274341) (lf 7969849220534656024624) (lf 59930162274341) (lf 59930162274341)) (lf 3424565))) (node (node (node (lf 13422952580) (lf 3309929) (lf 13422952580) (lf 13422952580)) (node (lf 129205167022243) (lf 8412670162993851039802) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972619) (lf 7231817308207136849932) (lf 14966972619) (lf 14966972619)) (lf 7315742821)) (node (node (lf 1543675923) (lf 12482723851) (lf 1543675923) (lf 1543675923)) (node (lf 97318457409680) (lf 8412724213885960978504) (lf 97318457409680) (lf 97318457409680)) (node (lf 65426780905495) (lf 7674728321559367811092) (lf 65426780905495) (lf 65426780905495)) (lf 9445854497302812229816)) (node (node (lf 8043618172539877081226) (lf 8265096193911231774748) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 8486529217773582450784) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 936849888300892192) (lf 1843297) (lf 1843297)) (lf 3162391)) (node (node (lf 15101075617) (lf 1117012562409111592) (lf 15101075617) (lf 15101075617)) (node (lf 57730333745221) (lf 101166479269930) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273252903) (lf 1044949475108126800) (lf 57731273252903) (lf 57731273252903)) (lf 3375425))) (node (node (node (lf 9887652997285959254020) (lf 3539315) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11068532857727317475340) (lf 136351925076026) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085573321) (lf 7969741114352389636108) (lf 123709085573321) (lf 123709085573321)) (lf 131407411994799)) (node (node (lf 5704425491) (lf 119856096297046) (lf 5704425491) (lf 5704425491)) (node (lf 1531963) (lf 1053958868151484500) (lf 1531963) (lf 1531963)) (node (lf 123709622493385) (lf 8560009908611962896406) (lf 123709622493385) (lf 123709622493385)) (lf 17249001663)) (node (node (lf 88521223348365) (lf 8634103132980131954716) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953868501719538221060) (lf 1103463281961631756) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 141302345441489) (lf 828759099465662500) (lf 141302345441489) (lf 141302345441489)) (lf 3178785)) (node (node (lf 8338730055520019054755) (lf 102266124582956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668971721) (lf 1103509464806129726) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407143297191) (lf 8560262135479863541828) (lf 131407143297191) (lf 131407143297191)) (lf 3342663)))) (node (node (node (node (lf 1335435) (lf 3408215) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 8412670155297269645356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906463941) (lf 1071984262918291560) (lf 15906463941) (lf 15906463941)) (lf 136904835916005)) (node (node (lf 1302673) (lf 85771235426332) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 8486511185782886891584) (lf 4228243499) (lf 4228243499)) (node (lf 981901281160872082) (lf 6125012668180596998164) (lf 981901281160872082) (lf 981901281160872082)) (lf 1859795)) (node (node (lf 1777815) (lf 15704342539) (lf 1777815) (lf 1777815)) (node (lf 11732417495893935505438) (lf 1008926169741606998) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245066907) (lf 828750302701420570) (lf 122610245066907) (lf 122610245066907)) (lf 3187075)) (node (node (lf 14966595743) (lf 981886979388424232) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 1103500666028621846) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 999900283486847014) (lf 15772442787) (lf 15772442787)) (lf 3309867))) (node (node (node (lf 1613957) (lf 3375457) (lf 1613957) (lf 1613957)) (node (lf 58827831877675) (lf 123156845821996) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 8559955859918876213260) (lf 7449747535) (lf 7449747535)) (lf 109412288176133265261609002)) (node (node (lf 5436219409) (lf 327687) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 8412670170690432434248) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 6493992585651732906004) (lf 119311307415701) (lf 119311307415701)) (lf 2023655)) (node (node (lf 85232590831888008332066826) (lf 864776896133988380) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389089) (lf 16643981398) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690034775) (lf 7453223284083444187168) (lf 53332690034775) (lf 53332690034775)) (lf 3326221)) (node (node (lf 123705863954589) (lf 1117002666804314152) (lf 123705863954589) (lf 123705863954589)) (node (lf 126457260597442) (lf 792723702625468452) (lf 126457260597442) (lf 126457260597442)) (node (lf 13134568224772871192612) (lf 8560262124484747264048) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3359031))) (node (node (node (lf 352267) (lf 3539307) (lf 352267) (lf 352267)) (node (lf 8633913991695749628042) (lf 1116994970223034426) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040845519) (lf 6051252709085342334988) (lf 16040845519) (lf 16040845519)) (lf 1941739)) (node (node (lf 10134659219) (lf 1053952273296474184) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 8486529204579442917448) (lf 12550824083) (lf 12550824083)) (node (lf 48934106603593) (lf 7674755343157132083220) (lf 48934106603593) (lf 48934106603593)) (lf 1007707)) (node (node (lf 51129505521691) (lf 981870486714236956) (lf 51129505521691) (lf 51129505521691)) (node (lf 13624713411) (lf 126458870415456) (lf 13624713411) (lf 13624713411)) (node (lf 53332555735073) (lf 7674728328156437577760) (lf 53332555735073) (lf 53332555735073)) (lf 3293463)) (node (node (lf 2617548835) (lf 1053967664244621352) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125765) (lf 1103500667773452336) (lf 119310502125765) (lf 119310502125765)) (node (lf 108203214755541699262988326) (lf 7305793463174249873470) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3522881))) (node (node (node (lf 95118293049477) (lf 3424633) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577771) (lf 8265042170506912530496) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085524113) (lf 7969786150348663422988) (lf 123709085524113) (lf 123709085524113)) (lf 16040911023)) (node (node (lf 10537312403) (lf 704523) (lf 10537312403) (lf 10537312403)) (node (lf 1414197357163397146) (lf 8412697198885266473044) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 14564368585) (lf 7674638250666331865110) (lf 14564368585) (lf 14564368585)) (lf 16577847519)) (node (node (lf 86321998758028) (lf 128653330300956) (lf 86321998758028) (lf 86321998758028)) (node (lf 11953940565910847266820) (lf 1103466581033435156) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1153045214564843680) (lf 7969885242734605287460) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326241)) (node (node (lf 3020234789) (lf 8265006130714777223212) (lf 3020234789) (lf 3020234789)) (node (lf 8560262142083443769540) (lf 1103500669115629636) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076843046387410583718) (lf 8560262136579375169606) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p32713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3347714f8f8e261bc27c6c2bb1e113e2e33186f09f13017406c815b02793e1e2ce8028857b19ec15e4f858f721e9643587a48f33199c145475b8e36385a3a1c22b0591150e333842c81371e6c3cc887911161d6c3a181130a86026a3e9c83b0fa520063ea88009e071cd43b1c8890ec51d0601182208e3f02ec0308f030ac21c7c3a04f83818a0b627c0c065034a3dba7bfc56108d13df61018e1c9ef70aac16b421183ca0842710c0671c41145e01e80568a27145c2898e229ef30f9c02b47478e8e026a781c4391e053bc605a8ef09eef14142c04f75819600647b9c3ed00ad3dc6069844f01613dbe0698f6d88a202c27b5c02302293da677780728ea721943a94f67866606d27b2c06300d210c27b1c0231e313d860698f5c9ebf1fbc3fec88b0ff93d7603382a901613b6604d8ed902253d6e0628f58882f01a420b4f59855602c27abc0a3015e0b5a7aac6b91c453a9e04d8ea70e813d4e05182d88e971d2c04d4f51813e02ac16b4f4f862a06d27a6c74101353b1e763821e90df2244437868e9e970f942404f4986660b327a3c55d08dd3d1619882d89d9f004c04d8ecf0e411e7e41d879e9da7019c7694f438aba10f471c4f41900611ba3f3c8790fcd3cfe0f3828c8fef1f543fb4f3d867a0b62777ceef01350a0602182811e77079c1064f398e86026a768c2f901363b4409e4e39813611bc71c87409e6f3c7419d424185f2090279ac52f091214fc28d4f2d81563cb2799c05f04813cc6162833a8f9322443e44f2f9db61dea796c09f05b13cae0628f1a9e53033c16c4f27901a1f5439f4f25889e3c8e1ae83ba9e431e7c41d873c9def0aac16c428580c603141428ef69e3f075c2c04f1d90261f6a78dc28505ad3c6615582209e2f1b1478ac6e910fa22444474f138f721e4e43587929e2302140c047b590fa22443da8f0f81e60b92397c72f10313c361558ec090ff39d42b24831912220c2409c88110fd1d263a4809a8f8f22444094733866a1ccc3e34e2d9c5a1ba2785c4871c453c2622980b09dd703047754f078486026c76787988f2f22243cb4f0580723ae23c4c8790f113c0e05f809a9e030b8c74e82fc9dff226c3e34efd85c63bee75686c48f571e643d582c88e6f222c39b4ef99d8a0b22711c68f0dd2388c4364ef78086021a77ac88b0f313bce0e883509dcb013c7724ef1830a057404d80711ddf1d0444487349ddb02dc13682c89dd7018c01c80869dd300e401d817e8e8b1d1404d4ee781360ec43a287f190f21fc23c6c78d10761fd2772c1e3043d3b8e01e8e489dc31cdc3d5c88b0f553b7e0348edd889a02c276dc8790eb53b663ad88790e891ebe1f385f88e531ca43d7475791121d5a76bc2b704411da643287689dab1884109476591161d92769c1e704bd1fb644487ec9da31d94767c88b0e851c7e38f8ecd8eee06da0aac06502a93b2e3bc874f91161d3a10bc067042d39560348e549d931ca43c6485b9122216a763c78d01361ca43a4421785660972107c20f0032085a0abc06501ce055a163c2c71d8b026c3d488890e813b0e15b8ec183ca088275fc1e504453af61ae83be9d77006c013820c9c6b00fc71a4eb98182015a446c88d0dd13ade03281568f8b1aac1c584c08e631cc43e24e9d9d3a1f1a75ac1ef03e21a92759c6a709fa188c369472f8e5e2212758c07b08693abe09d81689d273a4c3e34ead90fa3aae44887b48e5b21fc39687db06693aa615f83349d4f1c7c752c80308d51f5e35a83a909b11cce39987d69d470cdc17787d70f7f226c3df4ea18ac6204c44888409d3f06c419b4e9d91361eca72cc2e50f6f1ba472c87b69d370874176487190e21a3a417c771102b220440a476d905e226c3b64e998d761c2274bc835108e1f3a74ac89b105d3a4e44d887a9d2307442c04e8f89b2204440ec89b10393a36185830d05ba096a745c8810f6d3a2603d81cf02f93a1e0fa82b504b53a160e6807b02f93a0e34986f09d030acc12c4e7f8562096a73ec663072a10b2248c487092239ee1bb80130fc6222438e4e798cbe39de208842c9ceb21fc44088429ce71c4436a4e7189be39be24284b29cdb07a40f3830e9cd70c2c187806703ce0acc12d4e6988b6393a733c32506153996034845506ca105a36dc7170db51e16164878511121ea2731c09f01461552730c6bb0db1397e38a86f08ebb1fcc2f5c8650eb9178e1de85e30bd61a9272ec1a90229396e374884b1cb3220444941eb83d207ac3524e5788aa0eea72ac457082d394e22f80b09ca3039424f4e4f833e1552726c7190db5392e21c846c9c930fec02b4e478d4e1b6a722c6a70d761b5a721c5731c8311442404e3f8c6218ac35e86a49c7b032c02b4e3b87ea015a71cc889100538de35d86bf0c4d15c62b886f09c5f113c7174e35819a0fbc02b4e33889e0f9c1de4e31889e0f9c1dd4e2f87ce1202716c8931c571cb43db82e29c531a543784e278a323896374882f1c47226c4464e21856a097270fc1ed04b1387636285bb1c3721f4424c8911091386634a8e178cce1bc223fc52f0a3511de23b847f0161385607781529c27384c58684e1165d384e27284eb15f1384635986c69c1f125c24c80289c1b19644f34e0b8dc20c5417d422983da0ac41144e098a5e1b7c29f84890a3129fe70484e509ce29fa704ca7b09de2a4a703c21d0465) (ReplayFast.packedGroup 6 0x427624284dd0969426e283857ca1331c64378509781c2054284ac38b0991424e260869f0b8d424624a87c4a11f1254260508d85e61b5a845c5810afa0d447ea834ca1131ef41715087903221da842c4950985420e32b9036a1031f1c42485b90d1a12ca83fc495098d41f6042907b829605fa83cc395098d41de1c884c8a0eb0e542e650738f9641c674582e4a0df093c187506d89c2417425a506b8b22192a834c1d10699419e2088524a0cb21042b1506386de1302830c14b0a4d417e2ca8028a0bb206482dc8850d8d41664198815902a12d282bc87d0d8d415608584c6a0a716542c98028a06714dc819505189d612d425980f306de060421a81ad08c615a2827c4950a49413634d8524a05b14c481641cf9e3a0cda0dfc1cf037e02c2825c107098505b607c816c8f4f1e9c13b504989c21b1a823c4e12069411642e8872a087093c32650418dd21a0c363503f911a3bfc17f503d9e2a1b0a81dc24f061140e60f3825aa06f018402f902ea06b3c54363503380ba016c0d8816aa0633cd441988130d8d40be2c38642a05b121c28e502b809e1fd43f88ec90e8a002c10f502980c2111442340c380c6030c0585027802e0832812ce850162018c0be43df86ba0f7c1dd4fc5836a3f140375023882e0d7c21a5021808e084a2b9c0d10ae5407e39b87ee9edb067c0688f6ca03b0594037501b8d52084a80cc5970c95405e05b803110e9405615784530d01404e03290118a9a02c2807c6670865403628f8e14a017174c33650098a0a15ea803c06f1f8a06da802ce4d0db6076a801c0cb1c7700fc71d500181c206640b881509f7719747dd4fff82a2055407785249ffb00f41fe80569ff7034c16b4f878b3e3e1a2f9c50d0aa917be01280e301ca0f0c2f785f30d493fe61b483670d493b4602f829f1da13fde156833d1fd93fd62e883be9fe7113c1de4ff18ed21cec0384fef8aae12027f6c0d305b13fae21e88469fd3069c0584fe7867a0b4a7f2c80d08dd3f8e32f86509d9b1d5c7664fe18b22171a7efc52f10d93f7615782d29fb70abc16b45738ae6076a7ecc1ab065d3f5e17c818f02790c8e19180b09fab0ab40d58f6e9fa706ac7df4fd18b2e19427e7c355075d3f3606f81149f1b069c7c64fcb8ba20ef27e4c02507753f1e0db80711f8b1cdc3bc4fc3843e00441d84fc188b60f0a7dfc2bb1ca53ef622d83c09f7716443284fb98ea21ce27dbc74f01f93ed61ae8fb388b60eea7d8c80d08e13ebe1718fad9d3a0bea724c0cd1c913eae01382129f53113c1dd4fa785c63aac3ec83349f4b15840db4fa382263e862f58724850f0a1c3784f9f852e17547cec785043d3e6e4238ecc9f3312bc07e47ab81761eaa7cbce6d04193e560d585549e033c041974f6981fa3d363a987249e9317441e14f478e561eca780c2bb0e0d3b1e1aa83b09cc302bc1974e458fbe1ba244dc65f0de1226672d85be912f197c4f347ab852a1eaa44ac0dd030a1cd439d87630efa04f40da82f706620cba449c35d07392246330828c911f1ba43ef833686c70d8c1b086a4911710fc23548898e223912440c7bf0f651eae3d5824290f30fb428b478d8f1a0ec204dc195013521d602d8f688923013c763448f891e1242120c05f048121c621e8f4690d70a647a448698d4e3982433c6e11e01190636e86408c871b74321463f8dba18fa31ec6dd0c79146636f8518827b017409e407380b601ca03bc05b00ed090e02f8242827f017409f414180ba05021d9c05107650ec602883b080df016c037440580c210121d7c051075d0ede02883b6876b01441da421f809e087a089c04d0225100e030840280e3016c038407580b601d2122c05f04890bee37082fa8a3b1b7c28e451b8dbe146a23fc6df08fd0bfe37082fe85fb1b8417e4865910221c2410c88110411f0e44087c2909722044254861912221d23d1c8910f451dbe448876e8e4721e4391485590f22152414c87910511e0e43c87828ea321e43a8484791123d3238ec8890e391fee44488608fc322243fd47df8fc21f7a3e8c7e10fa11ef63f087bc8f4f1f843d347958fc21e523bac7e10ee921164238844906b211c41a4823908e208a40cc84710311dce423877290bb21ac42e485390d6214a3fcc86b0ff12136435884c8e57226c3954859913621623eac7d510d120f63ea883c905b1f54416480d8faa20323f5c7d50fd520ee41d886690af20ec42b449390ca124a415c86510551df6432877c8e43222c39047e591161f92374c8990dd121de44b86e890eb223c3744873912a1ba2436c8930dd11a3e43b868e906f21d4347480f90e61a3a395c86d0d1d14ee41b853a8927203c24940138e56004a393c72700251c9639280128e471c8c00947218e42004a38ec71d00253e260c28f889e6b1b7c79a4eb38d7a3aca743c0671d0d39fe0338e7e9d03019c7404e738d4e39ca36dc6a70db539363538e4c9f27012c71d4e2f819a38ba721c0d11c85172635485c884bf019c12f425980ce096212dc06704b50976033825c9c3f019c70f46d38d4e1b4a261c6ab0985021e03180868b8f1aa42e345cf8d52173a2e5c6a90b95173635485cc89931aac26444c58d561312260c6ab0981131e35584c68dab1a9c36a46d98d4e1b6236bc6a70dad38560328e1482a701940a9415180ca054272bc3651cad3e4601e8e3c9dc7)) (q (ReplayFast.packedGroup 6 0x18c45783f707e210ba457c0a9013a01a40318021002a22bc054809d00d2018c3319102915f12041ce842e84e30b84352426ba17e1592036cd1b04ce233c0368271115e22cc45e80a700c6019c00f80650a6604ec3708d3318a633bc13586e90fa20bf417582211a5d22be467806d04ce09c445988af11e608fc32c806300ce14e481f88e918f205740eb8d4e91d3196429c86e110c221f4359904911f122be467806d04e222cc370806900ce22bc47589110a723eec48788df8cb6236e37487bd115122be45788a511dd22be036827111661b8429c88a50d6643e4430887d0d8e1c6c26d84ed11be075c455c4790b01229603480671f76018c01080150cbe248242cc83706372064259427198c2244a036c06300ca0c6c467806d04e2445c37088ab0a5e216437487bd114a22b4454c20505c5229688b88ab0a5e1b8442c886110fa1ba43de86b305ca1b1c07984db09de41dc452485980d2019c32c865b115e3eec4564271a236099c35986e100c6019c454853509d61b1c43e8eab10c20b8c138826918f1159e43e8e10863707240be406d996214dc46786e104ce346c036865b10c221f418d8e1109ca239a18dcd1b04ce233c65885370dc201b432d886110fa1ba43e8911706360bf409d8e1109ca23da18dc313222e346c13388cf19620c6c2ab80a9014a01a403385550e2a1c2c34c8fe2863714dc370806d0cb6223474a86b302b2155c18d91170ace241c8848f3511f9159e370865b111a216405480a5047e161c877903f0c7e0c4c09d866911b60c762aa870c86371b8432d888d00d20194477823f0b0e40fc395813b090614ac474406d8d6614dc370806900c601640338065123221dc430884510fa1b1c272806d11fa3eec47d406d8a6e08fc8778d3319fa31e46d4831d063601b40ae8d6b0872110c2b3491980d2018c03386550cb224647dd88ef072a10ca658c8cf04ce14dc2758cb1103212840ac86e100c6007400a80f9021a12d434386c7185e43c443e4cb1910a3842651ccb3194605746174c5590fa0d2675582e484cf346c179892704ce23641a488ce924310cc21884790739227e17287bd110e1b1a1a4ccb1014e007c1108349113e22e633286a90de1227e19e8347113e018c033801f12324084490828e913f018c0328179116622e462a82f9113d248646186b30caa198449082030b0e230c30a8e1c9963018c033828d051219948854ca18b76325642687b884cf099c46c4c6180c6019488e4c5181e605fa621ccaf02ba309a5d3c8c30c2a246244fc06300ca310c62a4267825a0bcc493911b174e099c44f88b3117204ec88288bda22e242a44fc89f047e22f40ff8c50913f197c38a889e98a34424359911721fe313e3638bbda1a221f2133c261002a007c5de911f04ce08346764bbd814e098404e806300ce01946278c951a5209b416b8d3084cf018c032826704c631425d3c71b2236227c09388b3117208fc32f892096ff161c2dd4b7980d201942a585289173019c65088b902ba058465848b99942018c0338c2b02b6318244fc069002a019c00f80650de21a543499101203614ac328889f16f2241c5bf88b8913f005400f901b00ce227c4578b7f83fe08fc5de4b7980c6019409d8b7916fe05945d3511f84c2421a884d109115d44760e8817ca23702a405380a500ca07248125119890e12d288bc06900ca327a88ac4b522270b94695c7bd103533b6031806700ca312c69482651a55327e24a852a992b005400f820c9887327c1758c9519da05946214d1b814a007408a4c9f80c6019468d8c9f02ca313281fc6e1207d4446031801500ce007c72f8d1da0360a3a3e6c659047e0bfc31f885d0f993286031806700ca313c68e81651941443e42e863ea21b0a34053809d05b1442e00a801f04254116822863e8e630bbc39886c4a21304ec48351078dc2218287cc9210cb2233a877c6e121dd319648c865712413156031806518ca315265ac6b3220d319687c8cb502c23192690c7c90f81315662a8d20a20f0bbc36387318e62221a882c01d002a0432881c4810861440600e80150d56043246dc3150e2a236a87fc8ef09d6244287ec06300ca43ee0e5817ca10f029c04e82d6902b20544364ca5a10e12ca62acca502ca315287cc15b02ba30c287bc16118d943d61558ebea1e71a1434684d8a1e33aac430827105d143be32c823f111a3bfc17d41f383e607d435250ed8dd60b74875c6a503ea0c3a874c05f052a1d22873c04f03be1c72701c44506b6176c1db4d6b81ba3b626b4cd6b1c0615746b44d6b8ab215846b550e583460c140a850e3833a02c2870c0cf21bf067c05850dd88ba0f0286dc1e704b14366370886ea1af320c0168cd2a1ab0cdc869c7d921a33aac17150cf8c262b9a866c60d0c0e2b8a865ce1b0d8943262c385bea18f42f40588065061d431678a8e10a18714542014f2184ca01bc7908f32a18318ec20250bf908a21da7ccc0351f3142f603382b3016142ee73290b98cbe193285bc0d701ba308a85ac0ed1d6d3b660268ed8a1671c4c38350b185a2199c03e828ca15f0a540f08263048542b622485d3076142ae05780a30446006402b50a98342039c08a50a783460c14159832e85b70c1474042d585b6028416a50a59d161f6a850d0a106a1428e28386daa117075c84550a19faa160284fc5850b75) (ReplayFast.packedGroup 6 0x80c4f4521185ca429419d520f817e3a9a7bec6570b0e18547be4f1d86763c7436251f9890a47e2906c657153920fe74a883ea4170ba4904ce8b1065481e00d8212a40b1a44378520383320d3a836c48520d947761688290a1331c548ee4e458d4e426219cce45067148060f385cca3ff0dcc73851fd8c0617ec31183baa323137407c81b1232242728fdc4790a0615e28fcc0f920d947de1c685cca0db1ac483651f5809610d28f9c38f0869315662a8e10a3e3073c70851ef873247b610585cca3d7260c07c8b1ca3d3066405851e7873210d2572c4e909d62b928f2c4e909d62baa8f1c2a905b13b4e15a8ed30521478607c84b923bf34ac1744169836205a28eec70d0e161afc8d451db8142027c12f802302a1476635d870aa3af06c455b4ad189d213ac26e8ad0a3ab25fc8e9c65712f147465dd8c1b0aba304a8e5c65716b52ee68e585590ac22ee28e7c6571625473678a86c8a3972edc2ae8c14a3930bd45f551c789ca40d285fc1b1217d20be29c882ea00f02d48034ed1831e3b423b6c6070ed945fe05d917e9f8f02d47e34d1d8dde3472893c357224d3c8605b8f20859b02fc166500b8892402a809c1a5202517be22e85ee9f3f08bc7cf4fbf80c63efa8cdc661233545ee06c917aa2e300bc8b851098322442268dc6571a35426e0e5909aa19f181c86751a1817201c280ec02d2039090614f824090e302f4438486b817621aa8cfc4392341465e155919ea2fb06948c740c5818a465a8aec02d22f924863308920a193195c86443f185e60fc27bdc0cb1ef5427629a909c8ae7067c2b94f7381963dca835c65d20d544760d2911ca01b1c448ae4e87834a4032323c6471d0d3a663888e989c3f0ac470f51c5829614a28e1c14b0a4e1a8c18751c180ba017c17f51bf88be0ad405851bd88b60f7a8ddc69d061146e615f834ea36f081413b503783a215fa48fc14b234d217e30f86d30bf617e415b845b07be3b042e547a78cc6245c32a805b00be199c32f891f119a40dc10287a710bd46d61928708a367182c100865b213d46c61558226a35f008c00b8212a35b079411251ab8b2219742e443b386aa0eca8d4c459056a192434050f78e261c2a6d5c0470219349e6ea8ddd0c7636aa62ecc5d21ee349a866c0cb05b12b7e57290cd15bd4476077911c9f7f03047df4eb980720fec75c51a7892a149a757c5331d5d469635283632347166c01451a186ae100a891c5e7224539fe0f68e7ea33f17a4113519d806e0f542da83789257197c2ce840f0c9524a649481ff040624c2494c929040a24aa8cdc24f051546660e487150699465e13e8045010d1db635785850eda1b128cac5850c0e1b1443e884910de1b8c2dc51298bb644a28bfc16522fd1e0e39c8783040d464e2988487096546463e388410ad13f1e0168fc6a25f077c89750bfa17e15a28c7c52102a546362bb8480a317061c05d8ed8a31308342e651878d561a9c28545778aee1bc27e2c165016a3f12639c05b00c231ca62ec16502b631728c2c33b0ad221143ee5183832a460626a8112a2ff09b4037446d901a11b282dc6b109b2208c82d517d82ca02d4038517b805a058407e517981fa45de3a887669e0700d47814fc782ca3f1a692c02d016a34928bac5c722e71a7c263517184da01ca8b7c58f0b8d45b62a2883d0ec145ae11f8e0aa2d31ef417451678d621b1a8b2c1b10ad1458e0f18490a2c332542e04ee5853a3b928afc26d1df144be115912ea2bb1aec3694efb9df60b928adc53122311cbe39786c2a2b31fcc3f885eb0e8a002408942358f721e4c11a51578b0e195c2dd51558b1e17228a9c6310c5e163c2e64ef180ba3bc2300ceab05d117f630086990bf945160c38c209a4b05948a24c5998b234940b08c6898b305940ad8c58a2a31044325514f8cce021421a514d86b6100a6b5c18d1ad5452e10182e2a29331543645147840a196c2e0514580e23ee67dc80fca28714d42b24e738d7639ca8a0c4850fad407e80f8070a27f199472f513d9e8e0b8a89dcc9505c544e63f28376a26f052c0bd51359d16210a899c325069d44c62c785fea25f0a5c2484ea3831a063c751511f8d3e1a8c0fb4f03817206440b0851500e23c0c88f512d86aa0f241d7512b83be44a6152821ea24f10e42018377224b1f9c3ff512388ba0ef2890c6750b2e17e288fc0d902c204fa88ec51f1d6d446e75a8220a21314540a04f21852a3c82882c04d032a1d22880c36d0d4943fe0758114a1f305d484b5049808e173281fc1cf0d9140860ec847d0afd406e0be818101c23ada7e8c137080214a270ec1bf0afd36a63d987bd0e56221c2d386c29a9f088c00f80b08edb21f442485b882d71db40b54d338d7e1c1a698c71b0de134a627e87c49a370dcc67ec5870b7133be343911499db067485e4cb186e6420263cc411086523a62c788e892431644124864c9233199c042828c92270e0c1c98028905f05bc41784b684f3196c10082c504f1243e27d908491fb01a40338fd091ef36346cc863b1b4523ce35e87190da90fc638c85010dad099e6d58c8304ca36d2036c8d904ce0fc438d806d11df1aec28386d680db01b449348e98c42171a45ec58b1c4522d61898708916703e445a43f180da0fc449348af8caa1bc21fbc06900ca14a21f8c6bb0e32099c36b850104ce1c6436a86d700d2))) (q (q (ReplayFast.packedGroup 6 0xb749994ced858a0cd237acb47090e2c3a0fad3030cc607d40a58ced0dfa0c2c18686a30d420b7c033852b0dea02041cc904902fd3716052930499db198c67691c483eb4c0c3318ffd0d5239ac1c3838d073237147289229265e4ccc900802303ea4694317522980c601a404e80a9220537166e29215a6061c5417a5201a65e4ccc18486f724513716735838707324cb49818ffd071a2af4285932f2666008c91486f72402341c99a8dc495a3019405280a701524092562c06526752af655e8ad1242a2b12914c023093e4c5a56ed32f06112af655e922915b94cfe2978b04957b2bc458784e715794cf6032801f25ad46260688eb09cd7198c7fe8e6a95bb2b7426f8b309cd746247355201a15204540558e8c9cd74c0c33192651cd6018c040869d0dee48041844e6b8cc64994735806301024c5c9994ac595f6138c5625201a40209449994e6b8d3e1a8c24f85cd028e39aa8c4c0270036164c8c44ffd872a3ff2991c45708b24a5a7fed3231ffa4b7299dc30b061a019c997533980ca019c186533788be393a99ac31305d60c2473f8d9ca6674cbc0149331828e4b5a997c2dd05be00a2996c06500c605fa995c1c7265303040c0531f861a0c2c033869d263d4c9e192834ca64b1b7c36e8b52a083221c8205265a4ca10ca7fec663092e4c3c7fe84171cfa10cc06384809ffb041c264869f0cc6171c7fe9074a647125496e53218552096a98fc715064a3a3418690ed856a1c2237ac14b2606103437a90eca63b1bb438446478612191c352531b81fa3b2c0db53198e2a0c943854ffd81463ff298bc6a905ba165435250658a7e419470453158dba4baa989cb510cb228da988cb750cb2293a987c10709fe1322986c1cd069d4c2e08392b6a603120c98044bb8d3612ec369530989061302983c5ff0bf611741dd5305815606ac74648e98cc623a2981c6a91f154c0678784c6a5ff4a042e652fd83d6083297dc1370a394b9628092e4a53b4a740584c5190da21cc74587a505ce09dc0358c50a5f3081436f8e2ca5ef07fc17152b38dbe4aca97ac86125e71f6419d52f1836241c40b751a58d7e4692977c26d05d14a5e3889296a2272dac3098ae8a133426438a9112a5db2dac32d8a4aa5d71ac481a4f159c22196c78a52e99cb21a0c44f50eda1da00a2973c041010d180630086c8a5cb041c2645071a0e21dc284fcc95213d05a629b8168a5c725dc32d8932a5c3122428c52d3840a4b4a4c7c2050406263a96fc8a914714b7608384c6a5b70814101899892df25bc5a3853312e925be297853712dd4b660ba84c6a5af0c3c18582b304b53c760d88f1c9bd70f641eb83d11bd54b563508308a5a721b4968ce8b10960b9c96385bea59f386c36152cd941e139c51452cb89ce2ca2964c1ff13b124c632b865912614abe32b92aea58f0dbc07984c6a58b328417452c38096011c2635201a402096a960ca1b0a5e287295fc48914314aae10292aaa4e714bc939472d8e5a1b12865c657219633f294cc2bf25314af62448afa9a37196c430431b863633f2427c3731a360c6e18d884ea57712145934987840a080c4c34e5b9cb633f295cc83b0fe94ade0e48180a403165490045a78b4e388a95ac5310a6a2d0a959c4871949415e4379056a563008c12d52af8cb22802956c6910d2617e2955c1ff1389444e19291ba8973444c25c485790ae1fd2944d28921914aa600c8f18a54f053419685270d361c2a911c4df090a488a923c6b70e55417e2e785c90732417a754c3131d51470e9238b0699db10240a591c30a4e1a7c3518e6b06161734210817d253a33b290cc1f924314a96889909ca22b121488a52a3840a4a865de8e10989f0814627529f8d8e21f44248eab219212c4174529d80f6071c0be529b80d605ba94cc1ad06754a5e35d8706a4f71abc93d510186d644028b4d1690dd14a5627084eb16514a4e22c80b0a52313ac947c0f925094a362728954a51706c44475289a2d22142943c4eb250b33bc44f528385ca3ab4361528183f20b8a93fc49d029e149a93ec4e112c549ee30386c4a4f31eec3de88190dd21a2c25b527781f20b92922d24516b946ee8dd870aa4eb195c43052738912388a938c4e112c149be18481a302a549b636e85870cae396c2dd526b889a1202934c0a3082d499e5a184e51645499620b844d086939d62b28e750d85498e0128416a0ab0e5c82a506389b6418a800d0010af9498618a91f0a4bf1c448ec5153a2a6173a92ec6b1238d496e011802504be02bc20b5231815602b491850659062419292cc0cd00ad495e09b82fea4ab13ac82886c8a4a71214432525186260bb2927c38d229d493623d80b0a4971a9c38b86f0a4930afc19d4f379e6e1b1a923c4e515e540be32b902ea48b137459b5243837602c2920c36f0c0a33f291fc36d082d414643e88850f8e2114828523d8e2634ca91dc7150e0d487e36e858b0d5e21bc90f5239890a2c9291bc6e11cb148d640c884ea4671afc30141f583ea079c2e4523184be009c20b522f89c213b4566522d89c213b4567522b89d648a62768adaa44f3d1c17248e9871a23a2912c1a101ce054a911cd2b096948860688480a1330c9484c521f90fa1b1290ec1b102dd477e8ef84b4a2df187c8b7521b92fe03e458c52199d160ba290bc7b305c5485627284ef15711806300887ca427) (ReplayFast.packedGroup 6 0x1b744868a310d724b449398a38a5a349044689365145524369208a2b0b0e195c36e891f05be0b74351820525a221b42979309121a4154014838525b94c2648f86a314564be60a5852b020e4226263842102fd247e48f908916c544ee89d85baa347122436e905709ce4dec50750898b0e1b745159089123e4eba89ec59923452ad63598ab4965b0dbc9844a2d870a131a48fd2f9123e2cb4272913d0a5e1b7c46f8a2ca5f3247c596913d0a5e4be427784e525d6471a97cc65725f14bae9bd8a0a965b4c5489e891f03ea14bc36f8b2d145a4bb49755315a27a247c32b852f26854ad69d18f34a53f02f475352678b0e415a8e3c4e509d62862831c2050d660b8c3dc87bd109a221c2df90630d8d44f6515891f21124c4c513ca270dca28dc3598205020e471c2c3913d0906131c1b79253a27643228e3c6b324ce313a513c6b324a64e248e38a26a4a72cb493390eb8dba236a628c2052755247e48f924121d604dc62850eb8a5e1b7c2868f1524a64ad487552539e2a1a342c39253167943ae29786df21d53146920891f0a5e1b7c78a830f047231442c3929f256b08149b48a3098a33c546288a4ca53f14bc36f924121d73c5471650319d1622a248fc91f029640c248fca2b2482247c5aa50898296247e18586ab092a247c38190ea96ff195c5bf5031a4822d5278ac65b0cae2932515c6f514563c2e0fa8b5a94573c2c37a81f5162614d478a8a430dba40c45154f159e1607d437a8b1309d614d478a5031a5da411a78acb6b0dba19648624f0b8dea07d46d4d24116dd2d0e05f846a965b196c8444b0b8fc21cd2230c67d08c12bf605f829b1df12ad639588591b5221ec17185b50d851bd657e8ab5263e052c8188b430dea1acc5858b2d163e195c2c385311e152c2e55a9031263e052c57e86f509c212145a190570b0e28f495a8f148deb2d0c92081f516ca2cc437a8b4725da4eda57ecab5263e052c8188b4324822c2c5878a1d15e22bf42c386b309124ec2818cab5263e052c9a08535253e13ac8189315145a2c8c32d93438dbe431298ac6dd0cae431282bc6b320ad40c62758535263e052c09b86b120624c5432d865714694c5698a8a352113081484452af888a100a94fd3410a6a2ad498f814b026e49040fa932525da4a7c46d8a30a53f14d42429253a64a3d542c3937f16a52ad655a8b0d24a64d0c36e8657253e4aba9a1ca3d165a081427092a0a53f1b9435985870956081451484e1090a415a255d29f095612b494452af90da411c74588a91451494e9208b66956b07d49768ab5268214d492984eb255e42241029389208e28ba957c4eb0a6a052c94290411c3603cc3ef86a302f605fc29581ad010210349cb8336a4a749045ba9241268214d436e858710da3a2c171820524a628c255ac1f5156a196c9578a04956b4d0455a84eb0a6a4d0a55ad3410a6a490454c8ab5090a1b7432b93b78b0e3d529bcc65b0cae28829a0d241163a07d49769379269a4d029bcc14b1c361a8c774c52b00d23ba270dc14b26f12dfe3618e1b16fd4ed69a887b2a61b4c3405853afa75e28fa650cca1201948d691a90c8a72b11442aa5365829612549bc852b20aa4e52920d24103ea2d6c920936516c54ec6102913ca6cb49049b293b0a663008c99853b1a76228fa9d9cb450a622c329d8c5870dba4ebe5a28b2f275b081424493ab8d7244f27a3c6b91e8d4ea604081809dd3052c2068ee9265d4e9e29788daa74b22a451b48658d722192929c6b924a54e8e09b817aa5db4bb432c8657148931461028c50a74314d4960539f8b0e388a31fc5870c7d4e762978b4aa737080c9c250eba1d64b5a9ccc5351445396e36e8e5aa72f0c4c5625395881a4cba9a6c53526994e4e29a852f15fd4e4682a8385265d490638886a70de219540fa9365270649045228b4b0a5e1ba43de82e303fe2782920d241271f08149c6c203132d49069c18e2d0a6a14bc5818b51227649029b2c7110d4e1bc40a5937726f21a8c9b2852b20c20c3403484230aa60cac0be81c701614e2e980886ea7131b7c36e8a34a70f08149c2d13b16fd4e0e36f86dd16a14e0636f86dd16914d9616e830126c929062c58a40a21f21cc2c3910ea6ff389479a45dd843a17729bec7111d32117c8ec537b87164c3a9bcd377267a0c3c18582b3065a4a729bbc551081214a29bac4570aa94dce22c9101082d4936239924ca6e307fc4ef4ca185c618146504c9f8296327a920c50125ca4904806536f8a0240329b6c205146d4dae46d8a12a6d312247aa5367a5ae0c3c0118027093e07ca9b2ce99056a096a9b1c2b922354d862e3804b04194d7e284935d8c4a403242fc58f10bd4d6e05782b506394d6622f8554863b1c5418e53578d7e1c229aac66906263a629a9c74f0fdd4d4674a851a9d433a848c94e4d8a120bcc726534f89d213745675349a5ee28520fad34903e90116022817ea69b14bc581534b8046009c24f53498e224c0a9a3c71926054d067099340a63f0c9498f53458d621cbc7385343a4022aca9a0d20116314cd62c785caa08f1ac482353058a7a1c2a900c6dd21894176359905d232511fe243847e96871b7c36e8b42a113422482051e7870e17328d2cb190cb2288a824c6630102479a7fec663003602041cc92649cd70b741844e518d660bb25a3c5350a622d1a562c30b158a)) (q (ReplayFast.packedGroup 6 0xd0e18493030686246250bcfdb0e112826157870891b7081496246438862408c2038e5484a305c4976864304a1234630a89968c87136c0fa871311a21aac37881070396190c26448d183ea1c4c26d81cb0b7e15f450b8a090a961b7446888db2346184c9c34a09941213b42708a0a941328642738a08942f48bc56084e715ed248e53c84e7150d234646884ed09c22b1a468caef09ce2aea3e2c41b0de11bd684887c484a305c426d81f512462c9c4688a1704a21bd435184c0942f1c4c5128a3109be285a491d2ed02e22c9c5ba81f509b6248c6e28479163a1c4c62786a30d2e41843788a39040a10a48448531039615f40be81810a7a04dc079920b0a35313e0fa84db12461b746e2847908ea11f458e8713267a386c6d48c4f122228e409b8e89211214c429e90629b8b07d4439c71309b621ca627c30b217a0c3a491c2510d46130c26080f306de1bd49398922964f07d4389817109b64034785909b21fa3714593862b065619fc74c4b53a2c20b8a3e2c38b08f21f14264849716a61bb421a842d02ee313a128d33d03ea36a4128832b164d313e72a857a96a716042bc81771caa10ba525c205149509de11c827695ab052c2954ac58d361302321c4250b0109de200864282e32b540fa82770d561c4c3788b5304a21a8c26184c120aa0e142128ac502e21602128c1f50e264cf46d48309164e094415a87090d36130482a838526652d4e13b8ad516a61a8c8254b53865a0cac0fa933d164f1c4c4888afb8af216042a681be95ab09dc27d81f49523161c31e46098c122dca48fc6130c2a26f2447c487247112ae18991b884ef09dc255891f25da223c98a92d30a622a4248fc91f04ee2b5432b86dd254628dc29890c495ab223c255491f923e09da548d2a3144112ae70d92ed04ee1acc9c1891f15aa12ac5488b5095ab28dc548c531206912ae9c18205095640d248fc6b3189e288a2d0c487090a2a4213bc27715aa1a8c2d0488f8d46052c77445a19e2a07d48309325111e16845268b5311b714c446d45a1911e4c942c385a12112247a2d0cb27090a1682447d32515f6289458d8b050912223a56ad0eb03ea492c32a86a320c23c2c58c8b510dbe14c42438ad4a1d743b40fa924b0caa1a8c8308f0b21f643ac24385310b0e1b74959886d06e6219450550eb8a6243aa87dca370b0e08142838ca0a0c3152c83050eda1da288c58185870dba43ea8d1c5870dba4eb455c50fba75a2be2876c1f524961a8c0a5852b084643ea864d23523252b56652837326d528e651c8ad5040a0dcc9294dc582863712831d35111193d1e30b89d49e17072c1b64a2b8d7a1c5c28186230da50db638b8503115509de13b836d145614c458e4a2b9c362d521b6ce1b03ea4cc499e86a70d764d9c51581f50e261a9c35d906306560db43524da9865a050c185491f96ea293c59f888f9152161c7a345a19e8e4b7a1b6c1430d4e386c99e81f506da2444876888f0b4200641ce8da8911f1c4c28188738396160213bce1b03ea1c4c99e82770d763c2c844887303a24c7c192834d069e050c18482a9122240dc2c0854d016201ec095818090e7386c35d93251e2a1ab4439939f149921ce70d86bb264a3c544468e951e1607d4389933d040a223c09b81430a36147429e840110e60dbc48f8e8986560c2415a870c90e721cc4268ca521922c6a447ce1b0d764c9478a81f50e264cf4185831306560cb4381888e84ef07d438991a323f63c5413b8a2525660dcc50bca17039616fe23c8f7684ef1b7c78a888d1d2a21cc3d2884d2112386c0fa871326624cf41028277026e050c28d851d0a7a1004385832b0b7e1bbc488857f02e610c22dfc14314561a942c185bf06de247a13bce1b03ea1c4c99e830b061e3a249b3832b065a08e485e86ef122209dc2a6806b0e0e116421851fb83ea1a9c976933d2662386c9b38a2b0d4a160c0a1871320c60cac91f924106da43b42d0801923f5490624392bea3f704dc36f8713111a3a5428d851d0a7a10048fd839d123d48fe36f820510e621342dd86050a0e40328d1ce1b26262d4436e86e90f7a4e92876c1f5028624442cd9333010243b42a681bf247e0604024891ea1db1c4c383857f0cfa06fa844c4872579223e4478911035a15fa447c88f156d0db61b1836d123d418e32387089e171aec5aa4da9923e4c8c20b4a2b82861c4c34d849f06c60dac48f8a27865643b4184491f8e262444217817300f640442bf491188fa11d4058490d9652139c48646f58d464e420fac6f503ea3c2a486d37b15ad07d637a924103ea24345b6891109ca2cca488c1f524821bd44868b6d14864dc4950490d83ea4bb4488890d0dba1bd49ce925d16692446515849525f124360fa8da90deb490448f86a305ba0b7c486906316ca28f410282e30f7a221c37a86b312224a8436284db0c26130c2608a2715b1418e98490891456161c32b890d123e1a8c8318a33234628a2844d24116ce243648f86a31456243426d904a921b28ac486891f25124224975852f262b4a8c51a52eb923e28ac944908903ea4bb4969d0410f7a0b8c102938921894226351814b0a564224968c0f318a94a264869241149a3c549849325274e2d4a939c2052511289e0858381005124365159309121a161c32b86dd123e1a8c513852f25a64d0c27284ef25d5243692085870cae) (q (ReplayFast.packedGroup 6 0x51666d08d0905d6371a785cf131e154d9e192937d24be3a6438a936725e5515e2cb86730c99515629c8e58a73f1b749cf5453a7fe180aa28c325069522d633488b48d0b0814342544f84960c3aa26c6730bf1512e09d8866a893080c342485f8e223a6442f9296a88f0e54260536588be4d928e2c4112389511622f84572031490e0d29242a8871afc33985faa8831aac378531b81ae061c98d543986ae1014892837893e727cc1018984a0bb13ac82e4e8f9cde12147474d1f8cc2093c18683090d4203b48be865098a750e468f8c528f0b09b405b8784a87f198c2e7543d81c20394293543b80ce0ad49b8543982ca314a626c16502b63132a1bc4d121e150d60c480bd0e9550ce340845f0e1550c615a825ea85f113c1e047339c160c543994d239a4635f46da822b1b41348e6918231045a363a691cd77045e35c2675c71526c21c2a65ec53910c1319e2eb85db19d5315e62b816102b6319a62bcc5702ca348a654cca9186932e67d48cb78036015a656cc3b195a057465e4ca7994e057465b4ca999720574654478d88921e32631cc33185230d422481df0f1b0d541e4878c98a7318c0ad8c52a85b009408a542b879212bc4a34d1f82c2347aa12d429284a27aaa14d42913c2181c4f254298c1e18545b45427807a4bf2a12cb6f0c162dcaa11c61716dd1e0e017826d0f0645c2a10c0dd0225507e06e813e8cef19dc129864c84b307cc12c541d83460c147ff4ead89ce1ac430c86c31d5a4bdaa0dc1ed0bd2088a2a2c54501aa50662868152a82f1b043184425884a1bc2a0ac2a3108d504e26884f087bb0f74792541186b611041d8540f8e5221aaa06c4fb0b013b1614d8ec50599502e0b2897c858f017c14a8263058d502671a8580a80f1fac39f420d807a084c10686650b8d501606683fb09023c142268432a8071c5c2c04fa5817a3e92a00c58f0c3e17229ffc1ed0562088277bc0cb1ded4ff622a836507853de60698f78a7f740ac1d893f9801a00442484f7f879a3dfa95cd2b90cd94f1632e93c4a7ef112c33853f5809a013c17853f3882214aa9f8c54b0a4d44ee15c82268d0b3bf4342913aa7df03e429c9284a7db10e42354215809608529f5c6ed22dd4fa607984c29073151409f876510714f9e32f8e44a75b161c426885d275a16ea9f2c04b23713a5e74b851aa7c7176c2ea8dd0a7c3095412381f49dbb066403280d11db94f7e1ab80370e494f763fb80129d6b3ad411253db832a133c8b053d9888e44b29ebc43b09a244b29eac0c90b014f4e220835b075d4f4606c8185027d4f3e073917ca79b0d541e493cb895e0dda9e2c5910c9917862f093c505e14f269dd87d8a78f14244444d2b9a564272982c31326094f16269872aa787165c82153c182964efe351830aa50f14d494353bd8892077c3c653bb8f920bf284cd0990a494ee627f9084a76f121426c532789fe4c9a9d8c6e10e554ebe18a82eca75b18fc0fc823905154eae33291730b994e9e821824f25a9410e3309042a64f0e448474e898bee3a228bfc02d22fd0b3614d82cca5e71c5499352ef810a403a548c657152118fe32b863ea06f1c6c81b51ef8cce47ba67ec65719f941d633190749f7f06ac7df5171816e45c263cc65f18f1426e38b909aa03b02d480e51d98e224762962c66525893a8e0c28ea2a1171c6c845409b809a026a8acc04d22b1217e35e885e8f1b176c3c69128a1e3061c8b0426fa5de1b8c13790f125e54bbe430886d0fb23a2c977833aa74b0b4416780b0a6a31c4c9a8539d8b320eea8ecc6bb0e0e0aec8ec53978d7e19fc3845015a02a1c329c8cf05051123be38988eea6ff153c2bf537181a23c22757d0711d5d4dae27d84c2839f073c3625369881214929b3c34b26cb0abc870536186520c9c05853518a9615fa9a1c1b10a6e15928eec07923b94d063268e1f0c054cf691a82d6a667018c0348432a6630194034852aa62b1a6c34e80f0a627164c1c485c6a613027c0e3924aa5f307440c05023a65e408a975c49509323ada96fc31521a94b4e083932ca047383c8118028a58b165410485c8a57f03940bf52bd8052051c99d52bb820e072c27d857d02f244742614a7b847e09d2491c92309c213b453d52b3872a10d2676c1ff19d94a261318334a0cb14bc83252738712125c263525d80ca019c187524b9d6e05f28dcc0692371490e0d5830aa4830c5417e523f93f214d44ff52398a6a15a251cc149147148d615482af0c993ba62c885c91dd248be02585c6a34300c48d041e98d4207a49b051fb83463ada813c023204d46e61af8028a347270c10e8b088013044c0048846a2c3035c08950fd8566097a87dc63b048543b627d84c8a1a70c4c86a508989aa35aa676d0d319d92c1684492bb160943ae0a28526a0473714081811b828e03c408d817a9fb707fc78ac2c504e53c2e0ff823281d703ac3524ee98b22194479d85c89d130ae41114e1b85ea37626e2ce0f0052040c2614c4f830205fc0dd8eb696c302142184b2781c603943524af7838e490a563c9bd15ce183c5764ac181c205f255dc9dd043a2d8253cc1bf016201e480d4a39893a149a50cc0ff02f50c8e19185910cc2093c32880690c9a02148f78919081e0a3c157820905b2033c014814702f90d0e38086a48647093c2c886610ca20d0c03491ef081e4cba190c3210645) (ReplayFast.packedGroup 6 0x18cc31d8c371f3f14847324e8188b606ac85e80c9184a061c8548c20892306540c58c210232309212ec5d5045e0a5c248805f00ba002c6158c231f3e087c18282b304c21e3c12e87d50c6619b2248c297009e12443a48ef903ba078c41d8261185619b416d8e810c660c0496b54b39c2627aa805cc39087239fe72b8c36968706b40c3818518421fd661182cd83024f3a165c00d053602fc21d80511d4d084614d80bf087601441e794b304220b341178231185e30a4613812d1d8630946188189059642b40068ea6859752cc10882cd0462309c617812d184a08bc6148ec31862062405f829b0596098421d80510fea1fc441d87452016017c3198e7f18550846108822f046230bc6148c27025a3b0c6128333186108462e983cf087608441d887f1168508461e7843b04222d0e4038b4284230d546198011053602fca5982c904c2174c1e7843b0f12215410f861d1852168c01f8211184e098c6158e7f0c66402c3fd8803168552ce1e7843b0f6220345a154b1a152308aa57c11d185d52b62ed835508920eda839d07305f92f0e36e8bc2994715842ac8d4498a7314c6514bc38dbe1b845314b93978e2e4c5e194a5170152ae22b842ca9530d548564e8988ba3a242fb80270785529e21d8f7e877b006c1de54a589a2238aa51c041021951ce9f6863b239320143fe8404980f012408649dd8d4e47224e7c6a90d4e273ca3984e116ba080c4ee49cf8d521a9c35584dd09ca272a4e2c9c513c613844e74ba189a213345d04b9b899e238a5c5cb9b180a2e2c60388e2a94311741e14acb89c22b2aa4fcf2708d5527635382f517e1461629b9184a9373b648ac9499801e0ebaa4bc5070da5525618781a30611070e0e1857ca9271a941808650a0b3121c82c8518a91b16d455f4f4f930e26ba09ec0dd0e6a1cec3b1877d1e9e04f2a42c0cb174f00fc02b491d87aa37ea10ac39d004e085247cc019004e0e72475d485174e23ac47494851186183c48e48eb91c25234a4248e791ce138427588f891cf239c27288eaa923121427084b4a91f01a4033806506221a8c295545581f25152749c663291d32b67088e931c15317662e8cac91fb195447e8c64a91f0e54999548d8c32230aa45c60529131424806528b8cc223f2657c69d0d4217e264ec5372515310e6218c9c98bf317c68c8161195d32a63319229071a4cca62ccc59195142fe29b90be814f029c0529488a90b5214493548980da0cbaa42c6052909521e61385b51865521680681331ce5520e3fe8402a90305740db547f897e0e72a3ec7f10761513635f85972899417e331905e85cf08d4173547b89fa4252170c027004a0b82a3cc6630b8d514e2c79452a2e70e548b99074a737195c9cd493d951214dc49e52cfa59e33f2a3bc6e728931854a2454758a6e14d44ac54658392041c7885463a8c6092c56e54638052053c99d54378812152429253dd8cce0b3c9d28911081210c2964c06700d23eea8f6c665073647b27d5c595041241d207ac0f505c93e8613e8eea9807102c3254bfd8d2e1bbc033806324ba0a340364bc588b214924b0c697003e019c00a806324ba347403648e392c2238c3538b3e91c7238c2759464977714847274bb59eb217ea5d9c1df05c5272e58a820313952ec622b845f0c952eb63598efc96fb012c7d5839c9477263c9648a3a90cf080c43349618d562be2471d46309b61bac47184af16fa2eb45f88c01023a38d45d18581182643c40c385611db61dec7d2815912c12eb6a3188e3095e2df45c883f507f62f8c5fe811d17322e7687881871db603e43bd8fa497231aa4353863096fb136c37586a70d562eec5d883f51c6a160455e48e391c61aa435589c104062bca471cb7d28c62e444718bc9178204745c980d721e21d643b0874f105a2e747828b7b005a059407e4b9d878a0fec27885611789238ea318af1078a238c5f8811d174643c43ac87610fca20b42788561182638d41f38c01279a3022471caf10d5200f410981e703ba083c771947511c52bc6354803d0426079c10786ef1e0a3e4414648e3878a0fd4471811d17c62fa45f28561087613c489688e58fda2092471c6ab11c62394578856117fa300c5ce803506aa035c7d0943697231aa435386ab175e2eec5d5811d041e3b8c01e8b91176a084c02680d703ba079c5d6805f28ea2ecc55e83f5176200d49eb835527b951d637783ed1ee63c141464b7da8c6136c37585570b022df4a3a8bbb1dc62eaaa3ac0cd28ee145c782805717822dec015811d016a059498d8b9296fb136c37585810aae518c35486a7006651d4a3b8f050c622fc45be811d016a059498d8ba2a8ef518c1e283fb09e22fc4412811d0eae43c45d154758d521a9c5dd83fb0c6151ce35486ab160e080c4e1530da74a4c32342c65b0d0951c60e8857ca8df0a5c10f4c118e6e45725dcc4db177230445da546d8fda1f8a608c55b0ac2304280fc0b9203e4f4aa35c19322c1396e32b8e5a839f1acc0e74ae5962a2b945ae546989da51a256bcad715ca2afaa34c4ef160d224e01f8892a65b2c4c3038b16916703cc35386ab265a22cc47a54678302260aa32cb2f039603e44b2546393a21a9c59f86a928c3185459a53cd806a4f324b0c6ab12c203e45784c0789a2133c6034ec5817e3b12a2fc23f05fd5176330945b8b2e19322eec6b70bb9))))) (q (q (q (ReplayFast.packedGroup 6 0x43c61f88eb016230d47ac82af1852319c2fe81ed1375262606684511fd230d4a5c8c25021e3b8c6138989185a400ca6b8c3301623d641aa83c9055e30a462093bd1fef52bc7fb8c20931338d477180cd08a23fa461a810f18660d541e49181186e01a40588c2f283652e461280bb057e309c08e8c21030e1344a62844918820ae415a8c2918560a241158988a98b45641d751819fd230d461983c9283652e461280bb00c21104617811d1842061c268949a9313098c4c450b786ca0d742174fe99f660d941ae842f1f66033465b4fe7821e0a4c14d8f7ba9aa30b20f6c22d045e309c7c88c2c821f043c1e281ed1872027c617813318762e9c1e98c3283370fac72b410f821e30a40f68c39033610f461e81ab186206a44cec2eb1841066e0f68c390306066c612899d1862069c0d181ab184242dc61e94b51876133c0898f7b0ec126760f68c391eea3f9c0cd8c25021e30a4027818305461d1c3be899d184206a461e855d0372027c055833106660b646164fe7821e3f9c6144fe587d630ea7bdc80d10e1066e0878c29033606747f24f75817a52ea0f8c3c71f9d07b60878c29013e07c461f8f75045a30bc6138517023a0f9c7bd8c21186a1fcc2f581ec9eeb3fa43b094af184207b461a83e71ee907b60878c2903da536a7f4c7f71eea3dee0f88c3f021e30a41e283f907ce0fbc61d8c351866175c1d984cd09a23dec61e4f75813e015c00d80170a2e07c461f8e35290e029482f89e083e352e4612810f18522ddc7ba8c2d052e02ec0f84f7587f602b404f80ab05ae3fb43c0c75b090107c61fd810f18523dd461e81f10f023f9e02e8c230342068c7f2d4db18413dd67ba8f7b835230827bac1ab1862267608782eb185107c622381f118691e060878c29009e060c3a385eb295e30843c08c3d0356536a3c0c10f18521e0485b81a329b51e060c18113099e52da2e5c133187507c62258443188230dc1b2912283df07cc12f41ed8306069c0d181ab184242dc8c08c3c821f043c9ff80ab044207bc0568207186a07b46108c2f026630ec26889d083db30ac0d381a10352047c6188c23062230f461d82f9099a2672087d4d127fe30ac02f80ab0442009c00c8227009a027ca5c8057184a0f140f685f7298a0f9c0878c41187630e461882a1087e02f42b08fe5286907b6055822103ca309c11381ed0bd230fc1188c2d015608849ff81e51eea3dea0f6cc350156088400c809f00ae4ffc615805f03e2089c0c18c4108920a840f686bf0bf107b61e294b9184a0ff41fd8c3b1872134405e949a821f17dc0f681e5056e166c013801f003252e402b810f186a17b4a6283b907c630fc7f485cb290e04d43c08fe72991043e00c8057078a07b46158c410542008c2e8844929e20ed408794ed1841043ea5c8c25056e043c0c39159017602f46168c3907f23fb419e8134a9e3008ca768c2109a252daa77c1ed1856009c00f82a1188253bc7e98c3d09aa30d42fb94a0a9df0a540658c2ca9db069c08a54eb88ae30f2a74c43906ae1012a73c03706aa10ec02888070fe24f5c89683b1184213342e88c3d045206a4615805f03c21c8c06a81148c3b30cc1aa861c9c670f9c65b8e32a1d30d5c8ce42b18ba20ac461582ab185a0ae4620804d052643a441d866ea9cb0ac4615805f055630b415c8c41009a0a4c05f843f0e961f5433754e3856e0b2c61454e185560ab4a6d8c2881d7098c16440e9822a03a407554df89aa3932a6ec43f18713fde0668517184e08ac6178c2d1fee536e1758c30a9b338c461c4009900e200c76d8008a9af0054034809d11d630dc61f805707f630e41f68f451869535606580b0a9a7062414c8846a99f017c14f87449ec30a5c14e8c2d1ec230aaa58cff91c613dfe1b28e309e8b3d14a678c2c9e8b52c406594b7017a014421c80610ac23dfc4018809108e1df41498f450371533ea5894cea9a352bc61054cfa83601440308439017a211c40194b5017a529c61d541b85260a5414b829b185630a4a0d8c40a99b0f34a5b4f79823e30ea7bac667051d393608a8c208f0300640f681e50512032c02b8c2b004e53147ba8f79187630e4617812d023a30946108561009a061c3c08c25017a30fc1988e4d03721ddc19e8c25017a017c618829f284a17dc423843f18811e060f681e51dee0a22103c01f03ca309ca6581ed0032015c1f68c3f03e20f8c2e5948729923d64619803707ce009ca628c2b03ba533413082070f021e5ca67819d033230c41208c22a99f30e461d8c250ac227642a7857aa99b07940f68019184e532c02b83ed187e07c41f185cb290e3deca64cc2b184e30b414482632991532e0f881ed185607e405180cb185a0a2413194c707da0f8c61f85cb290e53261188990a98f009c1dd54c587d6530e1dd80a300ad530605f846e90af1744112461d8ba630cca4383cb215a215c30e52a9a552015a760cec1184d52fe1f18ba6a2c7017c8b154b1830e0614a588c2090c7033443183c50a2d52f605d94bb984a52e60968c2e90c70a9422485db168652e4431866e968708bc1158c3f184e0b2c7718c388597176c22480bf185e04cc0968c3b184a529c1e688070fe20ec41da835b0596133461b8b43187952e62ed84490fe21e241d88011225152de61d94b5826630ba96bc0bb03160972740ce8118563b943c787d50cda) (ReplayFast.packedGroup 6 0x3094a6b861d200630cc04c8c39297230941f68c351fde3d1461e8f3d186d18768018c33295e30840998c3b0c3a13442678c350f1b3fa461e461d813230e461d83d3297230942b0843f1eea52bc6108187159215ec7f48c351e8a0d54a628c3708ae3f9a04cc0990f1a30b204cc09907f6033465c4099a83652f4302809918820feca578c212972309430e8c3d0896061c61a8e4909aa006401f9159186652b41aa8c2910ae0eda3a4c4591d911d06612818b030a1fd461e4671a97230942b08f788923061c26894c4859710ec1e38ec6856352e4612843b08be30f4a66855d298103c661a8c29052e01447ba8437003a043c1658c4108b2117c61b8c3d00c20d6ca6684910e8a1fc4a6f83ae81ab16442e64099819a30fc6178099185a0354724813307f638ec00d8c3b023a30cc8918c21186a0f2426889b681ab114c08780d5137630a206ac2b90bd2353a04cc78d187d02560698c66803b2ddc0128f7b186a026461180ed01de007421b8449088e11046208c3d186e148420b864505490076a5d8741003a31043a48f63187a402c33894af1842025406a81871db100767b18c3d0e82402c33894af1842025406a801d021e03c461682b1184a061ca6a8457186e018476c42b18e8203c461694af18420ac48158c2881e33dec61a82b11852176c7b18c3d0e82402c33894af184202545a18f6101e11d0633882b118523dec61a94af18421d0462085db05d630c415682b3185a30ac5a194e31dca30e43c787f71c0652b44c44741856220f2338d4af184230bc7bd8c3509a2172a158c7410ce20aac61694bd295e308415b8c3103260ac25ddc4571775402e00e810f01663dd4058845118713d8e8058c291ec630b4a5e94af18420654011822505620882805d4af18420bac618900b185a44147848c2ea20b52bc61082ad29b540ae1758c31185e0cf479447498132308c012802300be01846158749186d402ea578c21032a3dec61a84d5012a0354a5e902b18823b64011805f00c230ac61b900b21131924a18502ba97a52bc61081951ef630d426a80950bb62d0c078500b8132308ca578c21060a536a3a4c4590c92097c0a7841681e340ac9fc83b681333dec61a94af1842025402e8099185a52f40788c3d088e4222078c0f118621d243828c4081e303c4614899da95e267204cc749188203c461494af184201747bd8c35012a007408782af0132402c05880d3187210ec8448c3d05d643ee3828c30a0171d2462094af1842063402e8f7b186a013404a843708b2117c229874b186e30f461c87f706b61354a6683ae907b30a4a578c210576536a3a4c0f1185252bc610818d00ba3dec61a8449107a1d24a5794e118411d267bd8c35089203c461494af1842063402e8749107b20f46164749a95e30840788c29185e0bac7848c3081e303c4338c02304491796228856b0aa903c60118ed70ba230c40788c3f0bca17a47bd8c3518821124a578c21031a0174026809501aa00940118f63185a52f411093ff1e721d240578c2b0eca20ec17c81410a1a42e420b8c370c7619c2078d4af1ef604dc30280f105721d02078d315195e17e434f80f09ef73dec2e894af1842008ca5c8c25030e402c61882eb185243ec11083e729ca30e2805d0fb295e3084a5c8c25030e402c7bd801d021e0ee41f383ed00aa30e461f80b11eea0aec15682b7188230b412e8c28a1f7009400b94c2a1eb028c1dd500ba1ea402c61850f5812e3dec2e894af1842009401182eb18520884a7294d8a01710dc012801d021e3f9405882bb188238c4a6e4fe580aa03348054f7b804a0f0ca578c21012a035421b845b08aa113c61e8c37187206540308f751db252bc610845b187a00942678fe5077d3d860c394ba907b52f42ed912f184e0b2c4318c388ed73dfc61b4547821e08bc7bd42a58dfe1a9204cc01d021e02cc7ba80b108a630e204ac29300460884149801d021e30a414b8c2d29aa30a41528c4108b230dc22f8c3d1ec230e414e8c2b054630c404c809505260354011867904be0bdc1828c230a2a44243b5883d0a8e1574a5d4f61854a310408784531ec135ae21f8c371ad618ec1ab91c89fef062c7a14fef986a0f147f785d10ba6176c61f8c2907fa43d461d8c2729ce21c27f7cc3506aa10ec1e283b10fe2201c4384f3d986630d41aa843b00a201a41e28f75021e115c79e8c412972309406594d51eb23d741568c29185630c42ed818928fa533a79ec10f08ae3b2615794d488e30f142b08f7508e135ae7ba8c37087211a238fc45d021e0abca6a801511d63dcc61f4545899e013c030818b087a15847ba810f052e1c7c3a58d6b1db2056441e854518451e1e14b80bb03be087c3c38ec90fca3cf461e843d220a018473f4f3d88ba3ef48de83bb0bce30cc1a9919d187d3c260658f3c8f1b52e461283fb01a6043ca6b8c671882015c00d900318663b8c6138f091852077c3c68fa918691e3630e8c3d1fee1e348948c3b0f1e047c3fb8c2109aa52b2784c0d307f64aa2633c2af1e1126ee115822f184e3b8c61f49899866106461b478b854243ea30ed4b7019a11447f48c35297230940878989187e23ac1e880b1137630b405d861d0e0a0ae415a8c31185230ac0c4833303da175c772878b0efa3fbc0dc461d985a30fc0668c35188238d428b8c27046218724ddc451019a)) (q (ReplayFast.packedGroup 6 0xec416583b510d600341ad8c331862211c61b803f29de46e210fc1ed01d631040668c39019630b405985d1012230d40048c3f297230942ae8c3d043e0a6487d421f830e0f3c21d8051043e1fb4423800d0761087e1e7843b1d4908460488c35001230fc0668c39079e10ec0658c2d0166028c05081ed0ba223aca5c8c250a8e0a5c10f809883db024461a8009187e23aca5c8c2503da30a42eb82110142028c05980cb019a151c6168c3901320a5c21d83cf043f19c48a293fa8423024461a8009187e07b461485d701d6310447594b9184a043c078821f185903c6614809101d631040048c3f11d6043c10880b108a603c461c4211801230fc1178091186a175c0758c412972309415a82bb185630c41088ee4845b024461a80eb1882002461f88eb29723094087821f812a0abc3a482d9187202c461b83311eea10ec1e7845f06b630f41d8818b0aba1fcc3be81b883db03ac89d8c40812302440758c4103da117402a83c08123002461f80eb18821c7c61681ed019a30e4a5e88eb003a17442fb8c29052e08bc04887ad0f621e24406821f03ba077c613803d00520d741b28c33186e088e1ea93ec8123088c61580eb18821c7c6168009187e17dc614822f052e17440f680cd187252f4a5c8c25295e0b24610826100aa08b4613878718761584048422d807a3cea111c0eb18821c7c6168009187e17dc614822f052e17440f694bd29723094a578c21030e3f948b141ed81d6310438f8c2d08ba002461f88eb2972309408780b105260ae415a82bb185230ac618822f03c607b42e8821f04231e243d6886a83db52e461280eb18820aec6188189056a30ac02f871f185a002461f82b9185208bc0278293297a084461c886b0f52211c21c8c3706ca5282075c009187e23ac00e81ed0ba217542e98c29186a08a4615821118723dd421f80eb184e00f40f28ebf005202841a98365045a30dc1e2947281d7002461f81ed0ba630d42ea8c290ba203ac05094cb044503ae0048c3f03da17442e98c35042230e421f8f750baa30a41148c2b054223aca5c8c25021e08b41e283e307d630cc61d856108de35ac40584550e523d64616823101d508b602b90ab077908460668e3283db002461f81ed042230e471a94b5187609746148263184e08b46314263842230e40f68c3504ba30a44318c2d295e30bc61082eb18620ab4784425d84ba08a46158009187e46c48d68c2d0512309c1188263132509760f68c350892002461f8211187238d461983cb06aa0ec43f880510cd252e4612801d021e17f412e811518423c349ff8ec3030e30b46158c31297a533a12ec669001207b42fe8211187238d499a93ff04b90f6614d874484bb002461f8211187238d4a438c2703da30d42248c3307960d541d887ef1dea0334475810f185653240f08f590556113461b82d704c21e2a108d4b70422246c0f68c35001230fc1e78f750892014447594b9184a529c403880d0fe20ec41da835b099a134461b8c3d18421d0422b8fe70e9508460f68c35001230fc1088c2d01960f3c7ba84490cd223aca5c8c25021e17f47ac825d07b230cc1f98c3b294e201c3f883b1076a0d6c26694eb186d0f660f68c350cd200242fe825d187e23ac0878211185a032c7ac83cf1eea52e461282cb1fde1fc461e880708ae4fb461b425d801230fc1088c2d040f032c95441ed840e028c227845504ba081c0048c3f089e30e41ec94b9184a116c61e855d16be15ec1f581ed215630a21ecc9e508aa113c051825d87722e9c2174207801230fc475801d040e0974616822f046230a4613803d03ca00a41ae8369041909760048c3f11d6043c06594d51eb20ab41ec8c28840f002461f88eb021e09746148207185a032c7ac420784ba30a410394b9184a112c61e8ed71862062419985cb187210fc61c88c1117e3b12225c009187e23ac7f394b9184a112c76b8c308897112c435866f0ff61ea212ec009187e23ac7f394b9184a097461e818b08e230c430e8c2d297a1514435461d84ba30f4a5c8c250316112c0048c3f11d63f9c08780cb1eba30ac77291630f1e3dd43ea8c3927ee18ec3b544718896002461f88eb2972309408792d7185a0ab4a6a425d801230fc4758fe72972309412e8097031206146188e81184509760048c3f11d63f9ca5c8c2508e230b4a5e854510d630c412e843f1872172e1f38fe88a8b013c0048c3f11d600743d687a90f1240a410f912b186e07746138365007a00a2238c009187e23ac087910529a90f664ce8c3081330a5c21d83cf0bae530440387f10f123f0a048c091297230940c38297009e002461f94bd11d60f647a18c3d1fd2015404c843f18823f4c2388c31281e202a04cc297009e38e2048c297001230fc0308091001630dc1b28455013230ec1ec94c1100e1e247a4821e813301840cd8c36801302640048c410a8a30d41f690b72245151630e8c2d283652bc6108099187252e46128f75296e124621d8187079a1344248800d2935002630e8c2d2836026461c8f7529723094a578c21030e013421f8545186a52d461d94a709a20022248c3cd092115161f6878d185e17b461483ed1cfe18746168099187252bc61094b9184a15142e545ed87da17b485583c08c3b52e461294d70fea310430e8c2e8feb026461c94b9184a043c38f8749186a3d1461b461da972) (q (ReplayFast.packedGroup 6 0x1442248ee6a6eb12bc47244c5a142131276aced523594c5698a855486f712bc01a837a9fef02f47fb4ed5807a3b529adc6a5267f127424d8028a66b2adc18a8a76a5af4b5c0f2820d807a084c2c7820c9dab079476a53158e261c2296fc4e109d6273296bc1e5007a0e34109446f887e11ba963c03d04254aa638990f70afa32542bc4c079b56301c2e652a788e2116482152938086084a947ce1316ce2cfc26e8b1c853b2a144a881b115b5090e0f1829d048522461278890a41f14e407c9168844702fc11151bf80ce46fa235c3c508d548362ce859f214147f65de86c2a3c30c941844cf78316065467b4cfb809a013c67d40f181e2015a8ebc43f241d15262a48528a3931c249b2870aa36f1d747a2513381a612027afd08b1ebe4f4a789c715226508de7898236a33b093c9e2509f8406452c305909ea32b26ec3015191a88e1a7c83a512b826e44aa8c2c4ff2129460627f9090a2db46ac1c6862ea2cf02dc76c51638c5e3f828afc1a502a93a761728e9d2481390610192de9b7b015c06580cd1b791a1e3438e409ddb13b43644ee1853245c47708eeca2b314f49a15151880245363399018907f38d4a02447f88fe20fc9a151458d5e183c362512ba7920cda894c36f01a944661c680d4a21f0bd409a48678276219a884c02500360432883c6b31df5441609d93b505c943ee87d877a9d2f3a5c17e50fb9db63d12871c537220d250605a8072927b24f429c853512812a869068aa0a1bf296407c893a87c317341f085c8a19f2aac32b8ab2a1870a8c14f8d8ca1832d9c8eb8982a16f25e4589928f16dd42ae33990b8a143040408480289d1b4ce47464f49830a3d22329c5970ca532560688c949d87226c7614099845e0262248c0bd0921423605e94a6a0b314c482c4a7b8cb229ea128c5a304a105c62d181708deb13dc37a4fe581563f920b6c53902d9422e220914ca0ef034c6204d6b8e3235aa834c71b28e107c621d81f09fbb034c7ee4f5b80c63d6a831c597288519de2cd8676a05713349ec502182b64f425a1c71316853f8632e8fe082af06840ab4afd887e2bf218dc6570635402e35e91fc9ff314e48c84ff18d5e46527f7c4fb21153fae32c93869fd3195c9c24fe78cb646da7f2c32726b53f0e2ab93a09ef7154c9534f798a724a427bac71b20413d8e1ae8367098d3d868b691609e4b395c79284308ce314843384f49816a52027a2c18d28413d0e2c086ed08593cf605b915e9e13148472a4f07879652a2780c66308f20e342164ef587f60fd48a74ee5856e089a765c6c910fa212440992e9258e1fea764c4ff20ed3b1e2b1851908c610042164ec583624612761ce1703e93b0610e85de9d374eec43e4ac98e2a2b2235bc6b71d353a96303865b207921fe43f91669d03079ca184e7f89f2130a337c71b214219ba1c0c3810981393627d904a9c8314cc09d90629c730cac1864e33890e446428d80f32745380e2c790749ad71af4846457f839615fa6a7c31505fa056c8f84c9588a6098a397c72f2325319e03e864298c7198c20683870865310622984808f0b08ac3c24c3f987e02c42a98cea987f154433c923a8ca719cc80c86530cc2387a61ec05f1e0d30ee024947e9873409c6d54c3785c23fe261ac25703ed30ce6c682f91b2530c635d83f095932b243854c2f8d663c5a616c32515924c6206ac65d01a930ae1018e2c98531c54a284c27887611aa612c03106ee501c0384c23877a1a7c9f94c2189ca459a5bbc187036d2d862c286b50d1d2d1e2f4913a96871afc2a6867d0e0d2c3e1c6943e95bf181c3578efc95931c541a6834b26ca1c2210fc445043d26ee7fc83ba936f0adc7ec499d8046009c82f839c931314e48f048e5888e156c26683af11ca13c24a5c6bf0e1521ae780870a90c73e947658f9890af110c861404182fa01040bd483d808e010c0bf47fb90da1a242dc47f58b8e3f842c992648fab03840a946878d0e40f2304c565107e1462108c2110c12184c3068b688c1318245b747b78cbe45423d8c6910eb51eb610185bd05d11ea6275903c8f1f00c405a815d1fe204fa3c6c30522391e2e330824f051d1e2632b910e8f0f0e5c26345bd992a16f23b5c68323991d2e29c894a8e9301a415c92928e8301a422b90de8e3f11e421a4671834a4dd2337c71b20d112e629c80f90971187613985f79f0a0b8a2fac6650b9917c63db92f68b973aac45445478c2a27322a2c0ff1e2111c6330824f0ca1112e63c838507b300a42cf8257077b10447f143b5a31203449f284308763197c33381f485b32d1c99f8b0e8593031c04342b18cce2d82131c2bb21c5097605d83d8845b02f47f5421f86ae4302108cadf219e2bb20f6c40b021f197c80c40f181420882075c4e509d62a1a074c3c51cad02462b58e40803b4ffc786828e801307b42e880e9001208b4616400981d203ac6208009187e23ac00e810f012230e422980b105720aec6148c3105d63932048c0e903da17440488c3501d631040048c3f11d6043c21d83cf01e20ae40588459056230dc403835b28f903a60048c3f0142032c6168211185203a41188ec081d307b40758c41042230a42fa85f1021e2ddc10f80e91841087e1088c29001230fc0658c2d019a30e40488c35079e10ec05981ed0ba20144a5c8c25003a061c10f94c1100e202c40187f10e52) (ReplayFast.packedGroup 6 0x121435893a115b614d4915800d0d8640f473a86550cb60a7450a808520a12e9635993a1158616bc52a8ae31d462b6c29a922b001a40f432a865715d21044833914d09062e945734ff1950a0034708831510fa221c8f887c91a361f7c14e8e0b142a3f3619a8239057e2462751cbd7150a1acc708887d0f924904705813704724fc4611848315d2161c86c453b83ae4d420afd241062a32d4751833701ba057c09f87630a753bf635f8b4319d53b9e3338e448a931aec2a591d924be3dd41948ceb12224c8c2a490371ffd3b2e34886950a9650dc7ba936121ed38de1018585248e485a614c5070396500a610c07b2611307e12f943105661c2260cc08525de05fc20092fa9817165c9a0474b8a621d2a2d7cac30b5e2f9c569853115c6285432d8bf9840a00347164bef8cbe45325f3c7110d4e385a2d7cac327422bb45718ad30a62121c00686b317ae2ad436191fd10fa16b42d7908097af13845674bd58cce02141474ba58d5e3bf42db8ff0972f18ac7394aeb8dca1b8c3038eca95c3093c96a84708897112c1cb8c7893734f0456a46458c8a0c149f946458cbe1044382864e8713419c8e2869f02990036a50800d0e221a9c44d414d88220ef4a0e8528801b52840a6800d0d7e19cc83593c506d7395ca29400d801a51fc0a685910f6d0036006814d0cba1aa437c86f0801b05342c8947f0f6e51fc0a6836b22c6003496485910d520e243799067077a0e64351825726b50e26a3f86450e1505361c4814d157a05341c4850b28fe26e456cc5970ce61eda4dcc2110c4e3062322c69b20cd0f662a5869f0d32149432290b2871326e4a3f87130a9651f417a82110c4e2fca0a6d47f092a0534263911706d60e2456c8385029f4fcc0a783d895b351fc0a684950f0d2b367c386a49573125483c4389829a51fc24a936b210a140426386dd15d62b3456c8c21072a1b74570947f092a0534263836f0dca1b8c43e88131092444c3fd414da8fe0dac0a694a10d761c44280849509821b4c08491170d56483420886a50a564cbc181838918523a6227cc6bb09f214b20a6d47f029a252624a854b0e2613ec260904f083215e20a6c0f328fe12544a48ab90a5651fc88b80f3129248341b584950d560534352830707790536a3f8ab9209e154488b920d02120dac0a6814f0d3a1afc38186ff1f9a0f04184864b20d6095412b82290f4e38dc10880b10052307c5ea8bf9174a302c0598353054e064c2ed8ee695731044a3f49498dca1b743718aeb15b22b3427292e88a5b152c5bc92a9216500364dc82f527860dac196831328fe1b94371852d09b62bb482087df0f7a0cd419b81ad21fe526c5f7800d0a164d4493f8115172e252426a8be71cae3ea424d85249293252493b8ab8801b2fbc0c580bb06d60cb4a3f89b924fe469c8278115214e395c5cb8bd717ce520414a84470019526e9e183130dca1b8c82087df066e51fc4dc854b053952065f7904f09aa395c5f350ff86d63c3c89b452d97da4f0c189947f137214b42a58abd092a421482580f305ca3aac3ec829d066d14b65f6836b065a51fc5f78acf099e13345cb8be7215243fc72b852ca78726e454253498ce64f0a859c54b21654386195867b0e1130a6339862a937352044dc854b28fd26e636f8ad329020dac2a894a118520bcc4dc4c29864a4ce46168c2925e61a74870825523c126e6a50871513722af432f944093730dac1929339290215442a9949b0e2a1b9437194a7069e4e94576904126921ef450792f71371529e38a81d3026202c460c93970c5d4d26a4085530aa214f41b5832526721c5437286830dc639d482081ad0f7a0d3c9d293491379528636e8ae8a9370dac192949b0dba1c5435f87090ce62ba2a4dc36b064a4ce4a4d936785e64d9aa4dc7150dba084457486a9290f1974378548186d64264a3fc6df15a5426698c869b213151f63398d32a8e3197c7149066a8a3152c389857ca57f1984378436b8dc229521b0c24b010a4afc1b0836b201d4afe95e8029060a4afaa21c5970ce619343768d329c4f1b7c713543f870a1302a11c30502a9478e06791e29eb3034c7ac542181e63bea40ac48510293bce38d8ef2a837121486c540f81f24a92a03c6610c99501638d81d70b7d4fee21d83aea5130c549448e0aa6af02143338290994b1c4c9ab45a78b4e3292719c5311c654fe62cb867324654fde3db869f20cd4fb612b830e808b012402253d9892a3852616c325267230b29b1d361159132be350869d0d4617fc9b18caea4f3192c32882b504b1217e339885ea2eb198c1ca9174a3d30e34a3c51c783f22c3a703d27905c922063058e0685e3220417841e58b2a07942e44a29a38e28a42708a1c989700ec02b4c439896310a2a1c5431dd5444e8898b7498bf01948f44c4b98be05940ad8c4aa7a34e845f84c7ba7a2320405f8c7aa7a302dc05c8db0a793320c0b28d58a77b1bac1a84221a986006411053a1a7424ed648f8ae3274718644f053a195da508c4f54221844202bc1dd51558cc6455287ad23b065d381601f83e300ae24761ae83e321e90f2e1e5891c9bef37dc6ff83c71c094e1e54d8aa30a7e2a5a76ac1e5007a3b54078400da9360034a624d5b830e064c6ad538586123ada96bc4e116713c9e1628a4e80e710e42348f2700e546b670784c69dab46b476a92d69dcf)))) (q (q (ReplayFast.packedGroup 6 0x13944e049c389d61384595860f13992706584860f1385255e57a860f138103ae0758a9309c22a222e3d27112ad1316302931311d6171c34f8595098907a635081e8a1270e5484941e983d21722889c8eb0c0a4c4c1ca91750b8e16548504aa7954e183c4d74ebf84523afc14550198dc24062884c13500764962882c4fb1e3d151e2a390ff0c2a470a87fc9c109ca270a2a3d29509c213ac2a350998b36130c26083852141166e24b8e0f21420e5c26445998b361a7c2cc90a1098517f62fe85fb08b64e72840c28b25260a3283cc1ab016114b6297852ca09f0a6477c426383aa098a52ac533220911de2828713038611dc52a504d8a7247e2825c5390a6225aa752c7131d492bee3898afb0afa153c23b504388be4c32820c67f0cfa02c280cc6dd14d9402e24280f923bd327e5899001193e2d6a800d4750a7225c264fc6c109d642da628d3a1193e21f47558c5115c53ffe2d68c2e95971efc7284abf95962afa78ec65727593b2e042817c974b1f7c5d24e418e3607441a7466f83a231843379068993f1acc362494d8cea448422a90188b5f16bc80c474b8a6e3c5a0e1c54f038514b6272874a89f3120c9f4416b82d6147214ec23f0c7d043e296829d18620a74087852d0d562b8c27c8aed12a214dc2998adb15a61e442d28ea3142a136c95144f989f200344a68aec929350cc38448678d7e30b227cc29d0e2a3874296429d950a043c296829d10ce254429b853315b613e45694867853a14b4388800d15c626f470e8c2a853b043c2968951053a14dc2998adb12922b4a14ec10f12a22bb4571829d0a5a4e843428a15193e2b6c7208ecb26922b9c357886717593906a2489bc993f003438986b31c3a3c5a52ad3d50161219e0fc8f1d057e466a14eca85021e327c4338a5515c60a7472089bc90cf043c2968ea314aa2b8c4a889bd15a60c544334ff19c1e130a752d2a90e0d3a8e3898495210a4fc42a590009c3b1954a204cbf8d7e44f43524c9f8a5a140426d93a115c62bb4364887d1d5631468a589bc941b19cc49583bb2899043e0878a0d0a5a1c54355853b1d852a0e8df87089503050c9d24a7da10a130c24c8c4e94f31c541a091c8941b043c29681071419283e0539360941b1aac38a86f1141e1c5434d849509320724506817a941f131c21592b6941b47ec88e870a929f1c2c99b87088d6315342a783b1864e29e2087c10f0a5a0ec438886ab129d0ec6087852d001a283429d81f513760ec45718aed142a2b3c56d8ad31d461394358852f091214fc7528e2722a22b9a29dc1070e26072c27d853b030128362968107021e282c56d8aed159e139483e8f1115a606b4297874a94171aac3338f8e9377104464f495385c60b940fc80f31749172e1b7930120ad043e29686ab021e1404972900d06de18142e58a1515c61db632d820516a5172e3888e168b831aec9549296821f4e844a9852d15c6043c57689530a5a125408384990b82284450645c18a5a125424c8953020e26ec50885ca821f041c82584db15da131c1b786c910fa212467e800d0d6626ec81a876d0b8216e42c18adb0a5e043c53e8a8115b22a0a087c1f90d92221c3ef887d10622e943428a0b021e284a506c685259a139450545cb801a1b248e6887d0b96283c2978a0c974b3c4494c93569423021462749bb8dce29547f88aec85c30b844dd49538a5a1c4c2bf48818d3e1a8c8ca41bf9c3a06fc05880c7030115fe95d810709f6072c29dc4c9084e1602296c52d0a760c942bf933926cd15fe2bf8ac290a30c9438a931926b21c22323ce8702a60b7c3234795a0d22bec2a78f6e8f23152c84c4201840246cc16288510f2a220229dcac3150a15fc38886a712a61e4429d8ae312a22b6c508889b1d95284607c800d10ee206484e8ace8f23254c2bf87110d4e0034571895101f2385c50a8acf040a1214283900d137a18ac10782d50c0a31447f482c50b962d0c2c18ae9197e1e4433991090466086480549538a5a15fc38886a7129f1f34571494da74230ba43fcf8720851d2e29f887e8aff15fc3a58aed12a23de456d474b959e14b42bf83b115c62af4242894f129a3a8c576874b15b5253e29a8ada929b15fc55e8aed0d6225323a5c08520a23842087ca0f142219cc08787b708023824506457f95c615fc567874b1d9600342428ba50a72254c4a784e124cd3b2e32b8ae89d47196c50a474b8cbe1c4c378869517f21d2c5678aed23f225425fcc54b20cd2e9657686b109c2253600690348aff2b8c389852d0f9a1a5437786970d2249746d48a2712222bec26d894d02e215fc04290610c852bee3898afa929b244438981cb0afe15340588eb100f60604218840f18751f3670b889b04a116be72b86028b574134859452d8a5a2b0a2a4cb790a9114ee29c8535129914b6296853b0e221a9c70b8ae315b6285432d853517f114b629d86bb0b5e141c29645a79ffe14a229dc53b15d916963338e5e8a772b8c52a85af001a2b0c29d854b15b648ac56785350d6212142d585a70b4a16c442c45ab8d62121481e86c310fa1f1c86c85ab1cdd14ee5d28ac315c629542d7800d0a762b6c9158535218a195432b8ae91cbe1a54833453b8e2a23847ba8ecb1dfa2b9c29d858508ea33ac9b087810d361c3450a93f120ce19a409b87cd15d12e965618ae30b5e2e9429e854b159e) (ReplayFast.packedGroup 6 0x4732862c6b30d8621f442491570cae21ec36e8203218a12944d449afa51a26bc97b8a00a51b261c8ab4a918cb2281a4fcc6571c2221ec36e86b3094a40d23cfc7f70f411c9e454850e8a232a2c45489f88a1f00dc84185870dba1acc17281fd20ae4fd41ac80db0e4e1c943cf84930a1e1444548902f24820a84799527f8cae2dfc2c392cf03f20dbc13b5267817a4c6a92cc485243d4956707824b223d45ae517916b14b93d8e7b183be83871c4c0e14a0f864a283a2a4c7910a9111be05f846e933b007c4ce505fa262417a748c71b1d21441638d9104a403068ca1151318b2644c2516c49714593b1e2978ec6a3af14d492a4785852e1e12822c6dd2089471e21c9472876b01ec1da51c58cae4e7a304c52f0c111ea629a87a8a2cb1c5ca4b418f8536475a09ec18f027920e60c888388feb198c3fa47898dba1e224cec0191339445e05d94d2845b062c116444ba22e112a8b1c06127bd431e3708e2c9dd319747745051a672518a56ed33915b909de5ea827725dd27d618a89f48b971b2443e8eab10921b742c385cb19f9171e6e68dd1078e375a275c5c709d64a32440c69b11013d0e0d185289e7b19f49b14b5980b63cf2577d1c316b2384c57744a58b0e432c252872a96b307d48e14b07962632f44bc4aefa38a14d45468b191446465452c495592aa14cc577496b8a5e14dc4b5493992722d62543d393160d24fe5438cbd127d3a8e196832b218d2f0e196924312952dc67518bc295830c944a44ab583a22b0497c4aaf94e6181c5374a679556458c58949c1890a436443e49398a6e25da2d9c9390a6e299a2a3c9c10b66471c3068f4316e21b7455786550dce4bb455a937b010a2c4c2a38e1120a212148b24aaf8d664dec7a18547155e444a8e3c5b3039618348d3c7130b7d27062d9860d13821834474860d0c0a49fc8e392a0a2cb51844e85121966a181c59c5113962618544e44f43a4b22d6a5b8cb6b0c2a279a55ac6150cae279a307c5051e3d16ce302860f0b6618345b884f70716425484883ff1cca04847a1460f956a448430780f924fe315255ac60d11d22ad278fc71b1e3d2ad655a86e70dca4adc30a892f0a72272255acc9f0c2a279c4e486dd0b0e2ad44e84c9f962625e407c92770f762064a488b34956b13842428ab496571c54192894a8b67327c2d99113193e16cc595860ca17f39bc4b24c9f8c1a470c8b292a88b67183464f9295252218342d990c518aa4e0c07993b8993f327c30a89cc96e3183423c8b71234e4804306860522ca0e2c94992a1147e07e41028b0f16b52dc6306847916e1424e4be860712f12dc65b884db234e181485f8663212542fe5b890bf24cd2dc685f91a724022dc4889c66322252dc69768b710c0e431494cc6dd16d542fe900860d11d24bb48d390bf09b642449c19298a17f480430688e925da469c1c5847b08e61afc23188eb0d6642fc38a936119d64e5c92685532706431294cd0c509b64a6472c516589b642448b25291a5224aa280ad015069d183e497860f12f94ade589945512f1480630684790c1a480433284c50c1a2cac900d201252b4a4430a89db09ca2742900d295255218325b8d20116e14aa662a84ff253303cc84a5295993e18548e189cca1eb114422990f4a2cb45944b9853316894596272853712c942fe8b286c70dca21f475590bf25262d8c2c3938aa52714bc29b896d25a241fa85fcb5b155642fc4bc5267a4ce181c948cb5b09ca2cd28b2c6b3206a1b1c36e888515662d8c4bf884522c9469e3068479234e2cae4748b2aa34f469c8e1d1c312b614dc58651c38a6a14e44b951a78a8e470c8d3527f9c1a183c96b8b16a4e32c4c2708b34a34f431436e91a71631499e59c84e516bd496630a89daa3871b0485b85b38b664a821c0c4ff098613fc1c090a0995f162ca0d4aa78d2e32ba50fd295238524c649893ef143d26c655386070c2a26c2915c047005124c649892e2a0030ee42aa4a1fa6f2287c32c8b1097af51d48008b068c1b2f5c3064ef98d822af2557c5352069280e557865914052c2658b8b5f16124a444be4c518d82314274fc4e5159d2f5e74f860517ae1b0477c8c50a42f199ca2051fd8a662d2a8fccb6b148a29bc8ca8aaa8c8f1c6c35f8325263e1e4498c8709034a191a74fcbd70c0a3a7c77cc58f1fa13a7e30993a28ad313bc70888870fbe221442286b31d3e06c429b831706323cdc2b4846708ca3be28f8c13b28bd472691692a097af2f5c5618bd70c3227228aac6a90cc63e3a5ebd15523922f5a8ecc1ff254147262769155a76a18148aa92a0a38b07d45b18aa3147e465453449bd83fe26f28aac1f922a9469e35990c5113e1b7407c897e95d32ba432c8a1495e7139c2768af2a32b08fc65651638d6638449f792a1113e221c4bc81f901e62e92092c12502560d3289ec48920b53f0e72a870694673f0c9608531146544c61c3947896572cac3078b39162e41344be51219392183c58b511da74a07641a74ea58086011c0c0447788ee153475250ff8b1e44c41ae93069fa30e54a3c4641847e517c7e886409c1b272427089d096572cac4e6c9cd13912cae57a860f16132c5c29a8b5e95eb276c29a89c895cf38344cb49cd93b64a44497460d8c1a26f43078ae68c1b186430689e493874b7c87f49c187224c3a262c39109fe13124abc9c312ae)) (q (ReplayFast.packedGroup 6 0x444288815f24ee49f20afc6b30d8a21f436e91cf160d04465798abe81eb0bbc0b88111094a155c2a386c101ea057c37390b682bf1b742a38557256e03d635986c510fa3aac1728bad006621ec3df93f5110e1f7c42d87c90dba195c2c392cf210612347f581fd13f240d482b80f50a66059c287848b02be40fc39183170f361ffc799863f255e40ba252c15905de05c42a3848d094a299c97644a582221acc0b885470d8a21f475582e501e6056424681cb05de221c3ef86dd206a254c589853123f244dc5a543db9e0a0602088c4a505de1acc0b885470dba04445eb903514ce24c2088cbad0d661b1443e8eab05ca00cc43d87bf27ea221c3ef88830ff2216c3e486dd0b0e4b3c841848d1efa3fac0fe89f90c82415c29b80f50a66059c287848b143a057c81f8f3702221c743918667062e0afc3f1879b0ffe3c741bb8f3315fa0f6c845902e894b05c425286b30a8e1b1444387df10fa3aac4a981f50b4112960ac81710a8e12363598b7f259e00dc362887d10b6420c2c3865710f61efc3e48eab0dba0b940fe903520ae27e49fa8727091612347b442ef85de129435985470d8a21f475582e501e62cd48c289ec894b151c00982ef8d66151c362887d1d561b7417784a7094a4bb461789a10a760bba252c4a705de05c42e584fb0d66151c362887b0f7e21f475586dd175a0b9425281f901e6130c26489a9206a319431b839713ea32b453749a98d661b1443e8eab13430b94079890f23fa25e22e5c1071351129e17784fb0d66151c362887d1d561b742c384a48633041c92e84a721410bbe2a386dd06324bb42e582ef0b960c640fa91f88b97151c2e543198a8e05c42e586b30d8a221c3ef887d1d561b743608bad05ca07e4079831905ea254c33391850c62376417791cb23a606c409792a885df0bbc5ad43198d6605c42a386c510fa3aac17280f310f61efc9fa85cb04c21dbc36e89a1230a314418c91cb0692474a18cc6b30d8a21f475582e501e628b425088870fbe1f2481a82ef12e214cc0b38b4102be40fc24a85b306261e1c82842efa51a25e2088c31902220bba4d0c6b313231b1443e8eab110e1f7c4a945a18d661b1443d87bf10fa3aac5d685a1232a0c544d689908b4327cc97b89a089f30c54920815b039d129617284f920ad0d26819856882e305c42a389af069216840b8893d094a125424b8663072a250e7759264927b13ec491ce931f56166ca2344a589f6511a1a4c93d02e2151c35986c510fa3aac25283491246431249fc54b247912964a1927715150d261e286b30d8a21f41a486b321961b1443e884922ae00dc42d90830b0e195c43d87bf0dba07f461793f510de24fc25280db091639ea49ec93d0b4116e636e85870b722cb4395493d8a8e1acc27d910701e613241b790cb1555168649e81710a8e16844d786b314fe27f6361887d1d560b9472882e293f707e48b945a182e224f42a386b314fe1b0c43e8a430b4124f60b88547127a26be35986c510fa3aac4a29277151924f60b8893d09fe0e448478663288e3a4c24b859b24ca3eac775493d8d66151c362887d0b421acc2a387b58d8a21f47558f0f2309168649e85a10c831b7493a45a1953a2a2c7bc8942894f0b741258493861e52543ea41718a8e05c424989fb038e072c35989af12461b0c43e87b51352198c4ff84a70f8e3aac36e86b30b4221bc2c18641232626ae1b792fe8c8327f497b89aa894f152c54885470d661b0c43e885b0f923aac36e8f17094e280c91e8a53140e19a432044a7894e0b92501c547243e2ac24ffca910d661b7489b8f170a622a6a3dac6b30f6a1b0a4fdc1c7151926be35986c128421442249c54702e20e6c36085111352124c4d789ed89ce31424d7c6b3073626a4361887d10923aac4d749a983963c42288c1cb0a0a443c854817a87371acca1042778cc6454a0e3c10709f63b24264839b2656015a0b8ca9501d61b7435985470d8621f4755817104ee144454481c713fe196435992f71351071e5499259153e163c8f792d11e22071c02b45118a8e1acc54a86dd151a1ea454b8655090a475c548427782e2151c3598a9501d61b0c43d86dd04ee2a24549848511d22a7c2c5924684ef05c42a386b3152a03ac3618885108a21f436e88e925a22a343d482770cb2280c0fa89fb195e27b213bd24f1e22118c0d6923882e32a5428885470d6603ac361887d10b621245448a93153a2a84242858719fa455c86c836f03f2294413b81708a232a540758510a3af02148eb45118a8e1acc36e85111516433c3d445118d661b0c43e885b1d561b7432b927f0f52144254aca9526f629fa54aca95020e45cc7a6c1f9254132f629f8ec6952b151c521c5cb15551c961b78e5a892727ec7f58a9480271acc362887d1d560b945d6803310f61efc9fa885b0dba195c2c39083219607f45218cbd185e21bc07a853306b21c9400984930fd6139c1bb4a4380661b1443e885b0dba161c84190cb03fa21bc06d83591e9a3e624face0f0d464954125821924a20c224d1c2e30a8e268c4d692f713e9268e4ca92891345277e4ef92f714854b06588914b138d39460fc80f322e526b635982e30e5a08ac72849a9935a1ea44d452bb9e22478e9ab91e317a94aa619d82bf04560a2c9ff8d46a52b042c0819052a5271a6c87b5291a29e46e4158528d8a6e) (q (ReplayFast.packedGroup 6 0x102c058433f94c21c5435f8a630cfa147c4a58ceb067e4ca228fc5530a3e3a140584a638e2a1c1c38485510a3e3a14507499f8cf619e405848b5a1de22d4822499b933638cc4cf43b98d7e19cca3e870907723e522fcc6bf1a661c242fc81ab200107ce0f98c1e94c31c5419393968e631acc3984a518472290e2008fba8ca7198472f44f793fe004a1dcc6730b2e0ee2245c4f709150ee61dc84570ca648ca51ed245162928d620893f30a521a7c37c87b6945345b406a452d836214b22d0cab90b41079632e8225119607924bacb5d12f606c4556495d92ea257426e896692d718147f0854681b725ac06d49ff8e2619cca2e947d194a09244ff49ed93da418a4d1c9a316b528864888430943b093c249490196ea195c5b748f5930614dc5b348e7a20210ca40ac90111ea239c40a4a138032021a503ca6924822a8a23bc50508ed2816328864b0cf6436a501cc57194e00224ffc54f065d27f671082170e112526197894893f71a64379864a93f305540d181a50e1527de2a990ea862f48b418b49f5859210b24f9c65b149127b62cb86730d7e387ca21864d136e4c724d7d241135e382a4efc315196905362a583d917f2053494949ad8d7e26b24e6ca690a6a29624e3c65f1f1d27069a693b29367281c32d8aaa935f08e409b8c22935b165c85c8e1f0bf5106e2bb856b083614924bbc977149d26a626f895c9347196c51f495f8a6214e44af49a1a0a617324cad26b0865264e56b946915c90f2e1e58deb132637cc1e68dee879737dc1e58df1079e37b24c9c3d3079237f24c8d32d1639263623c865f0869262e36f86e114c1245636f86e114c9239e47388f5122a13744804985881e3f8a304c4890c1125de32d8b6e92e30a24148866103dd250e7ab9132926734146e182eb1b3524c632b89e0921f00941ce490788ba48ea479d3612029232e9ff8b472789229e2608e931c1d175645385d50bae374a453cd970ba6368a441c64d0c9e01a47c347fb9e323b5c1a747f98ff226542c589928ff326644c6898513161acc4e086c28e4f01241ce42158b8a085238fcfbd21ba4a5a346c61f11e5190615786808c6f374c6d185d71bb916868b98e93072a198c9399265008646b47d580870146031c20b8e7c8917122c84a450fa0962bfc299895889974d5c5ea82a903dd129e0a4802889474d5c48c914f0562079c033804b06be4f9495e8a3924b5058e749917320ea040408490528027004c8aa84a28027129c00981630d66151c362887d1d56221c3ef887b0f7e1f244d18a0525ee26ca253c01302c6128c35985470d8a3bec079887d1d560b8c0fc81f5094e4bdc265850f0026058c25186b30a8e1b1443e8eab05c607e477d80f3094e4bdc496450fa4ee271a265c5470d663bec07984a30d8a21f475589fb05c5129e51e89331ef245cc51044a38d66128c2a386c510fa3aac0b18013175a3bec07984cb094e143c4bb92771622243c9c08b490a6615a69768c2e8a1f151c3598efb01e61b1443e8eab0d0a24cc93b8a21121e4dac51a9389090614cc7ff886e894f129c2a386b30d8a21f4755825113bd132e00981630946129c2a386b31df603cc0fa8b6b0d66151c362887b0f7e4fd443e8eab0d0a452c4658a3d12663de451091850ad2284a253c6b30a8e1b1443e8eab0f9221ec3df88870fbe268a251c0130a1d0d2603380632219058e25180130d66151c0b1834924363bea1a4c6b30a8e248c26d89fc82c7004c25186b30a8e143c3628efb10fa3aac0b185a101f24b020b1c6b30a8e1b1443d87bf10fa1f244248efb01e6204c5d681f9230a16841a484fb121e4dac264848306de0e5c265886f0c6e043c0b184a70b5a2ccc53684e71a9d058e29981632482298a31bc6a324ba27d21a4cb6b0a8e1acc362887b0f7e4fd443e8eab0ede09848a5810f06922d8a2d0c5470d661b1443e8eab12ee14468a5892c8a1f2aa435985470d8a21f4755914b1365132e36f8b71120e27d2253c547094e30ba256cf050521129e3fd9380894b1a3425b44a38d66151c4c880131565123607981f92575122e38981210b7d05c654393930a622d0206dcb410a6625c2009c0db09b6004c35985470d8a21f47558bad05ca07e40b8919109160c5c93b84ed12a1122e35986c510f6136c8c886631106214c36e88e9071a17342c1872b09462be47068b1709963b020b8c6b302e2151c362887d1d560b940798bad03f2036c26d8013110e1f7c36e86c12322254c2458511062e12b42768ae91e2d122e26d919114524bdc4e1431795f2139c56140db8026455406d415f8cc60e34775871e81b70c5c0af801302e2151c8e18bad0d661b1443e8eab05ca00cc0fc887b0f7e1dbc36e86c105ea27344d68313062a437c06d850b04ee0e1c1cc933b15ba42a49ff8d0705d6367206dc6b327ea198c474838d161e0ff406d431782be1acc0b885470d8a221c3ef887d1d56254c0fa8aef0d66151c362887d0f921b7481a8659234a45ac4fb8485195a18dc82b40db85ca1aa42d185cd062e372c34f85830d32415c75a80db06b236741be8bb323461f8c38e9033114d0c5e2e68dcb0b0612a482b42ef9e0a400c14841678cc60e54a238923211e125c4a1415f80261acc2a386c510fa3aac5d68e5105c903d624492468027151c17780f50d661b1443e8eab0d82004c1728a1f01e6) (ReplayFast.packedGroup 6 0xc940538049122a05d44c882170aa21fe419f8524842f012449583251322053c03d871512760d4439886550cbe10a450789152152108c0998057026e10dc10b85a3041e0c4c19891fb00463b5c2308d6f1b5e345c6c48dbf0f0e33ec05d8187058d11864c886c10b4618a41f6867d246611842c1853d109126464e18203175921260a786c910fa21242dd820310621f1c9dd899a922b053c48a817a927724ac065832705ad24ae38a8049029e0d3c495807b1276264432a82d714c21fe4a2489c28ff31a140a781f50d8251243fc4991a40a285a49dc7150cbe3a0c99e492b829e01240c0891581e6384c8a448f3a40a1c2c38481a5055e3dbc75b8521086121be36085a31c2621ba467ca81112121be788886f114b3bd4318486f824e04a46ec47b1819a3ac23d5c92b2172095c0144787826636246d3822b1b7d1cc608293a88e5b104456a451f8cbe42e432593e10a3d190e20881450a510c761078bb7178e3054607855d147501260a781d10092021433387b10c0e05f4398856b034a1cb432188a5097d01260a785a3009209443a5854b0a9e12fca028f048093318438d865f113638a43488bf90e6215342a7831d014201ec23e8eb125f22884024840f280a0e7218eca0f133e0c723a5cc6103a21c6c81b8f751dfa11d4479473198c240dc7ba847519d51cb60e8808502fa06943338c6127ba148448c8e4105662882322d14b132d181e30382cf0c891ac601392068c0f074463090691c82514478986b08b37267c9d344f99bd64af227bc1e7183d0e7e32f899f1805053e0a785a315ae0e7c00986c109ee4d24a1244f795ae004c0a7839f0c26168c62884f90c0a197c27b852da8ae4ffc831438189fe166c1c044f78c0e168c8498a4909ee2d3227cc65f029a10441c4914d1be633bc26d909089ef1b7c29988de873f1acc0a786130b46043c3028ad70026197c27c9457229a27b4831944d0472104427b8219073e1cb4398852d1c1634849d7452d94ca29742968a688e6324ec4b2897309ca32b2396ca9715364e1c551848909ca416a27cc6070d82168c4d8909314e613e45a6813b1d3a03cc07c9185132113e60a691811611053e56b801309f22eb40fc8cfd0d661b1443e8eab220e03cc342872d0b46233c5729185021e28bc273814f146e1b7c29984891ffe415a0a7ca2d092a1e1c0a7472d8d0a2eb40fc8cfd126913e635986c510fa1f243969107175a1a1456b8731122a13e443785ad0b0a3c5c2998dd3146e13dc5a644f98e9613e46e58a648e972a6c2448a968e631acc3628885108a21f43e48bad220e1cb456b80130cbe0534208914d0e621eac27c90df14d2297453984950e96139457547ab94a6438c5514731802605343e482030d661b8c2d6886f0906419c9f9853d026e281c4da84f92686139452e472d8d662b5c00986330d8a1a145d6887d040607f43e487aa839f1acc362887b0f7e21f43e48315275e382c39881cf0e5a090c05d879d0efa2dda3d5c6b3128a24ec7058315039e1eac3964cfd8cbe093c3c5808300fa1674031932f15ba5254751899f0816193a658c78b19fa020c9974a1b8d9221f465891cd0dbe286a6f5c25715b92b5e56b85470c2618142d18deb18a2501438a9217161219cc2cb87b70bf12c263038b089bd72b5c2a3865f0e2a37aca2085a30c0a151c309810f0e2a1b046f994250bf319cc2cb85f89be7151c32f84111c2645346774deb8b46184c6f949ad8ce626b2249c25709252b5e6fb8ad70d56169256bc6b30d8a21f475582e304062b5a452c667114a34c434b86931bd530fe38a86670822226c63c91110d221a4c03e8651049230fa6fbc685271a2eb2062c71b11361a4434b865f064a399c8f08a2726321c240d290130c9224440ec8a21085a03141a74df3a80a043a6f7c7e11e810e26208847115c21a7c1c44deb849e40ec95390b10641374e6e9852f0a6625ca6e9cb450a6e25b26e5c48914b9370ea028c50953f0dcc54f4d4f804a054a4fdc2dd13f5341e27d908e99fb40ec754919a93ff4d244ff4cef8c0e4a8c52446839cb21a0c77d4c358e264dfa4fdc59f1869229e1ca88a6930b1bb44fd459d8b3a261265ac497287d32be35f8f3c994f027488e416b8a6605aa632c357238d1e5629c900a8c8b31843ca436180ce0d821c4c64507111e3e0c2878e98af08745af41259d22049497c431d8e2a2cb43848f511eae1a447c7831c97af2d048824bb3849e347c8dd4b7f8ce632925b8c9791ef22c4a540c24f15c20c349d3845915012d263188bf091a323445224b419c6a049c2644b2d83920d3a588c2bb069d171e09985c6961f13b49a24b0783fe35da039c0b900e52bf634f9295098d2ad61dd8602897f074455a924a87271c54a20438387260e0c95e411ba65e37147078029097e046a579c5f5252a4eaa577c0f919de4a0a572ca2324ee24d256bc9c924ee24ba152c4110f6e0ef41268029267e14ac83380ed05492afe2a780b0957306940584aad83fe2eb2554cba7019204d2550cb1715f20ea45614a9f89da464a54ec6052356151a54ac1951ec12a467f68523056128fe9cc8a3e94c7298c4f54a8ba49a10d2544c597215524c649889e68f1319a43c44a8792222884061858094ff19cc9e24a6d825a5022533c45308a21c322d7c5970b5d298e7938ab6857b0cac12a82bc8a3f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e2a569c39901aa3ff2341c66320a6479c95e460183f22eb2006c6831b0a1804006945515851a0e67d8aed0a8e1a0c56185391b851a0e67d8aed0a8e348457181590b4203cc3414a8f9f5a0b92341cd2115c60e543008cfb15da1a0c299853715a6341c56d46019a422b8c0ac8cfb15da23846df8ae90a8e36bc1ca85a11f5603cc547944709b618040fc82769b870c5c5774dbf9b0a36be67d8aed0dce2b0c07c8317250936166908ae30b2233ec57690751fa207e43028bac9a43056467d814f15d919be17985070cdd2a9635e8aa485e3087417892f69a3708746774cfb8e224c0c0874cefa5ee0b147854ca39d5649da62ec2c503fe29ec7c292f6923f0adc48f4c59953e2aaa613c0c91c7525761058209005113ae275895c9403014403084410e891e16376843483bf077c3c2822b28dd261e4c38f4f03fe28024dbcb47136d2d3e024801293af2d3c10e89d6919f1c5419288cf1765307e2a5874a9807198c8fb43438d520e242c8919d049e47bc2ce8add265e41bca4a8e1506850b8617083ba97f3179c86e4bf3878e309a5f6c7570fda1354223949923052ede9a581ea9613142478245af8ce616ba4dbce99136e4a5a579c0af1ea5243e00b890e95d70ab41844ae59dca44ec74c4ad79f7a43743834ad581a63ac255acd97088e367a552c61f0da92a7e4f082c514892846012808518c628422a2d1310a8a2a7a551c5550e0d280e5018c5d0792316254fd2c50052082c82f45958cca165410485cc951f1a7c8f68e0e95033c142174a7d872a2bca52ed3d90faa4daa529d3fd285e3af42164a358cba34c2519c36f03f20352510ca210b2a3f42510d131214245d250dd1b90861182629f86089433260407c8b1a942f2d9c503c535163924de51280f9126d1cc64e8873113cd27d6101926c898f2a8c29a8a8c8217196c4cb404582160114263438f871e020463c49f1881e4bba4f7ccb51b8a0e5c08584c8909f2a3c29a8aa48e63121426f884e85930724398404380860b224eece571e4a10ca4ddc9f5086526c66518d84933708148b449919e0a145c0668434931f092c735494d929a283249dc6971c2d008600a8021073a4cca48fc0af05762ad2452d331286e02c2439c1cb1eed1ea60838a7c8e4f00fc1ce448d873a1c9c9d440eb891a03ac29d814e8c8b02048fa448d81d6191423c8317091919160a780eb10e612322e5c08123e5123602480130cbe03ac24689dd1f1d12360a78645010a03ac02480130cbe1b042d181cb0b96141439688a5091a247c5f885768c8b012432280eb0d82168c3d484790c62247c70d49159e0a10c23d4c14f01d619140e5876b8e261602322c0eb029e072c02482d50aae056436085a30a0a18c448f86450ad60bd41078d591b6a376c6be80bb031606dc3bc873722e23c146414645829e012400980eb0a0a168c27d81cb1e0a123230ac24d17a9123632f8431086a0604207872687d304cc5f840eb8092053c2d180eb0c261854628864507d21232322c5a3029e03ac3098c510c2a24ec1f4d37b1385073e207802881d7053c02481590d82168c17a81cf04c2021407584a1020e4dec0bf90a90c6234246418cd321ae035c7dc807681d7053c0e7804907d21acc07586c487d3053c0e786c10b46229402486c1029e073c17a83e91bb11236950848d18a90fa6094812f1e21073e360804905ea053c2d1820f039e26449bd8c510c6213bc4c78d7c839f168c10780490d820bd4009865f029e1b2443e8eab0c8a073c9bd92290c622fcc6be8a3b10c214bc48a936c839f0124009865f07d210448a680490d821b2443e8eab0c8a1f242d182f50026053c3148bf3185e1b9435981ce87d31b2443e8eab0c8a168c4cd87a918a226c43b583e88c8b196c32243e98092004c32f899b0092004c2cb86c105ea40d435f867328ae2fb49ff83e893631b2443e8eab0b46012436082f50c522fcc68d864481d7221c3ef887d1d56254c07549158d56197c24a89bb082241549f9906702923e1c3db86ff24f11ea6364887d0f8e266c3d4865b146e2a7c51147a98d0a286a396c13102563c42372c65f136238a439641cf8d0a012491f86e5002618cc0a78159122a1ea40e789f0922b012400989af13dd1eae39889150f5526c60a58a3493371a1451943e98c060fa42fd40498092184c2d18dc3029e072402486151336519478880f3138631524cdc14f0092185430985a318a24dec4e1804912771854951899692571a6ca1b4915828e2862479c55126d121be0c0817d01fe47ea424c65f0816114c21647f9a4c63ada024c14f009251940a781c9029e012435587150f9a1fe41a78f51014e0e4a3fcc14f00921c5435587cd07260ca4053431d88564b62053c107261605ec21592eb098d01260a780490e2a029c33385a52222481434b8461063a07243c3c66722221c5490285a50d2e11847418e19010a3c440be80e10f0e23cc1a74787a3f61edc382906688c31c541928da9144e4c648218708863b1c54333920522220c7453c886e863b246427b9356814f053c0e4814f009224ac1938329064a24ec38a8351014e1bc4902873113220cfc0c0807b141e43d42d180a30266305c18e805707ea52aa19fc12706a1029e0a7871512760d4405382c7824e060210bc5510cfa34ca053c92b029e01ec50784230cbe195438a893b06a2) (ReplayFast.packedGroup 6 0x27406580c91b1e351c14d82951b4636343248e6522e245746b88cc5287a079c91549af82ba34ba263c0cd1b3610f413288050ffa1cdc263895d8196363a263c0cd1b360a6414a8d931b1a030463884c7123a3652263d19f2342143428a8159240234ba132c3df019a366c059846880030004116c0c118e101ce1ef80cd2982366a000c001000f03246a3400180b603346cd8d9f087a0f7c05084c70fc208b400080070196363c4ae8d9900e61014130826d04ca18cc6b890391b19257602a8e56898f0f7c0668d9b01663d021efc0cd1b36028c1e283df1b3a0f4c1e68d951e46365a21fccc50f0e36621efc0cd1b36028c263843f1b420f541ef443f898e0f145fc843f1b450f7e1ef8d948ff3059476690f0887f03346cd843f098e0f140598e571b32018409780cb0182047c6a38d8f18e233e43fc829b009a061c77744c7878a03346cd80b31b2e032c06080c900a210ec1e383cf1b1e31c46a38d951b42016c3fc8737098e368c14d895c930b1c146c9495d9e72061c427c11f19f11fe68ae81291989131e0608c7100b603246a380cb1b1e03346cd843b00a21fe46cc835f0252047c6628cf901ae131c39c87351db6445c8c18d930e0a367a263c4c722fe17146b847f9819a366c21d8051018231c40668d9b00b603246a380cb1b1e02cc3fc8d7122e21cd439f9117101a364c3828d9f0aba392a3fcc5c50c6214045be47a5a1ca34ba3c3c15902ba34bc070918e8de745f469746a5860a3632263cc3b22ba331216cc7110d764a5c7ec870884eb2e3c378417182e209d416c4171a38605c4130827503ea273213ac27502e209848e189c10d960bbc4e684c70d4a26bc81887ca8da71a9c3888ec28c7f3aec813849e84eb2bd42c882ef02e21b9c0ff92f70f721e944e083bd047209d416284c685b32bd416c82ef02e2317426342ef95ea2b8c17794770d490bbe1779347142d0bbe17786a48bef4ddc81242ef85de391450b42ef942e05c410289c104c2470c365865f139a0b6411f82ef06263eba177c171047e0bbc3dc885d0c7e19a474c45358bee29ea177c8a902e10b6658c853516c505c651f91c30de605c43fc86670f0e169488881cd037a1a4c4cf87b682e31bcc8e18a3f05de1b4c16c804902e11fe636986f30ff2012450b42b18e823db415847f98de6470c51f82ef0da61fe42a386d30de6470c51f82ef0ff207241cd8f108feb05fc11c92568de71b4c3fa8a070de51fd651f895d0dce512457a46f38da628fc4ae80eb2386213c3fa884f05b2257437991c30dca052c83e8b651d9603cc7f481ad05ca07e475593570fb249224aed1c303de1a923fccb150a6a2d72379c6f3142d1fd617d8a5b0a6a29aa379c4c723861bcc0f780eb02e11bce2a391c30dca07bc56c8aaf05f70c5417d46d397ce28fa0a4c149093a4fca365c6e503e91a96589853516b518569ab8e81123117d60408399086515160fc8a9c894f1af436942a589be4502105d0bd237e4c520f7c6a91c2e0a947888ecb01c201940f78bd5041608244ae92911dc644c20f7c4a7054a3c4476580e10a8a019404286a903de25741c38c6325de44041839231216907be1528f111d9603842a2806505de4d5c0f78ffd20a617d41c38029049618520f7d35705520a947658f1101c2129c2a282ef0d52052c54881ee894f0a947888ecb01c2019434c84a726ae417c80185f48c2b3cb475b44a7894e0a947888ecb01c21514032808512ba0e1c63192ef0c2a48c475b4615854a3c4476580e100ca257489886cb0412129c34c91ef0d3a1a6c35482470286172c65f862e894f1a648f7869d054a3c4476580e100ca0bbc0428bd5123208244ae8f2d2522318c7f68aeb1d6d0a9625382a501fe15162a2859123de4b244ae8615005115161c389f0854b129c1918a11010a05fc0cc84a7259216448f786a911360c8c1528c4f216a03bc35286f3130a24842058af6894f0bbc042866503761fd4824914f08623d941c3854502fe478c104895d028e0524253925b015e3ca448c45458cca1fd48a783871eca03fc2a247f58ff2072c042812102fe32a417780850cca478c41f8e3512ba05243fa47f9a2620e1c2c98ee30be91516177895d23c5129e3fc8c63094d0bbe17785450b8a3b8c8a742ef8a8a2ba433281c91e223b2c07082c920a617341c682ee8a8b1514574c069013a02a463082b125de0e34240454583921512528d2770f663a5477f902d14a20bfa570c48701f2489a17dcae101e60b943d98eab1dfe1f647e682fa95c30214788817f035a44aa22cd03b049e4e9c5708d1f0d3a42c422c8cea8b97199c92685cb2521290e3de914a894b20642524a358d5228d2135c53f0a5e21dc1358835035a4ad228ec2391486147256dcdd721ae37540398c82958705342a586670e261a54348852721661c2c0d182bb114a244403e91db26a2033c1464a858c624f4253ecb0b00e1285628a8838937b05746414951841e2f24300d2db0c0123867a892028c03278c0ff8a46801b33ec5768601062e33ec5768c51001a25440e388e08c0318043028cfb15da31442a38f4d235523863008adb19f618145768c510a8e46ac0fc8e9f2541180667d8aed0c0233ec5748a85021e00344a88aed11c22eb44de8a7d22aa2b0c56d8ef9250e1b240798ba5110d26f64de8a1495d3043c571c6a90e2a)) (q (ReplayFast.packedGroup 6 0x36746d0854317f2395c07e8da31b3212c425494e90c7218d4097811f1a8e33e47aa90f0801f366c6ca802f198a00b4035800f1b3a11b46cb83eb1cae10ba2a1c02f198a035c427400fa3421ce43a880b9095e3e640078c2488db10ec1e380728893016c0178cc50002035c0ca8ed922c20a4c3ac8c5f0e6e45746a343e5805e33141bad0f118221d62132c401083210741328d9518e21ce439d873700b602d476d877d07ca34bc7bf837487cb00bc66284db08c603647a4878f20ca3d14427437586ea069429085e487bf43c467c43759b2e01440178cc50002367c55a818b01be3ce48b0829319f2068476f422d805e33140ad80d91b3a3e641164265805e331420e915d18e109760008edf089a00bc66287671f1209746c78f5d055a30ca12ec02f198a03640c28767027e14340008edf04ca368c05d8175036e364c15983751b3a09746cb836507ca399485d85971fe509760c2805d00a2112412e43758aae11342ad85551b3d099615782bb1b1e05d46c9422d88323652106c1ad005e136c09a41779efe365a0bac0bb1ecd057681593531f31039606b918281bf133426a884f1b3901d600094bf00ea04bc03a8d4707d6395c4278d9b1b3210e405e8557005e33140c38fc718e2150c0ac8b7708da1dfa03ac76b039601d472b837480eb36546ce802f198a12bc1f68da10db601d42a38b1c80eb36847f09113163900be0178074806f42a4697402f82ba03940708d2f005e04a40bb80250046037c6cb8d951b3a2f2c0908d4702ea366c2bd80bd045a0fb46d085ef1f82368c2e8820d111635c440380370b6a3b6c3f3885506fe3d14270861a845b037c6cb802f025204842bd845b1f9105d60ae802501be38c46cb40e581ca038c01280df1b2e05dc6ca81291b3a2f2c1e283d307ae05d20aec0df1b2e05dc094815d005e2f2c090803b021a130434d86a329621c4ca0640df82ee36540948d9d02ba00bc2ab83c901be128426080e5022e33e42689413104a1fb43ab8bed27a63d146cf86f31b31037e0ae822d18e2099406f8cf884cb00040ae822d18e24b9c333802f025236740bb8d950792134456784791b3610b41ef8d2f024203848be9008845b04a46ce81771b2a0f2401782651b3611e411643afa1f63d22132c1291b3a05dc6ca83c9005e155c21d80b908d2201c08b87f127ae33e2116c11704ca33e20bbc1771c6a366a0bbc22d1b2e04a46ce843b079a05dc4018117024233e46a384d1030e0eba0bbc22d1b2e04a46ce8121211a351a0bacd9b1b42113c2f1415d82ea05746388177005e04a43b5417582ba31c40ba8d2f02b200bc0948d9d022e33e406e8557179610742148d990ae2367c28a84cf088620e2263c001297d001e210800708d105760ae87a51b3600bc36c8d95098e04a46ce81590aae06b42bd88571b2e0f3421d8075030e2ddc26883af0eed215e1f18fb48f4b1b643c3cd9500020fbc5d344c7816a131a36cc6d9016a057236cc075005e00c40ac855700e21cec3be8b77098f072c6a340df81be528a239c3e31b2d08b61f1822c875f1fb43ab83af001e044a017c1291b3a00bc444928e87bf46dc0f843dd883a31c2017c02f045b0004625402f825236741ee83ed1b2e08b41ee802f07da365a017c38b1b2a0f140948d9d005e366c25081f10fe620ac278856102b90f76094802f07ba0e2c1ff43dd82520f7436c838b15890f766d088eb1442041c6d08129005e0e2c847942506ea418c73243758a8610ba0c1c5610ab2351c7348d9e805f04a40178d9707ba2f2c260869b0d4652c2017c129196a367425081211a8e00bc6ca908f07920d5447283df1b3e11cc2aa8183034a06a46978cf901ba134408987590ec21f94416837501d613ca017c11708323664220842718e631c41ca838b024201440948d9d19f2134408783d11b42351c67c8187016a000408081071f26400c6b88d8f005e45c413687390e6a21d476d9117052a3d146c987a51b1910fe1bf814f09e90f7e7d48d9707922b3c26884cd19f2367c0d4939484cb1344567415d8242351a039c0b9293e01c2003c4391b3100060038d9d00020f7c0668d9b0166027c06080c918e2351c2b080731b2a09940ac816502ba331469787870faa366428684391bde467a132c0c118e203346cd80731b2a001c6ce80c91a8e15841ef80b323423ec439f407380e624746cb4073819a366c21d80c91a8e030463880071b3a00041ef908d100e20143f887fd0e6e4574662807300060ebc116c4d100eb045c67c4073818231c40648d4722ba3314059809f00e201cc0ac815d0a1a1f546974007800203346cd80b3000e365c028843b018231c41168d9504ca364c03a83fd1b422fcc40387f105961c142ea42658192351c0658d8f00b60f7c0668d9b01660a640c48ea6845b0fcc03ac3df001901ce059809f22ba01c4845843e800f0f7c1f5800c800303346cd8d9f0002157400340019b3e00046cb80c118e2001c02d8051019a366c1ef8ff7045a03346cd843d07be032c6c78299052a364c6c68073100e20143f887fd0e6e01d46cc835b27a6215c20184d51a5e143467c830502ad01d605980a10c9245c46b881e7207242241308305135e01d2116cda312ba016c02880cd1b360f7c14d8ff7000d00061168d9f019a366c21e80010e7e203413240019b3e00042638d9906ca) (q (ReplayFast.packedGroup 6 0x34bc5f6922519f1050600881410336365a0a0c0831b2a1dec3f88d9f01db037c0f840e78a1a105a05fc12f0021025e1e3843b0117460c26a87610fee3f3a041c011005e33142108c710832003c0b28037825e351a008c03718e2055c0458159002234bc0418d9f032200bc66280d9006e31c46ce8f990e9a1d5c9ed8cf9083a366c431846c8117025c01b8c710106367c0088d2f1b3a00bc662841d084213246cd8d9507a61564257808b09e213d426786c100ea33e4275811902b6351a045c02f198a036441388250e9e1d5c7cc93db02b6022a04bc03718e2020c6cf8d9d005e33146cb84cd083a10846cd8d9503e251b49e64083806e31c42108d95083a366c6ce802f198a020c6cb93cd0fc61f9c3f6880727ae4234045c46d19f1020e01b8c71012e020c042802f198a36742108d95095e00d420e8d9b07a61324211808b002234bc06c8365017e35c40738f99128e1d541f687eb1b4216d41bf40e79b2a36746cd83d300ba00bc662815b1a8e067c08c8cf9009a063407383ed1ee6448c6c7818f1b45039e0178cc502b6351c6b88d9d1b2a12bc26480011b42173c80285b5162a295c2a3813b1cf22bfa05fc03718e2025c042802f198a367421084c9002234bc0008bcb050e21e405f815b1a8e067c2ba9005251d02fe01b8c71012e021405f4097805e33146ce803718e210846ca84af006a10746cd83d3002234bc06c80010072021c0ac8f990eaa1fac1bf85a3041e00bc01b8c71084213246ca8001198a004469780d9083a366c01c808702b2025c6a3842317961bc42ba81711b3a3e6401a83d3095e1d543f5837706b20dfc3a687630a7a10046b885b71c4e03b409f4097805e33146ce80111a5e03647cc8751030a218c6cd809703520832045c03718e236740178cc501ce022c257815681cf00dc638802f198a00d40ab408b85ee00bc66280111a5e00dc63880e71a8e05043b387510116055e2108d94811700043a0808b005e33140088d2f01b200dc6388d9d1f32056403480391dd6091c206932f061d0506045850d05ee00bc66280111a5e03640a080ed831a0dea045c2f7002234bc01b8c711b3a00bc66280010842365401a84af01ce351c3a0808b1cca10746cb8d9b279a1f8c3f693d706f5039e06c815b22f23e22045c011006e31c4034840f011600e4997408b84aa01ce1958310802300dc63880690002022c6cf84570a420694058801102b245f40aa8023002e009407680871e1240ec21182471fa60ab44909080802301cc6cd8d9d006e31c40458d9f08ae14842108d9507a600bc66284af006a069400080690162039c67c80d71f321d343aa87970fda1fac9eb8d971f3e0ddc008815722be05cc6a3856124cd055e319829305ee09541228d8c81cf00dc638808b1b3e4f3c0b98d470a42055c0738457084236540d2800100d202c40398d9b1b3a00e4211822d1e12095427c8fd3110508b61e9802f198a12bc01a835306ca0ddc6cb816b8fce03a6403908c811701cc6cd803718e236742ac808b02d605cc6a3818b017a06dc3bf880d01d221c20b5c08b006e31c405fcd9d005e33142108d95099212bc4ad408b806e31c40398d9b1b3a156421e802f198a05642108d95006a12bc1e9808b08d2201c3f38829087d022e0398d9b1b3a00dc6388159080210846ca83d3005e331401a8eeb0ab210f409b808b011202f405f8d471b1e046413e828519f236346b884cf03c22a54247816a80e70f7401bcd9d005e3314035802d00e6351c05a8165006e003c6cf822d1a5e10646ca84af059a33e498d85570ce108b60398d47006e367c0178cc502ca003c6ce820d0352025c3a8822c812f1dec12e407380e60d947188073098e11540358d9d005e33146cd800f02c234bc08c8cf91cae025c6cf8f9f0a4226347274097817210f4267844880e736746cb80971b2a10646cd83cd00e5025e6cb8d9d012e046467c802f198a0f240bb80730767390c6cf40979b3a0f14039841907f636546d0809706f7046467c40979b2e0d540178cc5095e0144016805b0002035c26881771b3e067c258912d0766025c2ea91611f4646fc3ac87611b1a1f9441681e106f62b7c27944b1895e00b489c87ee82ef4f6c3ae902a80e7365c6ce802f198a366c00780b902b20584697811919f205dc5dd8d9f0ab201ca0bbcbcb0aae01cc6cf85210aea45f4012889b1ca901ce21d8bed1e8100de0178cc51b3a02d40c581650ab6003c0db84190ef636543f8902b02ed003e0178cc5001e035c67c80d9006d003e0078001297e01ca236c1191a8d01ce6cd8d97087611b46ce84b101d200bc662802d00e503a61e680e91b2d12c6236800f1b3602e40178cc5005a000403887390ea203f425883c5174d12c6007802f198a00b46cd8d9d1b3202e4038873f101a10e4000846909ba407ca5f8d9688db136c007836f1b3600bc6628bcd025e351c08f8cf908da365c21d84b11b32135c0c38fc689af01a46cd80b90aae15746cf84570ce234bc026802f198a00b400080711de204f414990791b2512c621d8187009a02e4016805b06b601c46928fc70e721cd42af8edb0e461f84878840509a6135c2c6885888db003c0978d47023e33e40c38d9b005e33148de8d9f0aba3f1a007cd9b005e33140168bcd1b2a468439c87350ea23b6c3f0800f078a0f1c1e983d51b2e) (ReplayFast.packedGroup 6 0x3664221802f198a0f1401c8d9700ea365401a835708d2201c1f587e72796367203ac47300730f140088d9906b600140038d9b0aba02f42218469100e022c3f893fa800f001c1fc8007000a062c0178cc5011a00e4638915d1f8e1ce429f8edb21e2213a01cc007007200140c580111b3200bc66280911b2e02fc5008edb00e902460488006811b001c0088d991c6a36541ab802f198a0014221809318e202446cb9483011902460008bcb0121024e1ab915d1616100a048c44f08524632046c0390022366400284430316018402880bf1e7101d608f80df07bd001e6ce802f198a00446cc80051c6a365403a8d2f2152001a03ac0d902b614547cc9177204100e60028001007201d40458cb91b2d022e06f800480eb0f9c1fc8d97099a367201cc0111b3238d46ca8357000a00bc6628039078a0f9c1fc8d9726ea367201cc03919f201d46c782931c6a36540178cc501160364697806503423dc46cb8acf079203a2045c03919f201d46c78f911ae2024c0468e351b2a00140c580111b3200bc66280010116363486182a103c2364c6d191631f1a41dc3be806500c6155c62681b6811700e467c80751b1e0a4c71a8d95000a00bc66280670116368c1538d93034e3dc46cb809102ba03a608f8d9c812300bc662815902ca3e84638408b802236640028443005e331404a90770342155c697815b142901d60008299052a0a6c6c98d8d1b46019c7c640399c6a365400283e518e23c140178cc501ae00446cc8443078a0f9c0458d96801f019400082930162114c6d182a705421a946c940059b3e01d40088d99000a11046cb84391b360f9c00381a9285a3ea2003c02f035a04d2002c0751b3e001400380911b35001e3c380071b4601d46ce8005078a0f241eb8d9717f23682002c0071b4603a46c980751b3e06b4017800101da001400790c3007246fa002c0751b3a367c0178cc5009a00140288cf91b2e215c6ca84af02ad03b66cf8075035a00bc05e80b50176366c6388d8f00c6025401cc1a90269003e6cf80071b46117c0748d93031201d46ce80111b3201840178cc500021d1479c88470fce1cdc3bb800f18e2018c01c80ed02b634bc0d280b1055e363c19981b90aae158402b8d9b1c5e0fbc6cb93cd1b2903b60c480111b32018442387770e8a1f9c7cd81751f4a155c6c78d9b20ee0fbc09f8d94801f06240178cc502ca003c80e8175036a09846c783311fb9001e0768d95000e31c471a800e800f03b46ca80751b3e001c0488140800f03b46ca80e91b260a9c03a8d9d1b3e215c6cb8051000e05062138d9a800f00446cc8061017a1584a1a880d000d03b603a8d9d005e331425780ed009a001467c8d2518e205040abc0111b320d5c0178cc5006a0ddc3f187e90fc21d4c20180fd0a1a05640ad92251a5d03b60088d9900c203a46c98189054e00bc66280ed028231c405a8c111e7105061e28f0481db01d46ce80e91b2600bc66284af06de03b405e80b50176366c6388d8f1d7210a46d0813f0fc61fb47838d9707ce3e446b885cf0992523209fc0111b320d5c0178cc5095e00d41bb40ed802236640308189054e0d5c0178cc5095e00d43a287e706ed03a60178cc500ea36740768d95095e367c00080e91b463efc7e98c7100ca349406c8d2e81d300bc66280ed1b2a00d46cf81ab000203a422890bd1b1a01d40d682a1027e3f5403280631a5e05e46298c71113a3bc209fc0111b32363431d8d951b1e04fc7718d71215e1e84400821e827f363415080111b3218ec6ce8d951b420f5c09f8d9707ce003209fcf070ba64ae2076ce3501d3003c63880751b3a366c2b080bd1b3e00bc662809101da365c0748d9502d64f32074c0751b3a366c0008d9f001e31c40318fd31b46024405e856101da365c0088d9906b603a46d083f5010503a685687f101d103b600080631fa6368c0d580111b32116c07680b1217a0a4c1568d8d1b1e11bc4058c6510763654336835d07c63f2a048cd9d078a0f4c1e68d951f6a365a03acd9f00ea0244041c00f010503b600880011f7e06ac85e88f68123367c03a80010121003e0178cc502ca003a05fc0b501073c14638407587e614141fc807507fa36540088d991b3602f41e28d971b42020c69781a517e6201c40287f10ffa0b2c8cf85d50a1a4d62041c8eb002236646cd80bd005e331401a835b088201440308001179a03640ad800f18e202fc111888b0106363c6d18d71055e3f4c87485b51b261f8ca1c8ed10e3a18cc6c681dd04fa096a05fc15b030a036405e803506b601440308807100a20243f887e70e461d943be93d305960de42c4813f09121ad42d881b70abe388a041c0111b320004111888b1b1e368c1578f1a80eb0fac22d83bb000200bc04191bd002210bc51680751612142a041c45b0ad63d2a008c08318e202fc6a3802f198a059400782650021020e0418d9703360042041c0bf1a8e10746cd80831b2a055c697805d030a063c0c880ed028201a40008293016206ac6c982a721860a646d18d8f0c9209f4509825a832300bc05f815702f5063e1e3843b00a24a7a0abc0ed084600445e586f10ada19c2076c41d1b36020c6ca83c7087602fc6a380bd1b3e157423488070fe203b20a0c41d1b36020c6ca83c7087602fc6a380bd005e331422b84091b3e05040c5855d036e11a40ac815b1006)))) (q (q (ReplayFast.packedGroup 6 0x4d440d38025019a02c20cec00726a2069c34c83d9033906e617a80cd0e921064a3c821128b106ae00390b30d361a449a8841b28a1069e2a5844d08a616aa0cec0250d0242ca003d155028a152c389800724be43dc386869b0a4a4fc4854819903aa1d240ce94250c5251620ced25f05e9001e0ea8b790a961c4c0038c95034d001e0ce814521661a6c9f890a703560adc859869b0a9614949fe8699252e45540a28713025a04bc2bc802f280e004c5b984790c4e001a0d5d0b30d3622920d3c12f0af105160eb81a7028a152c38981ab0e1a3dd450741ab8a963dd40d581a7028a1c4c507834e836f01244f0414d829a1a020d5d351028a0abc7fd41a783ae11d49a8414596f206dc0d587130a961e445bc8607206e05140d38327037206fc9d2812b1de506e649590f4836f1e4456185a483571c4c70c93f0834f1c4c7208a672749068626084c90d46125c24990a08337267c43f4195872225aa0c7c391031d064622d8906831f18847f041858c3e129a0c1c4d50ff105ce91785c882d734dc4de8d5882bb04ec528415796e6274c1d489be828324a451d81b1130d04fe190830881db14e457740e9848e172a06fc1d9038a29845a180b081873f441ca8e9315f902fe214817c814f136c26f935d0019024e35a83ad276d01d638a86a90ce62984a3e86bf00e902463608a28811b198c35481ef0d9634c4009408ba80a0032043c5a1072a198c27d8109196a248c932808724d226ea041c21d000101d62c7865d14fe302ca228e1f04b2436c1f0888080730444a028a1e806f02143fa8bd4805f00dc0178039148a2ab44f04039806e37dc0174037805e083c46882f501d60b5462c8b0713c100be16a8a63041e180417a8d76804b152c85982bb21ed00460e48715005e4ccc00880251c5223cc01b834f0f62283a01bd3330e2a481456a871505ae4d84504402f95c61c5437786670cbe307c0178ec30d361a7c35189fd041e01d47a88f57210e00e434d8a7905563d647ad80370bed01d63338ae30cbe00bc38a86ef183e3b0c107869b13fa01d40e482c706a101d634d871500c601ec040933f223e01d43858709069e154c2a882b9018501d638a9361042e3b9201bc037030100e688f82c926b500de87c8523085d00ce11386bf223500be01780a1266227dc47994d5005e073403d81810e2a0cfa017d33111e600bc35d82f326c500be01788f313ee4cc4058871526c24e5c37780370cbe307c333865515c618a4a12801100661c2435681c92332029c177928f007218040759019207900e60998d8880670ae43208d23025a0d3a017c8f313ee4cc4058871526c24e5c019802e806f4184761402f95c600bc07589e0806723cc998936115c63a642a486d30cd227843338997040a0b8c3dc885d134a0a7444b402f8cbe199c5719425133227a47f589e2804b1c545ea93570cce4bbc8a791dd1c320aa44fb8ede80232b8c38a820f010a199c9778c3f1c3224ec902840913ee11849d284f70519003e38a91b4800f00049f18636800b02841578bb48003001c26380051b3a00046cd8007002236640178cc51b2a00d41ab83d3095e0ddc89387e30fd214343f0882b29d218cc00783ed1b42151c27a85570305003e0088001150100160028036800300146a3812f1c6a00146a3837b1b3a365400383e70002145c6b8802f198a035c02680111b320d5c01a80051a8e018401287210eb2003a012c0111b320d5c0178cc5095e00d401281fd06f900960178cc5000a351c3f18757001f4f6c1d94007800a351c08c8d97000a351c67c800709a204bc6ce4007805e331467c80d7002236646cb835b088201440028d4700c200e49e980070eb21ff439b908b080a143431980251b3e1454697800f02b205cc638802d00e202dc03b87211b1e09840ee823d26423632007c0051a8e06640ca802f198a035c0088d99088201840aa812f1b3a05dc1e683d11b2a366c6d09003084e003c6c7916718e100966cb80111b3233e401c80070eb21ff4845850d0ebe1f4c39b876527a600146a38001033e00cc8df8d8d010601d43828d93011634bc0a9915f002e009456e408b853e0cc40c682f9063d020e0ac808b010634ba045c159000a351c0178cc500ca05cc9b28c711b1e00b405b8070810700146a3819f000246fc6c6802f198a035c7eb89848067365c0088d9906b6110467c8039076e001c3ac87fd080a162c845875f0fa64f4c1e28001179a368c47b866b0bb218d428b8d710066144c6974075800a351c0cf8001011900ce02880111b3201840178cc501ae0d6c019872103ba00146a3819f08821ff420286332116143400080751b26064c041808b011b076c2b9856f1b360f346ce408b805e33140198737000a351c0ac817318e207ec03b408386620c7c17b81c902a901d618290fc800f00446cc8d9719f200e49e983c506b611040178cc501ae01440028d4700c200045e591831e8a51ac6cf8d2f1b26145c6b88033000e10143ff872303ba07846c6878d214e0acc18282db06820d14381897105061bc2003c00100ca3f4c0028d4700222f2c3198006807300bc66280d7002236641ad8441000a351c0008bcb0fde1fcc3fe85eb080a460c7a2946b0c66367c6978d9300ca3f4c003c8f70f1a429c18283450e0607ca002c005000e020a002c005000e366c2ae80bd0022) (ReplayFast.packedGroup 6 0x27520dcc1b3125e02fc079807313b626d40d8853720e205bc0358169026e2724703836f0372265c13786df18f227520dcd06f01c61e2a0d9c07313b602fc079810713924a944e841459e1e02fa07dc195001903de8b9802e817f02fc03989db01ee27ac4e886b901f645cc4f085010986421424189d50a5e471444b8711288103ee0fc80bf01ee27aca3d86ab0d761c4407d836f072e0e5410989e1041e07ac9298ee70cce12ec4f381d90c5503ee05f8501099103de05f80eb13c245cc1ca81f912d62eb205fc07313b6272407b89eb13863de449780fb136a004c70892a110fa221c0fc87c90fbe4aec05f807313b63de449780eb0dca27844ea80d506de417207dc0f713d6012457189e081ef03dc4e4807326be278407d892f028a07820d7d09d13a10516039817117ce042c9c790c681ef272403989db13a203dca07892e827324bc4e480fb81f2274403992a513b503de07b89b503920f6a07bc9c913a201cc4ed86a702e204e44ea8145125e06e40d681af036644dc4d28711047a07e44e8807313b6272400687110d764a9407d80f717ce265c9c781fb13c2198ca0089e504761f3c3ee92888477265c4e4807313b613a40b888c1117e20644118e6f054a0dbc1b8854101aa173476789e715ce160c11d88b4847b26940398171115e431a0dcc07313b6272400684e903724354189925f0a7a450c89a82e283c31b4c4d241b99392003409c89d500e6276c0b889d1028a24bc27488c303f206e43ec87dd0f8e211473791ff228648e41b789e10a7a118c3319049147226820dcc07313b60cdc18986a702e22724388925f037214f44d291430dc221144578876828b06c407c909d10361f7c3ba87bd06760cdc90e8ee105d104e603989db13a2272400684e9118222fc29f81450f761f7411e892f036203e47fc847f06760cdc174846708ca04e40f0904e847b01cc4ed81710dbe00344e8814510ee272429f848509d208f41b78e7110221f1c74a881d108238243eb9143080227940d68f1102162b9c4f0861f1dd108f632a807313b6272400689d10a7e12142748171046e1f5c4f2916f13c247fc08588111d2a306211bc81f104220c44218ec6828b01cc4ed89c90a7e12142748171103220d44228e6f23fe0dbc4f086631d8d02fe4d29289132d01ce4e8814500e627ac00980bf029e278432e892f209a27240b181f9175a4a8426284e7001907b60f68a0c811b1b940464175831205d209fd25d027d07f605681fc814f1c6c05340e381c636aa0c6c18d283d08b67498a2083db19d40f6422382e2205210fc6570b7108562e383ca841b4ccc545420b82662d02092c71b024907f605790f483e7012c10a40a7813e329a039c9d10d7607f44d285070e2e001c4ea88c303e604dc05389c9038617042a680730a0e230c2e0853d0d72001c4ea8489201a02fc49785330dbe1ecc3de8e950e564b84200820b0c3e27842c38bef13cd082e28388c30b8215340e1800713aa122435d81fd134a1c5c36f89e516c2162c4f089e70cba438454340a78d721b7c05f892f24ee2b8407c87bb1032456c05384df13c200342c28a2b13c907ce00389d5091207f44d28507017e24bc29988c30416272493b87b31d2a07cc28d420b89121aec28387170386170452e853d0a9a146c4198e8b00e70b940798e7f21da502435181d50162082c03941fd8a0e02fc497800713aa14cc0a289b5118604ec18a89d109123a5c0f9c53d0b8107c607c8487027629549829072817f02fc0dbc1cb234d02fe00389d5001a02fc4f586b3036e272429884ed0d8e21f44e88eab0f8e39bc8ff836f13c24a0413b41b7828a02fc38994410cce198c01740bf91de072c0a282f506da02fc75582e501e60f6a05fc14505ea274400389d50d761a9c389881f22ca072c84d86050a7a153405f857f136e272429891a7001a0b8415289e50c3e4fe40f840bf83961c4c2df800713aa05140db86a31c9a272429882f50d4e3e3c84d853d0d7645943028c290396207c4e8800d017e0a9418189e50c3e2dfc0f8c73113c106de0a282f52136153c61488c30d761c4c5138910828b1c6c0eb814505e6428c28394030afa0fec7249109002e39720a2c9eb028a27240f88163036d07c6a02800d13a2139c7a6414593a205144f581f3090a07f449780f90a7249dc17985071ad61eec3de90a313ca20645b084b513c2137c0f841fd828a19bc4f5414593a20514826892e828b128470686b303fa151c361887d0f8e20c40e8814513aa38cc29e874a83fb4f9c4f58049146a27820f9c6df028a27520f8c6250019078629b826d25e1076e16a8db283b319cca2b934904920b620e2c1ef068506fe1b7872e80eb19cc35f800f00e9031e32f8e77018e31e20dcc6f11372108c83d41ab8d5244fa0d3c8f52182069c97a8ab6834f1b7c37086dd16aa29dc1c48b74833b08dc171414d8bba4d5435b402599a21b446704007800e24fc33f854b0e26252c5a18b79029a4fc40d18024829b001c49f867f0a961c4c4a58b4316f205347bd8025922200920a6c695028a152c3898007129624fc5a186bf16f2098c9a8886b0f8a3d0a012c26326a1001e01280070a0e5142012c1ab000e4d440d3854b004a02ac3408643029900960d5800726a251440a2854b033a009434d87010a4a4fc485485050c5e06e2012cb79000e)) (q (ReplayFast.packedGroup 6 0x4047c5821796b62cd452284e523b1082635d820901f61afc35d8b730e2a1a4452792f70f7221348d9948716dd082635f86bb0d5a2dcc52780fb167e2dd410e92f705e21b742c587b90f6621344299247236612142698b6f163a177c9938611158d05b65ab821d13b1042e5b989d7157614fc08541559a560ba2085c08313a503de38a8a61042e02c2047d31924862142046c45115710226192870d012a3c4a030c15502a6005c14e405f864a1c54467824f23764e9c03c830d034a267a02dca331c0d00de079803680b30e9c1d68ace80170a9403982ef05c20a9402c887d228a246c005934905922332005c8d700be0b8470587cb1d160a94399805910fa1acc36287c1275e08bc044800b011e016c93d88a91f39016e02f82a505c2382c3e5820900b221f435986c50e661f049d7822f1175016686881f900b6016467e82ee80b343440fc80590f920a9435986c5153a09ca02dd0d100b6018415b88c680c30bbc15281f900c2446454e80591dda003202dc05b00c343444668205122d016e3d182ef0b2241d40fc82e100b6017c4668f15021501663e491c111ae3aac940805880bb197c20588490c95016602c82e1054a017475583310d820b9407980f680b30b8444387df1d560bbc02c824f0b3a4a04658405d8f920bbc02c808d00ba47044698061038a23b2030c0eb054901760468831054a0174030902d02da09e4075890284f30bbc1c487c9054a09ce075831082db02340f782ef0b2201640e282cc811b09e404681f905f205b40fc87a305c20a94360805b00be09cc16280fa85f31e8c170805b00be231c13982c5116d09e63d182e100b6245c17c88c704f222da17cc9170f46016c02f8fe702db018402e8831205a23243e4876f05de016c8e0816d118a1b94450408d90621f243b782a500ba018402d808d0f460b8402d805f05f23f6c45b42f985de03541b782a5223220c43e3805d00c240b4484800d000e13b40b88e6f11fd0bbe15282e10662004a170c2a511ba0bbc15282e102021acc70886c50c3225ac006839111e2138447f42e191ba0b8417c4311a382235217cc2a505df012448b42e190fa3aac3b782a505c2233497b807285c3017402d82e305ca07e407981ef22e622c40b688f0859b1f248e08eab0ede017402d88a305c605b40fc907511a5023646391c102da40b446288a1011a2322165c1ff02010b2602d805f058a07fc30e42a5924a1c4415242c7878e003215dd06f049e0b7c186832d03350ade0ff88b6854f141c09c42a58d4e1e9c37841cf8cbe10b421a8081039d0a8676a8000853f02144ca914e853b2b746a7830c852b3cfc148428d80524cbca274287a586084a0e7c069039d0a1655b8b67243a260a141c98f03e909de48081ef262109be0de834e84cb2e1c3784263899200fc7f8425d833e394a12cc55b136109560ff8203148903d636f80f48493013ca0a424589be0032105c21d00023b948d8834a83af3f4c1a74087848a021c00991050416091400981d725e609240438a0b048909260438245002601b47f741d583aa11f4a064087849213840438b18849309240438b4f1665021e009824904b209540438547185d096632b803884ab091436f86dd000e0962124d155048b384c5a784db0a8e441c5d680f303f246448c281c7801a13bc1244087969e095412280870dea071c00684e71669095612a831684b32c8c2708b00810f053c12c824504ba098c132808712c509961318533010e2c82131c95f12a9097612c824509c209742998b030a66021c5a5425d92b6021c4bc42598026136c1228255062e423c355871b084a3c7a12ac245280a004a122c2451ba605c426d854707364212124d2cb0019091626d8171020e13241248b4f0489092627784e526f62b3a122c395121908f62f38fb3252d08ee0a3859d11363e1c32f8add0df61932104c6b31d16204c17185450d8907ee29c81e181f206be10182e90f5a12943dd416f840604020b4c50326b904060858100828b03ec023813985e62222085c0fb1862011a07dc9eb00e706cc03989db017e03cc94389c9220e31540a784ef01f62782080c1b30271038e05f80f305ca02fc079807313b61eec40c80e3035e2722071c6ab0b4a011e0d9892f00e6276c29b80bf01e626d40d881010caa07840858ae7126207ec0b4816f026e01ac0a28eab0fb20cec19b82bf06260a4418580470412004c07188a70a0227aa0fdc0bf01e641c2085c1010dc606cc4da807313b624bc0d88537017e03cc46181fb241a08ec4cb810b04de27840b7907524321dc211dc1e100e6276c0d9892f136a06c429b80bf01e60b9490887bb057e1dcc94d889083f707840d980bf03f608ec50e80e319f908ee4e481fb13aa121c08086e300e6276c0d9892f136a06c429b80bf01e6265c61c810b04de2784894882e83f701cc4ed80bf01e606cc4e4928713d61a9c0f081010caa0e2408589e10b22301c35d8b2683c306cc4da807313b624bc0d880bf01e626941728eab0fb20c5419b410180e6276c0d9892f0a6e02fc0798101246e2692080c07313b606cc49780bf01e614dc08089e703731b7472c4101836624bc05f80f300e6276c4da81b10a6e41c40b7806b02d204dc0dc8101132e093c3c5830d03f2434a080c0bf036626d4080806b00e6276c49781b10a6e03cc13786df0896) (q (ReplayFast.packedGroup 6 0x1c07b90190a8e1c5438686b3010e0c4c8e686c31d3616ca0a8c00715c601242a380f720324bb410b871502a205b210bc49503a705c4617415181ee0ca42d38527212e0544011801715c64bb4024800701ee01b480c85470e2a0be4a20841f235905b64a5870b0d021a6c13940f795c6001c02480f70247085c4f040f795c60c94a4780490d66082498c85530aa214f438a87090622001c9d28b2d069e2ecc0d681d30262048c12e8547010e03dc84282b9032e05c46d38e7502d90c461048ac885f3021c0b891cc85e3232c31782ef8d7e16ba170c22f29650b4e97b90a51e610b3636f8fde8357062414c81750efa06aa164c21d0d6a0b8c3dc87b310a61efc2f042c1850210ca15bc66325650a960a992b100c10a762778b0c8017002c7d1429380163b3a133c00b225d097e005918a8493002c76c409b8016026a0f0c00b0e3906ae00587468347002c423402b80562faa0ccc5331dfe3a5409d851d05fd065e31480530c55062e55286ed2801061632d8e2c82ef068c0d2925e82c349dc07c922280e305845a589d502ee2a6c179868d00e22d320bbc177160605845a589d5029a06142838b45164a4a9407c896d031628dc0cb8ced169a0c5442f81f514c9065e3088d1a83172c0c5a28b25254a03e40c5896c830b05845a58711201a06143028b4d13aa087467788b9146d062e0b081ef169505de0b08b4b0e221aec35383f10a022a6c9b7818513aa18145a6821d19de28dc33286f082d30784080416197ce05840a68b03146e0dcc7a3876c82c3140448585a3029a0f1409c900d0c0a2754315939b16a2426432f86731512095c33b82d8829b05845aa800d029a28ac2818169169a2d2c2c289d50406060c0bb8b03031638da0bbc14d02d22d2c5158b4d0b0a140c4ea82030306223c71b414d829a4d7c5a5414d8e2205349c181771d66065c5a64177829a2d4432b938302e230ac4ea414d82ee2d342848585201a18144ea914b0f721ecc42987bf0299065e2c289d522962c943d986b50e56062e2418d2883071b8c65041778e22188c2fc416182c204f20b5c0f9220d058600688e9071a2d344b586af1df61b14079887d1d560b8c0fc911922e62d44581888f243d04f60758b4a826b28dc3428b4a81fb1c4c354911918061a8434c85931e024dcc7e140d9a42e143a03bc5050c0d017e192805f08b101c6572808280a7142409c402b91c62e1a001cf05190600ac04f80a30166033406580c91bae36d406c805300ee04a408b80711ab234246ec8561190603f40ac816b0faa395c2868dd50872000c4028e4a80071ff439b84030006250207ec187200e00c47918dcc80ef00ac02980d90192356406580cd01663c1464190d719a601dc9e4901d0e721cec3a8877d027a342409a80d716ee03f42ab84a11ce6142a09ecc8319a6407439d877d1bae047c6ec85611f4a062c6ed8fb51cae37341e98ada81b3374401580cd1bae03646ec80e5879a003206cc00b0056014c0668dd7087601440648d59019636d40598f051906047c0948d0919a6061c01d8ddb00ee06ac80e83330e6a371c42387050536377203bcdb5190601c6130826d04ce3cec6be406f8016061c06b90f11db21d6476d87370ef601bc16081b48077061c2ae81828057002c7828c8300ae145c5d3803b1afa3734669802b1bb601c46e8844701ca1ce43bd80771bb2047c0978d0919ee35649e480d709aa02d48bf901d036a3b646da826106620a4c169407786aa12bc1e4817711ca342408c8d5880e300ac6ed80570076005c5d38f0500ee01c46e68cd31bb212bc64180d9023234249ed87590ffa1d3c8bd8d370332054c72b850d1baa0d5c221840281b3334c6ec8c831ab2062c2ad8fc680ef00ac6ed80570076334c5d38dcd003600647828c83025e4f241dd8e571c62065c6ea8dd71e0634da038c057003601dc1dd402b80ae006c0158fb31ba100ae7828ba700ae005c00d803b00e200ac6e6808d1bb204bc9d4408d87920032038ccd31b9a320c0ac93c902c204bc08c819f1a6e3764684815322fa14346ea8fb31ba20f242688f5e8057015c00d808d00560eec6e8402b80ae00ec6698ba71b9a00ac00b801500323c1464183550492356405a80711a6e06940a9917d0a1a37542208a7d080501c60058f051906015c00c8015174e373401d8cd30492356405a83550a2e35f401580d904be376408f8d0900e21cd409e90e71b8e3b5c000425f895e3492124c12f1bb24264a15408d88b611446e882491bad01de02b803b174e3c1403b8179025e072c6ec84c910d22af203bc159015e015c01d8cd3174e373428b8d7d0056005400c8f051906065c6e882491bae02346ed80e50e72457403b91711ab209846da81c905a503963f88edb2056376408f80e51a1109265d382c71b99065e0058437015e3734641845508ba116c2278dd51bb6375c1ab80b923421cd43f084050c66349c12f83051b8e065c12493ff000109e614a92c683573c140948c8321ae3f14669411584062db2019c6bf0d762dcc35686990d221a7434d8101167e08740d582f501063b949ff8033227608941849407015602bc0118027266a29dc5ba811507860bb42c58d031b821f0426990d883571aec35f8b7302022cfc1048b550dbe122471b81ab16dd09ce2a88bc50e19082634885a5000e1c5434882090092) (ReplayFast.packedGroup 6 0x1eac0c0807b133d044609f9047206a23ec26d811103962bea0b6c0eb1625056e354865d1f1d04fe0a7800722aa04fa0a8c6c1216d008601084791ec904fe2878c9e824b28dc5329289153503be95080c584d232b2019c691018a271c01980ed8022004a019c0c5000e1aec35f8b73264a2dd42c586bb018a001c35f8b73160a491c3d98033149e4bdc4f540df94464a2452c40c581be03bc0758b1301be004400980c501de1ab4363887b103a21f47558b0d0d7e03b457c8b17160603d4171853f21e607e488c8aa08247121459a40ef81be03ac0088013018a05c4356865f0246121c07786c710fa22143e38831108a12cc1b78b5b197a2cd2077c171018a037c0758123090e1ab4363887d1d561f1c259836f01dd048e00880130cbe03b434c8123111e159c75587c7135612ca091c011002603b45a540ef81be0044009865f0d324bfa076c6990d361edc37f906681c32cf450c92a481bf1aec58e80df0d761afc5b980c502e21ab45b38101167e121407080ed16ea1b742c588370d1e20643de84b525ee47ac0f78a4e81db1aec59f892702021afc5b9869d03ca020c17a8e6700be082409b8b55149e3cd490492f681c31aec35f8b7302022cfc5b386ad14ee503c4c180e103ca485404140e18dc212145ba82771179037e06f86bb16dd037e35d89eb0d761afc5b980d9160a1a2c30582030b0a1a6406f848527360b2458d86690f6d037e35d8b3e81b338dc371909e818b1aec94740ab84a6220a052ca772896260a030c1971ce500e68138bb70c7e09c2008cae30e2a00e400880ab015a0ca40de80610d221afc44d80870d02315438680f3034a05ea030c039002206f438a80ad013e029467581a502f603cc030889b010e3152030c039002206f404f80a5015a33ac0d2817b01e6012435980610d56287c44f406d9d96385c0d286910e15004601c81c900720044030806d018a07d480d80df02f63adc07780d9063a0e4a06fc039020e0044030806d018a036602481712702074a062c0610072004438a889b0cbe3a0c348896101120734742807b030203844288c2081131c544cf839f154501b601c81c900da00e438a8ad1069e4e9403b86911c2d01de385845f0e1101b601c81c90072021401c8325002221ba030c03900221c5463081d100c201b403b90370a9a4e9478983b1069d01de01c8c6100c2181c2b5806d00221c540e88089010a406a036c1d118c21c5404f80ad065209bc61a8077011e1a443c040618072318400880c500c20c9c1928911097e40dc03d901080c31b0401c80c500da004438a87090e1a3904652869d240a15343149425280a043c1e0806101420aa409f84bf085210ac10a40619c823184488806105ad031638a83291ea209ba036c71503a2037c6308911206e153438280b100c301ec09240398e2a0044036806101b2048c1dc86b30d8200e4a1287b4807303140918049007203b45b889a2818b03643608715002201b4030812307725094024921700720312091d40500d903662a3806d00920364043812281b3021c06c92ed01db004403683c5029a1b7c02486b301b640d206cc71501b1031602480ec80c30544192806d0022031498f815b00c2054c011825b280a3f920adc151018a4c7c192871511c1048e24580ec818b054402483252672031409141518e2a0c945d980d98a8e021c024921701d901b602480d90e2a485c08880d90e2a485c024806d0d820844076c97901da2c4a06fc2af16210366024810f148a2cd4756810080fb0d8c473406d81b201f4530801101be19cc036832516563a342a782a480db004402480df0ce64e042a380d925da01f4617806d00220124287816d2209037e06c86bf282e1c54699870906260c942fe86b3135a08642a380870d862b2c43d40d980fa2d0c530941700221c54053804901be0364699853d0a9e0544058866703da05b463341518092262c47588fd2516236448288ad010e1a1a06fc0110e2a012406c80de814f2d0c530832516564ce40538abe81bf012400886732702151c06f88fd185d037e03e8b430d7e1c5406f808f069e1c147ba9360811f4e94168815080fb2984a0b80110092036c0478313064a0ca44c5815b04e6151c10b8c2f0cfa195447e80b1274a42c403e8ed284e7198429642178e2a34cc024801113161afc3608547185e387435989930d8e21ec3df82ed043217f20adc0110092023c192898b01b6505c4d681d2811f085c35f8011282e2a9c04787150d7e012400880db0e1219cc9c08547282e1b044fc8c2f1c3a441c4c9894f0a1635bc4bc815b1a75085e38a894b0022398c65b8fb283a7151c2b4416d9686298435f847d122205462a78cea80232b8c0038049002205442a985510e2a199c90b9111240a287c9d292a103f21e64148807d26c22a0a0a8cae3000e012409140f7a6c21c22008c71528e203dc00887150b4a0fdc34a869111e6149c385923b26c20b44858861523b5004607b815102da23cc03685470e2a004432a9205220e33ac07981cd2651004607b804915c640642a380070e2a0044a2081d2802305440b68525083e00420b6c0f715c6012480c8547000e1c547148655042d054607b804915c640642a3800725da085c29381370a4a10040b6866902a2298435980870d8640f443e89390b661f2442d945f148218f20b6c04915c6))))) (q (q (q (ReplayFast.packedGroup 6 0x18b410880cb290a015c600801b077e30241e483e9182d043e07180050d261a442fd92ad0196015c00d822081c700145c84063800a1aa435393a0803b003435486ab0dde304c1e38c01121e267401f8a1a800b001400ac01500ce007c0318d1d210d0016002801d0432181434986ef27fe465c32680e302a204d415f86a70d562cfc58e8b7504061ae424286dd0b0e08cc3c9880e81fb05445b740e38d4e03ea00ec0e3003a0014354819681c7007400286930d22038c06583ed195e180a071c01d280a007419e80050c0a04741fe80e301ef2e7c5e882eb17e9038e15f86a70d5652cc044819c815b1a9c355928e803b02b415586a70d521bbc0178f83003902b686682af0d221a4c00286a90d4e18a41f68602805704641f683fd02422e545f28beb09a200aa044c6a90d4e1aaca5989cf0406287c59b400581960012036c5ff2849001600280e3024a054403686930d2203dc056811501fa0444307808881ef043c34986ef246a4e9434886eb26c251343858bf7044e06a409f40e3824a054403683c50d261a443758005021e302413080e3274a03dc0e085d10bfe1fec9ff802703ba2f649b0870b0aa62fdc0d2841717523034120879f2821038e0a8810f059e01b407182270cfa4ab2071c151021e0b3c0368c090d261a4437586a70bfe2f4c5b985db14f201dc23b8ac1183a1c1455d81fd23a1001603686a90d4e5094956867d00da1a9c35494250d221a4c2ff812502a200143558b1d078a1a5c37593a51e1a4ffc9b08bc30e16154c0a68a7703e22f540a4406d8d261bbc036923501c63cb457994d481c75014377806d0d521a9c071852d284904d60a886a70d522dba071c1510d521a9c35580e3147a04d2071c151021e01b434986ef246a1a9c3558b3f251e2c740718bf1182e2f243ca834702563caca3341518d560082036c06d010e151c09ac3eb182d01b609a806d0d220642036c1350196001416783c50d221a5c37586a70d5602c40e080f7163a4d846758bc30aa629dc0a681f100da05263538982827f2e8c1758bd281ef1a44375864101ed001635486930d221a9c7a88f5705ae043c0029424826b032c092caf31e5a1a4437580b1055a282207ec0ad014602bc34986ef012a03f208ac6930dde2ec2088c69508261492087c6a90d4e2542071c20301c503f676f864a81df174410540e1975a394488340c38c5e030a06fc66103b102460488b190b46037c08780e10272136c1b9817101de185c25c892c81df0dcc0b4897e81c3168c087837300422d944c091e513d204544c440df8042037c5b28b190042286459e921302a9037e0298091963202440108b74812325fc0488605201a136c2d180df021e0dcc25c40dfa916024604885a30042240404885a323aa433c5b18ca303621f64420833706262cec92f84dd22b10246010809101c22d92048c7110d4e05c404887b90f7a213437486890b76385c525409185ca03e4288402181da03bc01080fd01be3d3404840df812207e406f40fd806603bc076867314fe41ac1b5865d0c4214b2077c021007205c40a78a1f02a1031e03d918902f9020616e93ec8097020432f8143028e052c032804b0c8a3a9421991891dba267c9f0832b0a3e1a849c240c58cbe051c032823b04ae0c1c03e80288073008401c807f01da0044360802f05aa1aa496480c511960af437280c7028e050c077823b04ae0c1479d868281df19742fa839915a602048248ea50816083491040c781da1b9400886c1005e0314063883d15a5031e00886c1005e03b432e85911f2e300c17840c58cba4b242c886a9235605cc0f48f3b04760c3a03fc0ed00221b043308323049e4d2403c828f0c5250a4a4e83490d6246bc01e823b051901e6031807900fe0aec0a38143033500e601080eb018a00e407680330cbe104456c81490d66287c3638885108a03bc29e8551018e03f4325864f0d3e1a843498067159a02041c7910281fb15442a9867b016246fc0328c22818f03ac50f84110cbe05c4360807b018e10c41b7846308f6158c6288211161a2c3c59440ef8822197c1fb906727ee190c24d867b133e01ec063843126e211ec24640c580721b0407685910cba07bc2088ad9140a28a201cc03903de031206fc957175903160758011155603142b38039018a037c3ed88131c21037e7558952818b00840758a1e80731b04008802f004203b42c88039018a181435986c5177a07e46018ef8818b008401c80c501da16448f4800c807300e47a68a9c80731b2444387df10fa1f240088039151a037c5d640398d92221c3ef887d0f92004401c8125175900e643e87c7232603b41b780d500661aa42c88038818b13b414e4021802204fc01080c50e2603b495f89ff11721b040db86272939031638980ed002227fc45c86c1036e0842010c021018a001c076815b02690316003814d01da184c0ad8b4a80431b7c076800700660084088853101de0314354859100721acc00380fd01aa0c5c0df40c581de1acc00880eb14de29149388aab1e2e03145d640ef82220044076860513da05b455780eb224229149388aab01de411a0b6c0ed000e00cc354859100722a72088c011027e2a3452c8a23062a33b40d940218dbe03b40ad816d0a6203ac09f80ed02b605b4389803321c21acc088865500423e3c59a86970d2641b46d481cb01e6) (ReplayFast.packedGroup 6 0x2c4a023c3311922345c6748d6f02ca02d40c381b518221de201cc071013202245aa804700da053401c861901c1026609e8b54811300445aa406d80da01c45aa407386e60032036c021029e01b45a5893d00da198c1ca816302be2642036c07100e601b44b68b55002a2d140448f7912d618645818391001901ce0398b54812f001470b408f806630b2036c06d011e2d540a78b4a811f01b45aa896d011225ac54e8395071a07e48e48b02811303840b58b0280db04e4283806d01122c94a07896c811330c4581406d986205c4029800d12d22c340b08b1e80c7167c011825705ba02041de926e805713ec84c859f0046006432f8713038607541cf899f015602c200ac02b0ba21b04314814f166a00840158015220e03cc8c280210d8200ac00a910701e628b42e8800d077e0ea417a8dd08057004c32f802b0c0a004c29694288057053c5b480130cbe441c07986c100421afc8c2863112990076360801c802b1744a144005805604b400284db0dd6049c00a8581015a001200ac08f00c6001400a86a90dd61a9c37783fb07ce4ab4a128c091746529413a402b80c6005435486a700560fec1f392ad011100ae37586ef00da018c00284db0d521a9c355811517c6043c439802b02422fc413291eb095e444a047c063000a136c375808f07f6047408c858101f9023e00a8063000a136c35486930d221a9c08e811917e20454a1287af021d01b6031800509b6005435486eb0d4e1aac1fa83e3255a50945f88a6d251d018e0318e350d521a9c5c893a1001a00143778c010792302478289dc80c7003400286a90d4e018c0478b91274230041e98c1280c7005400680050d521a9c5c892ad042230241e68c12800b1aa43538063000a01b49d08c1680db2e44002c01500c6001435486930d221a9c377806d07da18a40a286031daa2f1c9ff81ff04060a2c522406d80c61a9c60b86a9284a00540028bdf182e1a4c34885fb1daa2f1c118814480c701b40318015255a1aa43538133011350945f8406d87fa2e42031c0630dde0fac8c391bd1cae15ac2164063802a1bac3488706802b01b4092811d0266049c044801507f60fb41fa8b8b00c602645cf8c0f17fe305406b809680c701b40998127023a0224092801507da2e2c1fd812d0dd615f40a886a717722e845984015802a022403686ef024e04cc08e86eb04ea305c5d18b9b183500560368063024a022409681330dd615f476a81510d4e1aac30280f707ce4a3c00a40f780da018c354820f024e00140968ed5024a054435386ab021e2c74788814901f22e0c04c82e1170902260368127025a045c092406380da04cc09a812502a21aa435386ab00c6022407b83ed07c62f2460084af139503de09a808911c603cc092806d0dd604b408e8b931156273a044c06302a204d4459812500da001435486a70dde2f1c60b83fb07da0fd46078c0517fe1804148828b0182047415a8b9f01ae025c60a8fd301ee17a475f406382a2001435486a70dde181409f8089178e00540318600811304fc09a812502a201b404483ef023a238c0798b9302aa2fec2688b98811304d409f860501e6049403683ff0dd629b4044811d172504fe09a812502a20f9c1f1813f02d23a240ad41698d4e1aac2578b1c82b70014375812502a21a9c3558bcf17ba08bca59887323d5055635486a70d5612bc2da8b14827f1aa4353813f178d04d60368135013104fe5ff85b516dd00565e88c170d261a443538c050bfe005204cc133013104d6092806d026a0fec0968127021e02245c0413589b6054403680050d521bac35386ef024e2e045c282750462278c2da8b8914da0222092c0050dde2bc42568f0500da049c0998125001a054435386ab030204d409f815517562dec5e381651352238a0aac1510d521a9c300413f800a2e045c2826d001104d600686a70d56289449b8b8d09be28c2092c12d00d9045e02a806d023a04cc00286eb0d4e443c5fe81d68133049c5c6406d80da026407e811507d62fc40028bdb0d521a4c34886a7284a04042ff82311daa2f0208ac0fd17e200145ed86a70d562faca598089045e0a845e040fd87ea2f8c1fe8beb07da2f941fd8be9000a2f6c37586a70d561bbc0158baf277a158458684af04ca045c5ca94b3092213441618a92813301b404c8bf101fa04545fc8be4822b2fa40068115078e2f8a08ac6a90d561bbc01f839d06be245207ec0cd1881026603686a7001a1aac07e8be507a2026207ec06d0d4e0034355808f17c60f5c04cc50b17d5023e35486ab112501b635486ab00da2fa4047800d01320f541e78be311262f9204cc08f0d521a9c5a4408f80da1bac0478bf107fa00ac2c0408f800a2f6c0368be90aae1aa4353808f07d60fcc5f28be30132000476a8bc10b6a03f2047c00517b601b447586eb0d4e16042bc80c904ba0ae4000822f01f501b635486930d221a9c08a83fb07ce2fc4036811507f62fc41f78be307f22fac0028bdb1daa2f04118808e822b1aa43538a8482230f4c006410f8dd63dda071cb1301f225e204ac2550201023e2da86a90d4e1aac4e24063a7fe0a2a00ec261005d00562eb8b72800b018c0028207000a1a4c348801501c64c1c00d8e3c802b043c00a80050d521a4435390dd0c5a30247828f91003a025422990771e5a023c7a8410f800a003435486a7021e)) (q (ReplayFast.packedGroup 6 0x634123933900aa18cc05780650562067c05185f280cb019425140afa6ae0214333824b26723b2c7528307257a0d84002803302124b72032c18d0cce092c123933901a202bc0a1806528760a7c3878109006502be185869d0e1e06ec9b840798cce092c123933902960c2c765883d05be0ed4158803880bf2464333809906121a74186814b0286433405782af0be61c3a02ac1ef02aa198408580792216224402f8f2d026a433402a832b032d00e609d8039033a0a320d9c14b0365076e74a915103b5081e71281da83fb431c0a841f19cb21a2c8ef40b9808e50940bc800303d605ac2c280b8829b000c46d814c8173236c09e40b7817202dc66641c1838207860f0873483d707ac0f882a702e507c607981f125f2141478241f19d2211e478292f883d703cc8768e35220907962c381771131078e91b815083b7054c704815e83b3008426141d7835206ca0e9c3c506f100361d1800c839b0e9400641cb874200320e3c3d10019071630b800c83830dc400641bf87ae00320dec3a9001906de271800c836b143424f40398a4e00e20d9c529007106ae29580388353104401c41a7882600e20d0c4150071052e0a58038833b126c01c40e9893a00e2032c06501d1021e008808681b706b412c40b5816a1fe2053c0a701b501fe250807e8337005c36941998dbe09aa005c04d0015065e99c859a81b7003c06d4195a592071203fc07f02e1003e33986bf001d001e0ca8007007214cc0ac4119802204620cac1590a6e054a0c8ca3b130e3274494406d80da0a1a0a7c14d047e053a0c6c6670131000e0018b6e82fb000c142417b8006069a0abc00302ad05e60018b7282ef000c96d4173800647aa0b6c003044505ae001897682d3000c860416780064c420b1c00312010586001892682bf000c59f415b80062ada0acc003130505560018b7482a7000c5b34151800629da0a7c003134d053600189988293000c58e4145800609449818b6e827f000c13b413d8006293a09dca390071008624a80388007000c01040bb817606aa09acf051f2209e2092ca49058a2ac2090c63103d9046e85f895a8007004400141198c5e08b2069d07f0071021e9ab866717aa092c4f78109229e021c069829e82130e140844117820a4a42074c143028e02143338919052a03a208ac5250071044e6b48e008117137c045410f90c21ba486387d90fa24a22085c0790f1503b602580ec82130e5c08d40178a0e005c38b8a6d111102fe07c8a22802f403444486bb0e2e005c1f6812d15ae08f400d8e490b01005e444812d11124034003940307f63924093800d1e0a005c084810b02f240343028717002a197c8aa80be8217001c0bb818102a504260ac8a0302ee054a05fc0bf12f24e6c4bf403785c60b940fc803681870044061407d800e00e2002c00500f903f600292fc818b001406240f7800a30da076c005047503ae00292be81c3001432940dd800a132a06dc0050c8d02b600287cc815700142d240a5800a226a04dc005292502660028f8e81130014a134087800a15da03fc0051a6101c60028e5e80db00140f54049800a38fa00ac0050de1004600884fd28f6049c444401189164dec024918100720e2c27f9185098203cc24180110caa198c333865f002a25bc36f888d0dd221b477f87bd00da01c417482050b5221945184071933601c435c8a3080e321b4425888d1336087c526406d96da25ec53891f1148d005601c86df00e10046036937b00fe004400a407f80da0654070406d810e01b48c0937b091625bc1c59185021201fc4dd840109fe130424180f300721804044920b0a310226002838b26f64614084807f137613fc26086a30d36460429e871524761c2c9b9867900aa283a043c38b26f64614084807f1376100402484ff09821a7c24180f30916460401c816720ea2cfc0fc898305d21ecc74a81991c1229a2036c00500fe0e2c27f84c10d3e4614084848b26f64604378808711d2059c83a81e505ea3cec00093c502161be40364087805e01fe002838b26660e048c280f326f601248c080390b2a397c00a807f0112021c35c8a5e81131ae44b3408782761ae474e8a9880ff00148c0803900924dec245918501e60e2c99983810b2a397c00a807f12de13fc26084830dbe021c8e2922714ea1614126945716e5021e8c0803900924dec245918501e60e041c58595002a01fc4b784ff0982120c36f8e5905ca1ecc9d885ad266a029203fc97b12ea3abc5384049a6f60122038c0eb010e151c06d91cc80db0bd453181da80930e2c245804901da197c9998063070101268c0838b0092197c99984ff034101268c0896f00721b7c1c584ff230a130465a816701e61a8c18c89771cb100766a28d190a2a34fa009ceab2501000e00183950cc6264400180ed0b2241d4010400381d6000c5558003002618cc00680150d660564024801d00da0c540e386c7195a277c930887d10f6221c02681870f921efc3ef82fd275e0cd406e829703c6090c05d879b0f3a30f476d8769031a044c04d83a5227901b600e8003002a29bc03f8a44803b000c00e40498006005429d802080071b049d08002808f00143ad40038d82000c099806c80071b0403880491e0a505c001811d025a011a038c127274201b6318800280931b04318800d0c1a000c024806d17ae071a036c4ed0092) (q (ReplayFast.packedGroup 6 0x359c0988dfe80430584015800e800f057c35f800f0022001c021802102420552010c0970e2600140078011000618cc32b802102a606dc297819901e6078a010c00f000a008403680dc800f00a401780070052003c00880030cce011c022816302a605a48a681b7080218240d440478cce003c008871303aa13ec65a804702aa012c47587252665012e5a184fb03861afc82085990162247c6524047a51600aa022c003000a001c0b781fc800b0014003800f0022000c022815502be011c1b793a11cb5011e002804502aa058c00180070dba21b4745858710ca4c0400740458086003c0028cfd049e018c14386a3292a4f641874043805e00a600780290d7e1c54055804302aa059c36e8ae300060114128886700ca0c9498f8b2b000e01dc0d281e51d0e17cc1b784c10256034a022c0290d7e010c38a800f015627f40aa8011041e02549d086311aea053c0218155001e000c00893a12735010e00780ab002200a40f680750c6100de0de8dce8053003c008862f006e00a201cc1bd02bd00de116800e8053003ca128629002202ac0b5802902f2000c055816b213d00a60bc80030b0a0254107800f02ae05346c080f31ec5003e0a4800f02a600a40028173254a057a014c151029200dc0ac86e10052515201bc1510dc2003c0b880290dd21ef43e88037001e00e4001815102e200a40bb90c6807300a40a8800f02e207bc3708038801f010c00781490cc601fc0af81eb05ca1eec40c8485011612d2021c00f0292010c003815f000612140f582e50f762064a028073096d010e001871b03d6011c02f81d1014a04f40bb815102aa08fc29a84ab151d00e601c813c801f010c0078007005205cc91b907102a206340bd817d057e01ac44881b902a9010e014800f0292056402181550dba04f4165920e808700bc007817302b2052400380290086483c0f88045251d010e00781730292001c014805a808306a4218400f80820016002800e8083054437080290292056c019804100060bec03c404182b607bc09e86e1021d00ce0b8853100f900a632a8029029205ac0c6815302be4a940208172805300cc014815f027e05240a98173254900ce01481550cb2063409e40298052195404c402982be0524019859125921b9c32a928f009606a4328823900ce010c1b78387073239bc4088eff229a05e435a81bd1d1e14f40eb8115026e03a417f802904ae0542021c1a920d6164432882b50b9a015421990db001e010a033c591035219441c682c11805012e94781530292057c24285910c66168c37386550a7e012c474838d180605e435a8067012613641d580691cde3a8440884631d2a14642008651050210ba034c53f090a01a442087c71062427428c8035080a44940e940698aca158c05e846b100e20143f387fd03a653a401a905880cf14fc242823680974a3c0a485910dce1954025836f28f217343178ed505dd012e0a9815f0a7e39bc40881db009500ce0f792c90caa05240ca815902a216448f7927702ba1ecc0d48eff0ca208e412682ff026e00cc0d580e9005101963898015014e198c05c405f814a051202ec0770be501560d4842c809705e435a81bd1d1d011636f807c808301c40ad826100aa0bec0a840398be20402002c6ed000a197c0a2400f800a02640fa800f0296020400a80330072069c022806900be2bdc0204045a7c238e201cc14b036606ac37e93be806706740d081aa801f00e40198005013207d4007816102d6005402586fb0dfa4f14835825705b60112025c09903ea16440328da906160c249f0825700ce01742e680b1009601ec062406585ba0194033c38707324af2032c2dd05be02640fa85910b9a073c032830701d9019604c81f50b22173402e830d018e20f40578480801f01c405486df007202640b88065010e1ba43de800f000a07d420086a10ca2019c01986a301360b740f4862f07064bfa043c005013207d40328401007205c4061830b010e1bec00a40878dbe021a061c09902a600e404c81710dbe21dc41a81371e6a057a057c25700ce244c7cb80d4815300140174087a0d6000c03cc1771c59019604c803902e21b7c1034045807200cc0078005013207d49f0806723521c3c196840b2539003e002809903ea003c022802e80bf13e401486fd02750116002809903ea515c339914d007200cca2988e91cad00e6002809903ea0114a2b86bf229a19cc01c818f06d500e6002816b000607d401c805502a6081471582cc80ab001409e4045800a04f404c80450186000a022c179000a07d401c865b008a14bc0a940458b0a1b7c44680f502bd00e6969814b004206ac04080450342408a002c0550c66017c192832b0cce021404b86f70072052c1828303123200145798fed00c900e6042817f1d96199c02f832d065600e403c92d3010e040c0588e6d076901e601c808502fe03cc765805f031a0cac0f7800300aa195c36e816d15ed0196073843080733b2c0d6808502fe017c04b86f70dfa0c94333818d065a0cac18981ef0006015432b86dd0152041c07f810502e20a3401c8027080e00142e5900f06022af41b78bd5123207e415f90c906722a3202fc0ab00be08e4123824b00ca09fc13d827d01324ce40f7800300aa021c019817100f21e24387407980f23b2c0c081471f02045a03cc0cf0561019602f935700f2) (ReplayFast.packedGroup 6 0x9140db8b0c8083032c066804080cb3454688808d1a1901060c483751f8e345467f934f0666018a010c07d004e0284044912300d6019404f805d000a0304066800f0e4e170c02a808500420102038cdf119b237b46dc8d611912009602880158876059405d400f801e379c6f482c71bc5003e0078de5011a3782007c11101ca377a002c00503b2001e0938042800b030406682b701460334064876b013e17cc36f80270182006404b80150caa1bb4333841f000e130c0c0869b27b2083c007933b062600140498c42800b083c494800512e5003e04f800e800f025c00a86ed097a01c40938007004901c600a86ed024e01c200ac07d008601b400a4097819a030426084c90d36049c3c28024812b028ca634021802e01ac03280270046003c0da9316801f0084007409380420642001c183000502460c58002811f000c01080de8117066c001408980420b64001408797ce000a042c0211291020e01089b281034df4001407f9ce6000a03ed00d000501ee01090a680f33a6400140778a12000a03ac507000501c6723800280db1b3c001406b8e22000a034c6cd0005019e35e800280cb1aec001406380422a32030c0211289017e0108aaa80bb0084197405b80422aca02cc0211561015630f800280a7188c001404f80420b52025c625000501263688002807b1b5400140258dae000a00dc003006a012467286d10d9e009400d803d19b6309c7828e3b023a32ec004809f01463264268804b03b2130ca068181093217cca0c8ce31956156c1d7404b806a0124672803d19b6006c08e8c99184e32ec0c38f050012400c6668051007e332414b804b198208ac0ef805916b1012e2e28b7c807f000c71d80a1007e03c4113861f11f100f60248ce5003638ec0518f228037000c01a804919ca009466b808d19b617b4664804b199a0a5c7828009016e013c366801b025a015c08e8cbb0142028c64c8187007a03dc1b4836706ca337c0298ce70bce1a04315847101fa0352029d029088a1cd480b917104c20224660403d80060124672802519ae015c051808d0776336a00dc003009633340248ce5004a335c7828009011a336c2f68cc9003600f46608ff503bd012e001802119ae01246728025011a336c7b9801b15e60eea024c04b006a336c0e380488097012c7028cd6809700d40df804982663382009c01312b5011e0098958808b13e4141403780422a5a01ac003278e00dc0228043009200d400e83c11b9e0004027811f02523c1409780471a0a33446408c7b1aae36c406b802d030e0a5c029804b0396003412f40538092000410d810080970a4c0e6800a806b000c0248001009e00dc021850116fa1ac41078dc9077609846e78355023e04a4782812f007a34146688c811aae084c06b8035203a07740f040499daa00de01b80471b6100de001802100960404024818b1af608c411580531bae000409285ed006d012e0808d7b03fe28bc025805380060404024818b1af60afc115800104524e42025c021000601240218d7b020207fc5178507165e2a5c26d8ec503de2592024cd7b0092000c01080430a0e04a4782812f1aae06040a040499af6010c13080471b623c146408c7b051204a40978cd11aae45fc39e93ff0e52000414b8742808f0084021811f219a3bdc1568932808b028c28b40439112000a017c5010005004e0108003002e004c5468b0d03625224302862516260404169939b0406024486a8313062a497c52c8d1f1445004e010800315f2005c58681b70e221aec54681b102020b4c5118043162600bc189831524be1c249be8a590a7a347c9a1803900262102021c02100062a341698a230406071486a939b06260c54048925f1a3e296200bc017000500e6001866528021904a198247051500be0108003151a0b4c5118665066e43543ed81f90f86500435b8b168043000c17980208057020c4be402980e606ba010c003027204a400180ab00421a341078029005600e4739813909b600bc01280431af500be00180290156005c09c8719128604bc1a84021800600a401580ab0072008473981010e3e00bc07c80bf154207fc6e78ee31af100be00181390252000c0148e73005e00ac00b8cd10cc620fa021c02101f24aac05f402f80c2000a015c00308c602ac0108e730056288c017871f1542010c331810103fe35e40f989908087000c5cb802f80060084231802b011e296437080ab1446005c0b8868d11be2c4a015c003007203e4055802f005604e426d84b905ca0dbc03987bb1032427459a86631dd610d201cc0031ce600ac30280390052010c4bc81010d1a25f438c80ee8087000c010895b090a005c0b8813909b601cc18d8e6f0122205c426914701c224d201cc02b12c900be001802b005e005c4b9402f8006005c0108b0d02e204e426d80f924ee1eec40c84b5090a2cba015c1c900061c6405583511ea20d341568f57210e5352014c053000500866188002803b000c35e861f154a43fc9f5400f90d6017473085f2800f1a6434e8048800b007406d81131b0e14546964003800a003c00183950cc600444c88e02800b003c08c8003801e0044003817900720014003800f0022189c10880430cce294c6e88003010a1cb43d4400382be000c0218007001e004431382110cce294c6e88029004205549cd80fa805300a40a98169036e)))) (q (q (ReplayFast.packedGroup 5 0x354c0468d5f0e4e171401f85a31a8200946a54007812a0334002800b000e002400d800d005a0064050809f01923dac3b582f7016607740208165001e37a46de8d151e4236b40f3807b1b0634e444a917e801f00340668005000e002400d8165012a00b403e809f01923dac3b58085001e01940c380d721e202d43ac934f1f6d003e01a806d004e4c0c393400d804e028c1dd80cd001203040648c6b00160bdc00280070036008c04f80270032007c997876b191e02147b58c4721e21d643b28f8918b601f4645808d190e1c9c2e2803f20a607dc049807b1909002604f80c90182033400280071ed61dac04a800f001a002401080e50ac202146228b9d1619003e00680c9019a009c3b580050042158404280e5022201f40078727155201b4981400f9a1633540c380b4801b005401080cd0182032c05981dd008a003c003800d058e344c6468cdd009a00c406b915d03823492006cd0f191237b46dc804d030e10ec66c80d7005a059401d806f1bea00343828293053637e2022c0150042008c04f80c9019a002c0138019003e4cbc3b5807d000a030406580b3014602840ee87270b8a168c8298055007e27ec0fb8681049607d4086805d00a232340228d7e80bb333c6db8c7f1a0205948ae807b112a34d2028c43b00a2324c6378c771892176c0c3826680a301146c58d731986176ca05404584da1e0c1158935017e332a010c07d000a030406580c903ba009c0108d651aaa31b41638d610e4e171401f85a31a863534012c22b0f0500860ee8027022203946ae8d5118d21c9c2e285a31a7a00fc3c1822b1a910056064807d000a0054010811101ca357401f8096804301f400280c10196032405980271aca355467a8c6d00a20b1c21d8299032635840d187270b8a1cd48b88d42802b008c002801900160c4c06480cd0ed60114086807d0182032c01080cb0182009416380cd00e200fc00a4025991a33746dd816506660182010c11101ca15840c48313004600640428b0d008a04340128021013600fc66a4045804e007c00c804480432c340c480a4801701f400280c10196032404f80a1004e017400b8043000e02248918b47023a00840058099031200540728561010a2c34052c02501360bac663409b831202d407c946b18fa3cbc0ba4025988a3f1c64b4015802a326c6248d13004a340200ac04d05d636446658c77002a369204cc09719ea0bac6a6409781ca33c41758d488017030406680c90166077400d80931ada33cc6a58c6b1ac602146ad80d7054600b412481cb0015024e06080cd008231d41758c468083033400d801902ca01040428dfb1b7a073402880ba810b) (ReplayFast.packedGroup 4 0x841228b34804300044bc804724ee1eec40c80f90a72048c25a4005801e181400e8101000a01cc0fd876d273624d4047897e803f017c080801f001e0004035820300c61814029807327362d4c02d80eb0105007e02c8013810e004a00ac0011625004e080800f0c0a004c0ff821d046a4bda009c06b00264c0c52240138002005403185a30202021c107804f0402004a00ac1010b0a182c101801501b20874101860b09520b9a009c00100264d5c511401d8c56003a006c00f001a02b200dc053001d0066025800e80234d3c5f0400f801e01f2002c01300030044017801900022e9c04e800504c5006600084c8802b16f41714001824e0002007c133000100360368000801701a4000400980920002003c68900050006021800100ee04a409783da8003010c017800b001a00040488ed500390006009804300120404003800118ae04a4097802b01f232cc0d892a5006d001e006800680170034005862b00fd001e11380070449003603b8042801701ac033800902e2010c26d803d0c0a014c0058101001a011c00792a51669003e88a8b28801b05c4014801280170404033803d00a6038c021800902e2136c009807301f2046c521881a801301d402140078032028402b400580fa001406580cd019207740138009001a02540038d6d1ac6)) (q (ReplayFast.packedGroup 3 0x7e45248cfd005100060008b38800b00740808007000a00ac0088015001a0084615400d820230ac33980790caa516c00682b30111005600880070056007400f80150046023c3398a9f00f20c4c7d340239c5a008604392ec802b040404382548023005c00e800f02020024003801f0006005494c808f153e013c0088a3a802b003c004810100061b7400a808f16d5005600f8a9f041e013c5df40038d12080c0014007803a00540078605001204041018007002e009c4fa8203030a008c047802080030004042402b800200ca014c06b0071009e0008170804b01ac385402380022c62010c001144500160008005008e) (q (ReplayFast.packedGroup 2 0x4c0028017004e003c00481010406000c716808713e500165b480190003005c002800f00aa004c0008005001e01540098b5f000e001400780550202004c02c8ced010e2922003c005001e0154005810100260c4c012853d00b20c5453980070f7621149a1808b12f9001e0078055010201e400582e325ee) (ReplayFast.packedGroup 0 0x10036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32713 : (runProg 6 (evenMask 217) (s32713,get4 s32713 0) p32713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h26 h27 h28 h30 h56 h64 h68 h76 h84 h90 h91 h94 h102 h107 h110 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z877,Z5241,Z877,Z877⟩,⟨Z1871,Z6622,Z1871,Z1871⟩,⟨Z2664,Z7833,Z2664,Z2664⟩⟩,⟨⟨(R u102 Z291 102),Z3861,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1108,Z5593,Z1108,Z1108⟩,⟨(R Z2081 u120 120),(R Z6996 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R Z2874 u120 120)⟩,⟨⟨(R u76 Z470 76),(R Z4616 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1484,Z5764,Z1484,Z1484⟩,⟨(R u76 Z2284 76),Z7244,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5052,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1740,Z6114,Z1740,Z1740⟩,⟨(R Z2506 u110 110),Z7550,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z5273,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u102 Z1957 102),Z6884,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2695⟩,⟨⟨(R u71 Z321 71),Z4055,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),Z5634,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z7056,Z2136,Z2136⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R Z4712 u56 56) u120 120),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1581,(R Z5790 u107 107),Z1581,Z1581⟩,⟨Z2336,Z7298,Z2336,Z2336⟩,Z3319⟩,⟨⟨(R u71 Z742 71),(R Z5109 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1766,Z6222,Z1766,Z1766⟩,⟨Z2556,(R Z7595 u28 28),Z2556,Z2556⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,Z5298,Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z6900,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2743⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1184,Z5668,Z1184,Z1184⟩,⟨(R Z2183 u110 110),Z7090,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3071⟩,⟨⟨Z625,Z4984,Z625,Z625⟩,⟨Z1640,Z5817,Z1640,Z1640⟩,⟨Z2406,Z7406,Z2406,Z2406⟩,Z3382⟩,⟨⟨(R u76 Z790 76),(R (R Z5148 u84 84) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z6362 u28 28),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R Z2586 u58 58),(R Z7734 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3818,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z5560,Z1076,Z1076⟩,⟨Z2024,Z6934,Z2024,Z2024⟩,(R u126 Z2807 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z4504 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5694,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2245,Z7163,Z2245,Z2245⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z657,(R Z5022 u107 107),Z657,Z657⟩,⟨(R u65 Z1694 65),Z5845,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z7464,Z2472,Z2472⟩,Z3430⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1847,Z6519,Z1847,Z1847⟩,⟨Z2639,Z7771,Z2639,Z2639⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3692,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,Z5248,Z897,Z897⟩,⟨(R u102 Z1899 102),Z6646,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2669⟩,⟨⟨(R u7 Z302 7),Z3866,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1123 u94 94),Z5610,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),Z7012,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u76 Z481 76),(R (R Z4639 u56 56) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5769,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u76 Z2288 76),(R Z7255 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u7 Z713 7),(R Z5061 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,Z6138,Z1746,Z1746⟩,⟨(R u57 Z2516 57),Z7562,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3501⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3727,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5278 u107 107),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u102 Z1966 102),Z6888,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R (R Z2714 u84 84) u120 120)⟩,⟨⟨(R u71 Z326 71),Z4084,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),Z5639,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,Z7061,Z2145,Z2145⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R Z4904 u84 84),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R u127 Z1589 127),(R Z5796 u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7308,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3326⟩,⟨⟨(R u71 Z749 71),(R Z5117 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,Z6286,Z1773,Z1773⟩,⟨Z2564,(R Z7646 u28 28),Z2564,Z2564⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1053,(R (R Z5304 u56 56) u120 120),Z1053,Z1053⟩,⟨(R u7 Z1996 7),Z6913,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2761⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4223,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1205 u56 56),(R Z5673 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2188 u110 110),Z7102,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z632,(R Z4993 u107 107),Z632,Z632⟩,⟨Z1650,Z5824,Z1650,Z1650⟩,⟨Z2429,Z7416,Z2429,Z2429⟩,Z3388⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1820,Z6394,Z1820,Z1820⟩,⟨Z2608,(R Z7743 u28 28),Z2608,Z2608⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3825,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1083,(R (R Z5569 u56 56) u120 120),Z1083,Z1083⟩,⟨(R Z2052 u38 38),Z6939,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z2825⟩,⟨⟨(R u65 Z427 65),Z4560,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5702 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2253,Z7168,Z2253,Z2253⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R Z675 u30 30),Z5029,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1701 65),(R (R Z5854 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2480 u64 64),Z7475,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3446⟩,⟨⟨(R u65 Z845 65),(R Z5188 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1852,(R Z6550 u28 28),Z1852,Z1852⟩,⟨Z2646,Z7787,Z2646,Z2646⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),Z5253,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1905 102),Z6678,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2676⟩,⟨⟨(R u7 Z310 7),Z3875,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1128 u94 94),(R Z5617 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2102 57),Z7032,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u27 Z512 27),Z4660,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R Z1499 u125 125),Z5775,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2302,Z7273,Z2302,Z2302⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u7 Z720 7),(R Z5067 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,Z6174,Z1752,Z1752⟩,⟨(R u121 Z2538 121),Z7584,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z983,(R Z5283 u107 107),Z983,Z983⟩,⟨(R (R u102 Z1974 102) u110 110),Z6892,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R (R Z2718 u84 84) u120 120)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4111 u56 56) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5644 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2154,Z7070,Z2154,Z2154⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z591 76),Z4931,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1606,(R Z5800 u107 107),Z1606,Z1606⟩,⟨(R u62 Z2354 62),Z7332,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3339⟩,⟨⟨Z774,(R Z5122 u84 84),Z774,Z774⟩,⟨Z1788,Z6318,Z1788,Z1788⟩,⟨Z2572,(R Z7692 u28 28),Z2572,Z2572⟩,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,Z5514,Z1060,Z1060⟩,⟨(R u71 Z2012 71),Z6921,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 Z369 71),Z4248,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,(R Z5678 u107 107),Z1222,Z1222⟩,⟨Z2198,(R Z7132 u28 28),Z2198,Z2198⟩,Z3117⟩,⟨⟨Z646,(R (R Z4999 u56 56) u120 120),Z646,Z646⟩,⟨(R Z1658 u94 94),(R (R Z5832 u56 56) u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u127 Z2441 127),Z7437,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3415⟩,⟨⟨Z800,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z800,Z800⟩,⟨Z1826,Z6434,Z1826,Z1826⟩,⟨Z2613,(R Z7752 u28 28),Z2613,Z2613⟩,Z3596⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3837,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1095,Z5575,Z1095,Z1095⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z6961 u28 28),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R Z2851 u63 63)⟩,⟨⟨Z436,(R (R Z4579 u56 56) u120 120),Z436,Z436⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R Z5754 u107 107),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨(R Z2264 u12 12),Z7195,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z679,Z5036,Z679,Z679⟩,⟨Z1714,(R (R Z5863 u56 56) u120 120),Z1714,Z1714⟩,⟨Z2488,(R Z7491 u28 28),Z2488,Z2488⟩,Z3454⟩,⟨⟨(R u65 Z853 65),Z5228,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1858,(R Z6562 u28 28),Z1858,Z1858⟩,⟨Z2652,Z7808,Z2652,Z2652⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5268 u107 107),Z917,Z917⟩,⟨(R u102 Z1951 102),Z6695,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2686⟩,⟨⟨(R u7 Z316 7),Z3879,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z5623 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z7048,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R (R Z4684 u56 56) u120 120),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R u27 Z1559 27),(R (R Z5783 u56 56) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2316,Z7293,Z2316,Z2316⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z733 71),(R Z5071 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1757 102),Z6202,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2547 121),(R Z7591 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3752,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z5290,Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z6896,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2731⟩,⟨⟨(R u7 Z338 7),(R Z4160 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R Z5663 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2162 u58 58),Z7075,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u57 (R u27 Z3034 27) 57)⟩,⟨⟨Z603,Z4973,Z603,Z603⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5808 u56 56) u107 107) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u62 Z2367 62),Z7388,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3375⟩,⟨⟨(R Z783 u12 12),(R Z5131 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1797,Z6338,Z1797,Z1797⟩,⟨(R Z2581 u58 58),Z7708,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3568⟩⟩,⟨⟨⟨Z194,Z3801,Z194,Z194⟩,⟨Z1070,(R (R Z5548 u56 56) u120 120),Z1070,Z1070⟩,⟨(R u71 Z2019 71),Z6925,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z2781 62)⟩,⟨⟨(R u1 Z392 1),(R (R Z4412 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5689,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2210,Z7148,Z2210,Z2210⟩,Z3121⟩,⟨⟨Z652,Z5015,Z652,Z652⟩,⟨(R u1 Z1668 1),Z5839,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2459,(R Z7451 u28 28),Z2459,Z2459⟩,Z3424⟩,⟨⟨Z804,(R Z5172 u84 84),Z804,Z804⟩,⟨Z1835,Z6486,Z1835,Z1835⟩,⟨Z2630,(R Z7764 u28 28),Z2630,Z2630⟩,Z3615⟩⟩,⟨⟨⟨Z287,Z3854,Z287,Z287⟩,⟨(R Z1102 u30 30),Z5588,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u102 Z2067 102),(R Z6972 u28 28),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u127 Z2865 127)⟩,⟨⟨(R u26 Z459 26),(R Z4596 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1461,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1461,Z1461⟩,⟨Z2280,(R Z7217 u28 28),Z2280,Z2280⟩,(R u127 Z3245 127)⟩,⟨⟨(R Z700 u110 110),(R (R Z5044 u56 56) u120 120),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1735 u38 38),Z6038,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2501 u110 110),(R Z7524 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3470⟩,⟨⟨Z864,Z5237,Z864,Z864⟩,⟨(R u68 Z1862 68),Z6595,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2660,Z7814,Z2660,Z2660⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z879 26),Z5242,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1893 u38 38),Z6634,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2665,Z7837,Z2665,Z2665⟩⟩,⟨⟨(R u102 Z292 102),Z3862,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1112,Z5594,Z1112,Z1112⟩,⟨Z2083,(R Z6999 u28 28),Z2083,Z2083⟩,(R u57 Z2938 57)⟩,⟨⟨Z473,Z4627,Z473,Z473⟩,⟨Z1485,(R (R Z5765 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2285,(R Z7248 u28 28),Z2285,Z2285⟩,(R u127 Z3256 127)⟩,⟨⟨Z705,(R (R Z5054 u56 56) u120 120),Z705,Z705⟩,⟨Z1741,Z6118,Z1741,Z1741⟩,⟨Z2507,Z7557,Z2507,Z2507⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5274 u56 56) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u102 Z1960 102),Z6885,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2700⟩,⟨⟨(R u71 Z322 71),Z4067,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R (R Z5635 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2140,(R Z7058 u28 28),Z2140,Z2140⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z584 76),Z4716,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1582,(R Z5792 u107 107),Z1582,Z1582⟩,⟨Z2339,Z7299,Z2339,Z2339⟩,Z3321⟩,⟨⟨(R u71 Z745 71),(R Z5111 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1767,Z6226,Z1767,Z1767⟩,⟨Z2560,(R Z7596 u28 28),Z2560,Z2560⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,Z5299,Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z6901,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2744⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1187,(R (R Z5669 u56 56) u120 120),Z1187,Z1187⟩,⟨(R Z2185 u110 110),Z7091,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z628,Z4985,Z628,Z628⟩,⟨Z1641,Z5819,Z1641,Z1641⟩,⟨Z2412,Z7407,Z2412,Z2412⟩,Z3384⟩,⟨⟨(R u76 Z791 76),(R Z5150 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6374,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2598,(R Z7736 u28 28),Z2598,Z2598⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3821,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z5562,Z1077,Z1077⟩,⟨Z2030,(R Z6936 u28 28),Z2030,Z2030⟩,(R u126 (R u102 Z2815 102) 126)⟩,⟨⟨(R u65 Z421 65),(R Z4553 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5695 u56 56) u120 120),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2247,Z7164,Z2247,Z2247⟩,(R u62 Z3181 62)⟩,⟨⟨Z659,(R Z5023 u107 107),Z659,Z659⟩,⟨(R u65 Z1695 65),(R (R Z5847 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2475 u64 64),Z7469,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3441⟩,⟨⟨(R u1 Z823 1),(R Z5181 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1848 68),(R Z6538 u28 28),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2642,Z7772,Z2642,Z2642⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3694,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R Z5249 u107 107),Z909,Z909⟩,⟨(R u102 Z1900 102),Z6647,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2670⟩,⟨⟨(R u7 Z303 7),Z3868,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1124 u94 94),Z5611,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2097 57),Z7017,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2943 57)⟩,⟨⟨Z484,(R (R Z4640 u56 56) u120 120),Z484,Z484⟩,⟨(R (R Z1496 u94 94) u125 125),Z5770,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2289 u107 107),Z7265,(R Z2289 u107 107),(R Z2289 u107 107)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u7 Z714 7),(R Z5063 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1749 102),Z6142,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u57 Z2518 57),Z7563,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3503⟩⟩,⟨⟨⟨Z35,Z3729,Z35,Z35⟩,⟨Z971,(R Z5279 u107 107),Z971,Z971⟩,⟨(R u102 Z1969 102),Z6889,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R (R Z2715 u84 84) u120 120)⟩,⟨⟨(R u71 Z330 71),Z4092,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R (R Z5640 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2147,Z7063,Z2147,Z2147⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u76 Z588 76),(R Z4915 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u127 Z1594 127),(R Z5797 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7309,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3327⟩,⟨⟨(R u71 Z751 71),(R Z5119 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,Z6294,Z1779,Z1779⟩,⟨Z2566,(R Z7650 u28 28),Z2566,Z2566⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,(R (R Z5307 u56 56) u120 120),Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z6918,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4239,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1206 u56 56),(R Z5674 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2191,Z7103,Z2191,Z2191⟩,Z3102⟩,⟨⟨Z635,Z4994,Z635,Z635⟩,⟨(R Z1654 u94 94),(R (R Z5825 u56 56) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u127 Z2430 127),Z7418,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3390⟩,⟨⟨(R u76 Z797 76),(R Z5155 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1821,(R Z6410 u28 28),Z1821,Z1821⟩,⟨Z2610,(R Z7744 u28 28),Z2610,Z2610⟩,Z3593⟩⟩,⟨⟨⟨Z247,Z3830,Z247,Z247⟩,⟨Z1086,Z5570,Z1086,Z1086⟩,⟨(R (R Z2053 u38 38) u56 56),Z6941,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z2838⟩,⟨⟨(R u65 Z428 65),Z4564,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1358 27),Z5703,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2254,Z7172,Z2254,Z2254⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z676 u30 30),Z5030,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1703 65),(R (R Z5857 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2485,Z7476,Z2485,Z2485⟩,Z3449⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u68 Z1853 68),(R Z6554 u28 28),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2647,Z7798,Z2647,Z2647⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5254,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1911,Z6682,Z1911,Z1911⟩,Z2680⟩,⟨⟨(R u7 Z312 7),Z3876,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1129,(R Z5618 u107 107),Z1129,Z1129⟩,⟨Z2105,Z7033,Z2105,Z2105⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z515 u12 12),(R (R Z4664 u56 56) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1553,(R (R Z5776 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2304,Z7274,Z2304,Z2304⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u7 Z722 7),(R Z5068 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,Z6178,Z1754,Z1754⟩,⟨(R u121 Z2541 121),(R Z7588 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z992 u28 28),Z5285,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6893,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z2719⟩,⟨⟨Z334,(R (R Z4112 u56 56) u120 120),Z334,Z334⟩,⟨(R u71 Z1169 71),(R (R Z5647 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2157 u58 58),(R Z7072 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u57 (R u27 Z3022 27) 57)⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z4933,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1614,(R Z5803 u107 107),Z1614,Z1614⟩,⟨(R u62 Z2358 62),(R Z7333 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3341⟩,⟨⟨Z778,(R Z5123 u84 84),Z778,Z778⟩,⟨Z1789,Z6322,Z1789,Z1789⟩,⟨Z2573,(R Z7694 u28 28),Z2573,Z2573⟩,Z3563⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3789,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1062,(R (R Z5518 u56 56) u120 120),Z1062,Z1062⟩,⟨(R u71 Z2013 71),(R Z6922 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z370 71),Z4383,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1229 u84 84),(R (R Z5684 u56 56) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2204,(R Z7135 u28 28),Z2204,Z2204⟩,Z3118⟩,⟨⟨Z647,Z5000,Z647,Z647⟩,⟨Z1659,Z5833,Z1659,Z1659⟩,⟨(R u127 Z2443 127),Z7439,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3417⟩,⟨⟨(R u76 Z801 76),(R (R Z5163 u84 84) u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1829,Z6442,Z1829,Z1829⟩,⟨Z2619,(R Z7753 u28 28),Z2619,Z2619⟩,Z3611⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3839,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1097 u30 30),(R (R Z5578 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u102 Z2057 102),Z6965,(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u127 Z2862 127)⟩,⟨⟨Z440,(R (R Z4580 u56 56) u120 120),Z440,Z440⟩,⟨(R u76 Z1439 76),(R Z5755 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2266 u12 12),Z7197,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u127 Z3242 127)⟩,⟨⟨Z680,(R (R Z5039 u56 56) u120 120),Z680,Z680⟩,⟨Z1726,(R (R Z5866 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2489,Z7497,Z2489,Z2489⟩,Z3456⟩,⟨⟨(R u65 Z854 65),Z5229,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1859 68),(R Z6563 u28 28),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2656,Z7810,Z2656,Z2656⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z919 27),Z5269,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R u102 Z1953 102),Z6702,(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R Z2687 u56 56)⟩,⟨⟨(R u7 Z317 7),Z3881,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R (R Z5629 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z7049,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z579 76),(R (R Z4699 u56 56) u120 120),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u27 Z1564 27),Z5784,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2318,Z7294,Z2318,Z2318⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z736 71),(R Z5105 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1758,Z6206,Z1758,Z1758⟩,⟨(R u121 Z2548 121),(R Z7592 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1025,Z5292,Z1025,Z1025⟩,⟨(R u7 Z1984 7),Z6897,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2735⟩,⟨⟨(R u7 Z342 7),(R Z4167 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z5664,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,Z7077,Z2164,Z2164⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z609,(R (R Z4976 u56 56) u120 120),Z609,Z609⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5811 u56 56) u107 107) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2370 u38 38),Z7393,(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3376⟩,⟨⟨(R u76 Z785 76),(R Z5133 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6342,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R Z2582 u58 58),Z7714,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3803,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,Z5549,Z1072,Z1072⟩,⟨(R u71 Z2021 71),Z6927,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 Z2790 62)⟩,⟨⟨(R u1 Z396 1),Z4440,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5690 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2242,Z7153,Z2242,Z2242⟩,Z3123⟩,⟨⟨Z653,(R (R Z5018 u56 56) u120 120),Z653,Z653⟩,⟨(R u1 Z1672 1),(R (R Z5840 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,Z7456,Z2461,Z2461⟩,Z3425⟩,⟨⟨Z808,(R (R (R Z5175 u56 56) u84 84) u120 120),Z808,Z808⟩,⟨(R Z1843 u4 4),(R Z6494 u28 28),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2632,(R Z7766 u28 28),Z2632,Z2632⟩,Z3616⟩⟩,⟨⟨⟨(R u102 Z288 102),Z3858,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1103,(R Z5589 u107 107),Z1103,Z1103⟩,⟨(R u102 Z2069 102),(R Z6982 u28 28),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u127 Z2866 127)⟩,⟨⟨(R u26 Z460 26),(R Z4600 u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R Z1469 u25 25) u30 30),(R Z5759 u107 107),(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨(R u76 Z2281 76),Z7225,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u127 Z3246 127)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5045,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1736,Z6046,Z1736,Z1736⟩,⟨(R Z2502 u110 110),(R Z7526 u28 28),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3471⟩,⟨⟨(R u26 Z869 26),(R Z5238 u107 107),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u68 Z1863 68),Z6602,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2661,Z7823,Z2661,Z2661⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u26 Z882 26),Z5243,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1894 u38 38),Z6638,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2666,Z7844,Z2666,Z2666⟩⟩,⟨⟨(R u102 Z293 102),Z3863,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1114,(R (R Z5595 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z7004,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u76 Z477 76),Z4628,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1487,Z5766,Z1487,Z1487⟩,⟨(R u76 Z2286 76),(R Z7252 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u7 Z707 7),(R Z5059 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1743 102),Z6126,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u57 Z2509 57),Z7558,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5275,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u102 Z1962 102),Z6886,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2706⟩,⟨⟨(R u71 Z324 71),Z4076,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),Z5636,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2141,Z7059,Z2141,Z2141⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u76 Z585 76),(R (R Z4723 u56 56) u120 120),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u127 Z1583 127),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7300,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3323⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1770,Z6227,Z1770,Z1770⟩,⟨Z2561,Z7614,Z2561,Z2561⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,(R (R Z5300 u56 56) u120 120),Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z6910,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2757⟩,⟨⟨(R u71 Z363 71),Z4199,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1193,Z5670,Z1193,Z1193⟩,⟨Z2186,(R Z7097 u28 28),Z2186,Z2186⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z629,(R (R Z4988 u56 56) u120 120),Z629,Z629⟩,⟨Z1642,(R (R Z5820 u56 56) u120 120),Z1642,Z1642⟩,⟨Z2423,Z7408,Z2423,Z2423⟩,Z3385⟩,⟨⟨Z794,(R Z5151 u84 84),Z794,Z794⟩,⟨Z1818,Z6382,Z1818,Z1818⟩,⟨Z2602,(R Z7737 u28 28),Z2602,Z2602⟩,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3823,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R Z5563 u56 56) u120 120),Z1079,Z1079⟩,⟨Z2035,Z6937,Z2035,Z2035⟩,(R u126 Z2816 126)⟩,⟨⟨(R u65 Z422 65),(R Z4555 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5696,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2248,Z7165,Z2248,Z2248⟩,(R u62 Z3182 62)⟩,⟨⟨Z663,(R (R (R Z5026 u56 56) u107 107) u120 120),Z663,Z663⟩,⟨(R u65 Z1698 65),Z5848,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2477 u64 64),Z7470,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3443⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1849,(R Z6542 u28 28),Z1849,Z1849⟩,⟨Z2643,Z7777,Z2643,Z2643⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5250,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1902 102),Z6666,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2674⟩,⟨⟨(R u7 Z305 7),Z3873,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1126 u94 94),(R (R Z5614 u56 56) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2099 57),Z7018,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z491 u90 90),Z4644,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5771 u56 56) u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2295,Z7267,Z2295,Z2295⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u7 Z716 7),(R (R Z5064 u84 84) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1750 102),Z6154,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u57 Z2525 57),(R Z7568 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z974,(R Z5281 u107 107),Z974,Z974⟩,⟨(R (R u102 Z1971 102) u110 110),Z6890,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R Z2716 u84 84)⟩,⟨⟨(R u71 Z331 71),Z4100,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z5641,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2149,Z7064,Z2149,Z2149⟩,Z3018⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z4917 u84 84),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u127 Z1595 127),(R Z5798 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2347 u125 125),Z7316,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3333⟩,⟨⟨Z758,(R Z5120 u84 84),Z758,Z758⟩,⟨Z1782,Z6302,Z1782,Z1782⟩,⟨Z2567,Z7678,Z2567,Z2567⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,Z5308,Z1056,Z1056⟩,⟨(R u71 Z2007 71),Z6919,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2767 u125 125)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4243 u56 56) u120 120),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R Z1207 u56 56),(R Z5676 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2194,Z7123,Z2194,Z2194⟩,Z3106⟩,⟨⟨Z641,Z4995,Z641,Z641⟩,⟨(R Z1655 u94 94),(R (R Z5829 u56 56) u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u127 Z2435 127),Z7419,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3412⟩,⟨⟨Z798,(R (R Z5158 u84 84) u107 107),Z798,Z798⟩,⟨Z1823,(R Z6411 u28 28),Z1823,Z1823⟩,⟨Z2611,(R Z7746 u28 28),Z2611,Z2611⟩,Z3594⟩⟩,⟨⟨⟨Z261,Z3833,Z261,Z261⟩,⟨Z1088,Z5573,Z1088,Z1088⟩,⟨(R (R Z2054 u38 38) u56 56),Z6942,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R Z2848 u56 56)⟩,⟨⟨(R u65 Z430 65),Z4567,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R Z5705 u56 56) u120 120),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z2256,Z7173,Z2256,Z2256⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z677 u30 30),(R (R Z5033 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1704 65),Z5858,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2486,Z7479,Z2486,Z2486⟩,Z3451⟩,⟨⟨(R u65 Z849 65),Z5222,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),(R Z6555 u28 28),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2649,Z7799,Z2649,Z2649⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R Z5255 u56 56) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1914,Z6690,Z1914,Z1914⟩,Z2681⟩,⟨⟨(R u7 Z314 7),Z3877,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z5619 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z7037,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z4668,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R u27 Z1554 27),Z5777,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2310,Z7283,Z2310,Z2310⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u7 Z723 7),(R Z5069 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1755 102),(R Z6194 u28 28),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2542 121),(R Z7589 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z994 u4 4) u28 28),Z5288,(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6894,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,Z2722⟩,⟨⟨(R u7 Z336 7),Z4116,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z5648,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2159 u58 58),Z7073,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z595 76),(R (R Z4934 u56 56) u120 120),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5804 u56 56) u107 107) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2360 62),Z7349,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3372⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1790,Z6330,Z1790,Z1790⟩,⟨Z2576,(R Z7695 u28 28),Z2576,Z2576⟩,Z3564⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3795,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1064,(R (R Z5529 u56 56) u120 120),Z1064,Z1064⟩,⟨(R u71 Z2016 71),Z6923,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2772⟩,⟨⟨Z387,Z4399,Z387,Z387⟩,⟨(R (R Z1230 u84 84) u120 120),Z5685,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2207,Z7145,Z2207,Z2207⟩,Z3119⟩,⟨⟨Z649,(R Z5012 u107 107),Z649,Z649⟩,⟨(R u1 Z1663 1),(R (R Z5835 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u107 107),Z7440,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3420⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1830,Z6443,Z1830,Z1830⟩,⟨Z2620,(R Z7757 u28 28),Z2620,Z2620⟩,Z3613⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3840,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1098 u30 30),Z5582,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u102 Z2058 102),Z6966,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z2863⟩,⟨⟨(R u26 Z446 26),Z4584,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5756 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2268 u12 12),Z7198,(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R u127 Z3243 127)⟩,⟨⟨Z683,Z5040,Z683,Z683⟩,⟨(R Z1733 u38 38),(R (R Z5869 u56 56) u120 120),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2490,Z7510,Z2490,Z2490⟩,Z3458⟩,⟨⟨(R u65 Z856 65),Z5231,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u68 Z1860 68),Z6586,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2657,Z7812,Z2657,Z2657⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z926 27),Z5270,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u102 Z1954 102),Z6710,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R Z2689 u56 56)⟩,⟨⟨(R u71 Z318 71),Z3898,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z5632,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z7054,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R Z4700 u56 56) u120 120),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u27 Z1565 27),(R (R Z5786 u56 56) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2320,Z7295,Z2320,Z2320⟩,Z3317⟩,⟨⟨(R u71 Z739 71),(R (R Z5106 u84 84) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1762,Z6214,Z1762,Z1762⟩,⟨(R u121 Z2550 121),(R Z7593 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3522⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3757,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1030,Z5294,Z1030,Z1030⟩,⟨(R u7 Z1986 7),Z6898,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2740⟩,⟨⟨(R u7 Z343 7),(R Z4176 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1177,Z5665,Z1177,Z1177⟩,⟨Z2171,Z7078,Z2171,Z2171⟩,(R u121 Z3046 121)⟩,⟨⟨Z620,Z4981,Z620,Z620⟩,⟨Z1637,(R Z5812 u107 107),Z1637,Z1637⟩,⟨Z2401,Z7404,Z2401,Z2401⟩,Z3378⟩,⟨⟨Z787,(R (R (R Z5135 u56 56) u84 84) u120 120),Z787,Z787⟩,⟨(R Z1814 u67 67),Z6354,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2584 u58 58),Z7723,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3806,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1073,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1073,Z1073⟩,⟨(R u71 Z2022 71),Z6928,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z4459 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5691,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2243,Z7154,Z2243,Z2243⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z654,Z5019,Z654,Z654⟩,⟨(R u65 Z1689 65),Z5841,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z7461,Z2463,Z2463⟩,Z3427⟩,⟨⟨Z811,(R Z5176 u84 84),Z811,Z811⟩,⟨Z1845,Z6502,Z1845,Z1845⟩,⟨Z2635,(R Z7768 u28 28),Z2635,Z2635⟩,Z3618⟩⟩,⟨⟨⟨(R u102 Z289 102),Z3859,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1105,Z5590,Z1105,Z1105⟩,⟨(R u102 Z2071 102),Z6985,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u127 Z2868 127)⟩,⟨⟨(R Z462 u12 12),(R Z4608 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1470 u25 25) u30 30),Z5761,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2282,(R Z7228 u28 28),Z2282,Z2282⟩,(R u127 Z3247 127)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5048 u56 56) u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1737 u38 38),Z6094,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2503 u110 110),(R Z7529 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3472⟩,⟨⟨(R u26 Z873 26),Z5239,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u68 Z1864 68),Z6610,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2662,Z7825,Z2662,Z2662⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z887,(R (R Z5244 u56 56) u120 120),Z887,Z887⟩,⟨(R u102 Z1898 102),Z6642,(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z2668⟩,⟨⟨Z294,Z3864,Z294,Z294⟩,⟨Z1121,(R Z5608 u107 107),Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z7011,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u76 Z479 76),Z4636,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1490,Z5768,Z1490,Z1490⟩,⟨(R u76 Z2287 76),(R Z7253 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u7 Z710 7),(R Z5060 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1744 102),(R Z6130 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2512 57),Z7561,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3726,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z5277 u107 107),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u102 Z1963 102),Z6887,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R Z2713 u120 120)⟩,⟨⟨(R u71 Z325 71),Z4083,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),Z5638,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2143,Z7060,Z2143,Z2143⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R (R Z4724 u56 56) u120 120),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R u127 Z1588 127),(R Z5794 u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7303,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3325⟩,⟨⟨(R u71 Z748 71),(R Z5113 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1771,Z6234,Z1771,Z1771⟩,⟨Z2563,Z7628,Z2563,Z2563⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,Z5301,Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z6912,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2758⟩,⟨⟨(R u71 Z364 71),Z4215,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1203,(R Z5672 u107 107),Z1203,Z1203⟩,⟨(R Z2187 u110 110),Z7100,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z631,Z4992,Z631,Z631⟩,⟨Z1649,Z5821,Z1649,Z1649⟩,⟨(R Z2425 u63 63),(R Z7413 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3386⟩,⟨⟨(R u76 Z795 76),(R Z5153 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1819,Z6386,Z1819,Z1819⟩,⟨Z2607,(R Z7739 u28 28),Z2607,Z2607⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3824,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,Z5566,Z1082,Z1082⟩,⟨Z2048,Z6938,Z2048,Z2048⟩,(R u126 (R u102 Z2818 102) 126)⟩,⟨⟨(R u65 Z424 65),(R Z4556 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R Z5699 u56 56) u120 120),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2250,Z7166,Z2250,Z2250⟩,(R u62 Z3191 62)⟩,⟨⟨Z665,(R Z5027 u107 107),Z665,Z665⟩,⟨(R u65 Z1700 65),(R (R Z5850 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2478 u64 64),Z7472,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3445⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),(R Z6543 u28 28),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2645,Z7778,Z2645,Z2645⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3703,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5251,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1903 102),Z6674,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2675⟩,⟨⟨(R u7 Z309 7),Z3874,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1127 u94 94),Z5615,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2100 57),Z7027,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩,⟨⟨Z493,Z4652,Z493,Z493⟩,⟨(R (R Z1498 u94 94) u125 125),Z5772,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2300,Z7268,Z2300,Z2300⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u7 Z719 7),(R Z5066 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z1751 102),Z6162,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2535 121),(R Z7578 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z977,(R (R (R Z5282 u56 56) u107 107) u120 120),Z977,Z977⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6891 u28 28),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R (R Z2717 u84 84) u120 120)⟩,⟨⟨(R u71 Z332 71),Z4108,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5643,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,Z7068,Z2151,Z2151⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R Z1600 u91 91),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u62 Z2351 62),(R Z7322 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3337⟩,⟨⟨Z768,(R Z5121 u84 84),Z768,Z768⟩,⟨Z1787,(R Z6310 u28 28),Z1787,Z1787⟩,⟨Z2570,Z7683,Z2570,Z2570⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3782,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,(R (R Z5310 u56 56) u120 120),Z1058,Z1058⟩,⟨(R u71 Z2010 71),Z6920,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2769 u125 125)⟩,⟨⟨(R u71 Z368 71),(R (R Z4244 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1210,Z1210⟩,⟨Z2196,Z7124,Z2196,Z2196⟩,Z3115⟩,⟨⟨Z644,Z4998,Z644,Z644⟩,⟨(R Z1656 u94 94),Z5830,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u127 Z2437 127),(R Z7424 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3413⟩,⟨⟨Z799,(R (R Z5159 u84 84) u107 107),Z799,Z799⟩,⟨Z1824,Z6418,Z1824,Z1824⟩,⟨Z2612,(R Z7749 u28 28),Z2612,Z2612⟩,Z3595⟩⟩,⟨⟨⟨Z268,Z3835,Z268,Z268⟩,⟨Z1092,(R (R Z5574 u56 56) u120 120),Z1092,Z1092⟩,⟨(R Z2055 u56 56),Z6955,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨(R u65 Z431 65),Z4576,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R Z5753 u107 107),(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z2259,(R Z7178 u28 28),Z2259,Z2259⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z678 u30 30),Z5034,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1712,(R (R Z5860 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2487,Z7484,Z2487,Z2487⟩,Z3452⟩,⟨⟨(R u65 Z851 65),Z5225,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),(R Z6559 u28 28),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2651,Z7801,Z2651,Z2651⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5256,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1923,Z6694,Z1923,Z1923⟩,Z2682⟩,⟨⟨(R u7 Z315 7),Z3878,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z7046,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R (R Z4683 u56 56) u120 120),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u27 Z1558 27),(R (R Z5780 u56 56) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2313,Z7288,Z2313,Z2313⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1756 102),(R Z6195 u28 28),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2544 121),(R Z7590 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3742,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z5289 u56 56) u120 120),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1977,Z6895,Z1977,Z1977⟩,Z2726⟩,⟨⟨(R u7 Z337 7),(R Z4151 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R (R Z5650 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2161 u58 58),Z7074,(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u57 (R u27 Z3033 27) 57)⟩,⟨⟨Z599,Z4935,Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5805 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2364 62),(R Z7360 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3373⟩,⟨⟨(R Z780 u12 12),(R (R Z5129 u84 84) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1791,Z6334,Z1791,Z1791⟩,⟨Z2579,Z7701,Z2579,Z2579⟩,Z3566⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3799,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1067,Z5545,Z1067,Z1067⟩,⟨(R u71 Z2018 71),Z6924,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 Z2777 62)⟩,⟨⟨(R u1 Z389 1),(R (R Z4411 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5687,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2209,Z7147,Z2209,Z2209⟩,Z3120⟩,⟨⟨Z651,Z5014,Z651,Z651⟩,⟨(R u1 Z1666 1),Z5838,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,(R Z7448 u28 28),Z2454,Z2454⟩,Z3422⟩,⟨⟨(R u76 Z803 76),(R Z5170 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1832,(R Z6455 u28 28),Z1832,Z1832⟩,⟨Z2623,(R Z7761 u28 28),Z2623,Z2623⟩,Z3614⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3841,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1101 u30 30),(R (R Z5584 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2061,Z6967,Z2061,Z2061⟩,Z2864⟩,⟨⟨(R u26 Z450 26),(R Z4592 u107 107),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1447,(R Z5757 u107 107),Z1447,Z1447⟩,⟨Z2279,Z7200,Z2279,Z2279⟩,(R u127 Z3244 127)⟩,⟨⟨Z689,Z5043,Z689,Z689⟩,⟨(R Z1734 u38 38),Z6030,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2497,(R Z7512 u28 28),Z2497,Z2497⟩,Z3469⟩,⟨⟨Z859,(R (R Z5232 u56 56) u120 120),Z859,Z859⟩,⟨Z1861,Z6594,Z1861,Z1861⟩,⟨Z2658,Z7813,Z2658,Z2658⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,Z5271,Z940,Z940⟩,⟨(R u102 Z1956 102),Z6711,(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z2694⟩,⟨⟨(R u71 Z320 71),(R Z4052 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),Z5633,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u107 107),Z7055,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R (R Z4711 u56 56) u120 120),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R Z1577 u63 63),(R Z5789 u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2334,(R Z7297 u28 28),Z2334,Z2334⟩,Z3318⟩,⟨⟨(R u71 Z740 71),(R Z5107 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,Z6218,Z1765,Z1765⟩,⟨(R u121 Z2551 121),(R Z7594 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3758,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1032,(R (R Z5295 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z6899,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2741⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z5666,Z1182,Z1182⟩,⟨Z2177,Z7084,Z2177,Z2177⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z621,(R Z4982 u107 107),Z621,Z621⟩,⟨Z1638,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1638,Z1638⟩,⟨Z2402,Z7405,Z2402,Z2402⟩,Z3380⟩,⟨⟨Z788,(R Z5136 u84 84),Z788,Z788⟩,⟨(R (R Z1815 u67 67) u107 107),Z6359,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R Z2585 u58 58),Z7728,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3809,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1075,(R Z5557 u107 107),Z1075,Z1075⟩,⟨(R u71 Z2023 71),Z6932,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u102 Z2806 102) 126)⟩,⟨⟨(R u65 Z415 65),Z4500,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5693,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2244,Z7158,Z2244,Z2244⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z656,(R Z5021 u107 107),Z656,Z656⟩,⟨(R u65 Z1692 65),(R (R Z5844 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2469,Z7463,Z2469,Z2469⟩,Z3428⟩,⟨⟨(R u1 Z814 1),(R Z5179 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1846,Z6518,Z1846,Z1846⟩,⟨Z2637,Z7769,Z2637,Z2637⟩,Z3619⟩⟩,⟨⟨⟨Z290,Z3860,Z290,Z290⟩,⟨Z1106,Z5591,Z1106,Z1106⟩,⟨Z2074,Z6988,Z2074,Z2074⟩,(R u127 Z2869 127)⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1472 u25 25) u30 30),Z5762,(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨(R u76 Z2283 76),Z7243,(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5051 u56 56) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1738 u38 38),Z6106,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2504 u110 110),Z7548,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3475⟩,⟨⟨(R u26 Z875 26),Z5240,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1865,Z6614,Z1865,Z1865⟩,⟨Z2663,Z7828,Z2663,Z2663⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32713 ok32713)
