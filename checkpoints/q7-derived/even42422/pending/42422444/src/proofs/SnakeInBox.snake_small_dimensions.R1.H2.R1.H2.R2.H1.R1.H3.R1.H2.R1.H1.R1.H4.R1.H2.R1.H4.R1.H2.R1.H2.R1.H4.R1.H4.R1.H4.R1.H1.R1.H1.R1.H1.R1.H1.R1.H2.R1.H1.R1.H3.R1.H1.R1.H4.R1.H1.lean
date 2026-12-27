import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s30105 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85771235524636) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 7379562406379015110684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082885) (lf 126459138850900) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 14899937374) (lf 2023635) (lf 2023635))) (node (node (lf 7527046280383705464964) (lf 102260219002891) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 1144019870012129344) (lf 16040583343) (lf 16040583343)) (node (lf 186922681532436) (lf 16443326538) (lf 186922681532436) (lf 186922681532436)) (node (lf 140204310257855) (lf 828750302701420570) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10256524826167014998022) (lf 14630469643) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953559197) (lf 15033172020) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457250336) (lf 1130517868430622782) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424553) (lf 1044953874094161990) (lf 3424553) (lf 3424553))) (node (node (lf 2214846487) (lf 12885426200) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 1035953271506518080) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 91270202834976) (lf 135805726941351) (lf 135805726941351)) (lf 3539297))) (node (node (node (lf 1204363) (lf 1116978478555529244) (lf 1204363) (lf 1204363)) (node (lf 162734700625956) (lf 1144026466008154140) (lf 162734700625956) (lf 162734700625956)) (node (lf 7449747535) (lf 16643981398) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 6272613637970259607564) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695903) (lf 105562445086784) (lf 1695903) (lf 1695903)) (node (lf 1532083) (lf 14631141466) (lf 1532083) (lf 1532083)) (node (lf 1558297154224275482) (lf 1130496974890811412) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3252619) (lf 1044936279357980704) (lf 3252619) (lf 3252619))) (node (node (lf 87421711769747) (lf 139653278654590) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200686117039) (lf 8043681238323460374586) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709890896033) (lf 90169349013516) (lf 123709890896033) (lf 123709890896033)) (lf 3522875)) (node (node (lf 12819095703) (lf 123151745450008) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 981894675970048072) (lf 1630279) (lf 1630279)) (node (lf 860233) (lf 96768163708966) (lf 860233) (lf 860233)) (lf 3506553))) (node (node (node (lf 13221601413) (lf 1409159) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 9150566931048665137180) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 136354475212896) (lf 16040845519) (lf 16040845519)) (node (lf 136905775325369) (lf 972862191839690772) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 936845490254913676) (lf 13691314262) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16577405079) (lf 12482723892) (lf 16577405079) (lf 16577405079)) (node (lf 14832853197) (lf 1130525562596212762) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 8781695107665167712298) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 1008892084880637976) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421857) (lf 9150566947541339553850) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007331) (lf 104463537258516) (lf 15504007331) (lf 15504007331)) (lf 3260743)) (node (node (lf 123705863954589) (lf 15033171992) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729259987013) (lf 136352864600136) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523735087) (lf 122057602613296) (lf 8523735087) (lf 8523735087)) (lf 85770966892568))) (node (node (node (lf 1155211) (lf 123154362794036) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 119858310889524) (lf 7449485359) (lf 7449485359)) (node (lf 8265082710607389065360) (lf 16845635616) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105565) (lf 8560145015501272629268) (lf 2105565) (lf 2105565))) (node (node (lf 7748434236364146507923) (lf 136348502523988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414162721943142426) (lf 136353133035572) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195727) (lf 1130507971483648042) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293467) (lf 1071971072872398928) (lf 3293467) (lf 3293467))) (node (node (lf 121506572230797) (lf 136350985551896) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445602264933327044768) (lf 1035940077366984768) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029808136231) (lf 107762206408726) (lf 61029808136231) (lf 61029808136231)) (lf 3539285)) (node (node (lf 6644097059) (lf 125355869569052) (lf 6644097059) (lf 6644097059)) (node (lf 1044949476249747652) (lf 1035951073288568928) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 860209) (lf 114362363281476) (lf 860209) (lf 860209)) (lf 9328820248)))) (node (node (node (node (lf 286739) (lf 864776894657298443) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 1026926278626246684) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 1144040757645852756) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056371) (lf 130857453863016) (lf 2056371) (lf 2056371))) (node (node (lf 1187979) (lf 1008908580172857402) (lf 1187979) (lf 1187979)) (node (lf 532529) (lf 13691617364) (lf 532529) (lf 532529)) (node (lf 12618104422856248672326) (lf 2007256) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445881521099733975230) (lf 7305658335394219212826) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86871553228934) (lf 1144034160575987723) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956091) (lf 139653278580788) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556703776) (lf 1130517868967493702) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244331) (lf 8781650092559614853200) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 981894675969933336) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342723) (lf 9371981922920320254016) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870068535266394278) (lf 108862389141536) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457393))) (node (node (node (lf 1597587) (lf 11543150603) (lf 1597587) (lf 1597587)) (node (lf 1342104577880973322) (lf 1035913683047972892) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 6375989319) (lf 1035953273251348570) (lf 6375989319) (lf 6375989319)) (node (lf 2040055) (lf 8560009903114404757516) (lf 2040055) (lf 2040055))) (node (node (lf 2214731789) (lf 1008911878707740736) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 15033794656) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350227) (lf 1130494776001740822) (lf 122610379350227) (lf 122610379350227)) (node (lf 3482023) (lf 1044953871544025120) (lf 3482023) (lf 3482023))) (node (node (lf 120407060603027) (lf 16643981319) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325179) (lf 981896881435787322) (lf 17114325179) (lf 17114325179)) (node (lf 141302345375905) (lf 108861046964236) (lf 141302345375905) (lf 141302345375905)) (lf 3309887)) (node (node (lf 53328528793625) (lf 136347495596056) (lf 53328528793625) (lf 53328528793625)) (node (lf 98530627489893313900199942) (lf 8265123239698251857992) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899593) (lf 14496874534) (lf 136904835899593) (lf 136904835899593)) (lf 3416479))) (node (node (node (lf 1105927) (lf 139649520590974) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 123155772080156) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223433) (lf 1144040764491153510) (lf 6510223433) (lf 6510223433)) (node (lf 136904835801273) (lf 828750302298767380) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812127763) (lf 126457528541286) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287270054) (lf 125357210992692) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14832738461) (lf 1130507970812559392) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 118759605272624) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305635348) (lf 1116978477548142616) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 141300197744801) (lf 1117018064396681274) (lf 141300197744801) (lf 141300197744801)) (node (lf 125909316706469) (lf 114359142055956) (lf 125909316706469) (lf 125909316706469)) (lf 3162443)) (node (node (lf 123708011454621) (lf 139653278580760) (lf 123708011454621) (lf 123708011454621)) (node (lf 1477237857751474246) (lf 1671252) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 139654017630382) (lf 13154844740) (lf 139654017630382) (lf 139654017630382)) (lf 11542921227))) (node (node (node (lf 1155085) (lf 425995) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 136350985551924) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229187940496) (lf 16845684774) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1810621) (lf 1044953870738718740) (lf 1810621) (lf 1810621))) (node (node (lf 46732801155093) (lf 119855827861590) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276699) (lf 126450682986548) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862815) (lf 1130525563669954602) (lf 140202833862815) (lf 140202833862815)) (node (lf 3440925) (lf 1044957171689521246) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638221) (lf 119852807651352) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033730115) (lf 981890277923536960) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643271) (lf 14496743446) (lf 128108608643271) (lf 128108608643271)) (lf 3359067)) (node (node (lf 15235063971) (lf 900805692213329948) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1867980) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 114362497499206) (lf 974931) (lf 974931)) (lf 123154362794008)))) (node (node (node (node (lf 1106053) (lf 85767544340491) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 918844285615931420) (lf 15503581351) (lf 15503581351)) (node (lf 936861435992506508) (lf 125358956036182) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9224480056518695862450) (lf 972858892767887372) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695889) (lf 12483387450) (lf 1695889) (lf 1695889)) (node (lf 105564995961004) (lf 126455380754516) (lf 105564995961004) (lf 105564995961004)) (node (lf 15034163400) (lf 16846225512) (lf 15034163400) (lf 15034163400)) (node (lf 17249018081) (lf 1044936278955327514) (lf 17249018081) (lf 17249018081))) (node (node (lf 153933775577108) (lf 15033171979) (lf 153933775577108) (lf 153933775577108)) (node (lf 11732696719620923834398) (lf 17046683700) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025179345) (lf 1130525566220091472) (lf 123710025179345) (lf 123710025179345)) (lf 3424565)) (node (node (lf 6375858207) (lf 119860458373144) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342661) (lf 1035940077903855688) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870067985174806694) (lf 127554087092256) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391859))) (node (node (node (lf 1409392645) (lf 105564660129856) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649251) (lf 981870486714236956) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448519) (lf 126458467762266) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 972874285930905612) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 12885426187) (lf 5436088337) (lf 5436088337)) (node (lf 169328347742228) (lf 139653278957694) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245001371) (lf 1130491477735243802) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 7453376409769309945894) (lf 3244301) (lf 3244301))) (node (node (lf 6862900449933387776138) (lf 1144050653854679160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325151) (lf 981886979388637242) (lf 17114325151) (lf 17114325151)) (node (lf 9445746397716005126304) (lf 82473304375316) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440961)) (node (node (lf 53330676293661) (lf 704536) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007486189767) (lf 8486511190180933402696) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117020816129425608) (lf 12349423658) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3441023))) (node (node (node (lf 1237127) (lf 105562444922932) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 1144039660147687452) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858317001) (lf 139654620758136) (lf 114912858317001) (lf 114912858317001)) (node (lf 9445854496202495295672) (lf 8781370836397368541204) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10403094675) (lf 9060401236) (lf 10403094675) (lf 10403094675)) (node (lf 1107989973884518550) (lf 109956800512052) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825498701911) (lf 1130534359360454692) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408153) (lf 999917876343980080) (lf 3408153) (lf 3408153))) (node (node (lf 88521223397525) (lf 105564659515416) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115288670369) (lf 900825484228100160) (lf 106115288670369) (lf 106115288670369)) (node (lf 9003056068993060733092) (lf 130851816718356) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293515)) (node (node (lf 1008911880453079196) (lf 17046683672) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 119311039013063) (lf 1671254) (lf 119311039013063) (lf 119311039013063)) (node (lf 1144045712428351662) (lf 1769656) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 102258473893899))) (node (node (node (lf 95118293082253) (lf 136348770959412) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 1116994973712973882) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 16845766704) (lf 5704933443) (lf 5704933443)) (node (lf 1720444884563640414) (lf 8560036930209727168534) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85771907383428) (lf 15301926998) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029082) (lf 119852807929908) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926708908190) (lf 1130512369932877872) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211553) (lf 1044953873557291070) (lf 3211553) (lf 3211553))) (node (node (lf 6936696433977169445004) (lf 136347495333912) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161584323) (lf 1026940574693539904) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 93468823470106) (lf 131407277777063) (lf 131407277777063)) (lf 3277151)) (node (node (lf 12013887651) (lf 1035913683047710748) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 15301525588) (lf 113813212455107) (lf 113813212455107)) (node (lf 1666396739890462770) (lf 130855172161606) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 136348502523928)))) (node (node (node (node (lf 1597573) (lf 981870486713761803) (lf 1597573) (lf 1597573)) (node (lf 7046832167) (lf 109961632350236) (lf 7046832167) (lf 7046832167)) (node (lf 1695823) (lf 15033172054) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 828747003226963980) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302663) (lf 1144016568389681163) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 15302230102) (lf 1466419) (lf 1466419)) (node (lf 136354476007624) (lf 1130514566540247052) (lf 136354476007624) (lf 136354476007624)) (node (lf 3187075) (lf 882806692772347936) (lf 3187075) (lf 3187075))) (node (node (lf 50031738707987) (lf 1144037459110920203) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200686117051) (lf 8265006138411358617658) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025113761) (lf 81373255860236) (lf 123710025113761) (lf 123710025113761)) (lf 3359035)) (node (node (lf 14966595743) (lf 1671192) (lf 14966595743) (lf 14966595743)) (node (lf 918844288368394372) (lf 1035937872303784008) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 860263) (lf 114360215797796) (lf 860263) (lf 860263)) (lf 3408249))) (node (node (node (lf 4630683653) (lf 123156846141536) (lf 4630683653) (lf 4630683653)) (node (lf 837764100167843978) (lf 8265123215508996046876) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966972619) (lf 1035953273654001760) (lf 14966972619) (lf 14966972619)) (node (lf 25233924200) (lf 8559964871516177481748) (lf 25233924200) (lf 25233924200))) (node (node (lf 14026940557) (lf 109960223178824) (lf 14026940557) (lf 14026940557)) (node (lf 12819308711) (lf 900822184887795764) (lf 12819308711) (lf 12819308711)) (node (lf 9224371956933029609626) (lf 1130507970409906202) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 999917875672891430) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539877081226) (lf 112160655245336) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 125356808519738) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 91269397528596) (lf 15504023779) (lf 15504023779)) (lf 3195205)) (node (node (lf 53330676293649) (lf 14630469656) (lf 53330676293649) (lf 53330676293649)) (node (lf 1035941177416278150) (lf 15302459464) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8523735143) (lf 12349472816) (lf 8523735143) (lf 8523735143)) (lf 9059893259))) (node (node (node (lf 106507) (lf 5637570571) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 105564659515444) (lf 1433647) (lf 1433647)) (node (lf 114912724066449) (lf 16845537300) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105595) (lf 8560081965106489327636) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 123154631229524) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 1144024264971190324) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364418639) (lf 1130512369261789222) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162395) (lf 8781695110963702595632) (lf 3162395) (lf 3162395))) (node (node (lf 86322065875085) (lf 123156845821976) (lf 86322065875085) (lf 86322065875085)) (node (lf 7121298999747529801888) (lf 109964048269376) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029942616135) (lf 91269531746326) (lf 61029942616135) (lf 61029942616135)) (lf 3375445)) (node (node (lf 2617548835) (lf 900814493943660572) (lf 2617548835) (lf 2617548835)) (node (lf 128107668906181) (lf 1035947774753685594) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944145) (lf 108864402407486) (lf 7449944145) (lf 7449944145)) (lf 13691314200))) (node (node (node (lf 112711552835717) (lf 864793387331960843) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 1008911881190768704) (lf 12819226795) (lf 12819226795)) (node (lf 119860928987282) (lf 16443277380) (lf 119860928987282) (lf 119860928987282)) (node (lf 141304358953183) (lf 8560181045397803286550) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10470203524) (lf 139647037456470) (lf 10470203524) (lf 10470203524)) (node (lf 12953559227) (lf 125358956036148) (lf 12953559227) (lf 12953559227)) (node (lf 1144036915530023070) (lf 1130525564072607792) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3227943) (lf 8781560015069509140550) (lf 3227943) (lf 3227943))) (node (node (lf 8117414155484147122316) (lf 105558888153112) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235342531) (lf 1026943873228472384) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 114359544709146) (lf 131407143526599) (lf 131407143526599)) (lf 3408225)) (node (node (lf 125905692565667) (lf 7379535384781250838556) (lf 125905692565667) (lf 125905692565667)) (node (lf 927853687049044106) (lf 1035947767908483156) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007251) (lf 14497218640) (lf 2007251) (lf 2007251)) (lf 94568469200907))))) (node (node (node (node (node (lf 286725) (lf 837755301658050588) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 864776895999770652) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082829) (lf 1867860) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 15571026024) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980775231620) (lf 102263641784378) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450033) (lf 109962706190408) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 16845979722) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203773386943) (lf 7305631313796454940698) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517438318590189256710) (lf 1117012562409111563) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12684992669) (lf 126459138850868) (lf 12684992669) (lf 12684992669)) (node (lf 193520556818464) (lf 1130525565012131902) (lf 193520556818464) (lf 193520556818464)) (node (lf 3457321) (lf 1044953874765250640) (lf 3457321) (lf 3457321))) (node (node (lf 4228128799) (lf 1144019866924613656) (lf 4228128799) (lf 4228128799)) (node (lf 46734143692867) (lf 15302393920) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143297191) (lf 96767761055776) (lf 131407143297191) (lf 131407143297191)) (lf 3457383))) (node (node (node (lf 1335435) (lf 1144000076319801372) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 85767679016988) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1026943874973302874) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 828750301761896460) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695919) (lf 105562176667712) (lf 1695919) (lf 1695919)) (node (lf 1466531) (lf 1117012565899018330) (lf 1466531) (lf 1466531)) (node (lf 1558297154224209946) (lf 134702523645972) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3318163) (lf 1071957877122252832) (lf 3318163) (lf 3318163))) (node (node (lf 102815008792731) (lf 15435874315) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200686117023) (lf 8486403096093294919738) (lf 140200686117023) (lf 140200686117023)) (node (lf 141302345441489) (lf 91268860657676) (lf 141302345441489) (lf 141302345441489)) (lf 3211583)) (node (node (lf 14966579351) (lf 15301509144) (lf 14966579351) (lf 14966579351)) (node (lf 47834058006599) (lf 1008916274136924232) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835916005) (lf 12349390886) (lf 136904835916005) (lf 136904835916005)) (lf 3539321))) (node (node (node (lf 11074183301) (lf 1409035) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 9371927859933582409756) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 139653010145376) (lf 1712209) (lf 1712209)) (node (lf 141303956185305) (lf 8559982885914686996500) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1204243) (lf 13690912779) (lf 1204243) (lf 1204243)) (node (lf 12819259559) (lf 900825483422728244) (lf 12819259559) (lf 12819259559)) (node (lf 14832853149) (lf 1130534358689366042) (lf 14832853149) (lf 14832853149)) (node (lf 3326223) (lf 855785096081817648) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 125354794778648) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 9371927876426256826426) (lf 106115691389105) (lf 106115691389105)) (node (lf 1035953273856082082) (lf 107762072190996) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342663)) (node (node (lf 123708011454623) (lf 1144037459110920216) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874311) (lf 139651399532616) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203773452495) (lf 127555160834096) (lf 140203773452495) (lf 140203773452495)) (lf 85763786211339))) (node (node (node (lf 1269899) (lf 126452897726516) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 15302230068) (lf 3154468903) (lf 3154468903)) (node (lf 941365585509941392) (lf 16443015204) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105533) (lf 8560181044298291658772) (lf 2105533) (lf 2105533))) (node (node (lf 1220629) (lf 136347495596043) (lf 1220629) (lf 1220629)) (node (lf 105016045559963) (lf 139651667968052) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862875) (lf 1130512369530224682) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326235) (lf 122060287705182) (lf 3326235) (lf 3326235))) (node (node (lf 88521223348365) (lf 139649520484376) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602263833815416992) (lf 13691781184) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 65427854647335) (lf 108861718052886) (lf 65427854647335) (lf 65427854647335)) (lf 3359063)) (node (node (lf 11208532131) (lf 1035922482765021212) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874296258756) (lf 1117015866581385312) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 663601) (lf 14497120324) (lf 663601) (lf 663601)) (lf 9060401176)))) (node (node (node (node (lf 548883) (lf 900805696709787676) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 8486367050803601473564) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301325) (lf 16643981396) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859795) (lf 6272559594774731063308) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 1008908580441292858) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 1671340) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672278) (lf 2056408) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249067257) (lf 7453250302382673575962) (lf 17249067257) (lf 17249067257))) (node (node (lf 18143619768341) (lf 125359359058016) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956079) (lf 15435874356) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025212121) (lf 1130534361642156102) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309867) (lf 1071984269159415912) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 13422362648) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 136352327729216) (lf 125907571876035) (lf 125907571876035)) (node (lf 8781695141208057757862) (lf 114359947362336) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3482023))) (node (node (node (lf 1597603) (lf 102266124582923) (lf 1597603) (lf 1597603)) (node (lf 10994520702000933650442) (lf 10469670940) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731143) (lf 15302606938) (lf 7449731143) (lf 7449731143)) (node (lf 17114783975) (lf 7305658327697637818380) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473613) (lf 125357211574336) (lf 3288473613) (lf 3288473613)) (node (lf 169328347856932) (lf 1144037462198173792) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610379350171) (lf 1130496975025029142) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 7305676356389798494246) (lf 3514795) (lf 3514795))) (node (node (lf 120409073885339) (lf 16643981323) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200551866543) (lf 13691732026) (lf 140200551866543) (lf 140200551866543)) (node (lf 9445746397716005191888) (lf 114358605185036) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3350935)) (node (node (lf 53330676293663) (lf 139646433132568) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217785703672605851654) (lf 8486484168583169130568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425608) (lf 122056931524646) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359103))) (node (node (node (lf 188423) (lf 102263641554996) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 9371954881531346681884) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750363153) (lf 16644866168) (lf 53331750363153) (lf 53331750363153)) (node (lf 9445854497302812360920) (lf 7305631310497920057364) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3422740499) (lf 1671179) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974287270038) (lf 1035933474257109044) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1826911) (lf 1130514567882424352) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 1044936280431722544) (lf 3227927) (lf 3227927))) (node (node (lf 1279039888305635340) (lf 1144000075715018776) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115557171377) (lf 126456320278586) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474179749) (lf 14496727060) (lf 128108474179749) (lf 128108474179749)) (lf 3195211)) (node (node (lf 123708011454609) (lf 15435874328) (lf 123708011454609) (lf 123708011454609)) (node (lf 1477237857751474244) (lf 136353133035604) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 131407076245678) (lf 13289062470) (lf 131407076245678) (lf 131407076245678)) (lf 9060122648))) (node (node (node (lf 9887580933094851559428) (lf 1138740) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449468967) (lf 102266124795962) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 16443064362) (lf 1728595) (lf 1728595)) (node (lf 1153058959936684220) (lf 1071975468502990868) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 46732801187861) (lf 119852807929867) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 688180) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612367) (lf 1130534359763107882) (lf 140202699612367) (lf 140202699612367)) (node (lf 3490077) (lf 1071978769453793374) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682637) (lf 15301247000) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 125357211172928) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 122055857782806) (lf 128108608643239) (lf 128108608643239)) (lf 3391835)) (node (node (lf 11476983971) (lf 112160655441948) (lf 11476983971) (lf 11476983971)) (node (lf 1486230763019452426) (lf 136354744336504) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 974899) (lf 14497136710) (lf 974899) (lf 974899)) (lf 123154631229464)))) (node (node (node (node (lf 1138821) (lf 85771235786780) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 900805693018800156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990906280989769868) (lf 14630469718) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2040053) (lf 8559955859918876213260) (lf 2040053) (lf 2040053))) (node (node (lf 1302667) (lf 1116994971229945914) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 1409108) (lf 97318457409680) (lf 97318457409680)) (node (lf 16644833497) (lf 16443621486) (lf 16644833497) (lf 16644833497)) (node (lf 17249018049) (lf 972891879056736282) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 1117015861950873696) (lf 1269787) (lf 1269787)) (node (lf 11732696719070832476190) (lf 918839889582620730) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 141302345490649) (lf 134705745428584) (lf 141302345490649) (lf 141302345490649)) (lf 3473717)) (node (node (lf 10805829787) (lf 123158993305624) (lf 10805829787) (lf 10805829787)) (node (lf 125907571875973) (lf 13691846728) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908841) (lf 91270471270436) (lf 1908841) (lf 1908841)) (lf 3506547))) (node (node (node (lf 2483134469) (lf 11543412747) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 1008892084881113116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 9371981937213971415130) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161192) (lf 8560181039900245147660) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5436219409) (lf 1144019867529101376) (lf 5436219409) (lf 5436219409)) (node (lf 12819308723) (lf 15436447846) (lf 12819308723) (lf 12819308723)) (node (lf 120410684874907) (lf 1130494776270176282) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260685) (lf 7674737338654227218470) (lf 3260685) (lf 3260685))) (node (node (lf 8043492070650799079562) (lf 94568469200920) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9371810785588751483038) (lf 12482936890) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9445746397715736690848) (lf 84672327663636) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3506497)) (node (node (lf 35736342700049) (lf 139646433148952) (lf 35736342700049) (lf 35736342700049)) (node (lf 927851487757353094) (lf 123158724870216) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136355080093896) (lf 108863060230186) (lf 136355080093896) (lf 136355080093896)) (lf 3473791))) (node (node (node (lf 1368199) (lf 109960223064116) (lf 1368199) (lf 1368199)) (node (lf 846773498580123788) (lf 126454307012636) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 123709085573325) (lf 16442818572) (lf 123709085573325) (lf 123709085573325)) (node (lf 2089211) (lf 7010555462912068419604) (lf 2089211) (lf 2089211))) (node (node (lf 12013707411) (lf 5772050443) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 981894675969933364) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451415) (lf 1130496976098770982) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424537) (lf 1044953872617766960) (lf 3424537) (lf 3424537))) (node (node (lf 88521223397517) (lf 13691617304) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197695665) (lf 8043681241621995257920) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099004218327990436) (lf 84672461881366) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342667)) (node (node (lf 8265006124671624773776) (lf 94568469397532) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128107668906183) (lf 139651667968086) (lf 128107668906183) (lf 128107668906183)) (node (lf 909417) (lf 14899675230) (lf 909417) (lf 909417)) (lf 105562176487448))) (node (node (node (lf 112710479126669) (lf 139647037456436) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819243183) (lf 105564659679296) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 2007224) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640382) (lf 972874286601994262) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10470203538) (lf 126452897726550) (lf 10470203538) (lf 10470203538)) (node (lf 9224227824150619963546) (lf 15301525556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1144037465621479582) (lf 1130514568956166192) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244321) (lf 972886384317087812) (lf 3244321) (lf 3244321))) (node (node (lf 8117288054694580748428) (lf 139646432870424) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235326147) (lf 119859653066816) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288199) (lf 12349292570) (lf 135805324288199) (lf 135805324288199)) (lf 3318163)) (node (node (lf 15235113123) (lf 10469408796) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 704596) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023669) (lf 114362765934666) (lf 2023669) (lf 2023669)) (lf 136347495104523)))) (node (node (node (node (lf 1204359) (lf 1008892087498440732) (lf 1204359) (lf 1204359)) (node (lf 7046832165) (lf 125358017052700) (lf 7046832165) (lf 7046832165)) (node (lf 5436465227) (lf 1867862) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 7305604284502109274124) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433735) (lf 900825487650652224) (lf 1433735) (lf 1433735)) (node (lf 3959857203) (lf 1409110) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 1103464382010146836) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 891813892027105312) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 1867787) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575599) (lf 105565599039546) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490593) (lf 82472767504396) (lf 141302345490593) (lf 141302345490593)) (lf 3391803)) (node (node (lf 10671579287) (lf 139651667968024) (lf 10671579287) (lf 10671579287)) (node (lf 1026930679425286276) (lf 13422461000) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274569) (lf 14496858148) (lf 7047274569) (lf 7047274569)) (lf 3424633))) (node (node (node (lf 4630814725) (lf 123156845821963) (lf 4630814725) (lf 4630814725)) (node (lf 837765199679471754) (lf 1026940572277620764) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714443) (lf 15302656096) (lf 16040714443) (lf 16040714443)) (node (lf 141303956300009) (lf 6272586620770541846548) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11879587985) (lf 1008916276754251848) (lf 11879587985) (lf 11879587985)) (node (lf 12819308695) (lf 102260353220660) (lf 12819308695) (lf 12819308695)) (node (lf 9224362949183415074970) (lf 1130512368456482842) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 828759099868315690) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 85767544340504) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 8265123232001670463546) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789635) (lf 93468420816916) (lf 15369789635) (lf 15369789635)) (lf 3227973)) (node (node (lf 87045020344130017658339344) (lf 1144034160575987736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177349128326) (lf 1117018065336205384) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927759) (lf 108863462883376) (lf 7449927759) (lf 7449927759)) (lf 11543830539))) (node (node (node (lf 221195) (lf 9328820276) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 109962706092084) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 16442900502) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056413) (lf 891813891221798932) (lf 2056413) (lf 2056413))) (node (node (lf 14161207443) (lf 126452897726548) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629418) (lf 15302492212) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105784551419033653416149022) (lf 1130517866820010022) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 118760544862278) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186389) (lf 15302230040) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595545776) (lf 112163071623232) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616103) (lf 93468555034646) (lf 61029942616103) (lf 61029942616103)) (lf 3391829)) (node (node (lf 2885984291) (lf 94568469659676) (lf 2885984291) (lf 2885984291)) (node (lf 128107668971721) (lf 14631403610) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944113) (lf 14497071166) (lf 7449944113) (lf 7449944113)) (lf 13690404875))) (node (node (node (lf 112711552966797) (lf 864793392365174842) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452267) (lf 125357211877440) (lf 16040452267) (lf 16040452267)) (node (lf 186922681647172) (lf 16845930564) (lf 186922681647172) (lf 186922681647172)) (node (lf 141304358953151) (lf 972891878788300822) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1237015) (lf 139646433148939) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 1035947767908483124) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 1130534360165761072) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 972891882009526342) (lf 3309863) (lf 3309863))) (node (node (lf 8117414157133615890572) (lf 981890277923356696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161633475) (lf 8486511185782886891584) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 14496776218) (lf 131407143526567) (lf 131407143526567)) (lf 3440993)) (node (node (lf 125905692565637) (lf 8043618171436002656284) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982156300426) (lf 14630469716) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007219) (lf 122059750096976) (lf 2007219) (lf 2007219)) (lf 94568470110236))))) (node (node (node (node (node (lf 548869) (lf 837755296490422283) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 864776896133988380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849541) (lf 136354743648340) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056419) (lf 15973679214) (lf 2056419) (lf 2056419))) (node (node (lf 253963) (lf 102260353220619) (lf 253963) (lf 253963)) (node (lf 4362477615) (lf 1035937877001551944) (lf 4362477615) (lf 4362477615)) (node (lf 52232641372183) (lf 16443375696) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445881521099734106334) (lf 972865490777276442) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10256777031044682629126) (lf 1144034160575987719) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864795044787617948) (lf 1867828) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1585320401457250336) (lf 1130534361105285182) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162411) (lf 1071975472529522768) (lf 3162411) (lf 3162411))) (node (node (lf 6375612447) (lf 112163608395800) (lf 6375612447) (lf 6375612447)) (node (lf 46734143692805) (lf 1144039662563606592) (lf 46734143692805) (lf 46734143692805)) (node (lf 135805189808295) (lf 12349341728) (lf 135805189808295) (lf 135805189808295)) (lf 3285391))) (node (node (node (lf 1597579) (lf 1144000075715018763) (lf 1597579) (lf 1597579)) (node (lf 10994520702000933650442) (lf 981870486714220572) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989323) (lf 123159932829786) (lf 6375989323) (lf 6375989323)) (node (lf 17114800375) (lf 7305631306099873546252) (lf 17114800375) (lf 17114800375))) (node (node (lf 7600842271574581133446) (lf 105562445103168) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466515) (lf 125359359361120) (lf 1466515) (lf 1466515)) (node (lf 1558295504352788506) (lf 138001058529300) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326211) (lf 972891879459389472) (lf 3326211) (lf 3326211))) (node (node (lf 120407194837147) (lf 1117019160485757030) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 109963645616186) (lf 12819325103) (lf 12819325103)) (node (lf 123709622460577) (lf 96766418878476) (lf 123709622460577) (lf 123709622460577)) (lf 3244351)) (node (node (lf 14966841503) (lf 126450682986520) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 13422477384) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608659657) (lf 108862791794726) (lf 128108608659657) (lf 128108608659657)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 1409163) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059277) (lf 1026943870812553244) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465225) (lf 15436906598) (lf 5436465225) (lf 5436465225)) (node (lf 141303956185273) (lf 6272613642368306118676) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1543675923) (lf 119860458774618) (lf 1543675923) (lf 1543675923)) (node (lf 12819161239) (lf 112163071459380) (lf 12819161239) (lf 12819161239)) (node (lf 15101305037) (lf 1130496975696117792) (lf 15101305037) (lf 15101305037)) (node (lf 3227925) (lf 891813893100847152) (lf 3227925) (lf 3227925))) (node (node (lf 10477894764999764770828) (lf 1035913683047514136) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691389089) (lf 123157785346106) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108474425541) (lf 108861583835156) (lf 128108474425541) (lf 128108474425541)) (lf 3408201)) (node (node (lf 106113677893777) (lf 126459138850840) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729796874309) (lf 15302492244) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773452463) (lf 130853695766576) (lf 140203773452463) (lf 140203773452463)) (lf 85771235328024))) (node (node (node (lf 1400971) (lf 425991) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 126455380754484) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 16845668388) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007261) (lf 972891878654083092) (lf 2007261) (lf 2007261))) (node (node (lf 29139004497941) (lf 139647037456468) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399583387) (lf 119852807913524) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195679) (lf 1130514568553513002) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375389) (lf 127557845844072) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638229) (lf 109955995041816) (lf 103914654638229) (lf 103914654638229)) (node (lf 1597507) (lf 1144026468424073280) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 111060741341206) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424599)) (node (node (lf 11476967587) (lf 11544002588) (lf 11476967587) (lf 11476967587)) (node (lf 1044953874766045382) (lf 1144037464345657440) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7047094321) (lf 122058944790596) (lf 7047094321) (lf 7047094321)) (lf 119855827861528)))) (node (node (node (node (lf 548899) (lf 112160655245323) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 105563585773596) (lf 11745419427) (lf 11745419427)) (node (lf 121509793800333) (lf 17046683732) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859763) (lf 828743704692031500) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 12482723847) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 119858310889556) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930377) (lf 16846143582) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249067233) (lf 8560054946807259938842) (lf 17249067233) (lf 17249067233))) (node (node (lf 1261025489527685140) (lf 1035951068658057312) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 69823350956063) (lf 1144040757645852724) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025212113) (lf 1130517869235929162) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375413) (lf 8781695136252470034526) (lf 3375413) (lf 3375413))) (node (node (lf 4228112407) (lf 1144024264971190296) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 139650862661696) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 14496825376) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506545))) (node (node (node (lf 7158066364012550996100) (lf 102266125246522) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 1116978477548601372) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 1117018066544164954) (lf 7449862223) (lf 7449862223)) (node (lf 2089207) (lf 828755799320117260) (lf 2089207) (lf 2089207))) (node (node (lf 5435957261) (lf 1035933476472012864) (lf 5435957261) (lf 5435957261)) (node (lf 169328347856916) (lf 1867948) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245066955) (lf 1130500273559961622) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 8781415882289246978086) (lf 3178765) (lf 3178765))) (node (node (lf 120409073901723) (lf 16644137080) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551866527) (lf 1144026468021420090) (lf 140200551866527) (lf 140200551866527)) (node (lf 8302034753247350751392) (lf 14496661516) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3375425)) (node (node (lf 35736342732825) (lf 119852807929880) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768159698950) (lf 119860189937736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093924) (lf 127554489745446) (lf 136355080093924) (lf 136355080093924)) (lf 3383707))) (node (node (node (lf 319495) (lf 105562176487476) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 15302098972) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416017) (lf 17047519358) (lf 5436416017) (lf 5436416017)) (node (lf 9445854497302812360888) (lf 972865490374623252) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570224147) (lf 136353133158520) (lf 5570224147) (lf 5570224147)) (node (lf 1107986675349635222) (lf 12885426228) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 53332690034775) (lf 1130525562998865952) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 1071957878195994672) (lf 3277079) (lf 3277079))) (node (node (lf 1279038238836817932) (lf 11543150616) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171361) (lf 136351925076026) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099005867797004484) (lf 122055723565076) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3244363)) (node (node (lf 864779649745649808) (lf 1144040757645852696) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 114912455614661) (lf 139651667968084) (lf 114912455614661) (lf 114912455614661)) (node (lf 139654017433774) (lf 13557497930) (lf 139654017433774) (lf 139654017433774)) (lf 9328558104))) (node (node (node (lf 9887580933094851559428) (lf 136348502523956) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449600047) (lf 125356809224250) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 16845717546) (lf 5839167571) (lf 5839167571)) (node (lf 2089087) (lf 8560289130689348747284) (lf 2089087) (lf 2089087))) (node (node (lf 83417800140907063963435012) (lf 123151745466379) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816351084699) (lf 136347495596084) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612319) (lf 1130507971886301232) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522845) (lf 1071984267011932264) (lf 3522845) (lf 3522845))) (node (node (lf 103914386137229) (lf 126450682724376) (lf 103914386137229) (lf 103914386137229)) (node (lf 13356277955) (lf 12885606464) (lf 13356277955) (lf 13356277955)) (node (lf 135805726957799) (lf 127553416003606) (lf 135805726957799) (lf 135805726957799)) (lf 3440987)) (node (node (lf 12013854883) (lf 981870486713958428) (lf 12013854883) (lf 12013854883)) (node (lf 1486237360290619402) (lf 139653279219838) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 811091) (lf 122059079008326) (lf 811091) (lf 811091)) (lf 15301926936)))) (node (node (node (node (lf 1204357) (lf 85770967367708) (lf 1204357) (lf 1204357)) (node (lf 3288653861) (lf 8265042150715703230492) (lf 3288653861) (lf 3288653861)) (node (lf 990904631520952460) (lf 1117012562409111638) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007269) (lf 6272568601973985820684) (lf 2007269) (lf 2007269))) (node (node (lf 1433739) (lf 1116994971498381370) (lf 1433739) (lf 1433739)) (node (lf 105564995960976) (lf 136350985551956) (lf 105564995960976) (lf 105564995960976)) (node (lf 16644776136) (lf 16846274670) (lf 16644776136) (lf 16644776136)) (node (lf 17248821441) (lf 1044953871141371930) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738724379) (lf 1117015860944044043) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575611) (lf 864793388674187322) (lf 12953575611) (lf 12953575611)) (node (lf 123710025179297) (lf 1130534363252768862) (lf 123710025179297) (lf 123710025179297)) (lf 3506485)) (node (node (lf 10805829783) (lf 15302492184) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311429) (lf 1117004871196672072) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121032807) (lf 96768029491236) (lf 8121032807) (lf 8121032807)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 11543830614) (lf 4630618117) (lf 4630618117)) (node (lf 783720904639398026) (lf 10469687324) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040730831) (lf 136354072559706) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161192) (lf 1044953870201847820) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10805715085) (lf 1144019866924613643) (lf 10805715085) (lf 10805715085)) (node (lf 12416606375) (lf 16644407416) (lf 12416606375) (lf 12416606375)) (node (lf 9224371956933029675210) (lf 1130496975293464602) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 8781541983078813581350) (lf 3293453) (lf 3293453))) (node (node (lf 8043618172539944263818) (lf 864776894657298456) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581121) (lf 1144016568389894202) (lf 1581121) (lf 1581121)) (node (lf 9445746396616225063072) (lf 87970862596116) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3522881)) (node (node (lf 53328528744465) (lf 1008926169741606936) (lf 53328528744465) (lf 53328528744465)) (node (lf 8486430125394151096454) (lf 9371954905720602493000) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355080077512) (lf 14496907306) (lf 136355080077512) (lf 136355080077512)) (lf 3506559))) (node (node (node (lf 1630343) (lf 13691314228) (lf 1630343) (lf 1630343)) (node (lf 846771849111306380) (lf 136349911810076) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085573321) (lf 16845471756) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056411) (lf 7674638249566820237332) (lf 2056411) (lf 2056411))) (node (node (lf 14161191059) (lf 119852807913483) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 1035937872303685684) (lf 16644571321) (lf 16644571321)) (node (lf 69825364451407) (lf 1130500274633703462) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490073) (lf 1071975470382039088) (lf 3490073) (lf 3490073))) (node (node (lf 103914654638235) (lf 11543412760) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197695649) (lf 8265042170506912530496) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099005867796758692) (lf 87970996813846) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3178833)) (node (node (lf 1008911880453079184) (lf 837764099160358940) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 119311039013061) (lf 1008926176989413466) (lf 119311039013061) (lf 119311039013061)) (node (lf 909393) (lf 15570763880) (lf 909393) (lf 909393)) (lf 105562444922904))) (node (node (node (lf 112711552868493) (lf 139646432870411) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 105564659695680) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 2056376) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563509310) (lf 1044936278686892054) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10000416900) (lf 704523) (lf 10000416900) (lf 10000416900)) (node (lf 9224218816401005428890) (lf 704564) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9371954918371161129118) (lf 1103496269726875696) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277089) (lf 972891881875308612) (lf 3277089) (lf 3277089))) (node (node (lf 8117414157133615939732) (lf 12482723864) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624729795) (lf 9150566950839874437184) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 107762474844186) (lf 135805324288167) (lf 135805324288167)) (lf 3342687)) (node (node (lf 8338730055520019054755) (lf 1116978477548339228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 139646433149012) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056437) (lf 14497169482) (lf 2056437) (lf 2056437)) (lf 139647037456408)))) (node (node (node (node (lf 1335431) (lf 1035913685531148316) (lf 1335431) (lf 1335431)) (node (lf 162730942447652) (lf 1035940074951065628) (lf 162730942447652) (lf 162730942447652)) (node (lf 5436465223) (lf 139653278580822) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 972862191302819852) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695879) (lf 105562176651328) (lf 1695879) (lf 1695879)) (node (lf 3557187619) (lf 1008926174841929818) (lf 3557187619) (lf 3557187619)) (node (lf 52232909840411) (lf 1103466581033435156) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 936849888300892192) (lf 3219847) (lf 3219847))) (node (node (lf 85232590831888008332066826) (lf 1867915) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575583) (lf 918844287629197370) (lf 12953575583) (lf 12953575583)) (node (lf 123709890961617) (lf 84671790792716) (lf 123709890961617) (lf 123709890961617)) (lf 3440955)) (node (node (lf 12819095707) (lf 5772050456) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878448541828) (lf 1117002666804412488) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032777) (lf 127554355527716) (lf 8121032777) (lf 8121032777)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 126455381057638) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 8486484144393913319452) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 1144039664711090272) (lf 14966972615) (lf 14966972615)) (node (lf 136905775456473) (lf 828747003763834900) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14027071633) (lf 1035937874786959432) (lf 14027071633) (lf 14027071633)) (node (lf 12416508055) (lf 981886979388424244) (lf 12416508055) (lf 12416508055)) (node (lf 9224371956382669815962) (lf 1130514567479771162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 8781541985277836836906) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 85767678558232) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187619047604256) (lf 1026940574290886714) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789603) (lf 96766955749396) (lf 15369789603) (lf 15369789603)) (lf 3211591)) (node (node (lf 87046200935750735069642768) (lf 125359358738456) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1646665) (lf 126457259802696) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 114361021104176) (lf 7449927727) (lf 7449927727)) (lf 13691314187))) (node (node (node (lf 352267) (lf 9060401204) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 11543412788) (lf 3288719399) (lf 3288719399)) (node (lf 123709085524113) (lf 16845553686) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056381) (lf 999900282278887444) (lf 2056381) (lf 2056381))) (node (node (lf 12013756563) (lf 688139) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629402) (lf 126457528238132) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424664121374) (lf 1130534359494672422) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 999913478834339920) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230805) (lf 126455380754456) (lf 121506572230805) (lf 121506572230805)) (node (lf 9445602264933595545760) (lf 1008918479602712640) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273252903) (lf 96767089967126) (lf 57731273252903) (lf 57731273252903)) (lf 3424597)) (node (node (lf 2886000675) (lf 94568469676060) (lf 2886000675) (lf 2886000675)) (node (lf 8560262142083443769540) (lf 1117012568046501978) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449747505) (lf 108864805060676) (lf 7449747505) (lf 7449747505)) (lf 9060384792))) (node (node (node (lf 6346382602072256233604) (lf 112162668757003) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 1035933478955040832) (lf 12819226791) (lf 12819226791)) (node (lf 186922681647124) (lf 16443293766) (lf 186922681647124) (lf 186922681647124)) (node (lf 141304358887615) (lf 1044953870872936470) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 47830433718291) (lf 1008926169741606923) (lf 47830433718291) (lf 47830433718291)) (node (lf 12685107357) (lf 14630469684) (lf 12685107357) (lf 12685107357)) (node (lf 53332689952801) (lf 134705745166440) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 8781587036667273412678) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 125357210992664) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 123158187999296) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 127553684439066) (lf 127008828350631) (lf 127008828350631)) (lf 3490145)) (node (node (lf 94569074278532) (lf 1026922980091314204) (lf 94569074278532) (lf 94569074278532)) (node (lf 981896882577490058) (lf 1117012562409111636) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056439) (lf 127557308317776) (lf 2056439) (lf 2056439)) (lf 85770967089180))))) (node (node (node (node (node (lf 548871) (lf 837755301926486044) (lf 548871) (lf 548871)) (node (lf 125355869642884) (lf 8043645193033766928412) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713566560397) (lf 15435874388) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 127558247841886) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590002182) (lf 981886979388424203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477585) (lf 13423181896) (lf 4362477585) (lf 4362477585)) (node (lf 65426780905495) (lf 16846028880) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445881521099734106302) (lf 8560009910810986151962) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10671546515) (lf 1144034161180262490) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 136354743648308) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 1130514570432561222) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195179) (lf 8560289163674697580624) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 109956800512024) (lf 2080595991) (lf 2080595991)) (node (lf 1459205866317692932) (lf 126456722931776) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9076870068535266394310) (lf 107762877497376) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375473))) (node (node (node (lf 1335443) (lf 11543830580) (lf 1335443) (lf 1335443)) (node (lf 1342097980609806346) (lf 125354795237404) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 7449731147) (lf 9150593986731289870426) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 972865489837752332) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 981890277923356683) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 1035951071141085280) (lf 12550824099) (lf 12550824099)) (node (lf 12765570287405265141786) (lf 134704671129620) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3449251) (lf 999917875270238240) (lf 3449251) (lf 3449251))) (node (node (lf 102814874558611) (lf 1117019160754192486) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 112162668970042) (lf 12819325087) (lf 12819325087)) (node (lf 141302345441441) (lf 12349177868) (lf 141302345441441) (lf 141302345441441)) (lf 3277119)) (node (node (lf 1318945) (lf 688152) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 1144024264971305032) (lf 56630687883331) (lf 56630687883331)) (node (lf 136904835915977) (lf 114360350015526) (lf 136904835915977) (lf 136904835915977)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 139649520484363) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511141) (lf 8486511165991677591580) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510223439) (lf 1117019166726881382) (lf 6510223439) (lf 6510223439)) (node (lf 141303956054201) (lf 6493974571253223391252) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1812111379) (lf 123158993625184) (lf 1812111379) (lf 1812111379)) (node (lf 855785096216887446) (lf 981890277923356724) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 15101304989) (lf 1130500274231050272) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 936849889374634032) (lf 3162391) (lf 3162391))) (node (node (lf 10477894764999764770828) (lf 10469212184) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691323553) (lf 15302344762) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108474425509) (lf 111060607123476) (lf 128108474425509) (lf 128108474425509)) (lf 3457353)) (node (node (lf 123705863938193) (lf 1867800) (lf 123705863938193) (lf 123705863938193)) (node (lf 12101532530700077023300) (lf 126457528238164) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 139654017630414) (lf 12752191550) (lf 139654017630414) (lf 139654017630414)) (lf 11543830552))) (node (node (node (lf 1663115) (lf 1105972) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 1409076) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322158224) (lf 16443031590) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007229) (lf 999917874464931860) (lf 2007229) (lf 2007229))) (node (node (lf 46731190542357) (lf 139646433132555) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276715) (lf 15301509172) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202833862863) (lf 1130517867088445482) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391773) (lf 130856380727406) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682645) (lf 5771788312) (lf 121506840682645) (lf 121506840682645)) (node (lf 4765294659) (lf 12885590080) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777123) (lf 114359276273686) (lf 131407277777123) (lf 131407277777123)) (lf 3490135)) (node (node (lf 12013838499) (lf 864776894657495068) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874766045380) (lf 126459139686502) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1657385142991847472) (lf 127556503011396) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 119852807421963)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770967351324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 9371810766343270563868) (lf 15503515811) (lf 15503515811)) (node (lf 990906280989769924) (lf 1008926169741606998) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1728691) (lf 7305577262904345001996) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 12482723851) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 15302230100) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136354476007624) (lf 16443572328) (lf 136354476007624) (lf 136354476007624)) (node (lf 17249067201) (lf 828759098794573850) (lf 17249067201) (lf 17249067201))) (node (node (lf 153933305790484) (lf 15033491552) (lf 153933305790484) (lf 153933305790484)) (node (lf 11732417495893935505438) (lf 16643981364) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025212065) (lf 1130534361910591562) (lf 123710025212065) (lf 123710025212065)) (lf 3391797)) (node (node (lf 6375596055) (lf 13690896408) (lf 6375596055) (lf 6375596055)) (node (lf 125907840344261) (lf 112163608494152) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 122056528871456) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359091))) (node (node (node (lf 1089541) (lf 105564659515403) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 1144000075715477532) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 1144039664308437082) (lf 14027448523) (lf 14027448523)) (node (lf 2023655) (lf 7453250294686092181516) (lf 2023655) (lf 2023655))) (node (node (lf 3288604689) (lf 12886007872) (lf 3288604689) (lf 3288604689)) (node (lf 1387137825643986964) (lf 136354744074360) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 1130525562327777302) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 7305703377987562766374) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868947) (lf 17046683659) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325167) (lf 102260353433658) (lf 17114325167) (lf 17114325167)) (node (lf 9445746397716005191840) (lf 127552744914956) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3408193)) (node (node (lf 53328528777241) (lf 123151745466392) (lf 53328528777241) (lf 53328528777241)) (node (lf 127007083520195) (lf 9371927884122838220872) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108541542600) (lf 130853024677926) (lf 128108541542600) (lf 128108541542600)) (lf 3408255))) (node (node (node (lf 581639) (lf 105557411659787) (lf 581639) (lf 581639)) (node (lf 846773498580123812) (lf 1117018062383415324) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396644407632502259728) (lf 136354877866086) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9445854497302812229816) (lf 8560009907512451268628) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10134659219) (lf 139651667968007) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287171734) (lf 112163608395828) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825498701915) (lf 1130517866685792292) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 972891880533131312) (lf 3326231) (lf 3326231))) (node (node (lf 1279039888305586188) (lf 102266124582936) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115557105825) (lf 139650460008506) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099005867797004452) (lf 127553281785876) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3260747)) (node (node (lf 1008894837821505680) (lf 16643981336) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119310502125765) (lf 119860458373206) (lf 119310502125765) (lf 119310502125765)) (node (lf 1144045712428351662) (lf 13960151120) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 102263641554968))) (node (node (node (lf 1206973497100812292) (lf 136347495333899) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879702699) (lf 12483657786) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 16443113520) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 828750302432985110) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85771907383428) (lf 123154631229526) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029098) (lf 139646433132596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1144037465621479630) (lf 1130511270421233712) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3178785) (lf 999917877283504190) (lf 3178785) (lf 3178785))) (node (node (lf 121506572181645) (lf 426008) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624713411) (lf 8265123235300205346880) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 87971265249306) (lf 131407277777095) (lf 131407277777095)) (lf 3539291)) (node (node (lf 15235080355) (lf 125354794975260) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500754599946) (lf 16644669560) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 127556637229126) (lf 679987) (lf 679987)) (lf 126452897726488)))) (node (node (node (node (lf 1335429) (lf 85771235803164) (lf 1335429) (lf 1335429)) (node (lf 7046750245) (lf 8486403079600620503068) (lf 7046750245) (lf 7046750245)) (node (lf 990906280989720716) (lf 125359358738518) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023543) (lf 6272586616372495335436) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 1144016568994218042) (lf 1695883) (lf 1695883)) (node (lf 105564995944592) (lf 119858310889558) (lf 105564995944592) (lf 105564995944592)) (node (lf 136354476007624) (lf 1130496974353940492) (lf 136354476007624) (lf 136354476007624)) (node (lf 1157564758855778496) (lf 972874287273082912) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 50031738740763) (lf 1144037459715145824) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691405471) (lf 8043645209526441345082) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345490641) (lf 1103512766159634536) (lf 141302345490641) (lf 141302345490641)) (lf 3522869)) (node (node (lf 12819112095) (lf 126457528238104) (lf 12819112095) (lf 12819112095)) (node (lf 1026932878649893058) (lf 981894675970031688) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274569) (lf 12349374500) (lf 7047274569) (lf 7047274569)) (lf 3375481))) (node (node (node (lf 2483200005) (lf 11543429131) (lf 2483200005) (lf 2483200005)) (node (lf 837765199746654346) (lf 1144000075715493916) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13893198023) (lf 139652607492186) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 828744804740546580) (lf 25233924214) (lf 25233924214))) (node (node (lf 11879456909) (lf 109960223162440) (lf 11879456909) (lf 11879456909)) (node (lf 12416606359) (lf 17047060606) (lf 12416606359) (lf 12416606359)) (node (lf 9224371956933029675162) (lf 1130500273828397082) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 8781559997477323096102) (lf 3326221) (lf 3326221))) (node (node (lf 8043618171440365453450) (lf 900805692213133336) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356162593) (lf 981886979388653626) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 90169885884436) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 53330676293657) (lf 125358956036120) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035937878814244998) (lf 1035953272043389000) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 127554758180906) (lf 1957999) (lf 1957999)) (lf 3539327))) (node (node (node (lf 1138699) (lf 9060384820) (lf 1138699) (lf 1138699)) (node (lf 846773498580074636) (lf 139648446742556) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123709085556937) (lf 16442884116) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056379) (lf 972874286467776532) (lf 2056379) (lf 2056379))) (node (node (lf 10403111059) (lf 123154362794068) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 13422362676) (lf 1531963) (lf 1531963)) (node (lf 69825364451359) (lf 1130507971215212582) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522841) (lf 8560289146082511536176) (lf 3522841) (lf 3522841))) (node (node (lf 121506840682651) (lf 119858310889496) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197630113) (lf 8486403099391829803072) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892455) (lf 90170020102166) (lf 1892455) (lf 1892455)) (lf 3342673)) (node (node (lf 1008911880453062800) (lf 864785696924631068) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 128107132035269) (lf 125358956970074) (lf 128107132035269) (lf 128107132035269)) (node (lf 909361) (lf 15973417070) (lf 909361) (lf 909361)) (lf 109960223064088))) (node (node (node (lf 112710479093893) (lf 864793392096739386) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452199) (lf 981890283426496576) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 16845881406) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884026638398) (lf 972886381230080022) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 85771907383428) (lf 136348502523990) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 139646433148980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144037465621381278) (lf 1130517867491098672) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211559) (lf 1044953873959944260) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615939724) (lf 105558753935384) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161600707) (lf 9371927879724791709760) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 108861986488346) (lf 128108608413863) (lf 128108608413863)) (lf 3375457)) (node (node (lf 1351717) (lf 1144000075715215388) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 125358956036180) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007267) (lf 127556905664586) (lf 2007267) (lf 2007267)) (lf 94568470077468)))) (node (node (node (node (lf 1597575) (lf 10469212171) (lf 1597575) (lf 1597575)) (node (lf 162734700625958) (lf 13691486236) (lf 162734700625958) (lf 162734700625958)) (node (lf 6376005711) (lf 15435874390) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 8559982881516640485388) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433759) (lf 105558753935371) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 125358956707930) (lf 3557187603) (lf 3557187603)) (node (lf 1558297154224275530) (lf 1103469879568367636) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227907) (lf 999900283084193824) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 136354743771256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114341567) (lf 900822185693216826) (lf 17114341567) (lf 17114341567)) (node (lf 123709890961569) (lf 87970325725196) (lf 123709890961569) (lf 123709890961569)) (lf 3506491)) (node (node (lf 14966579355) (lf 119852807913496) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878649892996) (lf 1144024264971288648) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 991337) (lf 130852890460196) (lf 991337) (lf 991337)) (lf 3473785))) (node (node (node (lf 11074117765) (lf 1409031) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511147) (lf 119857237147676) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714439) (lf 126458870415456) (lf 16040714439) (lf 16040714439)) (node (lf 136905775456441) (lf 7305604288900155785236) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14027202705) (lf 13422878792) (lf 14027202705) (lf 14027202705)) (node (lf 16577405095) (lf 125356808290356) (lf 16577405095) (lf 16577405095)) (node (lf 15101305051) (lf 1130517866014703642) (lf 15101305051) (lf 15101305051)) (node (lf 3260687) (lf 1044953872215113770) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 981870486713761816) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 119859250413626) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 12349243412) (lf 15504007363) (lf 15504007363)) (lf 3227975)) (node (node (lf 106113677910173) (lf 1035951066443415576) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453701) (lf 9371981927318366765128) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523735119) (lf 14496956464) (lf 8523735119) (lf 8523735119)) (lf 9060401163))) (node (node (node (lf 614411) (lf 119852807651339) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 11543429172) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322191048) (lf 16845586458) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105589) (lf 1044936278552674324) (lf 2105589) (lf 2105589))) (node (node (lf 14161240211) (lf 1138772) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814563866) (lf 1671220) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 105785658228184424395685918) (lf 1130500274902138922) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277083) (lf 1044949475108126800) (lf 3277083) (lf 3277083))) (node (node (lf 103914386186381) (lf 1409048) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595480224) (lf 125358017347648) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 56631493189671) (lf 12349259798) (lf 56631493189671) (lf 56631493189671)) (lf 3490133)) (node (node (lf 3422871587) (lf 1008900885000749084) (lf 3422871587) (lf 3422871587)) (node (lf 972891882211819716) (lf 125359359623264) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 860241) (lf 111063828348996) (lf 860241) (lf 860241)) (lf 5637341195))) (node (node (node (lf 7526974222789667537028) (lf 102263641767994) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 12886310976) (lf 16040452263) (lf 16040452263)) (node (lf 1531270608053633044) (lf 16845946950) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141304358756543) (lf 6272613645666841002010) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 47830836387863) (lf 125358956437594) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559213) (lf 1117012562409111604) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818512) (lf 1130512370872401982) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408169) (lf 999917877820375110) (lf 3408169) (lf 3408169))) (node (node (lf 2214846491) (lf 1035933474257109016) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 9371954901322555981888) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 90170691190816) (lf 135805726941383) (lf 135805726941383)) (lf 3514795)) (node (node (lf 125355869642914) (lf 102265050841116) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982089117834) (lf 15033172052) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 130855843250256) (lf 2023651) (lf 2023651)) (lf 85765396856843))))))
set_option maxRecDepth 524288 in
private def p30105 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4da81cc653050240de21a85cc8f571eb43d58fba810b021463a44f389e6317a81ac59f1e3540b632984410b9940ae24290238192407a80dc435014902160429022a02f194c2e64fd981a23f6a4a7c1e303f9021604282811fba197432d894f002a3f6c15d902718c2317401f804302ee315462c8143021624ca4a7c2bb1fb23f6c04282811fba318462e8c5f129e042c07a8c58929f197432d86550cae255c4a78115126603d40ba4fd9804e405a384c29b2035021634e808502fa09740268fd90caa194c32b8aa114de2adc10c9027022e135c6368c9118be07747e38227004e005401480c301a21c241008f5918b21e542a58c830d3e31ec1b48039001d405e0fe90268d3b0a0c34e4705844e021c7f287068d431e94382469d992a405c64a90230d4202bc0268261205631b402e80870d761a74383902ca0670174113502d83ba01741308226a057195c0328279046e3fac12190269e8719546728f6f19c51a868118c9518c20aec1308655032e3f741a2808f012a028c13c81cd0276405c3508feb00f63fbc1fd902b1fe6317c7a1828716e540ae7fa902ca02f109c21590248d433f7413c80a3012a0134130865520560fa41ff901700523f6c7fa80870d7a1a8437c8c6d204a40c60ee8561041540ae8158c82a05f1e5437c502b82763f7413c80a3032e0aec130805f20563fbc817902d98ba317c064902ca05f19547f98c5f1e862a82816c04d0caa194c04386bb0d3a317c27c86db09e60472815c05f009a098481480870d761a743838c6d00be09840ee8226a05302ac62a5027842a3192812c65519063dbc63f50239fe231a266dc5dd19b540860258100a03f012c0438ff9020940760598086a0370aac0f782dc8e331eb438c5019817a14940ea501781563fcc7ab8c54a02b02bc63050138f4e1aba7a1cf4318c1404601f807ca01f1bdc3d38706a01b07241b14fff887a3ffa805c17f027e021c03686b90f4a1ab2804c65716953d5e2178f56a00f109c2158d06a00b1af40435003810e0eac35e873f8f2a1cfa66cc04d009e33627abc0610caa3d5a800c36b090a0eb27ffc6550ca613e2679c655084e10ac6798f6f19e13f460318fd09ffb019c7fdc42f01491b3636680868d971e543654ff98d961e5435e46cd8d7e1b340804ff78bba321a7fac05b00ba32d27f9c0b3190d1b1e3d286c68dbf1e1436f4ff1857231d2559c5b915653fbe0a98fe09fd7197432b825304ae019413c8fea9fdb095c7f5c1e504753fa60cb86570caa194c27c84ef014607241994699883a013c0c580870d721af434c86a10eaa1cfc22784cd07513f9e04386db1fcb1e9c35d4fe3832e195c3298273068e0cca3a7c6df0f0a1d3a377c6ef03793f8632b86551fbf018c09a4fdd8cae194c0cb834506653f6e0ce8fc69fb3195c103c065040d3d5e20183fa8df7019c7ab46a38d461bea7ebc2731fab02dc1494fd18cae19547e8420784f208da0ffc1ff002e081a7e9c0631fa3035c09c47898caa10a42128d0b1ede343a354c6a90f113f3e78c86329f9b01541b683b69f9700647e4c02b03f93f1e32b86551f8b018c09c4f1b8c323c6a7e1c0a106653e76224859d1efd07be7ce871883db07b40f786109f0b0c042648f849f8311f43af86370d571aac3d04fbf835e140a7dec073082d3eee30c86749f730ab47dbc7990e1f1ea438746a78f361a9c39883389f6b11b423e4fb38c460e942444fb1834a0ccc7d7c0a309ed3eb631486130d260b4c3274fab8efa1aac399833a9f533d740164fa7836e140a7d2c50308da1dec7d1c75d08f93e860db833a9f3f13fc3ad87a90ef11c46388833b0d4e1cc27cec7ad0e193bf62dc83a51df93e6e374875d8f3a1d723b4c7690f5a1b927ccc6530c4a1a1a36ac6ab0da93e5e3ac8f958f5a1da23b1c7ad0ec53e4e32b82f105e60a9c11a4f919f1618427c7c6e91f1b1e743884f8b804e00a42a14f89899201cc0e381769f0f07cc13d82349f0b071403981769f070c043354f8184ee08d23c3c7ab0f5a1e1a7bfc6331efb13fc234c79b0f3a1dea22fc45f012211a27bdc68b0c993de6236847a9eef005401483989eeb079c0f28f6a9ee70bc47b5806503ca09e411a4f7186320bc27b7c067086e0dd41ff4f6d9bf20f0c6f542f58cae0bec17a4f6b8cae0bd27b4c08d012213c27b3c1a309e13d96329868f1ec70bfc3354f61812202840e743b380aa0eca366c7850d9915ce2b485730c213d7e04b809d00593d760f381e90c213d6e02a843707653d660338c8d1eaf10e41ff4f5580aa192c31383ba9ea7192424c4f51888202927a7c0d508f13d3626284129e9710cc7a4c19909e13d1e01480f69e8b133c2824f438936194c79784f283af131420b41d183ae02340e846518c2619427a0c6130c4a193a79fc5191e7b10cc2334f3b852a027c0e94f398ca6195c5a74f3781763cd61a882949e6709d42e745298a52148433545178a2e14343354f318866119c04684f489e7320c24e8c8c89df13cc05084ee9e5f066428c843309e93cb630385f91e571324794c3030cd53c9e30385f906023c96264866a9e4709ec11b4f21898a19aa78fc0d501be05d222ac45508ba029278ec6190b1a16442c985b71e3718d43398f198f2e3c5e3d687aa9e2b187431b4f1381be04ca788c6370bd60aaa787c4cd08e6127a5f1c44917c5) (ReplayFast.packedGroup 6 0x1aec391808719720a1c58b4cb983120cd48514cb1986210d432a865309f2196432e823906be195432b8c6d18e2318427982d921b130c611c8c309867106c80e4c31a186062402d8c69190e31b4638804d0166106c85642398472317a59dc19505a108e663b8c830c1217f41688b3b047206540d18b4b8cba196c64a84f3191a31845a18c6d211e05dc6878c5496773d0c11c46bd8cb2196c29886550cae13cc6468c8718c213f459d423998be31dc02d8c310cae1af4032826f047600748478239031230cc6588b4b190532c605f843101492d2e64a842718d201345a54c338312016c6188d0b19b2195c35e806504de08ec00e908f047230cc5a58caf817e328621980a4986730c42fe86050b2219543298c69192a31fc2798c33191930c662f86bd194210fc6188c76994309bc80b4c3180b6328466086bd211e08e41118cd919c62d2e6348c8718ca31541348033015a1ae235ec6050bfa195c35e8ca118be06246818cd7192a3ffc2c88cff1862158408b8b4a9943328465c90b1195d32868588d028d7b18242fe82d118da1af462f86db8caa18142fe865718d231dc64a82d9167e13cc7ff8591218231fa35ec6bd017609d430485fd1e6a0b22112c70718d2089463b46bd99821b6c6508cbf196202c435e908c994342346608c6d0db6110435e8ca11996332466680b11a21332e68680b11995332616c86590cb614c424e90d6994334040588cc88df331840588c868db71b6c132826319ad1b6e6698ce08d7b10fc66c844108323fd404386bd0d7e1e543c286f90e4e1b6c6508091217b09d414a4ca1866a10fc66c90bd2146328465950bd887e336466b8ca184ea194c0ee90bd04151b6e35d87a70db633846728cb519d2127465050b188824232683c43b1a0d33b667690b119bd410e7e8904299a709a46694cc1886a4232657c18d032232bc7e88cc09863335c64a86550c0a17f42c88c3119fd436619b8b1699e733cc67d50cd831205fc8668d02986719bc2b08c32a18f431c64a4b438caa194c32b82d90cde2d0a869c08721a61aea688c441086a344286bc6550ca6195c5a18b3b09a22cda86ac04501e1340e0c4818b1a05343e09f8d0ea1a71e9c3a550d180ca09bc05243fb80ce0fea867c0b7014930c62b08c309943027408481890146025c02d8657004e030c067823b023e047416c8ca09ff3021c7fc8102a19b19543298d011e5e3322865c65507ff019c1ff50c98ca6195c80485b9169d431e130826b19a943160298271014908ae383874b045533ae13f8cea96370cdc58d508d8ca64232683c6531a0d408e0c4805b2045342604880a3052508ae02d822a9a0f09fc2e64d05814613e2671d0c51a0e338c20d8d051a114316211841d19ca341468650c384be09a466a50c18ac22d2a847c26f211d42ee85d83fe8d73021c35c87a50d5a01ba85fc091052942f62ab85c8a177007c05250b98876173285bc2810b9942d632b806504f608ec015865508760ffa682c4350ca609ec2e64cc5890a2cda361c6c3010d1e263c48cc4845708ac1f54cc599c2099c6824ca1998a04f46505007811a027c1494d0f8caa194c337849d14851e26132878899d7194c675422b84ca0b64006822a9a17401c68584231a1d42ce35c8086a16333b412f8ce096330b6427e8b18a15f42bc135826d19ad42be66e82691a0942b604386bb0f4e1c1c112c2d903ba0892855c1a305a142a604f85cc8f231ea43c885f0a14f0db41cc50a5808603ba851c2d9061d3d0e050809f202d339e32d865900ba016402f8cc5192e33947a18f57090a14c467384fd11d933b6132825b19d933ae2c185d08f1309b4675442d885a1e22850c09f0529427e13982c89fcb003c0438fe50d351c2e3b9870a8473079411c509d8146119a84dc755089d426602881a30211422e0c4805b2115424e02880cf21251cee3ca873aa12f0794129509580a2424e0ca81088e871cac3a1509186860a52847c0610cae090411b508d84ea1732845c30f02361ca43b986e09f6f18d47db903ea11300fc12181e503f9421e35d8086a10b337c16c8ceca0b3019482c5083a0ba0cfa11cc65700ca08f411c494f8086253a840c2d9044941fe23984cd094141f62668c3ca0bf02ec82f507b84e60cca82fcfd10c1217f47f1905f05a141e604f906aa0ef017411250759f8e41ce068817aa0e3018c32e865b0caa195c00a8043007e04dc09c819302f541be1848338a0db09bc11d50598cae416238dc7a90e3541ae0468294a0d318d47dcc29b1f71419e32482d4a0cb02ec14a5063808603d235ac70b0ee61ad2830c0b704920a3a82fc2710529404603080b70492404282ec79b0e61416e1848708a0b307ac13b823aa0af167c31a5055a0aa25bc57580e713e5415682a80e501d228aa82ac9a701d6251a389c7130e071e2c38150538f0a1afa828c46f1f811aae355875ea09f11a428149ff93fe03ac59946358c3218d209ac0630caa195c09c81350cba196c013801501a207f4124817aa09b1ebc3b5c7a90ed5412e14483388f371e743cd46c18d82021a824cfe31fd51d9e3b3877f0f691d6e3d4875aa08f0a6c15650458ca6195c5378ab7061229fa821c6090bfa0b42820c62109a219d281fc29b055540f60318657047208dc013809f1f8d40ee0c98fee9fa3066c7e8415980c6195432b80d102b2)) (q (ReplayFast.packedGroup 6 0x408a3c5c42520011e163098f548f07195c7b9477f81763cea080c18102011df602181fc8eeb195c7b847738caa3d6208dc05b023501be02c806e823b016c08e411f80b6047a1d5c04f07550fae02f83ea8753013c1d443ad809e0eb2105c04d0415041602581048207012c08143ed80be0fb2036c05900d90fbe02f83ee8453017411447658f3a1d92380c79d0e011b4e3ce86d28dcf1ea4373469f8f2a1a7a362c7950d891d263d290b28e6f1e943a447358e6e1cd2390c7370e411c5e39b87168ddb1cdc37646d78e6e1b5a3b8c77f0ef91d7e3bf875e8dd71dfc37547578f161e0a3a3c78b0e8d1a963d686a48e571cac3ba47538e561d5a3a5c7850ee11a6e3d3869a8e731e9c39c45f18f2617c2352c78f0be1003e352800e8d3f1a7c007469b8d36003a394c0651f0d1c9e0328f808e0f184c7bd46f7817a3cfa1fbc06707ed020e030808281030184040454f8c2a153a1fcc06707f10ff603383fc8427014c109423b80ca08ea119c065046508d603282348d0f194c34342f18cae0bc2342c6530d091a2632986888c97184c32544b78caa12da25cc655097112ee32a84ba896b195425a43b580aa0ed203fc06100fd01f6030807c82130144084454d8c2a15322aac6150aa9154630a85508aa718542a9464d8c261932327c6130c9d0bde32b82f685e7195c17942ef8cae0bba37ac0631e2504ce03181328263018c098413780c604da25ec65509790ede02a83b6877301541dc46db80ca1bda36cc3751eb51afe346866a82e71024231417182e619a40b846bb8a323d2a357c52503a117460b1803d01f113760cc8515039d0eee02a83ba86c314541acc19909ed08e605e846283771dcc39441b386c2198c1ac41518e561d4a061cc7500d6195c1398653068641ac19940878f4a1b62035c0c3036606ec6418c7700be064c7f0815102763fbc7e886550ca631c462e902918aa316412f804b031a00c403586af0f4e1aec6198087190e10947978c8c837731dc64180c309ba416467686590cba0d7c0d9805f1fa231c480a8c5d18c2012c0c6833704723164062810b0376067c64684250d9906ee7e88c5d0096017c32a86531fc204ec0dd86f50f0a1afc0438419084a0c4627c8c8c847319740ac825320890406062810b0201030e0d98fd10c1217f406182cb06a2417a061c0c318ed08de12a8227816e0a5209ac0290739030e26e827120b2014c0d98c8318da08dc64a8135017e04e4646866f052a109c1328fd118ba012c630818300be194c06189d1010e042c0548c5902b2315209cc063033e32ba09ad05918da109c1328fd118ba012c630818300be1be404386bb0f4e1c1c3a58227001a0faa061c6bf0f0a1c9c35d87a70d3609947e88c5d009631840c1805f00c6195432b8335062219bc646819f1ffe04e409a8c7f01860344632836b18b2076c01b800e846f31840c1805f04e2416402980630caa194c32b8239198208dc36d85570ba2084c050802702711bde32b906c89bb410c0d9422b8096013465441b398be31dc58d82d9120a08ac0d9905909ba2cec63a44dd98e219543298c9509ba1bda59dc23918fe09fc32a8657057a40b462e84f3198a323258dc1b320b231b2482c22b036602ec1388789052922360ca80a48f130d4463a423784e2194c2b885c8845731dc0d9822b0cb219741af9059163631c2115cc771906241411b81b320b23fd40c490590f12195c64a8c6d18c2109c16c888d04561e9c35d873d010e029c37c80a918aa2cec63f905918da0b6413890c90aee195c2fa8605052609242a78b469677109c1b58657111a194c5a786550b720eac1de8f310a22322a482c237036609c481646db98da1be46438c7f1922099420d804f06d60f0c801423798ee320c11b8b4a8d7b10942138d14846f06cc82c8cc1046d08e621f8cea846f31b416c86bc844b019479141b398be31dc11c822503661b6c11b46e39fee31c236dcc9518e2195432984dd9e5e3fda11bcc830db606cc1128239192a31c411b8c8d084e430c0c486090bfa127433782d1032a016c48280b5039a075409d816309f6316426e80c70eea047439586e2920b19543298905186240a4047808703aa1afc27d87850ee2137237bcc6d09e62d0c64646db990608e4112823718d232546388335009a1b6c84490268db7109c63890c30312016c64690290cde021c35f87850e4e0c4211bc237036618242fe8b3a846f089436d8c6c8367320c11b86090bfa42ac32c865d04720d7c1128b7719aa331c6798cfb19f201340d94237990608e411286f718e22ddc65886550ca608dc27c8cdd0866336a11bc6550ca632e427c80650cae028c21982370486177410a8cce9973195432984f900ca195c0518237048608546684b778cb2197411c835f044a19543298c9518c213cc64683370cde2dda658c6550ca63414618c0650cba195c7f682368367430c0c4805b0caa194c24e866f16ee26ec0db81b309ba021c82987708def196432e823906be089437b8b1b8cae31b463082d916351bde86186530cae335466f908519e633ec4468b4f0cde08ac67c87a70dee3ffc8188cf0844b08e41128c710cae09ec032823b03ca1c8e8138c68844b194c1128287814242a2112cc83047230c46588c6d18e20b6432a86531e5e08e4861818900b6195c63484f3191a013421282250f4e) (ReplayFast.packedGroup 6 0x45ce17d82f08f2b066c084474d8e761d32370c43f07691b7e050809103a91ace203836f07ed00363168686801312bc7e2400185b21acc08d800100120032359c6e10dbe1c2c3598795000601b28b8c2fd1e49003612d800c820b061c064810486fb0df4308516f811602241b78045005945b6131820aa2d701141ce51698086154a8b3c75d0e61459618181771eb203447e250e388760df41fc4ae7a0464552513c2f921c527be4f78ae7128603a45134ae781ca03ac4d149ef92d627bc0738ae6a2c71f043ee80eb0f95203e8b087fd01d2203a8b0c0e701ca215a8afc0530426008c052515d8ed2052a8adc65705f219aa8acc62b0d09455e30d86329ec71a547b151318c5216bc32545e98bd217ac8985155898e14c2893c62d063e449a8a9c19721dd45463298c95050217228a1c539228542ce2a7854d008e42ca8a7c30300f6094a8a6c38b072600b209ac0150269020e0208082924f1664493514b8c4e4526349864ca28f019c0308f4ca28b039c7da51438b4a15328a0c06700c6130c25c513f84c61d2288ec0970112019c030911ca27b115c29a45f18be21d7c23d513b80c200840098063227303d40bc4e3d8992104a706ce491c7a04fc7064e0b897e382a89bc70f208d44d615691338e2e1e8c31b4e4580c2019412948018602018403188009c2f1c3c81f4e0b80ce018c27184b890b7019470b885b027e0504722485b9c2e01840328e0b027a3882400c4c7039205da3f0c46f08f91f36400885b0f9a03ac3f0485b81ce039442d48018f8a20040748812a26311f4897c2ad225b1c5c3b0512b80c20084009806301ea05c2894c013004607f2893c68f0d1144962b386109cff0bfc030801300ca008c7b28e3b9eb6095270bc06100ca018c70b8e7f028638ea891c253224302540448294a23f004c0118202a23b119c209511b899e1282355c6ab08f9446604a80890525389e0a08e26a22f09dc0f58212a21b09c4886511580820202889c1f103e61842888c6630cbe1964153861103e63daa887c05d04b61b02886c1e30425442e860830300fd44260468464a20f02ac0578d1ea20b00f405b82410101440e0ce82eb0261440630f8672a1ff02ec87ec197014943ee05d90f98332029287bc525092143d621f83b8a10f09bc1494f118192061c0259087200a407c34d902f074e082a3cdc33b0e5e1cc4387879b1e211eae3d58796a1e7011c66f50f1a1de02940318f6aa09b1aa43cf4ff5a09a128235ac49d07dd003603686b520ed001e2138267015a01b435686a10e6e0fac1f68007001a3fd408b9076a1df019413c80a4a1db03747e24ff980963fe2875c047005943a63468684a1cf18bc3084297816e0202148c297011e0a42872cf8d0e61438e18a82a105dd4386264807b02f52c1e2cf8b06a1bf1d6486ecf170ce1436e26890d9a082140c864c7710f69430e3ae87b081f31a4c33540f381f20054079439f8882173a1cbc39700320e7a860c0b9010142ce1b78398a163133c28144a789a6129a856c46d0eb611ea854c30905bd428e305854f0a9a011c1b88398a1431c747c69046a11f07241ae508d860e0bc2836c4c320d942163ad84d121031de427f506d825612da835c53d0059417e2ec86708947133c251505380b6017c7ff846f1f461db2822c2790665410e30a866aa06306dc284502d8a7a14ec016502988fa11ec071838102f6105c0d384430a11409e17d866aa047071c0e080a4a04303ac0a6501d8e321b92170c29b05c1405e02d80590362052a805c79b0c6d400621d85ca9fff11bc2524ff580be109c3a44fef80c202d40524fed802a07f27f0c4c91f0a0c04052806102ed3e1e26084ba9f030db41e783b29ef7010403f4f7387f60ffc1b781d69ee3010c101473da0261cf2650c199017a3282363c031009602a47b881010d8e1ab27b8c14300d93d6e30a82029eb3131c0bd4f55897e1314099801500fd3d4621a85ca9e97066c06b81309e8f12bc37a45338122023c2e6452d8a6619842964f43831a40827a0c0ad006a01ba79fc1311fbe037c25a4f3b8526028c2314f35807a03d2798c5270cd53c8e24d84f08aff10cc27b45798af215fc3084f13a142073268ac48d05a9344615b82c106f30de41bb86109a1f09cc1a18d029a1b0dcc1cc434f86ae0d3c3354d0b88620ed2682c30304a9127e237849e9a0702fc14a4d0180a206840524cff8a3207525a1c04316861df21a5c34b0cd5339e19982fd19cd33ee13a828e99f309d4149488d80a22232679c0bf08c533ae1a3827320c9339e1508f6a99b7069466d43a986ce0ea2671c04707313386084802907651bc60de806d20261bc266fc3730735337621e83ba99b70a047a84cd7887a0ee2669c1a1059d334621e83b2999f009c07a42db85360b6a666c1bd0de6332e3658100999300ac1014cc58ade0eea65fc24d0cd5102e05c816f081601fa65cc36d076532c632484948ddf1d243774caf9eea07f2654c01d03f930ce21f836d07692dde1b383aa8cfb0a0433e8332969f00fc05a824d02d201f25a5c54b07352d0e01380f69677152c0ff4b1b8e6a0cea482c4c503a50dce1b983710c211eb60c587488f531a2c7a047a78ee213fa167c0cf02110b1e1638603059d1a6602d86988f4b00647a346b980b21ae23cec0a920151e5602e90808f27132c673478f84d2))) (q (q (ReplayFast.packedGroup 6 0xbec098491f860603da41cc6250c951ace00f80110c2a0e6a351c62d2321032e8cc80ca8ac744cc823455f860620e2243c3bd0b69032e065848380aa35120efc01f00220e62066c3bd22f9032e6a683bd0196140424b8d4a8197014c69c80511a6234fc04e804923a234d40c08d4b0a2235248d98d8f083a0f0c058864901960e942418487019a07840ef805900be016c68c8d471a6612c435941e180a634e404d808b04d209746a090911a79077e0c086c10d46082a066cd4b1a7e19240298d3903b2033469b87970a9618cc48f40cd83c2077c35240cb80a634e40288d3100921efc47b91d5239a09a4802901f0e7e002c06580cd075a158c2af91d2a39b47346a851d58ac209ac802873f075a002c80f51d38c661a943cb51d18a2a352a8e7c62f0b2147366a08f1b0d0623e28e5c4671a9147261e08de0a38f14e42a74f9f9f3e36b28e2c5b50b66470e29c8552a383016c3ce51bf86020b522c7c70f0561162e2c785ff0b15460604c808b03a92d2e00f801116953a0e2a591809c4b152c12482009c37386c74181411c49386e0a1813d1c3546f630c86708497092c14751bb80f6105a8d0c34503a946261848fbaa3071e6438782aa9f733ee431c4ff99a3e34d468c8d6f827e34ca68fcff91a3e05046b74ff9828604f468e489b8132022c0ea919e8f7b016402f87bd1a4e101c6e646778f7e3fe2280c501113646c433b86492342460c1de809b0116014c00f8011077e368c6e4839b0a960a548c451a1a37619dc8d087d72377226c33b864923620264045801b0022075407a919ea35b01546e583c31ba9363e02a8d4f0786351233bc0992362022c8d681d5013a026c02980510036004433b8d6d1ad6356427880f51a62086410b880f1aba355c261828f048e41840bd4677813246c404591ad03aa02748de8d8f0cee13dc6c880551b12014c6c0855d00a246ec00d801111b603d443180e91a6946f68d8808b235a026c029801b0022042c07a8d4f1a72086414a8d3ca37716342c7860d0d060b428dcc05500a235b41e18d62a36f01546c883c31b1146b628091ad236d1c1e3128706a36f14043eb805508860f843ec838f0fd946d62368fb2a36701546a283bf1a8546c644d91490c9245ec04e809909ee374a8a4c62905a645228d1c3c31c0d46862d487ec913746c404d80990116014c008801d1c0236a433b91a30d16192c7d681d51b1a226c2d48295234146c62808fad0116026c22488a9052a46be1448dbea35b11243f451ab8e1e46a639791a785120cfa8d2c2151b7d468e04e809909ed46866df8203042a366a280d1a10a02469c8d2809b011637e48d18e0304320a546df51a7a342140404d8011003a080c8d28d9b1bf208546818dbea34b014c6d451a3813a022c8d14677813a026433b51a38b52119a8d0c2d30a023b8c04e809923421a2c27b51a1813a026432786778c4a13da280c09d0132140427b8676a33f361469f8051233b042c6af51998036004407a4f0985a6075233bc67722fa37ea76ec0990116075418081ce8cef0264280809d09ee3b748cc85010132027427b80511ad6140433b82d31e1145fe46880e910b93c2604c809d09ee022c00d801103aa363c08580f51a993b7632483db1db919de280809d0136026433b919d0aae45fc1ed85cf09ee1fd42dc8f08a2ff19dc2808099013a13dc324917ea33b19dc3248501013a026404587ef0b4e119c27b8edca1bb43743bb46778a0219dc8ccc09b0132014c02882c70c520b348a482a10665465e3d38674a31f16e433846778a021fd432086768f4f1e9c3da518d8672438639a87b68cef19dc16987d29f3f08546e1467780a6014433b830706120b4415087ce8cef0154029828906721cb478b86750cee187c2db858f0fdd22ee18190e091571c3c156489b91761f5c0db889a8a034634324850105a622aa46bd187073522b62ae8d389157189404e808b115a22ac46b84671f3d458e33584c907313e7e02a80531bd237f46d3855d12171fbc8c387ec91af015402981b722fa37a46fe88d71b4d22ae04e808b08ce01540298de91bfa22ac6d348ad8132022c0ea809d08ce362a455c55d115a461c45548d78aba24348c3890a8a0346343248f9f07aa140242bcd810432360a425c09b01160a52280c68b0c4a184c1698500904f0be41af4507901e458a280c01b002203d404c808b03aa46448c78d350a0e14048cb889c8a0f21fc42580e90f9d140600d801101ea34d4280885711ae141c3bc87810e1e1cd481f833f04363642280c8270fd21f2c8cc8500904f194c04e8099101e03a443085010f021cd419d8307104e1a2418184f12337130c335518f8036004407a809b0116463c8cd88a910c21fa40748295051234f28cdd197036e1f2c3e784ff23331de4387903f03ee15543f6519791461f4c4268877232b03a48bc9193a25a411a8c8c05300a20ca415082d09f3f02640458055003600441f0838105a6075407a8d8b1f3e463e3ee88d7036e22727cfcf9f10c2463c3f44f9fa3221f8c2368f9f08f546460db884d231f03a46a4518d8c4a1c1c24883db1b9d462e3f787d7074a1f8a8c4cd97042a36e28c3c05500a6461629c858ca30701546e5518180220074101517f9dba45f604e808b08cd45ee0298051063e0b1a8bcc0e91f6938ee3338e3aa2ef08ec11a91758542) (ReplayFast.packedGroup 6 0x244c16383070d01040e0de81651952373c1e18dd1019601446af80c500a6368c02a8f431b8e040c6e985150892140448986818f56245c34186811bae158448685910c1a0b320decca91b9e059420e80cb00a2357c0248d850f7202c42248ccb00a2357c0c080531b46012400d86f3200a06f41348263027604f46e391031b6132a61de809d0116119c0288d5f02ca1f8c6e884850a22374a0b9c09d011605ca48fc01f002210341cc4103831e1214081490b803e00442008398920b02640458011039a073c03e88c18a3e3d8a41ac1c90a0d1efe04c808b099224123c7c099011646040e6851f0a4e1cae0b4866a8d9f012436646b78892206a26dc0990116006c008815f1a9a01f2243c51d1e61092e0088ca883c30d2c147416580aa31fc065809b011631f46e581e11bd61adc6c4816509b637a428e8487015202bc6948dbb1e620d2c12544878a3a13ec02a80511ac6042c63e8c7f090e3cc226dc4fb00aa01446b18181018a042c08186cb0de61b3c3958c7d18fe0264045801b016206f4243813b028604f46948d7702663d5424d866b0a2637b420f84da8e8f050c3a3474b80ba077434d4747815201b235bc0551bd601446b180c5077a1adc3a3917d1bd11d1e8c0805500a2358c1a28dd9031a014c6d283511b7609743a380b3088a407c3c780591aee054c69446b780aa37ac29280511ac614546f6818f0d6d1d1e02980551b4a01446b18099011613740e681cf1bda0d44292818f1b7637a412e80b3083e137e3df901e83c301540f08dea85c7026400d815505c604c20f0c05503c2059406580511ac6372c26f810b01fe362435bc0551bd214546f6841f0a4e147c0298da518fa31fc04d80990116012400e866b069a073409d816905fa0c0c694823300b200c4056806d1b66174689f86ac89bf01540f08de902ca01446b184df0a2a37b40c7841f0f7201546f480cb00a2358c06280531b4a372c04d80491e6e36ec12e80b30d99137e02a81e11bd2059427d80cb1b1202c4243805518fa31fc1de84950fb21a44790448780aa01446b181810092333402a81431a52026404580550036004409d813d1b1e01f21e4c1430de107860b2805500a2358c06581e11b12042c1e4919100aa37bc6e584870fe219042cb890a890f01542ce8dee879301540b281e11b1237ac2c980cb00aa01446b1810b0886372c32484870791078602a85251bd5059602a80cb1b9601540288d63077a02640458deb092e14048be8de902ca3c246c44165821613f43f440cb877a027404580cb08ce078402a8165075b372c6e483bf1b9d05960f0816500aa06160b68ddd1bd20f146f7416d9182379c1df8dfc82cb473481780cb83c24734065809b00aa0144024874b02da06140b28ddd1b12358c6a28525031e37a42e8841f1a5200d40568f371b76097435c4165906a247c69883ad1a8605946c343ad875a14948cc8d34875b0d9c1df842909f6027404d80491a8e35446c5818f090a17446958f371b7a1adc3a1872b075a137c2ab85610cda173c6ff46b780b2097405586c2830b05b40f091cd00aa372c6e48d85077e14946e7416d8e9613ec0f091cd019601540c2874718ea31cc69f8dcb1b9210a41df83671b9e147482686b71a4e3cc40b691328d6f1adc024801b00b202a401a86c304d2098c6e38db100da04ec09f9103a20635ca826c0551b9601446af84850852027404d87430e560eb426f85570ac219b42e78dd68e8f01543a391991a893cc6291866a8e8f47340f08747106b006c008851d098e03bc6a34747819634c48e681e10e8e247c33585231aa2121441a4d5180a235841df8d6691830f0c8e4483583c2473448f80cb1a621d1c33585230d2a20d44604d47a366352241ac8a30fc606b440a91bb106934c6265809d0132014400f801b0caa31748658fc7090a13cc474491f8036004407a8c568e8f014448f87471a6235b48998649237d247e1e091991a851d1e2428747123e19a4333865d0022007432481fd1ec60b523a3c485077a1d1c48fcd4f123e20d23c5c34b1a051d2e02991991a7105960b28f308e8f19248e247418a4a45f239fc5390a99121e3a387f10f3e18e2241d04d0bcd0f2e24287e283c30ef400f80110732006c00880f503c1082e0288185031e35520f0c0cb090647340f0848723960f2c242818f09f610a404e809b00a601246a48d390416353c20084090a4a15746a38d191a6a1e2c05487410e7e1d2c80284df04d619b42e68d508797032c24191cd23a607848e584850702164c32483cb0e8e1e7c31c88f6a3970144698448783c20ef4243502f877a3d4a1a9c84b06970d4c1a54487813a022c8e541e18196120c21491d3239a0ef402883c31a62353c242848703c213ec7a941e18416152c69b844d03c1082e02c805f1a32101c6a341e180a634e40ec81e100a234c40c78049200a1b0c817872b09be082c336809d0136155c2dc85cf1aa1121e24191d30786353c8e68649090d477e32491dd877a12528edc3431095120e8cc8482a3b3026400d8fc505fa04ca8ebc7170561475625c849d11d1474e8cc8d3e9fbb027404d801f21963f7403551d18d2a19ac1a6852ea39b46646a5519180aa37aa7b6cf6d1c05247e00d8011123d44ce00d801101ed1eae3d5863482cb006c008816501dd424600f8011098a0e626c7cd771a9b)) (q (ReplayFast.packedGroup 6 0x144045801102e6442c26d8d610806354c1b38d65018e04f424e83ef0e9e04720f0c051001e31740a98c5b090e14942888d6b0416355428e84fb019600c4054814303c20c0c40786f083c3003c02880531ab2316c62e81030136022c1258d57042a07846ae408182da022c02880490022136c040807d1aa6101c0b480c71aca35541b5817f1fc905b604d8051003a017402c805b1ab6346c6a9824505ca08ca0a9c00f00a2359c8dc81651aa2054c7418d5682a7014400783bd020631740b28d510d6642441a98d5d00a608546ac400f801e054c065810302ca0d5408591dd077a19240b684430e820f241e08d8686ab054c0b283bd07960d5424b43cb801e054c081816507961fc4324816d0fc614442428de50782381a1e5c153077a0d2e3188494801f054c08191df001d0546237847a801f003c1de815302060594065834b02a2007c008839b0796461c32084948797014c1e483cb0aba369c3a08d808797236c0748862879337f43a08d9086ab0f2c280434b8196042c0a8c153020605941de801f0022054432088d7231505461de849502a501b63388f190c6d003e065806d02161f641de80cb00da042c22487e921221ee4058818102ca0f0c35981030136014c1e48355192234bc6d684071bee05446e1800f069600dc8308d9c82a3042c12e8676801f05941b583c300a636b4065810b030202c422483c91a5e32443dc841d018a040c04d80491b860d2c8308d9d03b2003c0a883ea879300c41e4435582a6477c081406d877a054c081806d06aa3d4c8db43558132022c00f8011039e3b741aa83991fba1acc792406d80da05941e183bd0d66054c08180cb212210147ee85270d9e34bc48281c90f1d1b3e3598e830c923f7420e80990116014c335818f069a07343c7830302aa348c6908d251a3a00dc0ec80b304ba1eec7884405877a32c48db406d82ca054c065806d02050d561aa9180831f0d2c16a406d80620ef465883bd0d66007c04e80690d9e432c0088399080a1bcc05680590786107404d80990116014c024801d236e36b429385151e42468c1a6818f039a04ec18182fd00da08cc356913f1b6d1bce1de84990c92191c8db8edd0cd51b3e1de801f00220e64221809901161b3c7a684c90932073c32491b68d9f007c0088413073119de0588181083a031436744df83fa154a225d0770e16443a1d1c6151ec50b8e23c861083bf050c09e8e1c837b1dc4284415382ca06f40a983a30fc5054e0de80cb02a6363408181650f7206040298da9018a0ef404d808b0092040436481df0d9a02c405480af1bf234b46df81731bc60d9c01c874b1b6a090414941df80a636a412e82691b7e476c6ed4153837a040c0b280cb077a19dc6fc83bf083a378c41a82e303be06340a98dda83bf031402486cd00b2017c6968df5080e077a171c09b01661efa0a9c3bd02ca19dc6fc83bf1bc6054c84881871af60b8c26f41538206059433b8df9019603140de841d0de6112c3de80990116074c0a98835034e32240298da919160124366818f030e11242808d7b1152244c0ab835310c236fc10a879a906b014c6d4809b04ba1efe79b8dbe88973224645844a8f7b026404586f303a6054c64480531b52322c0248269031a1b34225c44b0166231c6df87bf06a5054e02c805b1a5a054c6bd46f380a636a40248351068a36fc6ed825d016606343dc86cc8cef06f40b283bd013a022c33b84668d370cfc28486818ee21cca33bc519079638020dec16501960ef404c808b021636340de8de3077e37e433b81d50a323804242917e8cef20d48be41bd8196042c6c68c891916040c1de80990116007c00881bd039e075476e835522c51746300860f05a106f61de80cb0206042c6c68c89191642440de8355069a19aa0dec3bd212205940658103021636340de8df90132022c0e685d109bf05946fc841d1912014c6d48c8b01960314081866b06a6146c6df8e0104ba02cc0c7848509bd174620e80531b52026c00e816902aa0c0c17e8d2d1af608cc02c8031015a36d413181dd1e2106f66448c8b0132022c4858df522fa424428c85291c02474424281cd02aa47546bd41039ba201446af80cb01c6040c8cf8165077a026404585d1037a12146e9851503aa46c424b45d18196038c081919f02ca0ef46e483bf0e82373a0dec6770206032c63980e3233e31d40b283bd0132022c3a08dcf083a06f444d81cd2122149c28a8dd3031e1ef4335813b00a6368c04d8049003a05a418182fd1a4e08cc056806d0ba236c20dec3bd003e004434081bd07311a0608180cb01c6467c0e4881501ca21720dec1030196038c8cf80990116073c26480530206032c63980e3233e31d40288edd037a19aa33bc0530206032c63980e3233e31d41de8099011601440188039006e349c6e48d97123e2d3c335852703aa06f61a482c6820705940658051002200746af80c51952373c1df841d235a37240de818f090a19dc6dc8103006200dc6938e251b2d040e3798681077a032c0288d5f018a32a46e78165077e372408186c9202646b40298da300922d2c6cb81d90d360dac6e684071a4e02b403746f3877a32a46e78165077e077c6e4468182ca32a46e783bf0f7a372233bc0511abe014c6d1825d016619da0dec1bd02ca32a46e783c31ba2014c6d1805500a2374c28a84490a02) (ReplayFast.packedGroup 6 0x16342c491bf887e0eca8ddc09f034a3e4a8dcc615227d46de7ae81fca35b18a415082fd235946ce150832905e146c6150832905dd46b617882ef0246049c024917c819718ac0655081944e0c5484051a389a23efa8c8c36f07f940be345902ea31f0b1417b458f8b1e18e28c5d0411825461e0d781489c4f133c71351839ed60bc413c8234a09f413c31b5181845e0952846c2a1064a0bba7ddcfbb022642328bfc6130cae0a843148610921b243411a517d82120b42353c6a70c6545c67be8634a2db0a8417b504d850641327dec4c91f794596074847ca2c703a478c490d8a7a243289fc65722e144e62698c16a26703a4697512f84460952896c0b500f925ce0738972a21f17cc2fb8586a21744bc24051038542289c18a862905a60124164510189a219c2841c46d1a5941ae2aa854f072a41aa7eec2fd09823f741f9812b0abe12dc305860f0f060bc42a98279080e0e5411a8177210600748a950ff8542436631782cc8da71cc43698110a16b12443255091813e073249bc0e9126d420e0399138a10301241aa507780d2053a830d12f22f141463b086d7022141360d3833ea05f189434250299ef22bd22afc4c305fa157a1bec37b06f9409e17c82a1062a0bc280fc46b08f9404e0758d2ea01700fc03f4d2f8bd234ba7eec477025e12da7e7c6030d653f0621783f89f4b0ca431686889f331d0423f4f9789a23e927c0c375086e0fe258dcb1b0f6d3d5619382ee9ea7092c1274f4781d6414a7a1c657204d3cc60d881ad13793c662c786369e2319c42ea84fe9d0b0ffc21784168f731ee45044e838362251a732c02907fd389e2688c109c4b18648054e1d85fe03e26ffc68b0e9d22fe00788be9bb347142aa4db784de08ea6d9c027005208ec05183fe9aa7027c0508d529b6309e46d6c19d06651a06340833e9b4b1dac8404d8f8052006407a4d87871e1b826bdc459014935de30986910cd535ae84186369acf03a48284d6581c6044c0bc4d6189921e643d0875b0ee240a26adc68d22b107be0f782da9aaf10ec13d8d5283e707cc0f2854e9aa708ec01583fe9aa316743194d4d871e450a6a3c2cb1a63066c06b81329a5f18dc3a3c7990e1e1d6c3a34d2da25a11f2694cf971f69349e05e84669a47460c31c4d21860e19ca661c5a30a72330a68ec79d08f91cfe2d1873e9a3719246c24ccd8c3e463a665c3270595330e3138586970f16e45c34cbd8b72301a65dc0eb01d2252a2c7c58f0f3132d607580e9126932ce872833e916f11b445b4cb19f2a1dda654c01904052eee2f9866a90c311b44304bb7803a026c11d4b4b851a095a07cc61301f1247e04f81d488d311a431c49138a12178c19f490d83ca154a485c4d1061206c486c490581d63ed246dc5910b12169c1d948d7813600b2463c457091a14aa45bc0eb10c122a61c7855290c318747e04853808e105a41cc391082d20d61ca81fb0aa5206e2dc9100901f0e5420b47e981d203ac4a047d98aba021a3dfc5950b72021a3dec00f10a51eee13782948f7306bc4be479da25a0ac23cdc00f116d1e560d881488f1f0f6c3c7427783d609dc11d478f87a2162a3bac08f011a08ec01381308e9f1894344474b9c9a399427e8e668e8f11f43a0c5ef05591c9e26880868de7131c8b2400184be0002122c60d04891bc613990fe894f11cc25345c78986171a370c4c923751b3e06b87948d6f02e4885410180960402359c2f90ee9118602d865500be32f47b78cbb00ba32d482c8cb3216a330c30285fd08c104de32a8657026e00a47ef80a107fe067403543118132015463f8655013a194c698831085cb1a3c1724009833e002233bc68b107119060cf8f46881700f420545c98d163e622e3c12b0971157e09584b70c1e3daa170c05b00ba0b8226dc44104f60292230c5610b22248a202c43d1f0105360a680eb11b90fbe7ff88dc879707248aa43c98b46193415c858886ab0a8416443538c3a18ca172c31f0019092e01380150405091617882f705f61ca2119c60d0b19082e30782cc83c309ec2e541df83ba45b20ecc68d0d1105ce0ef8e271d0905b62cb859d188d05965e185b91779054e31785390b0d046e2d0859f1775040e5dd8595176d002606f8008819b02b421086b8819718441b980c78a8200b2043c6191f9e19c2040c56f0dc101260f58726806f171c05185c88063010403e401f839e3d8c0e6400f803e003c0288d68803f01440078103077a054c00f8d550e82359c7a991b8803f054c0078165077a0274045801f002200c423083991aa100c6065800f00a200dc68d8143034e00c40a980e3077a027404580490d6e119c6b34049899205ea01bc00f00a2316c0a98c5d020605941de80cd1aa2359c48f83530bc63572018c153001e05941de809d011600c41c084671aa100c60a98edd00a2003c0b280cb077a027404d808b00a6012400e8d591aaa05b46b080371ace11840b984011a363594018814308460dac3a386ad010e1cdc1f7849b23b2354c063817f0f3a046c13182d70476356a01bc00f00a2014c6ac810302ca032c20e91b9089202c47418d57006e07640f08d5d04ba082c68d84db0102354c181813d1035082e22480cb0286157c35b41e18cd2199c0288c5d06a5054e0a985110a4a01440078c5d02ca032c1de8c5b1aaa35ac10584870466078468d42338852)))) (q (q (q (ReplayFast.packedGroup 6 0x412953c0ab00014a962aa854f0a760e6246bc09511ad35760858d5c9fc73f8c03552a38c1a17fc16545818b021842950c30103923d6294fc1a506654a76317858ca53714f40fc854ea53303540bc41f383e608ea48fc08f123d4a5e0c98fc4a52b05ec0bb929381a2418a948c19702e14a3e05083fb00d54676016812723d10b0616086109b0b36148ce8d3e810b0214638528785364a1a946c19724ce0752945c66302f5476e044809323b54a060339280a5130694178528786120b72920c129248141d6335907502ed4a1627b84b8a40b011c2a641e78c1a079c9025283833a3f127f6c0271fd93f66188817702f6018c7ed80d11fb20114035928186de00b293fc3fd0a760dbc2a9527d9a9649ee6b4810b1b1949e613c823a9fb700ac01386551f8a3f6c0509277a19601aa388c711055549d613e8212a4e710f41da4eef86120cea768c3f5081d3a9e7538eef066e3b42773c3c11bd53b8e771866f1dcd49c609284b6a4df18048e2526d8c5e37043084917922e365a935c2cd24d3036c3085267811e023419952658786372a6e0c2a31b81245e48b8db89b830a940164dab9b5608646e0526384fe084a930cebf1de20b6474a406d8c3201b2924d24923a9245e10a8da2920f245c48384cd11f1497e2658086a4bb01ec71e49ad935a26d426989ae937726ec92dc4cd1365496602280f4a4af18a49265255898e35da929c0d301aa1842928c0e91f2d493e2d186270b19493615282c8a497065c1995249833205d2923c4c9082949160ea8170911322242688882a4870c2440d46f3a046029403886f2a48311dc25b523f88ea0fe291ec2750d0d0fc61f88f4ca477104c1f8cf7307e21bea91cc2d5059948de295853509ce408a85dc43b217548d631087670ce1460e8708672a27b189c89e45c785fa04ac1788325064e171a89ec691091a3fd62d3864a9f13188426984731fea19c2486c691091a44f22e3c2fd121a032c09591831f12007405283f309c2171a919c2fd065a048c1784f9386563e4c177523188b6114c05240c78a7e031a917c12b05e13eee2698fba8ecf1d9c245522d88de3eee3cc87970ed63c5c7dd84a09c4b410471287b0a45704ac813522983ba112e12d844aa207440c3865227a3960292912c62108e6134c7fa8674a4471a2c3a7921509e148862488676a177019c85d521f822605d290ecf850525032e0658aaca1bb437428149ad899e13444d6521b8dae1e020dec1b70379486613d85c8a42f439415652158d161724220874e999f005c6675213887213c2908c43b06fa0ffa6bdc4511af5483e09591eca41b038c240520b899a140a904c3790775481e0ba8f3502ed442e074910aa40b153402381fc8e53195c39452038b5219da1e4c5390791480622084f0a3ff02f40ea80a108c947f60858502a3e310e41fd51ad885e0fea881cf95094142168428f788f1b11245c7423189a23332065c0cb220608c233cc7710f1908c606591ad0461190e02081788463190c09582fd0196130c33c82a1046245fa7e4d14d0a991e0e7e483988c87190c55487830195446e0248fdd85720bba3c1ca8b05fa0a843c18113117e24345498ab71542133c88d85010eda3f743ae854d07020542764d1f10975190e54580cb052246e4321864514fe0a2476451fb804e00ac23c506181d24182118c4772306005c11851ad865246b28fbc09109ed47be21c83f8a3c703a43f040cb81962a2a2a8c5390aa1477e2658688a37706dc19f4f7d9efa18da8b4c01700560e623c1c6790f06153a873c6150a72439a88dc46f22353f7629e853b23c5203e2648077101d22fe264801900ee0e5474246798c1a14f48c1423181ea47b2065d1b909920bf4065812b046222fc33f82f105e6183c30682a900ca12ec33c8077072a45a40bc48bf85fa032c09582311fba132427b8097013a0fcc21e8441117e3e1c1c6838f072a1804305860f08ee00b47b5804903e616442d94fdd812646ea45fc4330cf70fcc20742319fba171a065d1b90992185432b8231071a0e3c1ca91ef23be3d3c88e88bf23c2478c33d802703e6032c2d951df84620e3c45f82fd0992477c8f78231072a0e348f1862d23ed19ee17e91e123c60bbc33d91f6a3f3003c3eb51f7804e11e48e851f5a3c20bba8f7d1f504620e3c1ca838d05fa0a848138a27121a048c0938049239218bc8f785b303e547be8f791e2a3eb1a5c8dc490d80c6008c8c144df817a3ef2118c90d09be1a8c8dc84c905fa3a148fa806100ee180c33d823105dd47d62648e8523ea018403b91d123c5243626f91b90d2e1324742806100ee289c118c90d013608c48f151f585fa182c30784790aa6049c3c144df8056006429d84de9b4b41fc2668da4a3e710e421d902ea3e310e427b51ef813608d28f6c2fd23aa0bc48f5c19702e916762ce8ad6a3d30bc4179806523c1479e031806505e53d262208f48a3cb022404981d52255478e17e91e1005a049c8c151e1854e0aa401651df80c601840bc51dd8a7a07d28edc1d502ed3f3e7e791d2a3b30c641ae51d582ea05e405a81d49d0b3a1420a5111882a02e42334f9384f61a1a33cc12b05fa46e41fa86790cfe444446b8f928e530bbc3948610a3a71a3c18c8688a3a3185432b82a70a7a18423a0c7410941473626887a72379472e0e2835ea3930c54150917ca38b) (ReplayFast.packedGroup 6 0x222604680a108c5220e0cf813090ff357469e48778a921caa439ca47128a06dc505486d8d2214d2431c53910bb168c2a7484da3aa06540ba4815886e0dd41dd47e590360a248c647e38fc606dc0d8893c8fc725e40d78a048fbb1f745bf8983035e283a3eec7dd149606b44e147dd836e06c44a547d384ea42fc799474586de47ba39bc4bf09c612da395c04704091b5e10781fc8d5b18a432646a3a0a21202350c6d70ec10fb63bc87af20be13fa130c691091a192a114d2c920ad05ae17e82f10bf644fa003c19300c602f47fd400582d61caa001c261084e001c002800307d640cc037c70b0ea1001e13080b3084e001c03786ad0d421cdc114811507d9185e1a483410cd5158e483872e8a031d6c3a242dd85ba158c42e850111ee185c3f185930c721e643878863208e1a8c44146178c2e14042498dd08c2f158c3f1850111ee217416e861700a601443e9831f05a24b1c14c88f30c3644d23e9c2d50a03158c42e87e305ba185c48785010d16132c34487dd2332234407487e50e0e1f4c69a84cb036e449c45147e58c9245ec44d47dd85ba158c00788b9240623c23e9c099011646823c8d083208d1c7618391de8ac70b7404c808b0fa6132c280856303aa124c38e86a30f211c76028801b00221f722b1c7d30996026404e84f105ba1c7434785010c2e243c188805300a21a8c18f82d10bf61e442b1886d1e2a1e843b88fbf0ffa0c048cd45638d461e442b188931e2a1e643ad917910fd158e35187910c2e014c028831f05a217ec347919511c20c4404c808b00a2158c93d8edd2336073a3c8c7cb0fe21e443e7471d8fa6132c38e47d385ba449c16e88150fa6243c04c808b03aa21343f281b70d4621dc8ca889c8fcb2054045809903aa01543f2808b013207540288d54909b014442681b71aaa06dc02a87e5890a36223eec0f524f9158e30e85628fa7003c16e87cb0fae1a8c3e787d30f221fc490187ec8f230a6c30e8f150f321c3c3ad903f0fba07dc2368f790f220e0429b85530fd91f4e48782dd102a13343f2888909261a8c3e787cb224e1f4c3458dff060e0cec397870f208e141c26188729113449c3e9890f099a1f940d887c10986124c34588738c260c4479487c6902b380438ec50109250b7640a82dd0c62124a16ed1990e3a1f8c38e885d10c61c7447b850111d2217447c809d013213dc30b8501121e026404582dd05a6228c0ea81b71a690b7604c808b00a6014400d919f11360b1c16681cf25a24724183860f0986222425b811321420b7238ec90f0e3a21b443984d10a011c768cc89310c2e249404e809909ee243c045850111d2134438e81d5116606dc69a80e911c91c76487850109a2026404582d3233e073c26188970e3a1d7475c489780a6014416382cd060e183c15084b7112e044c3ec49319262243a40ac8151ba124c63f892d50a01205604e809909ee243c4988eff1e1224c482b87990eb618648cc809d013213dc045805110ba380447488d10fc649f407481cf0ac611f409d846b10293c264989199013a026427b805125ae23dc3f1927d0132022c78452d7921e3bfe2688e009263466443988f90132022c02887f524fa07541698eff12614b4604c805300360a6c8e48888a41f43847774815902a41b444149218986483a483c71b0fb1185e04e80990c5a13dc30b89070c62124c7004823822a41fa30bc62d0c2d1f6614d82dc8c2f1f6448789070c2e208c47c892111120a6c96a913590c644d2490c82311d2132c3ec860120da205448780990116006c00892d501de073c07281af1a69208e48784d1120e1f642ff8f150f321c3c3ad8823112e40fc0fb88e51ef20e042a989209047241c4878f150f321d6c26888e909961f64300906d10464b447da88e4a5a303ac4724eff9e2a1e643ad8eb9a2f22392431c0e911a11f66316890f10ba027404c805509ee21cc2688ded121e217443984d1120e18c43ec890f10ba21cc2688053013a026427b84931d711f663ec862f10c51f662b087d8920f243c483886d10ba140431284d110e5241e3168906924b243c968809d013213dc470801b00221fc407a849301d2399a483c90f0c5224c4968809d013213dc47088f700aa014c4838eb91dfe24943d7875b22f21fc2492c6170ce215843178924920f18a424948e9921e241c26884cf11d14b563fa84d10fc54b4e2dc8eeaa5a324c426888f6a59f0c4404c801b22b619ac1808130a59b042c6c852cb8c1a17fc16646a585361a92355c6ab0c654b268568798a58f015402980510c5e4a7430682d0a49f14e402a8053249d4b162c19262918f131446351d98d1e4762923c07b248d2436262890c87971a541e5474f8d161d3a920c4c324813f6e32b8fda8d9b012c36643c98c4e0f22659ccb3208d4b0e146828b01494abe34684bf255d03c60228f7701e11d3e312868505021d3a960cf7724b14afe31585c50d0d4af60759046a57713a42984f8f9f1e411a95cc68704f63e4c17980dd02654ade0e58322a56b0a6c0729134a5670fcc25a52b186b643ee13a90fa86470c8c19080a4a55f138c29851d985f2476290bd2171ddd4ab60d88502a557095c12a828b04752d2e0388b4aa55301040228170a3b7018c03091daa48b018403384149dcf018c03384ba8dbb378c7738e028d97018c030808901264912082c6dd0d96)) (q (ReplayFast.packedGroup 6 0xfc0bc4daf86f20eda0b6c4cf21b9040e0b6810289cb13944774d818be617f47b14d7f9afe360c10a8d8090e338244388dae99970a846654f71835a03946594f29860605d2784c41708260dbe1b783fe9dff18746094ef99df228940728ae49df3039c07489ec9dbb10bc20183fa9db3019c21c90f89daf115c0eb4ebd8bb2177476b4eb98baa178c2ef8ed89d6f067c9094eb5833e3f12759c6010c1e0b2a758c6950602423a757ce011c0a19bc6ed4ead923a37aa755c6291d1b1b3c1654e8991c232522cac595161535560298d549d0f03ac8c984809cff11cc7dd4e1b834a13da708c60d0bfe0b223a4c6cf22d9064620f81910e91383614090fc9be303cc6c24da1880e46426cbc30106bd3656330928a9b2706749484d6f816e09048434d5583c626ea68fcd1f1ec6119a6a0c1ed042534ee317858696ef10741df8b769a3f118c26284668b0b02fc68f4235847645cc11a457d8afa161430845818af61602699d17300920bda695c275014a0a54220912685830a9406d82c09a3f09d480d4cbb84ce40ca640c2750b950ea61df83a893ef444c11d49f18aee084a39cc739070d223605d888c87d7106c12fc36907d5036606c92688307060c12f874893a710d4341851109ed26ee1b990ea92e710e4708494da1421f622b6c56d2249249e181807102f524766f183bf1bf1050e0a18e0c91e7222c4d548f191e223cc4ed80e913a523ce07280e714b923c64aa893301d62532477c4c324e123a6264840e915b31e44568c8091b310fc962858300560eea464c047073922f601e80f6915b010430a836f1375229621f83ba9143184c16a8c72912b37546d182171b2d22464a28a2901d227c242bc8571b21222e65d897313ed21ee0f381fe90e3085c6cf485b9afe085c6c0485189ea156c052483d9a7a20f46a7484581ba04c241ec2191a71204e6aa883d1026365441ecd550436085c6d048138432364a340c1b70d02140a405c30101e5201e1e28efa8ff742cc1cb472b873600ac39547eb802e00ac1cd42f380ce019403182f305ee19a430784ba8fab11bc073847c82e705cc47847cd898e1afa000c59f00011e5616a82ca8b37132c8934001800224b22aec025004211e22adc0970126019c03192848413198433191da8003164c8a482090002024c04481d50aba156c435829b1121157642888a50faa22848ca887a8ab701840318013004203d40b887cd10d60ab438a870f0dd61cbc2ae855b0fd6222c46c919511dd15763e2881710264654403455b8362216c3ca833b05b22242104c21d108900060008097004a24b41d9913d0775074e301860d0b0d02a614d9216800711cc25040018002008c04a82130152247404b80610042004c03185930b96249c31481d30d22098432580f50ab6000c29281710412166a2adc5a11179074e2c99149012e02542e580230426024c04480610042004c032855b0ab2260c26481d301ee1fec41e455b8046025410980970112119446480038006202c6d74559a23a0e3c922400380ca157403388f300c2018c2ad855900063a222aec55d0ab61564755455d9d7a1574756480b8aba37c2054c00101510876032806305420bd2104c06100c6347c456880a815302540448593052a45244934001923a025404480630b2614e40a9929d0412000414182952292409c8e38871112a07dc10e8713207d000604b80950b26173442286530c5e1854049808900c200840328063130609441298e7f0cc60c0c49687070c960ae485280a9003e1f346a08d3d1a3234ec69a80011a651fee030806311d215743fd8d4491d301840318d390ff7347c3fd481d9ade34d2405ce1b11d1166e40e859b101508ce30182329a4b0194031832922d904fe032806305f60bca056c2f905e500060c4813f000102a604980610152349488380b3203234aa054c0ab015a02a46de90191b053a0614a8250976f095412b8bb721a139b601484751f0e220c25a49f5860627d235fc6530d7d398e17d8e63045e47d2731c02d025e47a2270c3f309c212d2727c2ed0c21392e18491831ddd33260238cc90735390e30a8a8e945b185430985b493eb4b0c91349bb880e0e724ceca2d01d227d24b3c967127a03ac4ce49ad935a26ec4e14e418c5e0b4271fd1271ac60b92715c19903263f3a70cc319242a37fc2e482f90d1e3862394c2ed0c821ca270cd2b123b1384e19881089c230dec25683fe9c1f0b2416681a124d604226cec22f05e90f2634583c90b91358e22090fa9abb067c94440058c2a00126aacf9f1b39000e7598eb51d5e000c7154c478096013c6b14b7f8056008c00e801705fa47d2507c1e31ee1282e30e84cd1efd1d9e31087670ce9281625f84c70265260e33482528e9b0da41f5874d070d239693b836f00d5238622090b68287050c47088e492f3100c01e90c08287050c472493180ba016c74646c3830602c43614925806e172c2208688921f09ec11d490788620ee247cc68f06461a2247bc52b017a14ba479c8f31d62156475b48f38aba156c77c48e991d2383a478ce111c8204fc72648e99c9604fc71f48e59c4604f470c48e182823a02468ce4f1c2604fc72148a38b3e228a459c14302823a1a451c599188d0afe10982bf03d922761808176913739b42428e62912f126c09948938c6216d2211c13718bd0eae1b584230755) (ReplayFast.packedGroup 6 0x2c44432886903ea13dc046817d0332068c0cf82871e7a3a9473d8e931e0a06d40d780fd023a16fc2e08fe683eb2b5c0028b010892110421e84331dfa11145854139800a2bd42778b1102722c3c575846d000a2c044b781f509fe1de43bd87770eb61d9478b8fb5091208c488080e301ce0e8458585b713e6169c8a481d3124241420fac0051602195456f84c10bc6299c3408e1d159904e60028b011e2a1e843b884ff000a2c0478a87970ec601b42e085b90b7e3894432886915d611b4114904f09121b0c3a18b7681ff001458085930b52168c56b8b0b0512112466685b90f0e179a06bc20f03e9001609c8b0f000a2b5c3d9875904c1001629180ff13e604e45878005099625bc06b8acd051206b419f87310e5a1c043b28f17044207dc58288631616333458884e315ea2bf42398fb281af04e4587896f01fe00141698fad0a2a035c6f847b3827218a4587452382722c3c8ed8139161e164c2d0826115ad03fe07f86530a451e2e1698e1881ff04e458780ff16162c4426386910c2600142658af50f162b34144848b14ce3d0c560478ba2122c12222ccc3160909661698eb081ff2c4407f84c702722c3c00284cb199a1ec43b28259088621b42468aeb15ea46d456b4259800a132c5888ccd0f661aa42dc859901fe04e458786910bce148c14182891d12365c56640ff82722c3c31481c9159a25bc00285150a3221941448af501ae1e2c56b8d691b7e37e407f906504de09c4222844d04b236d43a98da88f1704e45878691000a145432587598b522c123a9c1dd0e09128618f8d9689171884184906f21c219d206bc0050346122c26381090052035c06784a10a47131c09c8b0f0d22184c335830314cd128632a865d0df605d47f4806a891727cc00281a315d6456c57a846d01f6132c4b7810901ce0a9406d8fb50eb21d8c24586231616439c5824483898a1afa0a3c62d23660a841948d468273299c00281391622138c57e8af508e6187434686530996167c31987990ed612845828adf0c2a13147a18f2b158204544f941398b3e001426587ab060e051c5608309159a1a548f781c91b2e0c040e484c7000a219c8c68a6715be1954145807b247604e40bb4147800a132c04385b916161eac18386350cae0a840a38b0514ce439c3209172828f0a8417e82f10256051c57e435388de1f84250833d81c6487a0a3ce7f15e9001656f81470bbe178c2ea844314ce2c14002868d16221a4458786190d2a2b3433186610cb213ec432886910ce21ac31b8f1b010e1e8c18383090616107c39a8ac1067e0a8405886c322e60bbc3a9822f089e0ef419e853921ce20d406f802d06e20dec207433d8baa00dc88b85b31d7208f44384147960a00143468b110d222c3c30c8695159a051c6a68b0b0b2a16e414484830c6d051e53380050d1a2c443488b0f0c322b5c2ce8aeb028e35444f987990f3e1e8c3ad86a90e6a0cf429185270dc222ec1c0920c828f00143488b0f0b3a2b5c3468b110c3235443cf87a30d521cd40a3833d800a1a345888691161e186434a8acd0cc6198432f8659051235ac2f3906f0672069c2db8ac1060e19bc2968ee305423a9c177826f0f15051e56b80050d222c3c3468b110c3235443cc875b0dce1a5456686610a4625bc0d68146800b2bd419e8b0f12de001458883532269484e22b8d86a26b299c582861515be13147a18ac1231a3cac566913513e547d6181807b252a095a19ed1f5159a00145888af50c422bac309896f14ce2b7c2628f4315820c241a98f2b13e606b40738fb50eb21d8478b8735067947d657a800516220d4c8c651efa2b64636582861514ce46347b151e98b3e2c3a8efc3812285476e31385991615476630a8f20a39313147a151a18b462c128cfc59d0b2a35345824e5586be0bfc53346738bae0ce219ec6730bae0cf2240cfb515e9051e073847d0fc212042358afd070212dc20b811300d2051a1a9c655191a134c57e4005a31a219c4358353161e37fc3a7800515be0cc4918400586a62c3c6ff85311caa001456f4e558a62467c1a98b0f15d625bc3a78dff10ce21ac95b86f115ce2b344f980f301ce0a2472a519f86a62c3c5758af51bfe0c1c4b7874f10ce21ac221853115be069c00292b715ce2b344f980e71f6a1d8439a85e3067900163098653012247cc58281970c2e104c00281cc86a72bd44b7859f15d6194c1a987990eb62c147da8a6715be18540738f2b13e5464621a8e0ca31b131456f518388da2bd2430c0e710c1456e4f986570caa04dc62f8ac1022a2bf289ac1ad1e2a449682e8eeea23b0cbc00651098b464522883c0eb090143f62cc8a16a1f703ac0a450f9872e0e6c0208f4ca1d716e462750dd89820fd41c684149c2718b41648e13059943462a0823aa183095c12882fb121d1c1602e8704a16702ec0ea50918e5e41ba847c2cb059a09f46a0435b86b61a22843c1ed24c5420e18c835b23a5417e39a8eeea0a32bd45668ac120370c2482048e188da187435546838d062382501c0e501d2280a7fdc62b09ce170c3424fcf871e15521adc68f06ba0d6c6b1868686df10e41b7425f884e097a574c0451b1e0e6a4d2c379076525b60479090912322444d280e701d625b24d2c9a501ca2ba27ddc41709820ffc2084f9f8d2a456a35ac62b0d11109621286b49f0f02848844f7f8086))) (q (q (ReplayFast.packedGroup 6 0x39fe02989168c8701143214e7b85f20c648f390829ce309e43c34b1d88922c72736d11706a939561c7854c9c5314f40f1854e949728e451984d31495389633181749c3f12fc23c4e199fe249da6c3d1c70735201e1e088069b033bdc78083bf1e0535a61df8d689ad700940308479130612e239cc2fb05dd1b2639c86c89ad30d9c027842b200513e627c84f09aa319546a84d618d1a4afa6a8c6111a3f11dc68f4d47898e3ca268fc475005913e627c868d0d0d33fe2f285d91da9176e2ed8ec699f73b2c2ee8eec99f3340c0518aee975f14d40cc852a974f1a340ec852f0eb214aa5d0d0a521aa154a5a5c03f04051cf60ee826320650ea61d4873d1e81136e03284da8f5b016c3d64845833a0ba44224b1b817e33e421a8d1f21792c4604680a108cd2c3e89c8c3c9617133c2668ba69603426416846ab8096013473845b18b621aaa57ecf050bb63b3a57ac17102f6130c9414aef817e119a389d0eb18a10886389822090372c6c40d4aed833e10e47e3802921951626301860d0b112bae03d8e8495bf18b427181d895af0cbc95f4acd934a16422b1c1130ac52b0603a88ab8cd23c222f5c5eb115522ce4598e29027a387a524c5a5238d28563bc872f036e3e8438e85028ac7158c19d4a0b80c20942500c33b20ba18d2479c213222e09c4128488b911623cc51780e515dd27fe89b872e93e714bc0ca899c90d703ac43549d3a5363f224cfc1152206411a13eceb304fa06aa355c1031dc905060a086aa92d33be44cf80eb12d11d060a486e90dca3e347ca8740933b23dc0e6852e92e302d40e6496fa3261f824a4c949133a039c0728aec929326a44a480eb12e124860d88eee91b7183484748c78c1a0a947e446b986121f92055c0ab0d7121de892905690d73e3c87d486993fe0012433c23b04a103b60768b7d149206b44e04865940206dc50a47d583ee416a3d9d0e309691e2e09e8eee8f0f180c2fd86090c1e27da3bdc60d0c06162416186868eef11245ea4759817a46423abc1a513a51d3631091008e030fd473646c58602472a361c19919fd1ace1808b4a888f182c22343a18cae0e82355c189254d1a6e2628d80875310741d4461b817e33ea2f6c195203102167f5808489c312fc27041e983d221da2dec691118d16ee3468ffa8acb066c7e944b19f8e034432e81370cb60c44031802924ee1bc40bd8273219d120619592b888fb0bf48ce4471854a49aa234c2ff2555114631388da888f11d493743a18cba3f62142c4c11da108a65d08baf09a22ea2105c4b11d6d06e60218fa88357180410540ff898a115c07ec38f081d03b607681af036e2832076ce831301002e2348fbe800b2c1400581a70009002e076800a800b2c145758a67230603f4587800516022bac07f82290c721e643ad8acd01da002c0d889f308fa038c45d8ade81db03fc07e8469161d002e0058b0b000a2c04284844915be353456b400b84522b340028b01074203b40d582850372002a142c005160208a456680fd161e03fc1d08adf036227cc8ab879f0d520a142de85e7160a110c2248a671b0e2b5a076c005160208a456680fd161e2bac07f83a115be06c44f991570f421dc43cf87570c36111c2dd84ff14ce10a4181807b0aca17b46b0400b90ca21a4802873b0d8a03f458780ff000a2c041148acd15d6455c3d0877108a2002c56b84490a122b7c53381b113e60c0c03d8af508da3582005c0fd161e03fc0028b0104522b34575861b077a0e840db81b109020e1c005847101da1aaa240c0fd161e2bac07f91570f321d6c01c848088a303f458780ff15d6455c3cc875b20510e860028b0104522b3407e8b0f01fe455c3d087710a12186c2f18d6a83eb06c434d40ffa3d203f61d0868b16222c1407e8ad70b5207d458580370b7216643598eec81fb1a2c5888229159a00145808451161600dc2cb85b90c3e2bd426880fd01fe3c32359c6470c8a3c2a228c005160211243458b110e7e0e0422843a187422b7a2cac4d1232d0e8658283a10c2616542d4838f0a9a18147958a668b2b0e844b78ad7000a2c0422491b91582184c1148acd036e299c79586530caa2c4457e8f4520be1e021d0c3a10b2a001411481d112de2b3458089f303622bac07980e71c990e864b78005160208a45668af5074216761448680845300145808af504522c44268859d161e2b7c8cf80870cf717548b8459d85a616748d0914a8b3b2bd40028b0104522c4431084d101fa2c2c01b92d28b2b0014248422995be08a4587861310ce21ac36184c9098227cc57e8aeb0b2a1e2c560459595ea001458088230eda1d743ea896e8a47183c30091d3095e1aca114c2e515ea0014580822915ae16742248adf160a282c30a8a6715fa13047b2422995ea187433d85230832170c585859522ae1e643ad876b15d611b43558f7900722b7c1de8af5000a2c04582874d04523c3c57e467b864209d456f800516021a3c57a867b099613343448afd0be61304361cf6514cd19ee0028b0115ea187482781a71ca9148e0fa85ca86b71a3c1ad445195d6421457a444583ca243a1d0c0051602133457e84cb09a22c443a7902f160a08a62608d4d071e172c228867a83eb2c146a68ade8273177419f411d8b4e452a07ec13915ae2bd40028b0101fa3e7458740fd800a124456b8005160211244b784ef0936) (ReplayFast.packedGroup 6 0x3b44343827f05a13e0e26386951f05419e68f84b4a0bf035492c505d80564172814c5ff0c1a18143058615211e033c084809f034240a282ec029003240b282dc21304e2093a828c0bb0525413e14880c0a09b08442e64ee3819e0344771503387863522816c0010b26226c6b1854ca05314f41098e10a04721cc0d681b1137d4036805825283cf18340f3854ea00b18b48d880491f1d400e7c592529ffb18b419884e90d113fee25f866a9fdf00ac00c82009fd73acc6a04fe9961e308a7f3c1bf06b93f9604691f69fc318c424b4fd9818602127e9d0ad0f5d3f2619780a49f7f45ac1f04fb3864a0c9c0524d3389ee067c25d435585420d547468d329f57093c5a58252848b1b3c1224fa9886226927d0c1a501493e76893844105c93e3e34682a106523e9416884e90d9e042417b802722ed0b7625f82dc8ecf134c23982c9059a0c1c07d87669ee340fc872906e974f1a345d34f498d9e0b427a2c20f25393cf622089f49e5317142e180a487db13447da875b07d93c1e03c84168ba7177c2e991cc9d7b3af47834f1d83ee44ba003c4c9000d3c6e2628534974708a426784d317453c261818f0580f613240bb4f018d2a07246cb4efd84a63d745a54ef78542068c0cf8ee39a660b4276ccd3105a11ca618c82f90c5a449c1728729144d3b568ae84a49da324943434e398c5638e25d3cba70d093b3e31580c70c213b1e1448f709d73024405081cc9d6f17746dc4eb1a5063f1427481d88117022c0bc4e938d123d243434e899f8a2272741c2fd05420ca4919922f244539ee0718e7a8f2b0a8419491b30d9e1e526b0c32f1ac139fe3128ba7205d39ee45d904d1cb504661818118846f08dc127484d8d9e2132566c60b0c1e2b32731cae71082029405c8f589c7f06748f549378fe224da3e3c3190d1e474c900868689b7131c3e3400f801e136a6a8c00f1aa1347e0078d1e9c73003c73d4ba7801e2e9a0dcc00f0371274e00789d2918f003c4634759801e1d621adc00f06b538de0078ed895cf003c57340c7801e031a706c00f1ff926ee00789ba8b0b003c2c24d2b801e34aa6e0c00f1c1927d600789f49aff003c7314d7b801e49b26b1c00f2059214600788509a2b003c71f48f9801e23e266dc00f25850c8e00783229943003c6b1447d801e11f262dc00f250125960079230919b003c6e046f3801e1bca460c00f1af522e600791e0915f003c835489b801e453244ac00f22a5222600790ee90ab003c87846f1801e1bc2425c00f1fdd210600790229043003c7f0481d801e3282401c00f19b5029600780a488ab003c22a402d801e00b23fec2fb23651fde0d891a68feb1e748bc47f181d6039c4b247ed85121f5e0d6833e8f9f0bf492a47c7801e1a3491b47c189c61cdc91f84b88f7b03ac3c847bb913638e22afcf3f0971141e00780a111122b9a003c00f00f622ec3709247000e05e2242c33904460a0c8a742798476243c13c8686823301ec12a4117822e04647f243a98172118a188c5a324410b7600784e31c162e9c147c4e321d103662719126813b3eac284409b845e132403d809b06e20dec20a409b801e0bf423e802d05d64a6204cc00f0abe41b41178d1e81174a5c0bd407f890a0ea202ac027045e4a5a029c0bb0f75014605f90c480230364084400f80220274169800f00223eb404e400f801e0044741828f0fad007634a83012019006e10a8c6680230b7403f805500a21f1c03f805500a2007400881fd0136022c149801b0fee03d4029809d039235fc180869502ea1f3c9674055813a026400d8a05098e409c41087fd1006141c2cf8fb880a302743de86950622015402980510f823d8c2fd85f30bee18548cc82d1060e0d141a1831f1afe204c2d687cf0fe23c743fa47cf80a2316c3e5c10b18ad1f0604e82ff0622004400e8f5b0cd51ef604e869506221f2c3e782ff0cd61f3c03f84c70f8222543de47cf8136022c0298011003a0a4c0fe89168f97014c02885fb0be60b3203fc7cb10821f3c40e87ed10821f2c3e791610022027400d813b01de0c4403f8c571ec501fe04e82ff02760264045801b002201fa40ec011003604ec077809d05fe0c4404c808b0c2a3d8c283807f940a131403f82571a320d4440e47cf8022027409d8841062200740fb8f5b1ec6141c2628855119a167c2c747cb813a014c028884b03ee45ec1638315115e1fc43e787f50b3e3edc3e548af9096210409d8895803a00447ad809d0622014400d80ef1b0a23046e8484b82761ef673f8053112a164c04e8051003600448bd82c7068e0c540778d850fe21f3c3e587f50a0e41a23cdc48d1f590a3e3cd800f11720274045805500a2006c00880f50f7a0b747498dd101d2072426e8e36813b3a2404e9067109646bc457409d803a004404e80530116026c14781fd1025216e42d8d90813b014c04d808b052a027474488af00a20a2416a8d1510ae466443f4d158622026404581d50fdf173c0e6409d8fda0b7474491f91a2a02743fa920305a902764578d150512026c04582951d62493c04e87ee9a2b3a2468a91f887ef126c1fb4eb185aa3a22753c62904c11ade0ba86b702e13a962d688129cb70c0c03d82568b9f0c0c92a409d813a026c33685b90b9e3b5271bce371cb6121472e4e9380a236148fc4e89915e026c0458295051236e2741c48d05b9)) (q (ReplayFast.packedGroup 6 0x49e413b82c8a443004c012839b24893b9e1998eb289c3131477384e10149282e0328a0a90a71c3c38d833c80ef132403b8852a43701ec18184c91176486c0bb4839899201dc41c521f824e3daa800c4eb256539967328fc49c6f38dc8004f3d8d1e0c0418c92331f26474c79e8686a2b313ac2e19158a437034492c4b0b89322c2a90bcd8f24b23a12906c2870b0a42e492e520187b20f6c3704bbb8bfa2eea067c0cf240d32a60158ca8867b411c19e87d88a0f067c283473d83ca09e2385c70b0e7927964f28633152547e62688a309ef73dec1ef47f581d21fd2755c68d257507c60f88eaa800f0c0c0035171854a45c206bc54101ad021632a86531e5e01ac7f18085207613ca08bc05b022d35ae0318d6a839702240e54ee385523b8a811c33520451ca639490268137019404d4b1b99822c6a2cac6210b2925a609d8968918f0a8c46351f782f6034494151ef8b023d22135cf9d224e18b417f821d144e35fc66d822d04d6095a8f5d133180547a695e8bc4a3cf0a041af510180c6019c25c484986023602418c303220120b6424882d061220c2833cc5b20cd3da67b4800e9ea31a343428f5122a93d261508f4905e10836106905aa3c3167c31891db892a16cc772c2d51dc939b631682fb065239b48d846a588da1a927e1c0a31f8547365e480052266266246dc60b0c0a236a8e5c68f235f449c7ce917b09e146962dc8a56a34301ac1a18c74a33f1d6c23d8bc8a33b2f240028633226624e25d0d2531741035e15180d6a33718542a786050cd53d8693f806a9d13493484c82c69c5707242638e9b1d111d1e18f835b8c5a0d6a319c0eb0bd21d1c319426b8d1e0c641af8f611c56212a066c26b019946663348256a32f067c052420da22e083411b4ed99db245ca7eed1171fb93fee34a8ffaa32712fc25b51918ca615b42bc9190a2e318b48b85191830a0f845dc518d9a0612cc92e515f8126022404a809722be204a8c1c8c1082d3a06032806101120254740517b8c5a027c1988ed09f930cc47e451778a22259419781d8a2e30cc408382d0844b18b411282d0a01f403c39e43e589260f92767c6531d9d45861c68dd8852f00fc14b515d8ca6444c13c43218d1e0c8495f515b88de11b45184aeb89922baa33cc6790bcd455e4b28f4c9f373e6c8a2513785c6154a861c74f0b95400621d86849fbf18b41658225a1321a22103c225040e1a1a786c1970d113bd633486630a620f6c2974d839fbe06740cf868891df13b4477487f90fe360a4c2d13713090b8e1b982e293bf06dc4ef4adf95be32dc27190ad097e0cbc800855e92ab255c3f08954829306b40a449df835a277a04ec1b701393bce86187e08b1709dc2c54ebd9d7a3c326b6cd6d1a9d2ebe5d781cd0a690d8636f8360997b32f46064d818caa466a5f1c4991ed9201e6c088071dea0f0c7794b9597c62e528a9c6910c9d3fee32a8ffaa2a3408c4bf514d87760f7a617d07d185d452e38991509d933b2425b4ed3899a2f4a585cb0b227130ce6198f6c9747196c32a806b11ca2e8a760c26b04c63b0271ac17f0302317c7e88c5c96172c2c1cd4df782ca00dc4384d39893a37da0a0ced31d2a3afc7788e69028238d2214c429083e37a269bcd37042a34e28a0c029073540a629c9028a273378c6fc83c51c0535b69668d6ca26f11244c951359b5246946cd512f8b0643d2892c3971d592ed61cb83ac8e57152c3954ba3882e0fea585c36d1ed9073e047809f039d08a65d1822916162ed279dc0bf1e7543866438c7b077e31fa781d0e11ba92bf657e8f0b1da61774781512399ae43d481747c1897e1f02881c5a32295363690d81109a37364468d8d8ca20319542619042a1e32ebc4b843f9996e18b425f90ef09c60a3c2af843b07f21f040148130a1df0ca456f50ad8c5a0a3a7fec12900591e2e943878b208d3fa64f280eb15253cc6032806122453bde032806104a93aae301890f05ce1a1a74fc08f0469356e2718d5a9d3b0e341424a79835e29e2738c54b0dc1392645d8db79cb6014c08c4cb584aa36dc12b4b7993de3922501ccb5140625da49bc6e118b649723f8c7f1126e27a24a1c0710149141e04f85068f73250c79887b916f12b9e7058ae69aff0c9c77b4099a2820262457ccad115d211630188448e03130438046c3817a1b0a1d0c65b074132de3468ffc995b14ec85642e785ce39c25edc17f196e06047e88cac8db7197412b86db04a929161698eaa8903027c2404183815e060a09fc13f1afd250e5048943036e2912566c6011599215600c8079008a3a12422c60f108a1cda2c5c90f0b150cb625f84c517b50cae196832b10a933fe18c8ed095fb33fc57e4e9b8392131c95080d111393a6617e817a9cdf198c1274ae789c616ec3468d5b0b8a2b9a14bc249052d388e31582dc80ff3a7c74e8e231d323a6c03f8e6e9c4f389c7f450eb83460684344475384d61d4a874c81507c1439604781ce8f6712fc3d9500da01a093a3d9c5ff0f652116271884503b1438e05c8252a1c349946e750d58c2a120a37dc6fb0d09433e75c852c8f67182c27187b3051d43161819042914b229466e8684a15b0e342a6505ba22e416a852c615071e120c1268ed6a11f3fb47e581fd08f23d720e5ccdb03960bfc1af508581b60b2a841c03f008605ea836c539230a0db48e2506b8c5a) (ReplayFast.packedGroup 6 0xc0c30a8f731b02146c92080991a162eda003c09700f6132418186150ab21b7c1ab81f30ca63c9400383ff0692203c23e929b2502347c094924111de05e433f90b303aa034c74f914e88fb1b8404b854b1b6d0d2604b84c90ab21b0c9208348800f025c0148019071a137c0ea809f01ea001a0f9c0970dbe0d5c264807b060618540f98697227e3cac41890cb117e00a41acc0f5011507ce04b86df06ae0d6465681f286af497405e861683e713242ac8357012e1b7c0f983fe86b3025c2d48d271ce236da1abc0970693342c6db41f3812e1b7c1ac9240812f01ec2648303012e07cc1a481fb03f2152c92386e1085e0d5c0e281bf19b602948a7822d08fa05e43ea802901e91f5618184c900f6025c1a481fb03f207cc2a592470dc210bc1ab81bf19b6453c0e280a5045a11f40bc81c90c2a3d940168aeb01aa3b2223ece6521ba3ff21abc349060622ec9498f04869f195c6a98fc68693132403d8e5b069222ec1818f0501a201ec264921b242e3dec0958cb486930c0c30a834f0c0a1b6c7ed8553004e49640bc41f3812e01ec2648303253632b494081f3002a11a42aa919b08fa0d2490d409780ce022404b88010c2d07ce6568303250207cc45d80d11e0907ce26486151eca06fc0f9914f05160d3c1ab835119b648342fe8605192232547f1864d086e161c96c41f3837e071403d8cad25023a6c0fd929b099218547b2823d03e6028c30b83ff1a3e04a49534617a4ba491c1c7846683e7185461881f30c2e11f22b1c1f70e6a39ea242c56301c6411c386870f0e321cbc24282da8ac7132403d8303117605e40d3856285070c2403d82830e5e1c3c38d90471aca1f62141ceef20de069c1418f051cb6044c3ea52dd918220e449b52db91824972892c54b072d14b689286910a56131c2968fad1d7225b42e651258d2214ac26284c70a5a19dc6ff87a90e9e43d41a28fa10b463ae42e54fa1a24a2ee2619cc33227139e62468e7e89c3138c262868d0bf2199c2f984b7051e1a240ce828109c2259403a8775255e02ec12947a789a21e9c3a64e7788663e82070c60b0c1a03826c8ce790c9239da6c4cd911b120f0c6c54399802600941cc52d98b3e1c4a96bc49b09dd16c624785b086831a5433483410a6116162c284410a61420e84181fc8e8306bc2678740a2c318c48b091cca03b407481052d586021854329868f1e494b4e116822f117e259449b4905920a2e920f7c1ef208d4a460fb8dd8a4a3189c9485235836e4942907d0bf190145960748a15055b1c3c3ad82ac87eb0b4c1fa5023a41e406a156c2ad0bde45927e9c2a11fba3d227b8c62f0c2a195c1508d0c8daf18bc29c8cad0a9a0e548e286d71b0d389e1448a7a9b9b16ec65b8d61014935ce39a87170e421e2a685c1fb03f200b2617c62905a921ce268848a8f63361439dc1430d610bde45c82f68d63250449e894b1fa624ea15fc27f057e0ad42c04367877e0d9a1c3c54704950d9e358873b06ce0e1a3b2c873204606bc5bd46dd80c2019c20946c99b9a374c24e8d72891330bc7138c1c874f44e468586dc82030a247b8403988da187c268874d1fa648d43d787b10f6a1d6c3b287711f6a1224281803902020e9c36451fd89a211b43a692350f5e1ed43ad877123fa3ed2968c69523b143d62b790f485d30ba487652cfa3f63d72617ce27185d4b361448950a597065c0cc8dfe94e70a2453952c986f22292963c7e3135d4a2e14489d69f5326947d4928a94eb0a2453a50bf814642fa961c37d1f81433e66b83b9120e433a95fd0b3013e419295dce031b5208646df5141802a450295cc2730e71356636f8d2696ab09cc2e4485790fe35b441e88570432042c6ac486590ca06bc0d68b54a2a718a48a9498d931a27341d289b2a56f335c87a86849f7b02fc7de52b3886a40ba8c7c2a10d9e463a7c8c2a51f214ac6316831f1d12449a955cecd1dda3b862f28ee0a54f130c76452318c0248c294cc88b0b72224294bc04d04c54a462d1864ca51710f429852899a06453a06bc22f01ad1c16183806a84c70774131870480a709540298256a50f0c0c03d9264a187430c8175285a4ea498c2e442efa22e49d417751f9899e47e2940d29b005a07ec457527f8b5245227bdc53d03f2154a393c43f1ef519ee33d87269dcf19542608e1c84fb09f477352718c2649c2842d0850c2149ee90d86e0a4e3194c3458f2aa4df01f400a803f115d49b631486910c990b7631682dd22ee4aba874cd4d08ae03fc1c790e883671a3c1fa81b2a25b083c68f4747807e44b21fac3010e8d0a161fa8284a4d71344864c4ff219233324b5cac9036e25aa934c1ad14653a361508e8d05e149962649074a49f084c8fd8d40a4170e341ca88cc989b16e4626447598b6104a142c475050a13042bf84b4a0ff29540758c0a996341fc658920a9fab0c6c7ea524d80ea030291fc2ff0e8d3fae2b592ca9fbf18a43098feb058d0a8e01382a31fbd2136167884ca1cb04543ec41b385ca0c7c7ce917b1da2320487281b29f1700447c58108948b0a8418a8a45204d48ee7ce84f1224d3f9e180831d1fcd48de31486132463182c3078e0e9fa73f4c3a6514d85420bec7c983291da117c623686230be11166048845922994346868827725392dfe1178b7ea2ef32dc3169176a45f18242fd8f2aa44f01e41c88ed68593))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb546dc436b88421bba1b4c84106b3138c147828103b1046632a84c90d1e0c0496a80f910923c9c922900111de04640e281c9014a0c842d688a306af124c68941198d1e1324922835702323c9c800830106b2132492283010d1e2eec7de83238d1e0a4c191923c86b30c7c1af41198d1e046472d92470dc21acc796826f11de38321abd2d506021a3c26481ff00f6491c796922f17760fcc4778f3d19b61cf412943499026421c6e28e090436367a19bc2eb24f10c7669984ee85db126c1ff425f8a16144c65f425b8da204420f9c54b199107564d081b11275070e7e58fed08f106463168b011bfd030e2d180c2831718547924189806e3bb20c1c29b0c723ee469185630f4505fe3d781a710a505f6321855281a34b2c0ea40cd9cb611148a740c38c52184c32a873f1a9a14e41ca920b0c2235447148446815f189c32540ab8fe2261c50980e515a10266438920f102500d60039055000e03cc2a785ff0aaa471c94d80330c2a026417f866b006a416c206828b08d233fc6fb85a11a9d026600380f30aaa00cc30a809905f6476401a877f01da34d204cd1c70aaa001c07983811a9e16842cc90fd17322c8c7438ad4812f1d948a840819112003c27c40358cd6103412b40338c0a001c0198cad0a9e15341c78035202210246388c870bca324202acc3104a500d632a86050bfa194c648803507d23dbc20083ff204a321c21d83c30b0e059464a40359fb201aa019c65b0caa195c003805504ee00cc0fc823d0a96090c93c890f082a105c85783e91ede110c8128cd918f6108c6388c55192a10ac01a90cd015500ce32b805504ee001c09b84610cba19543028553071e0e342118c6518d20134040825718aa030c01984011aae1dcc6438c9503160332040c65704ee31a402680650caa368403a8409048201ac6418c8718e2106c059825d0bba3254040880318fe32341b584250316434a02ac6050cba195402a82550aa6093c6d080c280ab197432d86550c0a17f4003854b248a015404b8253082a105c6608f6f085e02fc64a8c7f014a01442118c6d04e631a42c88c770ac20b6480440978a9619543298007012e02647ab8f2f00d631ec2118c6d190632347f88369084a31a438587508133025c03a80072022196c2a59245081e026406886551ede33641f4842318da31c464390251fe631a464a841d03ba10ec6e08c7705b206242254099800e02ba04bc09b000e404402a8075012e026432a865b0a96103c7b783e9015e034466c8c71084631b463b8c870df2409463482d9083a48a2068cd07192902be80886e28133195432d854b081e3dbc808813708c2026464a8ff1218e02bc6788cf7198e2f6c6778cd50ac202c46b440af9fee325204dce3518c1026632a82812175025e8088f5700d6108c6368c7118c2320c81c817f015e32547f88427252e31a202ac65b0a964914003813708c2195404f808d014205f402a80291d0a49dc1ff9011034a34040cb840f207231ec6388c6118ba32346418c951c32431c12f80af009610b486940558cb6152c92281f9000e197468580552022025c04d8099063a0d7a04dc17d0142023404f86050c0e3d5c1bf806b190631b46388c6113e2069468090390d7a02bc64a822b0ea631a204cc54b2022025c050808d013e196c922813708c2195c20783e906ea026404d80d11a02108c6368c7118ee32346438c61066e2c62068d011013605f409b8461204a108c6368c71191a317421486f904b640aa04dc6550ca613ba04cc09f0cb6194c32b84fb0a62068c94f902518e231dc62390e1190e318437c841d0306426a04bc365026e118432a8197033206540358ced06ea3b7404b81d109f631c463b8c8d188e438464384291fe6064484d40978332065c03583e919da070c812842318da31c463b8c8d21c2321c7f982d90d32435a02ac09f0a96197432d800704a6105420b8cc107d2325462a902518f6108c636804f085600d413391c118c23cdc63a40078c2a0c0c03d8097000e22ec78280d100aa44fc795883124ca4a0c7ed809f01422e8c11d928880ab001c45d83031e0a0344031809700f6015408c914f03f607e4685893720f24374681908d1f89015602a8659000e22ec1818f0501a2018c03d86150132342c1c690dd248e0df41768d5321d9026600388bb06063c140688063012e396c04d88bf1ac6154c1c6802d045e026204dce5b04de0c0c0038f0500aa196404b8615025646344fb40558cb2001c45d83031e0a034403186150c0217fc41a8055115e154c31d838f071a35ec2d94099a0f23f1202ac055000e22ec1818f0501a2018c03d8d0b071a437492380991aa63f1204cc00711760c0c78280d100c6342c656863b00f643740fc80550bfe20d43018601012e1854116812325a64b7434b8ecf0b6501562ff88350c06001c45d83031e0a0344031809700f604648a781f91a1641e449b90dd1a064ae47e2400780f613241818615000e015401580290032437449b85290cae0d6202ac00700f60c0c30a805508a614a4824927680ab01ec71e8007101e132436e8099086e10ec1f980a324261b8430a83030f9a025c02a81f30a96152485f914f186236cc79285cf0136149c16a8d7b1eda059495541f3812e36da02ac07b1c7a001c40784c90dba02641f983031a163d7c90b811900aa05e204cc1c70382) (ReplayFast.packedGroup 6 0x3a8472f810b12b51cae395873d914616b464747378d1a13a47868eaa8e57194c200471d851225f2385cd371a791c062b78cd1205d1b8e1448a7e8cf709d45aa45d5a59640622cac595126625440d889588b2b277c53c89d683ab07544bb44ff9ada1f120b2c4ff02ca30ac08a8da50baa3e2227fc1650cf6174c625890b17063b9c55641658cf605941de84ff0b2a16e411887b50ee2468c01c89a68b2b35342ca874d0f6a1dc48d189ca8b2b3534485927f170d13fe33d81651a9a0ef42e98c4f0b7200e46a685d3189e08c43da8771234626a20b2c5d309a20594224867309fe1de43878595000a4af481f81f710c6301a2cac70f000a4af460541658b2a0c242e984d10c4219b437187af0ce22d645e0910902c91b8e33d85950612174c387876b1046001495e8b51172e2e747738a828b2b41043da877123461654224898a8cf719ec48586e28cf719ec380870b0e3a2f9c2d391488e3b1c7480d8b5e8e3b1edc39a892116bd1c065dc84d1089213fc3bc870f23d22b6a371c67b02761c045b186e30c4e168c27d869321691c0633d870b0e0249fc4858b608e0319ec395871d20821ed43b887008e3b0c2493f8b5a8cf7174c33d871d0e16313c5e5872b89a2188439587790f5e3c42395c75b23be3de238ec5d309a213ec5ca84ff0ef21c3c57092bd179519ee5f585d389a2174c33d470b877a16e411887b50ee200e4380d1a3131d1b8e3718701172208c43d7870f159e4af45c747018dc61344224867309fe1de43878add257a2f1a371ca1d0ce62842361c6271fe9194624686910b52192c61786508d7b0b4c63a46b3865e41aa34cc4c7218919fe24692028ce71124935431d88820c72029c0531b2919760db90228b8b17e42e2434f8caa0d3a2c8c5ff0b21072e34a81ca8c734174654461781b23ac22a0c5411e890ba60ce82e88beb17d409b865d0cb619647ed9083049241d40ce865520e2080c123928e8c07185489b43ed8c420fb2300c0211ad517f692291828b8f18b47c745c58c0e2b322c8c5f711b515e688090668ac70ad47ee4561808e1caa0e5c08d0395157e075846f022a267c38e894c8abb12343d4455981ca461a2a8c5a30aa1097e2d1825e806719640194527849604ca289c63317fd138e169923e89c31a2c312914c83131c1c0c444558c2a3d92221c2f9063218ac71c82a107f3446c7a443698c82393a1acd0bf19e50886110903e85bb11b468e428f9b7219246e141ab8fea2ffa06cc45520aa0a3c06c83f906d2388c16e8737092a35341ba836901b20b540d542dd8a26138c346828f0b3e18e43cc870f08aa382c1fc82dd196e16ec6ad85c5109637341ac8fa5097e157c42284430caa12cc7a5877521ce2ab427082510ada15e40fb87bb05622bca289c3f908aa0da41478d5b0b8a138c34686b51c16144c39b8113033a259495781a70a4e43bc52a8a7114d221ac54a4527a1de0fe427185130d1a0a3c6ad85c51c161ad439b819d0b7611541b48949014a0d6442284430caa13842b685811079144e1b4828f1c46144c293849503570fe423b828f1c16115c91392af212a06aa293c3691569144e1b480d905a90fe61fc845586d20a3c6ad85c51c46382c57385130c1e139422a4513851e382c5738e2322ee144c1478ae70886356c2e284e30d1a1ad42dd862b1c1619543e092c3033a199c7314513851e388c271836915ce356c2e28e0b0d1a1ad425f84b9033a115622a849488870a3c6ad85c51c1632dc22184550a2506ae89681aa8a270da414784951c45110e1478ae701e50da632a828f0c56356c2dd84e30d1a184c711848d1c16171465b80a506b21ad4289875910960da442283f901863e9438085271f76337c87984428a4f0a3c705862b0b76144c1b484e30d1a0fe47d2861301b219541828f208a270a3c71185130b46356c2b88649196e195470584bf0b8a4abc4b285bb09c602941ac9237096a3f0465489168a270a3c271868d1ab6171465b8e0b255e25943d98e23091a12fc30986b50c56195438382b305723ea42c64359817602fc957428f8c5a144c957828f086a0d642e5828e8a2742b4271862d1c1612fc2898369087612e40aa84bf09c612d42fc868d1b01146e4b08a6901d22a5223fc79d08fd144e271868d1f4a2b7a27cca0313cd137e31682fb0f2911f6383868b056a0ae415e906a848b189419482a108d2172412282d088d345fc19482a10ba2036c0c840af8b4602ba225d2b10546498a1e4ccb7205e172485684e7065e0ca4379425f8c4a098438386130ca614e41e4825f0dae112c2a8906d1eee0ad4171444b9fda3f2c23c82bf2389111e29c91c70856423a12fc3c90a72358431282610e0e1a343258cb70c26194c42e873f20da0ae415f8dff0aba428c4b9825f22ad1116312868d1f4a0ca41508d2520d6139c00689250d9e023c13d84248887005c86044378046004c72281fc885f02ac44883a512cd10b63c1842ba40a153a214c2a11db1091e12380332085109e18b8826884b3ecc8b6438d878a350a142c4b30de901e630a84c11f3e409c5138315025e04b41168079027e0e34142407980320e5403c88352502460c29c85b28847001c15085c6864734241914421800a10768f589c68837167c31c437f8b3e0dfa200c4c51aed0fce1948f4886ff40d431a87a30e6a19ca1bace270522)) (q (ReplayFast.packedGroup 6 0x17c40c88111ffe1dbc39082e1100a04e634581cc826f016c02f81390dca3e5438c83ef125601743458625025e184c0ad813710be0b8444382fb0902051c8d991b11f4a171c32082bf0eb104e6097815b00b601640a581391032217c81088d48297056c252805b00b220240a6884e8273056c02d80590272052c3ca81ad0fbd04e63ff88110f6a1f0a02ec12f02b6016c02f805900ba242441288e71ffe1dbc376867080bb04e402e834f025e2ffc47e805b00be01647ff876f0dda1db202ec12f00ba0b7e02d805f1202129c47a405d92361dbc390892b0d22056c09b84a500b6017445890a9111e0bec8ec88ca8273056c40f84a5025e016c02f80590272242445a81b11daa11cc47d4139825e016c02f8139202e1b947ca84a3120104e609784a500b6017c02c884f114e128c3b786ed029904be0028139025e129445a879305be246480b86e911ce1d740758fb511f50b7e16f813911320bec495815b026e1182097c2df1256184c0ad813701b21894345871f168a0bec8d991b106520a847d2812f095e0da41168759032215ec768471f8f260b7c252871f10f2220480b80eb0dd21d743c2471f92561a2c309871e8f270b7c09c892b0c26056c41288050d161c7e17d8f43095746cc2558fa485bf0b7c1a7c15b103d0b7e16f805b00b20d3c06c80050f262ffa1a7c13900b60164473834f0e3e1bac338d02110e90d3e09c834e85bf04e4338892b00b6017480b86e50e320b8416f830710ea405c37687811bfe132c956467182b6129402d80590ce220223c9d01d05c119c642782e10e3e1bac0a6d021113d04e6252813902b6016c02c805d103e223c45890a90e3e1bac0a68004827304e44654461897e35da19bc4a5116104e625288b1125613040ad813705f635dc19b8461103e24440d890170dca1bb43758f170f021ccc33881390a09118630f89231256015c061891a866f1304495815b026e0bec6bb891109a223d20adc92b094a0cdc0ad41618cae1844178837d01be11e20afc0e917fd056e0ad84610195056e0af815b08c2016c02e8161108e42a438d872f1dde20ec0db87c882c31184415415f88c220ba0adc4610c4a1a2c0ad820700b601746b8415b8d161894230820702c2057c230820b23e61a2c309805900ba37fc0ce8e2d057638547328d8102b6055468c8e2102161f220b0c4610d16189402d805f00ba05841038e8a82c311843c9815f8d16194c309815f02c219aa3c9c68b0c4a017c02c805d040e38ba230c8cb000e246a1a7c2e110e90cde3e285cf00be016402e86570caa118419b8c97069e326219bc4611fb6195432b807b20761e4c19b823b00d6028c1fd479388c23f4402f805d195633943c98aed19d11f16348805f00b201743e28461207a325c672903b1eae2bb48aa47c5a4aa0bf441988290f9203a43dd882a894b129449587c50602017c02e92550cae19542308c6d19060d3e6d9834e8f8b129449587c5000a04dc3e687d50fa11f3602d80590ff21f243e68836826f04dc23047d5898a38723e8c05b00b220343ed88c30f9b3e6c81047c5925621643ef881101ca1eec3e2479580b601643b6d021000912963ca84a50eda1fcc25287950eda240c43788e30f6b03a4829476d8f6a1db442c87b30ede1c8417087c5948a22023e0c4911f591db6002805f00b63ffc3b787210eda1d7482986930c26478c07582e10fa21f0c89f87da8f6b1ed447547bba1420b823dac7e710be23548ca8a45110d1ece02d805f1ffe3c3c46944a58f2a245447e88ed08e6016c02f84a5000a1dbc39082e1148a2d123cac92b148a1e544158ee710f91e56349861311ba2124002805b00b20b8438f86eb20421e523d6c57124c51e564068ee70ff11e167da88848f0706dc858477f800a411c4ba416982d200123bacefd049d1dce84b82568ecb30ec4e3800b149900b601688b91b390b161628ceb1b091d668ae83290d0d1d561018ef681df00b48f280ee8ea72a4c899895e8ea32dfc065474d98962fbc0038ab48e5706fc6cb46ab9946329433545bd83c62d2a09eca4b09a204f20d7caa512b606bc4f0443d887a3342227c6130ca61894964443d887a33742d38784883f03cc8318fed049600cc7954391811e42720f7c00503de25d21c4cf6d1f9a44e21b5cfed20c50ba61259062807316e4339803884bb307459c830916d5073631682fb23660ca48d88fa5033e3da43434169a08e2d1209ec4cd148502ce0ba86b70cc614d2025c62d098a115c1de868d01b213ec329873702d217ec3068011027a1a2434285bd0a620ba467582b30502228c2d68e911d9639d476f8ee9249e02cc025841f1b46113c12e87ad0ea904f622b84c5027a03640e6840f02d2115c1c48391098a1b7446641cd902a0dbc1ef413d89ce14540b4848d0d1a131422b85fb0e6e194c3068011114616b40e682b3027a0dac2aec0951da107360e68e5e86d717ec16a82b51eca07fc1918812839b1d3493d89ee827b17ec34680d909f6194c04780a7249e3b442e586ab05d20b9c49882b31cea397c76f8da31d223a847768187021604f4760836a82d3115c3958751121a16f40e680d902d20fc20e6c7510aba1cac486834d098a115c2de873701b2073405a83f08ea3131422b872b0cce1cdc3298f8b0d1a0364329906b0d660c7c92792388e571cac241474d9cea) (ReplayFast.packedGroup 6 0xa84308816122e61ce421480df2112355420a451394ae18cc606447b800e0a8432b86150c2211ac20d87a30e6a1e643ad859f0aa6180c1c080df22ea0c1c0e6848f08f63032247c7ab09a62fec319904b140d073623d86751445035e0fc80d6827b18c4247800705420bec20d859f039a04f430e85130cea288c51891f9245919d63198bf28a27144c519461d946e404c5fa413d89de195c00386c10b3e187461b813d1116399a09ec4cd0279187627780070b3e1874268813d8a2604f230ec61d08361e5c78b8675237a0c1c2db8eae839b001c17d86570c2a0a843088329236607340b080df0dea19841718b11081d1ba61d684871ba10cf6387904701c6132438d830125a24a840e484070e0a0cf22cdc005239a166c00386e908361e64387903f0a7207dc2a983810eb62a4c7bc8a9a8dd3166c8e6800714dd166e8e680050dd2237c377859b16661bb454986fb898a00cc1d146ed8dda106c5b387990e1e1e8c39a871b0f1630322cdc6ef0bde106c37487a30e6a2ffc37d8b1f165e11243fb861d0ba63df458a859b16691bee002841b0f321ba438786ef208e03944d346ef94561ba629c86e503ee154c1ca83810bde4584002841b0f321d6c2cf86330dd11bb606c85bb21aa32dc6b08dcd060a259456046e98a72185423d8f7908d6456c40b86551af51b96002841b0f321c3c81f886905610c56150831505f20fe22f7c5a50a7215341c08005029a106c3cc870f03ee0aac2f78d4d233d190641a91cc816302c402b41bb83761902366d26717451b0630a8ba08d3f0af46e8405780ae1bba338c0570d99190602b86c085eb015c34f42c5963a2d120a9c5390b4a15345248641000216946a685390c2a18bc1c0838b0726233463a90e70ce215040a9929d205a16dc10880db01be421492982c522920984383864d0cc2198c7f686e505ea47b412181d10f611b969338333249638fc6c2900b0e750b161c5864100020e4c466862f0c2a14e42d286710a82167c63a929d205a42149298dd107aa273c6e782c50bca36e2338c3cf1ba119062d28dd48bb318bc29c85d88bb70a2454045d98542195c30a8e0e8baf18bc84082911b7215c42eb8dd685b33a3c75d82d91d85171e317929d209a161a2d6c8d70425020627380808a4f00cc7b04507833a067c6ff44a78c920eb211dc9f723f608ea252cdeb0c9237ba251c2d3063e0a8a239c00518262fec4dc9195167d112e57f8c1516822ff48ca89ce809703cc025434f97ee404c51d412795420d3c0938433800a473400383ed947e404c5fd41838d1a1854329814d239a18342ff853b01fe484437d4127986e2a841a783ed000a2ee40c18126883b023c04886f2830710745eb8b3d16e22fdc60887bd030628ea20ec8ff0d1a0bec5eb848308ae17ec2f98bf71f26304445b8a3b24f6497442081c71c6d049e5dc83ed000a2dc45eb8c11083a0bec47f8f150f421e8c3b8873508660ca48d882a10ffa1d4411681268867308c51d81b11225107659e8bf7202628ec5eb81838b3e060a1f6c005083a0fb4002844b086627ec0038b28889700141f68bad089607dc81f87170f46106a225c68f0c2a0bfc524814d0c1617fc8ae824f05160c7c7684433a0262cc2213c527204d0fb6097868f03990d3e61b82451869049e919812725b90cde30a812f01961ca2122c005066e0fb45fd89b90d1618948b284270aae09146089195167a138454f42458d1618948b2867f0b5211f4122834f1689109e211867f1849108e614913d18450fb619b83ef066e25ec1f6848d1f5a19fc5b843ed87da0fbc5b443ed97f60fb41f7c31f22920b4c2d382a287db46543458b17039a29da1a7c68b0c4a45948ca8c0e866f1a2c5698625066e2e5c4c4916517522ee412f833715a62e5c4c4868b0c4a45945d48ba5232a111459042a38d16189434482a3250a3a2219bcbb90d162d4c884831f05ca0b4c2254317851229da170c28f1b7d06f622491bb037a1cca156c0e905590b7e2cf8948839f03a41f6417f82fe3b84766417f8bb2176a0b5c5ad115216ca0adc4c10cd5053645491cc82971a3c19091590149051e0db8bfe828b474c3e382f91ab9048e2199196815b0c0418b8123084e05d40bb816b220a02b2097ccb705ca0c7c8938f9d0c5a1a5417c8a2705423e4c00781cb200901e60e484c70d2a22742838e2a80bb01ec950405b82fe392a02cc1cf10390136026821e80af017402b891b125e415c3cc80591195015e09787990e3601e448d8615025e1e64373805710860bec02d86bf1222405c40f8007119504e62b2827704761e1c013928305a104de7e583fe80bf0ad488d405780ba015c20d405b8ed6016c48084c11195016e02d805f07dd016646e805f00b61dac7ff89010e361b9c02c800500f24084211881e80af015c45840798272001202bc0050f32246c30a876b0e360b8409b814505f2210c02b89111ff60b7a02bc66d0ed60174318805700b6017c25188cb00f224020a2c71b02730b8444741379e72223c30a805705f20a845139027062a24bc34782e50c5a449c7c989250a72210c79e8368825f106c02ec33700ba20a41a7805d00b601643e481ad01ca05143758733234d01760028147026e24ac02e812f094a04e40a580eb1e8e1eec443414b91aa2ffc44f87b30ed2405a0a3c05d026e24ac097815b00b6))) (q (q (ReplayFast.packedGroup 6 0x72c2ab84a284d71a2c31284e3063e1572132c657061d081e0038bb880b716e430f805a840b490c6b987b680b70c2402d924283972f04543800517722e4c20d87990eb6001c50c89051735071637d869510621a6478082970a4d06ce1818282826f353c8198d44825f06cc09b812f0307404c002413788361e8c39a813700162d9c09787f717fd04be0b58005145605ac2cf89e502d618b420d87970f32060c09782fb1cda158c1f9412f8e1e34bc0e281f7025e14dc4348a530b3628d20e2d03f10d106ce0b58a4d000a404c005841b0f461cd409b8bff0fee2d9a0c1c13d084105ae0c18421000e473209bc62d0ca603643468137098e060c18190c5036632dc0e281cb040a17ec0b5841d040e0cbc05284e70d0a10ec96d8be8840f0c0c2638cb70ca61a34862862d0d0e040c768906b04f632047a98108840b060c32981370d1a3cac26381f1a18a2fa20e5ccb70d1a036456b85bb02d61bca0e2c1370306167c32984c70d1a43145dc818302d604dc0c183030366036465b841d1b9a0ef43298137098e1a340c190c50c6216ac24a8e028367131c89d41838ea6001209bc421026e1a3400581b30ca647348ec83051f4a132c09e841b0f2e1d8c2cf81c50396296c53291b514bd04de346862d001606cc32991cd23b20c14194810301b2060c09b80fe839718cc4f189dd236a27620e2c1b31525050e0a18df1127106ce005859f0c62108406b919d0366476a0dfc4951dc906ce06c90a5030506be262922108ae1b720b5c00b0c62137a0b4c2a123dd05061cb80cd894e0612025c4a3224e012c8a4857105c9012e169831f058e495c84c400b819a002c02582ff0d1e18b418f82e501ae052c76840cd8016012c06684550a1e449a097c631239a05ac2a740cd80160334347813d235d046655081511525012e0058a8b025e012c0d9854e809705a4066800b15164b54097862d0d1e04641038d830b3e18c429c8f9d063e0b940258ed11902060c04a808f0b6649bc24a814082d3002c54592d501e504be0fb811900162a2c96a86e482330cdc00541038d121104343400f860247dc44e400b80160c04066868f0c5a3e7418f912705ca003c40081c91e0204bc65b814b19b605a48e6400f80160c0408181190206002c89381af037e0b940e2800f1942453c8e641af8206002c1729127063e3e74180868f2256052c4fa819f1e124732081c41b0f421dc489384cb00160b9418f8f9d0c5a0c04066868f239a032c2648aa52276040c6cb814b02d3132418090070646208403990731d69040e0d385028017002c081804b819a472a005c1030016012c8e64103863e1a3c08186b509d2132c2cf8764820718ac3478687155a0bfc08c8f290c561a3c34385c30d6a03340e584f080170b9400591cc80b310d411c400b82d2002c318810300b20bfc44981af06a233f424185b0835f01640b482ff1c8a06bc37b8435017a349c34d88f8835f05a40058893177218c48938c330a2a125a0b4c00b00b20bfc347814b1f3a172a0a5c27523cd0166449859f224e052c0b481f100b23f840d78ea883e3052c449863103e200645858bb883e32ee44498f9d00160ed4318814b17c505a60a580cd012648ea0a5c00b1126052c0118013040a44648af414b80160b947ce8c81001632dc1728893177247340ff834b07122594094c27f1025002e556800b0b760c8417f831f196e072c05281198046004c3aa400b8c56224c06686310d1e0cd418f912705ca132c08c814b1b0604a446c8e4103e2002a094c68f019a224c0a58119224e0c7c19083350251052e893862b088635fc213826a8253132c31586311b064344005c4970b3e3bc473e8e9524c23afc0648b4512ea0994005908a8233449c7ce8f67019b033406c8631023247342608f65092603cc82a8ca6823305a455640cd86020bcc89384ed09d60abc347811919b604a40e280a5223a03348e641298d1e128208cc68f023204a418f86c4825304640b481ff06020bcc89384ed09d618c434780a50296447413f8ea482330c041798d1506020bcc8e68119098618b419180b71f0a05ec094925885e7130c89d42af86320bcc29182f901b218c434786530c5a0d6c343859f144e0a847e983f307f208bc3d683570b010a66318818f827a16ca0b4c6150d1e212406c8631092603cc0c781f701b2185434786530b1e126433490550b3e106c31684ab224e39a43cc84cb0952151c387861102d21dfc14c800b055e27aa24cc45511e2167c22a818f03ee12622c7c18f03ee18542608f650b3e23c424cc58f14ba238452f418f81b218c42cf91cd25aa03cc0c7838f0932175c82a8e688baf063c2a291cd036718c409e816a831f18548e684c10d1e18c432980d9248a154c2ff853d0a72175c18f86870366498c0c791348baf0364249459b8c461a92289cbff08da1fa46969046891f18b419890ab0d1111ee30a8ead1ba215147bb82b305c511ae80781de862b16a4130430f85fa35da0ddc1bb061d073619891710321058632991b6827b473406b85ef0dae18bc2cd813d0c620b542eb85d8827b0c5484040d78c5e14e4320859b043a185415080d71aa20bec32b861108d617bc002841b0f461cd43cc875b0b3e4734003813d25a2120c262847b0a2605841838327064a123c37a8965039a3dac1c0908903ad058610e82fb0cae) (ReplayFast.packedGroup 6 0x30d400581df8df647320e5c1cb15f1002e0058c248397046c1a78c34801702ac005415b8ba62cda055c11b07da30d2005c11b186a002c0558c3682470ab43bc411b823603cc002914905a63eb4248804b0b5213bc4db81010912397208dc2d3023626dc4c886fb12ad046e0798ef91a7d040607280e9144902b60758bfc8157174c578402f97fe1fa4002401b887e3312009c02f024602b405580130c2a199c309801b03fe094c08d8c8518ce31ac0808c8f0b6a0ef42ab81df0dfa1d0c2ee8c930ade056a017c01318de02ac0e5908903ca3d6c023802f024602b46428c6718a631e408085dd1e82323c64983670ade31f20e5c0ad0035056e63e83ab16ee22b200dc11b0036318a091c6150c261cf2056c6150c261cf408d80ad0156323c64285710bba324a08dc01318dd02b600980ad0156177c67a40ad8156179464240ab991202b430a8613023602ac009866707a2056c09181cb086a09fc1038257049e02e481b85f30bf6199c32f8689065609da103c3d102b6072c13f84350b9a1854309812f155d072e1e880ad0b2618542fb85f30c26072a091c3d1015a164c30a85f70be6184c09181cb8b0e228a091c3d102b602b400080ab002618542fd86670cbe184c3ab827f103a0d7c1ba8257049e02e40f581230469056e05685930c2a17dc2f9861304d502b60ad86150c2616d464740ab815a02aa080c013043231ba055cc730396040410385930c2a17dc2f980ab18ad081e0008593002618542fb85f30cbe184c45182df221e163421a82b904220b54362872b014902ae507858d0c2a02aa080c10107a232220e5c10102b7323c1ed8c88820300cc51681010c2a10c4083cca9076502b602380130c2a199c0ff8ca91eb60e742048772802702b400986150c26046c6474101991e31f41e08c78815b28b4009c0ad0026019401180611c764462061c0bb1e2502b605680c3020218543098c4a8203184c63982d5239a041c002841b0f321d6c09785930c2a04047218ab101d21f848348a9f2456056a083c6150c26273c4ad91cd0203480464440c381e618543098c5708422522056c2750be617ec061809f014241e40568351068e223416540ad8186323c63986150c26301458390790cca197c1a18101020e03cc05682070c26273c07485f912de322424984e50895041e30a8613180a273c58380e9193e1f2c64d41018c26185460289cf160e03a433285f30cce17e415e819b0346041c7a49207096e2d2407981cb193a045422540c38c260a3430a8aaf0202029414a83191f3a030c332865f0c260ec488784350b0a0f9218cc613139e199430a85f30bf6199c32f8351068e33f45838c0501d21aac84982ca8203184c138828b05aa0402146c6130c2a22841468aaf04eb167c647426b8b1a228a103c6150c262d220e5c6150c26293a061c8a30185056e30a8a6c820317cc2fd909e8187184c01b87131a2d02ae30988a28117418c04540338396030c309810102b609ac103898b174a00cc05590470e2a1d7c13a8b99228a285a13ac10104ea072a103c1cb0202291410380ab13162e941358033164627e458f91450ec20c748eb415b8d7a3e0a080c98b174a0404191815b04d60c6418e87f48633030c0e58a1304ca2c7a080c15b066e0c64135831d02010cde135815b13160c7481f87150ebe2e948bc8b5086472d64135815b131603940d6831d23560ac218ec1cb03ee218c5dc4265898e099218cc1cb0186262c135803306320c745cc8bbf01d203642228bab12de2c8a18ec0c303961a449288bb88633072c16980c3131609ac348803306322d5c5df8653177211145918ec7142e131c8628a8486332e945dc81cb0186262c13588630e7e07dc1c0830f173e03a4236847e84d7072c061803315aa09ac56c8bb9061f036412f426b84d62b0c0e5803315aa09d68848bb884d7030c13584c5172509ae1448ba515a2262c13589e9228a459c3eb426b8396030c5d282651572122c2698ad30caa11841818a5a845313442ce40c39772030c01981cb04522ec456a8b991756262c8f180e90eb625bc3bc8b23150a13845228bbf0f062d5a114c1cb0622030c248822909de3802061c1cb01862ee4345826b092202ba135c0c31772072c3458275106200cc5d88ad5173209ac2708a1716ae2c8c07581b1051232ca13ac0c30922072c5dc868b006602bc54240c3863209d418781cb0986156c5dc873f10c6168c29c80c3085909d618781cb04ea19543098319060636043228bb90396184c39f8539000e10ac85390a319860afc94e4319839609d44c582d301e6074405588651a690c3e0e5827513160b4c0198bb115aa2e645ab82f3836e0b9615691a884eb072c5dc815b0e7e218c2d1853924a2011c330855b018645a48538f7721461fec661831d0af1056e5de80339726072c5dc82e5000a081c50c8a8705fe1a4c13a861300661bec0ad8bb3175a2e6c26780eb1de63332172c20704ea2a1c0e5800514322d641028b250cae0bec5c9840117661f943fb83070e5e45d437381130ab2262a103ca87040e2e4a13ac27517850abe3eb82ad0e5d0a5e32b87cf019509d613a8b590396155c5c982970e5e2a1c270927113160a243eb89e913f20a6c5d2906114250a5e5438b930396155c2708005039649c43878a19164a4af45cd42838ca64b2c3f780d084eb)) (q (ReplayFast.packedGroup 6 0x18943298691256e0eb40668041072e110c9524129803e147424684c50d2216ec4318397087d01c66a7838d1a91007e1e48a0b0c4a194c3488071086601d48bb8737003e14c427380a5088e04a488e44478c9237347e482a28867282c1e48071091a189434881850e6e10cc29884e7087e01041cb916910c64a9494284438c92245a21fc033019a448c56b8033019a448c3298625068e10fc3bd86490aee245a21fc5cb0ade23644094433809625c20c2c48d0a2202e4959846280e3123431286530d221a640389271072e0614288852508c61d3c2dd8f50830b123431286911b9a00cc2d792b703090f2621f8a0b1cfe13a4273844308660f22222c2fb0901110e42580a5017221b221fca0b087d0ef61de8dbb085e34f221fce7f09d2139c3488fad086202e4052911d086709fc89a4431a1e214d2215c52d205d058629c85a30e7e10ac7b84013802605820b4c01302d108ee009823a885b004c801441f8026107a213c0130ee90da600983688693004c1a444238026111a15fc013057d107600992ce8837004c943440980264212200c01324610fe600990f287db004c7c843e580263e2a1d8c0131a810eb6009924e8757004c424437d80263fea1bcc01322b90dd6009919085c7004c171437380260df21b3c0131b5d0d7e00985728583004c160435b80261ca2008c01300210d5e0098f64869f004c58d41b9802606e21a5c0131a210d1e00989a4866f004c7cf432b802615f2191c0131aa90c7600985808633004c2b64317802635ea18ac0130d7d0c460098f2a85df004c66f42df802611c2146c0131a1909d6009907484d7004c929425b8026484212cc0132411094e009913e848b004c7a1401f8026007a11ac013090d08760098f6283db004c0f642078026444a102c01306f1075e0098cbe8397004c1b941bd80263d720d1c0130a2d061e0098528829f004c335414980261842093c7792346295208fc2b50465040600984870dd2152c78140c98bd63c62056c4c10015015e22680568153004c7c1405d8026131c0e4869505fe046c02e8f2b00f63c247fd88551fb6080c65a4069875a00ca005c00b00d2032405486bd06021a4c056818b148a0b4c7f38101023e00cc4628bd507ea30dc3398bce823f002c03480a90d7a45243498301015a062c2d18bd88203007412c8e2b0b9e3f52064c069015a49fc054c0a916e502b6054806916e230444db8bf715f246545228b3c815302a400240ab8b2e00ca054c33500d218a40548c2b062a00cc05583170522168417040ab815201a400585cf0cae11ca054c00b185602a4055800717aa30dc00580071322002c0038bfb246a2f3a055cc37153a255c5469235152d02a66158069066a09140548a9d062e06f44ab40a980d209141de800b062218a434592b7000e117c3bb865309220e2477d891d08f63ddc92c8dff24463a4c4c881a324f901a66158aa108662f740058c2d000e2a8a005c9b90016473451f80ad0202072c055800b019200cc0d68253071e106c76b879900d21b9c0a7400b8192002c054803301563a9c2d48a9e820b16a4753400b819200cc05580a90016194451d800b01560324019913d091a049c0828ac715f606b430f85b91036392c1838abd05f618a48a985630851041600580ab019200cc3288691024e13ec2118b71040a2cf408d8bd6815330b455180ab0192049c0058b75148206b45ee80331a9a313c40d830708ae0e3c0eb8aff01ca02a45a082a105f63dec39c82d505de4224120891681930874103800b12d208d45638aff15ca06b477f812f10c218dc61b87990f4221dc37386d5029204340c380c9020a047a11ac21d12d2002c11a838104b63bfc0978c3720ae4ad43cc875b220e2d9c59881ad025e30dc82b87a30e6a0cec18387990dce052408991751519096e10e820700162dd45fe822f835a08ba11ac21d12d2081c005823516ea2ff40d6815a846b08744b48eff040e3c640fb83bd0469094e8998bf6846b167c3198dd917ed087610389ed148204046978a24840f087411a8a3d0016081c1de80ab1462433c1d28edb0b2e129211ac21d040e02ac34880af147508be15686d101ca044210ec0f3015a03946a58207815a04040798d3f0b4219246a7415b855a096a056caf100162b1c4f681ad15ca02b43509144815b25a408840ab8156002c0568ac7140e2c5c5b380eb0f222da2056c207015602b44f68abd15e205940ad40ad8156081c05689fb043a28c41448872843b02ac10380ad040e049c14481bd127d02b6056815b824e112414481f4815b06c410e80ad02b62d02056c309015208bc50080ac845f167c61a421d83622cfc811829b06120814054871101d607dc608886317f1081e0058b6f01562d1451c80051d8e26d2055ca3f039630940558207186e30ac5508235060e30d400982a10e7208bc8b98d31043a0bec32b862908520b2c2b1886321ce1cfc06f89ba846b06c419d872d1e2e462a103c0130c5a0ca405582a10cae08d461385c91bfe081c54e42358156072c51f81b1186a004c3368127089218b419482a10cae002c2e48dff099614143c08735067e0c5c103c7fd0e7210a4270857b06d1072e0058b728157002c0558c2516e619b4093841b0f421dc42248509036228fa055cc25186e174c609400b8156002c530411b80264722005c1cb0236) (ReplayFast.packedGroup 6 0x7664098ed106860a420e1c0f1034610140798515091a168c2a280bb04a906e607881a3030a1234019873f19ae03320d1d02f0c4a07640c280f1091a00cc0dc80cd0c4a07640d182b901e219240e1848d0d221d3c0c2801b03d208cc1cb84c50a623cdc409423381e2068c31281d9063e0ae4324801b038607a4817860d0c1616dc32990e70131068e0e1874f205e036431286530e0e068c11d8545046508ee0e1860d01e2123470991410465070e078848d0c4a0764817831f0e9e006c06c86530466070c38385610522068c48b41c38c920acc0a482e30386153c8a0423381e212340c280330c4a076481780cd0373189432990f5237e1c1c1598204830b03c400d80d90c4a194c28881d9205e08ec0c28d8f1e9e06e4135814920c60acc161891683731894078851103b203640c28d8f1e9e006c817823b086a194c30681b90466159c18e81ff102508ce0788511205e10d486141b98c1a194c87390c2830b06e407885110e9e18940ec852504b618940788511205e10d40dc82330036076411d8525091a036434881851f4a05c42b286171eee097c4a98e2710fd097e39f90c284b7096c030917684b705c46c9806312c908ce40088f901724a820dcc01b01b223c40dc81f7046600143ce89548467189400d823301e214440ec902f04761c1c15d85251ada178443f41b9803603c4288902f086a1a440dc895b1532300c53191951f4a29b2119c0f100361924119423b863e186a119c8f11a7d06e643190c2834715c41d6418784fe3b420a0c291226903c600d8fad052232dc07886910f5219dc89a869f05720ad4215906a825303643128507140a185c74c813281e319dc00d81ff0a9603c4119810681e3006c3d48fad052218943298dbf01e2068c0c3925503b22d0c15d801e81e3006c7d682911f9636fc7f6912901b2189432986691cfe13a435d8109003e3d3c0dc401fa4fa4b3200dc6530d22007c00d80f100c20f240eb40f1803e03c411d824b028240bc2e481a501b2006c35d850d0212092c08081288477006c0a0902f0a1a139c2e480f10cee007c2a5823b08b649147e4423b8282006c817850d0ca61a44312869901b209146c186bb01e63fe450f41418036007c078867701b218943298691028208ec286825f015e19fc34c85470a9609146c1834f0066241c21a87a91f5a189432985cb011e118c20a825b0d820adc93e8ff9077a0a2449a425f8476006c28684e9028203c400f80d90d22092c084825f025304cc094425f860609d211dc14101e2006c21a8fad0c4a1a440ec852f0cd23cc411d845d1f9108ee07881410d2214bc00d86770f5218940ec8d0f003e08ec654824b1306194c2d782e71c3e0c62126cd75093a377a11dc0f10d22006c21a80af21850506078801b086a007c34885190a421d3c73f911f015e172a00dc14101e2007c33b8233195208ec00d902e84771a4421e42338d2202bc33f9122828303c4083801f008e03c433b854b0406036431286530839041e75683df006503c60788511205e10d40a0801f01e2149428e86530d22075c08080f301b2144431281071f4a360c7fc8a1a820f03c40d7917682030c0c94a40f1891a03c489185bb19721cfc00f848d01e2448c2dd810681e3007c32980d90c4a107424680330d2203c428f851503ae0764080834106063ae4066814302830c3c861410181e2194c00f86910a3e075c06c8625083a12340199043047503c600f86530d2203c4263830303ae4a52078c01f0ca61234019869101e2075c01f824d0492090c262850b201a02440a0862503b21234019801f0ca603340809125051a0ae411990c281e3007c32980d90c4a1074246803301e2033412f814281e3007c32980d90c4a1074246803301e208ee0668143872e011c8a084c508e903c6079801f091a00cc066854b0a921c1c6c481371122165c05d8d6d085e36443638e32817718943298cb70021007e06c801f0476024405f80b7017613144558314817703c4246801f047602dc05f80bb01220234141912319720ecc67088630052363c0a184c7124d050e246803301b204cc0388649028501c64f78070850703c42468033003e08ec05f80bb011a194c34880cd072e3ddc92c88630d32042412a9055026d09563248d3f1be210bc6e540f1803e08ec05b80bf0176024404680890cf61a4426d886d0cd2095407886c30cd20fca078c0f1224632e41c640f1806621b43488f1b1d5a3ddc0788a0502123fe493e89388477007c33d823b1f5a0a5211dc01f047619a42858ef7205e0a0c0508d2a850719a477b867b0c4a23e483c80a4847719ec1ab8294803f036431286530d22007c128919907520204817874f086610d411d853123a60a0a219ca0b003e46643128251075202045d381d91cf210cc44a8eab22ee118a040c0d909d20202215c6250ca617242b38571002239021d4c08f003e466412880d90c4a194c3488245047504a6079817324fa251a00fc129003e19a412784c7098a282c1e48cb7075210cc273902f0e4e10aa1d4c01f0cd2131412781290752023c1f9c0d90c4a445c32983f3047510ce052888924310f2631280b90a1a076481784351f910ea6348913d0b7602bc1cb83a9071b44f401985bb0cee18943298ead0ade15a42bb85c90b8a0b9c0a44129803e1314285851d0e9e04a4246803301b2)))) (q (q (q (ReplayFast.packedGroup 6 0x234048806d07fe134c01487a514ea026c49e810910fd01e6210808700f1012602684210116167c31a87990eb618c40248dd907020462045d1cd084218c404c808b009301342108a49029a021c024409b94fe1fb44af408b810e0134210809b05321694045409b810e0134210859f0c6206fc8748a8a810f013402b859f010e29bc0028fe920d1021e02684210cae0be49688a8a809b10840ef80570b3e18d43d18735009a2d9c51582890fae269a026c42100ae035c2cf8005009a18cc506404d800a44cc02b859f0c6a1e8c39a879f0d521c0c27d812f05120dfc8d3804d061a0c2c8098a53146a46943df85e709b202c202bd1cd013600cc09d8421000e021c263859f0c6a1e6427d863100ae0cdc53780051f6e0cf49484057801604ec2cf86350f461cd43cb8f170f321dac3ad80570dc62a4c53f833f2312069c53782fd06a5015e00580bb0cde135426b859f0c6a1e8c39a879f0d52186441f86e3000a2a4c53f85e7067e359c18580568177167c30c86e30d4e29fa04dc13b0842001c043800b025e03fc6a683e900da134c54d406d8b3e18d43cc876b00da127c65e40878136115c210838f1a9a03fc40a83e10842026c0438d4d0caa04bc05d808b83ee04bc01b859f0c6a1e6430c863105aa375c65e800501923edc8b19299011625d205dc38f1dae35342cf92d101520be45a780bb24be3bd2043c09b08420e3c22b812f1a9a00dc25f86550b3e154c02492d101520be434a80bb010e132c298834d1bad02ee2cf8005253241a44ea4049884214f409780370c620a4416a8917205216446eb804924ea34fc367918f197a00140748975259a0b6204dc4210c6202660c784210caa167c31881bf25a202a44058421025e167c318813d092a16cc01b8f0b253239a2045c4c302560bf47bf8cae80f304f48f0406b8756002a02ec6070801013e25a800a80771a34006400f801e0c0401d824f20b21c8c638403b801e0c0401d878900b900ee145800f003a01ec1208c6d0f1202646468c650caa194c630803b02b23f4462c8c5d021626b201dcc61191a076c32a800b0ca6195c62f84f3093a0fec76e8da121720ff48128419190e1be463d8c9506ca013c27e803b04ce045c5a2405d8cb6195c65a8fdb02ed003e63a8301001e01ac02e865b06020d4412485f502ed017632a8c7100ba46b41fd8c870876177464a405d8cb6195432b807b229e36cc045400f8cb6195432b8345001e0d0c15c82bb0136090c6388c6918da1a7480a822b0ca642dc20c8262803b131c34a81c9100201741d18455000e20c419b80cd00f207146308e35021e092400e8c710d3a0c6c05d410f898e01741d186050aa6001c066833710021a544188079038a0c045dd81c918ea0d0c127831b02724b040ba40cd8d2a01744188007098e11541d1879b019a29248e6914b0a4d033602e84c708aa0e8c0e4810104920332078cc51244a308202ec05d17d1033600e8f0103921a541808c611c6a31c434e814b01771a0c81b83ca813319548f891a0810703ac4a640778ee6095c03b824b126d020617d908d046d01c6262821c806315ac2ba8148804b0d647d685b480371234019801900360e0c1c28bd31336168407488cf20c20ab48ca829f053a1b4437f872f165a291417a8111021e2d94392818105120ce41898269043d006e00c899b004a0a6c07480190d46006c0d68b2d148a2d92012c02500322f32012c01922162b8a00dc01914420994596401981e2123401981850062033401280f10346123400d8cd100560064038870703fa204c89782b90b9101c607881a3091a334400c802b19ae009400d86490b4615dc1008916804b00c40d1818501e2123401980cd00e2009466840718cf6068c27484e7014a02dc01880f10a2a061424680330036033466b8cd1005600a400c8d8f025205c4040807103fa1542040c0f1034612340188185006603346688d8f19ae19242d181c28063006c0188081222a023c0414081810200c4078848d25823ddc0d18515025205c2041c0f1006212341cb91690732068c28a84e709d2061400d86250ca60294041829101820104146830f03fa4a1422181e6810703c4018848d01020e641fa408181e2068c24680311eee42649608397080a14540c2801b01b21a44040808f0176020c7e580988107020c82740bb811e020c1cb92c119c6030414880998c4a194c88483ad04aa0764383408181e2123401883990346139c27480a501e2068c018848d00363ddc06c84e90266189404084e7012a026405d8321094502ee2128304813303c40d1850b062900c60c2801b026e023c04c80bb00623d3405d81a301b20dba05dc0f1030a12340d1850b006602ec2074099813203c40c2848d006623a405dc6d90199026631280f1034604dc0478185091a451c273801b0ca61a4405481b9008202ec1cd8fef1f92373488e85b704fe3a243248098817704dc047869101e206148a381a309ce1894274801b0cf6194c7e4920b1b9a447415186b30b6e192405d810901b607a41a440e181c2358a0dcc1a3030a03641f84137830a451c0d184e709d20364052813700e60fc209bc1b9026e03c432480f3038727bc69f4137837203c407981a3030a12340198071080a27bc09b407181e601c20dcc1b903861c1c1ca801b01b21894329869108460eb40ec841d03f9) (ReplayFast.packedGroup 6 0x45242d48fad0c7a003c08e879b06ba01fc0b78d8503420f920b7c03725ae07540438eea80ff000c3cd812d25ae3eb4180869322920f6c1ec83d306ba334c0b7807f00061e6c96b8fad0b52098c6e984fd161d0a0e0ea8dd284eb000c522827484ab09546e9427580061a4c180835d18ea047493f819d000618a4035815901be0fb207cc0030d260c041ae8363099209a413a819d1a1212c407c427580060c04349835d06c609cc134921c80d7000c349806a84c7164c1ed826284d3000c349800f062100ce0c1803284cf01146c342638006373c3248dfc84bf05d46fe415f82be001212dc1751a9d095e023801284ab2ac42678aa4849f444422f41db8db20ecc0dc802903b506160c28de8835306a40c781a31bb906a66f381a91bdd09366488c7b031e321a0dac1b5192106e60dc824f049a07646bc424d831e0932127cdfb031e3792121c3b900d1079e0f38dca84770bec17e859482b703a40ad41cf8006164c2cc823b0e0e090c60f81cf161a08a456541cf8b32093c5b381cf1711093e14481b7234e1a0439784d1055a3022121c0030b2605d4383862702a61934331824316122b244b58af321b619741838e8d157d090e1218b6d05e62fc2121c24116ce073c5c24241836e469c39782ad180508ee2cc8175187e054c61d422d84d649620eac1d524b6270a0eac4d30459051e5b3814703a908ce001826504a6117a116c4cf135d050600181ff028108ae00181419f5a0502112c3bb020d0326064854b020d087e04f8fae843b188486f8fb48303037c0b540339ef2140401940ab805605aa019c181015600ca100c1c7124d04be305812f13a6428a081cf2302064b5a0f4cce310c60e5a0f3cdd50346373a07fcdc90352372a006c0030c520a8417d868b09c21ff48d883290d6a003407f85390af6092c11241df815a17f20edc193112d066601382a71eea07947aa889682cb06640b241d99be612746fd41c58c5a06fa0e1d0bd201906fe466814882fb01844a1402d825a04ac17e81bf0116002c033860b06f600b4685817c837f04ac096814c83774a647998dd6809341540dd801d009106ee18084c70d2a0b4c63a814e8373381c69c8d7c836b31fc0d18c8683671a2c6ff92151da2027c7914033878e00ca0d4c3bf0065068e1e18032831f0f140194185878200ca0c1c449006506061d2803282eb1684019416b893611e20b2c49b09e9056624d8fc4801712dc005414d8972002a0a5c4bb0015051625e800a824b0494005413f8966002a09ec4ad001504e6276800a826f12a40054133895e002a095c12b001504be23b800a825b130c00541298caa002a093c4c9036504662d3870080cb019c03241178d16113a068c01901a1045600c8e8280af194c02b408385fa020a087c3170761042e7e98e8c80cb019430040ff8cae0da207ec2a5081103c60758f9681b3448c248810681af03cc0e887b913de3932066c3dd100e00ca064c389006502ee1bc8426816300145a285131465020e154921e80e31c6c387903f1e3a0b6a01dcbb50065000e06c8003001601c4087803b0162020c05d80fd01921a5c26080cd048a0c2406b4083819202ec001800b097e03fc04180d7054203f4066830722ea1ce4096822d12ca3a7409f83951e0d03360858071021e00ec05881151f1a1d7400281191f320ac41c081f723861f940934083800a00ec0588071021e045c08581191ae61d847da80f08007036404180d7021602ec07e800508de03340018fa3022b01c408787312095000e06682fb05420c1c178811301e200ec05884d31a52000a041c083022e00ec0588071021e0c2405d84850009020e085803b016201c40878309022a020c00240498092146a093c049189d0466024907e822f012452a410f80922e2a085c049181503fe024892c81e3012461040d780922d32058c04918a101c602480d900e202c462040718092032403840b1809202ec37d8c4a80e329540388b4d007602c462840bb80922fba038c049000a195c05d800b01b200ec62890270226273c06b8a5501e231040388bee81e303943a040d78092273c813811305ae036400e8c41009202ec0058335007631444948c2101e232c47c481b5035216fc2e081ba81770124625804917de012406c8005000e02ec52a40cd8092001c83f40bb8092036417f837d188202ec8138113139e012409d803b18a215643738127184102ee02480d905fe00ec5a680c914aa0df405d403b8092032406b8b8b019a2d341ad804901fa035c5c58455019a2d3431682f900761a3c15084ab0289033602480cc81fb012462540d78092001406b8329054203648b981130192295401d8c410362302c87d86eb0e661fda06cc049156900ee02480d701922ad4194803b196e1a3406c82a10c5a194c8b9844508521bd418e8ed081af01245a680cd800a0324605907f0f223082064c0490e9902ee0248c51188202c60b28c2081370bac6d84099a326002a045d2410015021e6268c4480fb195c150814880f3385c593406d851229f2024c06d025e01245ff8c0d0ba62fca036c16b000a415469740578122195c3664049825e012455b91cd009210840978007181a060c52b404d874e00ca024c04d1516022c005804d0842021c14880570b3e18d43d18735025e131402480791a9a0e3c76b845701fa00fc3a3807d07d2)) (q (ReplayFast.packedGroup 6 0xae415a82d7190e01141f38083047506868288aa512b60684124423b990e0a7a007c00f0475073e00781ce828f003c0a341c3801e13e20d9c00f0385000e0d9800283d307a40014237801e08da22ecd1b0005036606c800281af003c06b4057801e015a00cc0190005115e33d8002820b0414001416182c2000a040c00f0101007e007801e80db003c0364431801e10c222ac00f2515006e00d800288a31ab4001426584ca000a14bc297000507360e68002812f003c04b444f8a0e000a170c2e100050a8e1518002889b003c7e1409b801e026a225c00f2241112600786ae888f003c48f443d887a000a08cc119000502be0578002888b003c2ea8002822f045c0014443801e1c7221fc6c300050976007825c831306240014053801e014a21dc00f0bb510e62708002851f0a3c001443788fa000a219c469000506460c8800281a3000c00780d0885f003c617442b801e4a32214c00f23fd109e0078d58884b003c95f4227801e089a211c00f217d10869388002883b003c5394419801e4b3220ad0c30005103e96580028813003c83c427d801e09f2202c00f258d1006942800287ff003c72443fd801e33e21fdd26d00050fd6928800287e7003c4b543f1801e21321f7cfdf00050fb6007882c87bf003c74043dd801e3cc21e9c00f0d950f2e0078db68793003c5d743c7801e280a076c00f01d90f160078eb8822b045400143c3801e492a1e0c5cf00050efe007907a877b003c4ce43bb801e27ca1d8c00f12d90eb600785ec8413003c10443ab801e1f4a1d4c86300050e9e00787dc874b003c3f143a390da000a130c26100050e8600792668737003c6d64399801e1b7a1cad25700050e360079248871349540014385a27a000a1c1d21500050dfe8f9800286fb480c001437b801e47b21bbc00f23c90dbe00791d486d340bc001436588a2000a1b1c00f20890d8639f800286bb35dc001435b9bfe000a1acc00f170d0d5e007906486a71c1c00143518cee000a1a7d13100050d360078d028693003c6734345801e19f21a1c00f1f610d062e48002860b003c182433d891a000a19cc64b00050cde3228002866b1a2c00143338d22000a190c63b00050c7e31380028637003c5bd4317801e2e0a18ac00f16250c4e0078b66861f003c5ae430d801e2b12185c00f16bd0c060078a0885ff003c4eb42f9801e0cca14ac00f0529074600781d085eb003c4be42f1801e24d2175c00f13010b9e0078b7c85c7003c4bf42db801e2e0216cc5a300050b5e2d380028523003c14842d58b52000a169c64900050b3e327800284d7003c52c4249801e29ea11ec00f1501086e00789508433003c53e4213801e2e12069c00f1719020e3238002807b000c0218dcf141e36646438dbd043637f431f85a7056e10b400185a7222e094401e8ccf1b1e16b2021c0030b52020c109804303c6321c6fe902d0c720354069826b21ce4432109c00f000637f46cc821b1b7a09c414882272536218c4794083800616a404182171b31020e001800f0b52020c14882128107321c00180f30b52020c109cdfd1b4e08646de40838606092411e8dcf05d2000c0079255217e41e416792bf252a418c617812d01aa034c0418f2321ce0b44861907a81df09c46678212808b000c0078271044e0a44107862904c2011482f81cb01de439c1258ee3196909ae135914305a60f820f6c1ed0b590b4e1dd80a3042509ae00181e3141e253c2a4838b05a6189c360826b060610dc44d42d38006078c02185ad0c5209aa15bc00f1c4d0aa600787b8854f04b414fc303029d0a7660e84cf182d0a66269907c8187003c0614293852603945154293801e2d9c1498289052236f2149cc030517001c5e4427581ca24ea134c00f06c1098e0078b6c8487363428442179b4e085c6fe421d8006373c6fe86491bf10836007820c83b718a4001400b8016052c21c8e1a8393496457480030c7a151413541bb800622ec4f785a3037506860db8d8a83172aac0038be4830332e436c83b306ee076c02740e5934e003c0028b67035a03940b7c6d3234d0126001825b1a7e19246a5400f80060b4c0018fad001e0124248927f02dd003e007811c82df003c4f7412b9166234208ec0f31a7d012e364814c801f000c025800e80d7057c2dc821c803b187c3108c1e801f003c0d3806b00fe00741348a92803b000c5e2927f003901ae08e812b0006003c0e4816f138e01ac93f9103099e2614864899682df09a44af412b93a2000c00781a706021a4c095927f0d7a062c00e412b800a056c601411d801e07240d3811d001e07244c9800f039209a4554411d800a03e60ad8bfe80ff056c002401d803a003c0e481a7000a373c0ad878d17fd00760018fad003a0f6c8a4401d8006003c0e487c0801f000c0078fad00fe0074248407f8006003c07c807f072e0c0434983631e7634241ae8fd71f5a01a424883b31b1e3d62054c181025501fe001869306020d741b18fd700fe000c180869306c6401c1ae82730526000c00780f91eee45a41d0869306020d74522831f15ea45bc054806b1fca0564364407f8006440c00183010d260d8c68480f9001e3cec121400f8006003c13a83010f3603e4349835d06c609cc8038d09052602dc44e8171025a363c79183f70d91003e00183010d26003c0a7800307de000c09683010d26) (ReplayFast.packedGroup 6 0xa94125808b044e0b2473782548167002c02682d708a2198c3308153016611341d0842b0686119405a819d1c7e05dc784897904aa053205ac2d708a2374417c834504221e3a059c04d00160b5c22882090cc20c9419388c10afe02cc305853f1f82013c00581531ba60a6414e40b3801637441e882d7206e34ea051c4c923ea032a048c2c3065501ce1318405074a49a2035c0f303a2024202dc95b00730ffc4f74033814611341f7402f8cc2198c067802d8cc2389200ec6cf02121b2405082ec8017002c00e802d005e001401984d1246a32f434085e30f4d00ce189835923f900be4d38039139500b64e8800b000a303417980d2801700bc002800b138603e40c583a6801700740178dd109220b542288661006e010c0c48001118e00b42aa854d001644342f08ecc8017182c0ed82cd1c221d9c367800a805b37441ea80b4803b00bc60c8263003a26cc57b81b705ca2fd200ec01d183e098c0ed8dd109220b5422886610cc600b40028033074a016c4ba8e8d060e1f92019c5b903b6206c725830706aa25d2016cdd10922007460f826303b606dc01680330b72206c725830706aa2cba016c01d183e098c6e885b902da392c55d80371d460744134802d052d00ce13181b705aa03a415686d10e5e043419d8bd101f60c1c9518e54805f306c05b8dd10166132c134802f0066272461e8213180601cc584403380d608c42dc87af1d461d6c1f980330072268a019d179006502de6e980b709a230ea05bc9c9187a084c60182f3161101ae5ff806b137902d62ef8dce8167307c5818c3905b631244e29235180102c60dc814c815716bc2a280fe81230aa45bc408da376178c818407795de438c2334075860601ec03b407382463e9a02bc1b101e101362488dd0808716e461f4033836e0c4a017c21f073d00ae06f80dd0291008e18f82d92309007e22b8294802f00ac013816b026e04f4209400f8066010c2d780270046005c6b1800f0aa6010c007809100560ed40838f7b00460234047801f12ca2a2a00fc0430122003c01583b5020e00cc00f802f0466117c02b824f03b6013202bc669033202b2026c09100560bb40138017003e010c019800f076a041c017823301ee3dec0f2805700464744167813f05ee0aec06b402f9ef6005c01180271ac6024404686610cc60ccc1908553049e3dd48e880cb0509003e01780430066152c0079117038d00be02680330a9644d2007c03322d2013400f865700ae009c0608073117a10341d1802f066e053c00781be805f373c69f8183005d0136019801f012200ac02183b5017e02dc08387eb0a960a4417d9180806700cc94d8291008600ac0269169004e00cc01188af03c64aea019c04300561fac026401f8086007c1a8802b009a0e84046802702121fac0158023002e076c4668e2905a1007e00b802701ea010c2d78057011a042401980bf017201d400f8e311ce63a5c3638e5680eb07e412881eb226900ce02b8017004e02cc07a808d021249f4055802b0046010c2d78d630ca607140b5833501220ed4083838122d201cc0568131029e0c1403a8173127a02c449d8033128902ce00b8023004e010c2d78d63015600ac46681db01220ed402b808d074249dc0a480b3016a05ac27b81ed020e0e048b48073015a04c407b814d080e03040b98291041a198c16782bd24fa1ac405892990e9507b602180b5222e02cc0e3c0b9017e094402b808d004e005c07a810901af49f44af40b5802e00ac01188cd03b6009c1d0808d22f902ce00b802b004623340ed8027074202340f1917c8157005c0158023119a076c0488043004e00641d09277015607b410381bd23ba16ba055c027015600ac0488019074249dc00b802701ea0ccc01188cd03b6010c02b808d065a0e8c47b80b5017245a42d781091ef6358c93e8149026602cc7fc8932818f00144ba8419044102d622d83a280e7001c03982910181010e10780170056008c466808d004e010c0848e408087083c01580910046009c00b80c706ca071c05a80190086117a05ac091216d010e021820f005602440118027002e031c1b281c708b60c7c46680b52072052405c82d900ae05ac07a80ad049e04fc0b880d68087010c05a41c7805602d416c80910766085a0dfc59308b905f6048808d011e05f468240b5812200ac1d9854080af00ac04883b300ad01fe0c18c4280af02f402b81070fd645a40d381d1000e01fc5ff8183052501fe03f895e80af024405e81070fd6005c01180271ac645a405a8057011a00ac19981c71e9a13141de82ed0056008c00b813d03b606fa10bc7eb020d02be0728a2880630ad4018403d807a02bc2488df8830b06146f04215856a0caa0c2c1851bf907666c792c1083e099a057cdcf007a02bc169825e815f00f46a480af1b9e321c21781d9020e0ccc0798d8f098e49cc29541d986660ce40d0cae90a8a08b2057c333015e2ba419980af05d20c7c19c8c87020e15dc6d38d99042a36f414880ef878203ca022c60f068d010e16c87ea807b00f46a48da7190e010c6e782e901e6363c6cc8217042a0cdc6de8291062245ac6e7842305ae0b4c112403d9a92010c01e8dcf01de0e141388c87056a083c0798d8f034201140aec2d7258a0c7482f83e0808b373c15c8385068201140ae812d099235e496b81d908460fda022c3031b9e))) (q (q (ReplayFast.packedGroup 6 0x2c0ed81bd03ee0c1c15982bb0292215c00289750e12044c0b8803f01c2080a00ac83d0032194c0ed860b0c1e10cc0e6801110ae17440028975060e0cbc81f87090e1e044c397805b07a605c446080b908ca39dc00a405ba0960f1a019c019066a00ca029c00b0ca60ae415f834080a30e640b2404d81ca013402881ad067e1cbc3ad8fb5055e2bca028c05305210136026805100a7265400c8333098a09144ba877f0e1e42444e44051809a03cc07281ad1c8e0ec402881ad067e1cbc38782b1160901460d681f7067e1cbc37390772332391c00c8333048a0cfc1e1872f1ca61d6c7da825c809b03944ad81ad067e1cbc3ad8fb51531012e0798291083223c4005883d05a6395a01cc00b020e0b4c0d48184805b0b5472a40298016041c16983e08017002c329833500320d4c01482d5005a256c026831100d500b6025803900160d4c01482d70ca601440168d8501363cd2028c00b06a600a416b82a306620b5432981db07c9012e01c800b06a600a416b82a3065e0cc400c8399109500e601c804d0096002c00c802906a60b545ef824115b50136005835300520b544ca404b80160d4c01482d505ea00a4189826300160d4c16b82a306520c548ca830c8073002c1a9802905ae3744151833100320f6c1ec841106fe00e401dcf23082900e6005835300520b5c6e882a307b20cbc19881de802f02b4209801706fe1052019c10306b500be00c8490805b002c1a98feb0b2100a60058019009900760ac8170802b10d41b4400b802a00bc071800b07f6374419e8c75003a16bc019802d1fd600e421180290ae2375c02884531d6e373a016c6cf212a0424204802d01c6016a01cc01d005e038c005803b013e012c029803907360f0c02dcd4713dd00e6019801d005e002c6e8833d058e00e466485bd00d243dc28e810113dd00e6005801d006600bc071803900a1014e071895b1b0a07044f7404b83b6332a01dc0331ba2002c19e83fb003a16bc01780e30666012c87f803b00a2046c01640519ba20cf41cb806921ee016a01dcdd1067a0ccc225829100a2046c01d404b80663744005833d07f600742d78c75005e038c0ed827d0292012c108857105860174029844b052201441ab806903760e5a02ecdd1067a0fec2d78211223e332403490f712ca016e6c2899480a7375c6e38d5f00a6282c1f64053803a00bc071800b014a029c02984c7108208046c2895a80a700bc062818d04da222c43485bf061219c418980e70385012e8e782c705020be2019cdd100160cf41fd801d0b5e31d40ed85770ad215bc02e807d00520d94654891708120efc040402983b6017403e80a1089a020200ecc75002a002c6e8833d0666076c1fa801d00520ee41b380a105420044019402980160ccc1fa8c75005e00a434c929900b500a6005833307ea00bc01b8dd7197a00a4074800480530a440058dd1067a10647628ab31319007619983f50c16164429d86cf2132007404c4015805e038c00583fb1ba20cf41998015005231d402983f5076e026c2c880ab01221b3c6e792990a2243dc28e81710096100c35b409b804e076c16f927501f902460058333005e014c1fa805b806e375a029cdd1067a31d415283fb0b5e092c8a0805300ba245c1ca835f04e60d3403440539ba20cf48a0824b07f616bc00a8c750052008407181db042215ac2bb810f00d2036c87b8d8500b62652017c0531a7e0ba40058dd100a634fc6c7833d07f616bc01785770766108c48b402f9ba2002c029802f1a7e03cc19e8c7506062ba411a806880a700bc005833318ea1a6408e402f80160fec6e8833d005e31d469f81c9199e40a43be8552809f0394517402f852200b615b8db88017002c026815300d60134027802d0016076c0a982d708a20824029802f0d9e0b2c0e983af119a20e44ca800b05ae073c6ea402f80160b5c22886630cc200b40178091032a0fc2048c02d00160b5c228804f00a6076c10481530596074c1d788cd10722fa2017c6630cc2076c903802f054a0b2a029c2d71ba2076c1e881d305960eb4367809a809f013c0168c75001640dc143821100a5013e0058dcf009e198c181845107ea0b5c0c18aa4809f00b40488395058e013c0058dd1212a124404dc2d7005e1142048c04f001631d401681db0ae2083c2c1857b08a2079c1f080fd0cc2190c92c9207212a316c1c68eb30d920512027c00b005a013c0c9819f0336049409082c70ae2160c0f383e124b23614141404f801631d401681db009e159c2b8808180220b1a027c02d18ea002c029820f009d014e0ed82c71c220042027c4510cc2002c63a802d0102076c10885830af6079c1f080fd02a6042492c81591d66014c62d804f1fca11044284053805a011c02080531b8e29b4558808b86120922040c1db1d1900b663a800b009a0b5c22886610cc602cc04583f1016a0a8487f820f005a0c742c1815d07c20dec1b880a8805b002c02682d7016600b42128dcf02fe33ea016c00b009a0b5c22886630cc2022c1f880b521fe083c1928153005a026c0658fab0102089c94a402d8016013416b84510cc6198404583f1016a43fc19280b302a631d40168349240e05dc6c78d6f1e3e02440518fbe816b114417c83450422162486c408b8016013416b84510cc619840a981db013e065c0d2819d1c7e0c9c9038177199e) (ReplayFast.packedGroup 6 0x41a8865321320e1c00840038016000c15d80010032074400e927d0016000c1598117000a007c4ba829b060e00041a8802103ee0aac386870f0e321cbc00990e5001a02b44ca801505aa0322006c003060e001400f8975053600840fb82ab0e1a1c64387872f0026439438a875f00ba044c13a800d01d6407c0a5400d84ea001400f8975053600840fb82ab0e1a3e5400c833503b60fa4006855f093e24f42668940801b002c033800306fe3f2415981db0ca60dcc010811700020d4419a800d020e005422c834f082a151c4b98148802b00041a88019132a0b5422f400d80020d4419a865303e60f5c023854b16760054101800d0739008600580030566045c002801f12ea0a6c19783070032074400e80090002194c0ed822b226a108c1a68227020e0e040108029005a09d420a8973041605247fc8537127a17c44a2402d80060cbc113834d0826000c197834d00020064016803d130a0df44ca402d84ea00140758938805319a411b4021803e25d40028223047e07bc038872f00b5000e19a81db0682000c13d8ed080070084014800106a200b416a835b06820e0c00c81d1003a00240ed83b92132000c334927d009600bc03b8033019202b411b808f0365000e004835b004200a484c85d1032200041a8802d05aa007c4418019066a076c7688003012a0e440a580d924161d12017c2d508122c440649134805b0cd40ed917b000200640e8801d0ca60f9493e89c68053002c004865303b60a9416082d080430e0c00483350ca6076c306848f05a209641f2800106a2006419a81db05aa15147688391020d007e004800106a2194c0ed82a1065210cc1c1834105a2182c18c81e10e910076000801d06fa0ba419a843f1b1e333c004865303b6150c216843324b23cd413c801f04a2108c22b834d082a10f4083401f800200741be829100120ba489a401d9b1e0064004800106a20cd432981db0342005c01c83fd08be107c89a401780020d4419a81db02322292009d04b05e1002600582b903b600041a883410ae20cd40c3400180160b4c00080170012007400c842308120ea401d400980160b4c0048001002e008400c849107aa007c0098d8f20be45ac029927b0522204a010c00b0032076c212840f10260ae4019401380160b4c0048001002e007c08a83350ca6076c00980330812113c40992a9056a014c0e5839d1e5a2ab2009c00b05720cbc00988130cd21324113813515e9007e00c81d101e6008200bc00b00120064248800105a6005c00f84250052014c42d82a90016007c22b82270032109414882d3001200042488017066a194c1888303025a04d492c817a805300642128291066a194c82f82a7004327bc03e8d34803f002c169800900020064248801707aa194c0ed881305720ad4029838306820d6c0e5905f04fe04cc09b8139155a0f7c052801f03a2030492680410739007e181836e802f3f3c00b801d90260ea421b401780320cd40ed8291084a112c00f83a9253604bc029843904f2216c0be80ec8027002c00c83350ca60ae44098291084a0a7c00e40018016004c004804705a6006419a865309220f541e780150c160dc4000802d0496080c0b58541015a00360eb80168003002c0098009003212441e7801500020dc400681f707020b4c464812f004200144ba903f0e2a1d7c0a8898e804700642128457044e05c2010c013001a00145e48bd1232a2caa000c00b0012417c169801900c60084030808901260004225806507a6042426e812b09fd00560058047066a194c0ed81bd00a6080c0118549071605240e282b30ab9003608a800c8027002400c865303b6095c0ff8fed2252183c82f832309220e3c4a9800b05a60a4441e8a6701d22f22004c00b05a600bc0048015007e44a40ff8013005100fe00582d3005e0054148800907c201a44094015866a194c0ed801508720ca47d28d7f05f645d41a08033026605a200ac019002a01ac0fb803f028e01cc002905505b900fe005802f00120b4c01f854d0c1a14e408b8028807f0054079801903a200fa035c00b005e005400482d30aaa01aa03ec019055101ae00c81d107c201a400ec2a910b500560058009005e0b4c19a865306060f8400a855500d2204c0a78019084a115c181812d046e007419a81db199e09e2034c00b057223641a0401d801600640ed84230812115c11380331e4605c41598af506d2037c1ba8116802b002c004802f05a60f8400c8377002a10942048457044e0404009812d05d2092c00e40158016002401782d307c20cd43298311002a07c202ec0050e1225d200ac01906060ddc19a865303b604b40098ca9049605ac05d4013918e450c08b400980160b4c00c83350ca6076c2228015002603cc08a805d06220c0c7c380091026418c17480d5218a0de420589828013002c079811503b60ae4029835b006603540048137240d01760058ccf002a0b4c3be88130802470c556401380160054017844500320cd400982b900a60e0c1ad860b00ba0454004817101721194796802d15590176005802f002a004c029860b05a600642a682a9088a00fe4f78d34802b115c1a64013801611141698813107a07dc00a905500160b4c40984450032194c0ed811507a601741c1801302e21b3c22782d1006604b4080887a802700640ed80b9007e1194210801280bb)) (q (ReplayFast.packedGroup 6 0x841898027002e0ab42f487790f5e3c442688262804f0b9c010c02b004e008400b8aa9183218840d59195055a07dc5a287af05f600b41d48c3a805b076c08580431a4100ae015802d004e00be54d8265232a29ba016c333002e00ac0168253024e001c5a3402d8056009c5e8919504ca2caa015c0f303b60984024402780422ffc0ed8261004e0a44008802982ea0b82013c02117fe076c130802582ea0094263830319220d72012c0f31a9d008600b82f304522fca00bc0170002303200bc0170002007419981db04c20ce40b782890036069c0ba8dc304b61024148841b01e5007615687790e5e023462140178002034a00ac183061d004e70380171bd9003e199811a801b0bec085400b866e002a004c2d30015000e005800d00120b4c16b82d900060e5c6f1400d8016002416982d700260b640018397020e15dc00a801d001a36fc6d48e051e6e09bc6da8f8103ba37d41f5806f1975003600480130b260872001c00b00120b4c645800b0006002416980f3001a002c00482d305ae000c01284c5066e004c1e4800f08620ec4061802105b2105c6648866804b000c0e8402381ca276a010c00b00120cdc16981d101e6046c00640038016002416b82d90042450419b831105a60c7c0d0895b212a000a010c00b00120b4c16b8013020e0cdc18884c90db210440b1800b00120b4c009810705b200841a5800312b50086005801300120b5c19b82d319a20ecc29583988027002c00482d905ae004c2c982d3004a0b8400ec2890615004e005800905ae109c2298013003a0b6416981af108208440a0401d8016002416c833706220f2c09480851952432a009c00b00120b5c21384c50dee0b6419b82d3077603cc00189c68013002c0098009003a149404184490042094c22390f7084a0f44868914f1559007600e8013155900760058009010600740e880230cae0c0c0138167029d009e0058009003a0744011800106ee020c1298399005204b40ab805122ea0ae43788fb30a66009c41e40298016002400e81d100460c0c0418657029d009e01481d5004e057a014cdab1d79009e2678ed28047002c004801d0732074404180010856008437088e5062100860098be8803b0c7c130801d0db2004c010836d21f10086004831f04c2007436c851f0a2a0934058819300423cfc0aa838880430984150834704ca0f1200fc26b01d2086a00ec00b063e098400980090072020c00f801d1559007e005831f04c20024041803903b2004c0da811f07f2007c17780410a82147c1d888f1048a162c1ab8250803f35246a781a31a8900763f58397062201ec0a186da802f068c6fd40138012004c1cc85390002005c00e83cf0b8d00768a1801780121244009c0130012069c292800b01060c7c2638261002e001400e8291051205d4147401d8626098c10d80e902221b443ad9178802f14e4862854d000e06d41b681e8802714e4004831f03a211241e2801904c2145428f81810b8d0026004831f06720ccc3318661084a0f740e88447002e00741e5800700f6004c17481790326230200ec31f06720ccc1cc8447084a10a41a885cd15f9005e005831f06720ccc1cc81d1084a002432c84270026005c1d4836103f632e408f828c802f0c7c19c8333084e002421281d100260e5c06683990cb20114005831f06720ccc2138009084a07440098397019a196410a92ba8027001c03a401185120c4a004c009002615041f180111559004e00991431559004e1e682912576236457e4011872607f41d4400983b60ce41998399084e37e470181a3031e37ac65c8de28007000c004800d91e2352a004c00905b2000c00081db0c1e2ac40068ddb05a200440458a6c8023002c17e805e801b002c00182d903fe0a4415c91348013002c645800305b207fc14880312269000e00582d7066e0b640088003078a08e464581db072e00e400483b100020032008cc8b00020c440e883b1023600361e18ddb1806352c000888b10d2039c18481c28007000c132800306060044009800c802b0b5c2b780590071004e16c8211041e0d5c7d5401183820c0c00081db06c609dc1688609071100362ab8db508d636a2001c2d705b21094213807505ae109c1cc82d903b60e5c64580390006002615083468007109c0d38001085637e46ed807f000a0b14184815b0625000619a801900020d4400e800305b210fc00a800d0012004493e81d101a202f42108fa08023002c001800106a20cd432981db057643ac1a0856700210026000835100060b640048140801b0064001800106a20b640098425001a0aa40df40158016000400183510ca6076c08c856f040a0acc1a0400d80060034000835105b210844ca4013800600041a882d90b26110c170400d8002000c1a882d912b5000e006801f000600740008351066a194c0ed82910812115c1138023053e0c0c0968159004e00ac1c38cb4801b003400f800106a2164c00981f7018e004c00c800300020d44210801505aa152c22f80d8802b00344ca40138012000489a400d800a000c0068019084a034405e80130842007c0048001066a076c00a815f01d20c4c89a8a1503ee01e200ac01d0002352a009c01d001200041a8801301d21c2c7e58b3b002e041a009c001083a36fa006c003003a0024000927d0d9e008c89a800b05760d6c19a81db21d6) (q (ReplayFast.packedGroup 5 0x1c5e340118022002600280e9002a004c0048c8b01de012200ac00300260b64002800d002a0c6c5ff89bf045e291c553800717c10056001801305b200140068183002a0c4c17180e9007a090c2138b1108be025c00e8218802b060c001801305b2003414481f5002200544a28007132d00560018005051200440c180010026164c0188681013a19bc0134011852200a2001c001004a000c0088005062e2ab4181801717da005400e807b013e102402a401797d2005c0938b46803f27fc837400b801610fa00ec00b0835005e0058252802b002c188401193de0072006c00d062e004c004801f0022001c010800d19160f0400a802e8023004c0048011001a00042ab82130b7203cc1898005060203ac00b401180220014006831301d6008400ec0f3009100460098009001a070c0798d4a801b00440ed801d003e008c0008a510aae1f941838309001a27f2011c0010aae00dc0438be9001632541884011802600242c9801f000200740028557004600b464583c101e6352c0749299002200aa016c005003e007401180130012164c0008557006216e401640318042004c0048c43036e056c0278183000e00be22f8df880470004011894b000e266a011c00b0fca0c244ba8245128e13244cc401d800a04ec07280eb01e600740108048803b0a24000813b01e6039400280eb0aae01340e882a91c8e0eac72885b9003a272200fc01f000a008c01882ff01d6000401785b9047900c600f803108aa004c004829101e623c472b4031803e008c00980090522001407580f30512395a00fc001003e0a4421d8ab1004200a200fc5b90cda155c00f80130b260024016c2890055007e01685b9003e00be00980090522155c01781f71a96381489a8ccf24c500be00980091a960dac6cd402d805a2a24535800b23722a3a016c6b90625002e005801280570b841d58e04804f0a240c18679206100962d7801280430b54009401b8012004a00bc0371cd5004e00b8001000a008401280270666004c4d5896303b6041419c817500360a2400384c5006a107c44582471cb1004e00b895f002e26c40108027002604140ba8c9107824152009c021004e009400b8001020a0a240ba8c91078203cc72c8409002625d41df83091cc1009e000801713a2009c00b895e804f005c00280250042269c4d889c100ae251c0038998804b005c1754021938e005e00b800501d2300c0108017000a03a414590548043005c00280e91525005e00b800480270ccc0ed833904c2195c08d82a105f609140b082350a160cb41b384d30025005e00b81db04c2009400b81db04c20084079825a80430084189802f002f) (ReplayFast.packedGroup 2 0xd8005062e0004001800500160a246df83ab010e3812002c0210007005400c800300260b64002800d00120b8c4e682890022265c007800712ea224400f4011801a2572004c00300260b640068017062600240368010802f000c00982d9001a0a240088a910006004c16c800d015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30105 : (runProg 6 (evenMask 217) (s30105,get4 s30105 0) p30105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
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
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h44 h46 h54 h56 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s30105 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4060 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),Z4979,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1951,(R (R Z5774 u50 50) u106 106),Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R (R (R Z6878 u4 4) u44 44) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z296,(R Z4383 u106 106),Z296,Z296⟩,⟨(R u71 Z1175 71),(R Z5246 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6006 u4 4) u68 68),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3256,(R Z7297 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4635 u53 53) u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u126 Z1542 126),(R (R (R Z5399 u53 53) u90 90) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6584,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3510,(R Z7828 u44 44),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4834 u53 53) u76 76) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z5638 u50 50),Z1712,Z1712⟩,⟨Z2657,(R (R Z6780 u4 4) u68 68),Z2657,Z2657⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4114,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z5011 u38 38),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R u7 Z1987 7),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),Z6934,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4432 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6124,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3322,(R Z7451 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z626,(R Z4690 u50 50),Z626,Z626⟩,⟨Z1588,Z5524,Z1588,Z1588⟩,⟨Z2495,(R (R Z6717 u4 4) u68 68),Z2495,Z2495⟩,Z3596⟩,⟨⟨(R u71 Z748 71),(R (R Z4861 u76 76) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R Z5672 u107 107),Z1765,Z1765⟩,⟨(R u56 (R u20 Z2685 20) 56),(R (R Z6807 u4 4) u68 68),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4238 u22 22) u53 53) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z5034,Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R (R Z5848 u53 53) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3107,(R Z7064 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4518 u38 38) u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 Z1377 91),(R (R (R Z5336 u53 53) u90 90) u117 117),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u126 Z2382 126),Z6284,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,Z7687,Z3388,Z3388⟩⟩,⟨⟨Z657,(R Z4744 u76 76),Z657,Z657⟩,⟨Z1635,Z5564,Z1635,Z1635⟩,⟨(R u121 Z2548 121),(R (R Z6739 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩,⟨⟨Z788,(R (R (R Z4885 u53 53) u76 76) u117 117),Z788,Z788⟩,⟨Z1821,(R (R Z5703 u53 53) u117 117),Z1821,Z1821⟩,⟨(R u56 Z2834 56),(R (R Z6836 u4 4) u68 68),(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5200 u22 22) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2078,(R (R Z5972 u4 4) u68 68),Z2078,Z2078⟩,⟨(R u126 Z3202 126),Z7143,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z436,(R Z4582 u106 106),Z436,Z436⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5371 u38 38) u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2429,Z6460,Z2429,Z2429⟩,⟨Z3447,(R Z7762 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z687,(R (R Z4782 u22 22) u76 76),Z687,Z687⟩,⟨Z1657,(R Z5603 u38 38),Z1657,Z1657⟩,⟨Z2632,(R (R Z6756 u4 4) u68 68),Z2632,Z2632⟩,Z3715⟩,⟨⟨(R u1 Z827 1),(R (R Z4931 u22 22) u50 50),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1867 u68 68),(R Z5733 u38 38),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R (R Z6858 u4 4) u68 68),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R (R Z4012 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4071,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z4985 u50 50),Z917,Z917⟩,⟨Z1963,(R Z5782 u106 106),Z1963,Z1963⟩,⟨(R u121 Z2960 121),(R (R Z6883 u4 4) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4394,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R Z5258 u22 22) u38 38) u106 106),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2210 u44 44),(R (R (R Z6014 u4 4) u44 44) u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3260,Z7325,Z3260,Z3260⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4647,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1557,(R (R Z5407 u50 50) u90 90),Z1557,Z1557⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6636,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3521,Z7847,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),(R Z4841 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1739,Z5646,Z1739,Z1739⟩,⟨Z2661,(R (R Z6786 u4 4) u68 68),Z2661,Z2661⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4191 u22 22) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5016 u106 106),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u7 Z1995 7),(R Z5823 u50 50),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6944,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4442,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2322,Z6184,Z2322,Z2322⟩,⟨Z3335,(R Z7484 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z632,(R (R Z4713 u53 53) u117 117),Z632,Z632⟩,⟨(R u91 Z1592 91),(R Z5534 u38 38),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2500,(R (R Z6724 u4 4) u68 68),Z2500,Z2500⟩,Z3611⟩,⟨⟨Z765,(R (R Z4866 u76 76) u106 106),Z765,Z765⟩,⟨Z1787,Z5680,Z1787,Z1787⟩,⟨Z2706,(R (R (R Z6814 u4 4) u44 44) u68 68),Z2706,Z2706⟩,Z3875⟩⟩,⟨⟨⟨Z88,(R Z4252 u22 22),Z88,Z88⟩,⟨Z1114,(R (R Z5038 u53 53) u117 117),Z1114,Z1114⟩,⟨(R u56 Z2047 56),(R Z5856 u50 50),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3117,(R Z7072 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z398 1),(R Z4536 u38 38),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1389 91),(R (R Z5346 u50 50) u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u126 Z2394 126),Z6316,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3424,(R (R Z7693 u28 28) u44 44),Z3424,Z3424⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4749 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1642,(R Z5575 u50 50),Z1642,Z1642⟩,⟨Z2596,(R (R Z6743 u4 4) u68 68),Z2596,Z2596⟩,Z3661⟩,⟨⟨Z800,(R (R Z4893 u50 50) u76 76),Z800,Z800⟩,⟨(R (R Z1843 u4 4) u44 44),(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R (R Z2873 u117 117) u120 120),(R (R (R Z6840 u4 4) u28 28) u68 68),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,(R (R Z3983 u22 22) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4299 u53 53) u90 90) u117 117),Z247,Z247⟩,⟨(R u7 Z1146 7),(R (R Z5206 u22 22) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u120 120),(R (R Z5980 u4 4) u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3209 126),(R Z7168 u44 44),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z456,(R Z4590 u107 107),Z456,Z456⟩,⟨Z1485,(R (R Z5377 u90 90) u106 106),Z1485,Z1485⟩,⟨Z2437,Z6484,Z2437,Z2437⟩,⟨Z3454,(R Z7766 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z692,(R (R Z4791 u76 76) u90 90),Z692,Z692⟩,⟨(R u1 Z1666 1),(R Z5617 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2642,(R (R (R Z6760 u4 4) u44 44) u68 68),Z2642,Z2642⟩,Z3733⟩,⟨⟨(R u65 Z847 65),(R Z4940 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R (R Z6864 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4083 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z961 91),(R Z4991 u38 38),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1973 u118 118),(R (R Z5790 u50 50) u107 107),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2964 121),(R Z6897 u44 44),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4408 u53 53) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5272 u22 22) u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z6024 u4 4) u68 68),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3302 126),(R Z7360 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R Z4659 u53 53) u117 117),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R Z1578 u27 27),(R (R (R Z5414 u53 53) u90 90) u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2485,Z6680,Z2485,Z2485⟩,Z3566⟩,⟨⟨(R u7 Z725 7),(R (R Z4851 u38 38) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1751,(R Z5658 u38 38),Z1751,Z1751⟩,⟨Z2665,(R (R Z6791 u4 4) u68 68),Z2665,Z2665⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4204 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1060,(R Z5021 u107 107),Z1060,Z1060⟩,⟨(R u71 Z2010 71),(R (R Z5828 u53 53) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,(R Z6988 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4455 u53 53) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5302 u22 22) u50 50),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2336,Z6236,Z2336,Z2336⟩,⟨Z3375,Z7612,Z3375,Z3375⟩⟩,⟨⟨Z646,Z4730,Z646,Z646⟩,⟨(R u91 Z1598 91),(R Z5543 u106 106),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2504,(R (R Z6731 u4 4) u68 68),Z2504,Z2504⟩,Z3616⟩,⟨⟨Z774,(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117),Z774,Z774⟩,⟨Z1797,Z5688,Z1797,Z1797⟩,⟨(R Z2716 u84 84),(R (R (R Z6819 u4 4) u28 28) u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4264 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5046 u50 50),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2057,(R (R Z5871 u53 53) u117 117),Z2057,Z2057⟩,⟨Z3123,Z7081,Z3123,Z3123⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4554 u106 106) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1393 91),(R (R Z5353 u90 90) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2407,Z6400,Z2407,Z2407⟩,⟨Z3433,(R Z7727 u44 44),Z3433,Z3433⟩⟩,⟨⟨Z679,(R (R Z4771 u22 22) u76 76),Z679,Z679⟩,⟨Z1649,(R Z5588 u106 106),Z1649,Z1649⟩,⟨Z2610,(R (R Z6747 u4 4) u68 68),Z2610,Z2610⟩,Z3668⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4900 u53 53) u76 76) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1849,(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),Z1849,Z1849⟩,⟨(R Z2877 u117 117),(R (R (R (R Z6844 u4 4) u28 28) u44 44) u68 68),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z3995 u76 76)⟩⟩,⟨⟨⟨Z287,(R Z4308 u90 90),Z287,Z287⟩,⟨(R u71 Z1161 71),(R Z5233 u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),(R (R Z5988 u4 4) u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7225,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4598 u50 50) u107 107),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1496,(R (R Z5382 u90 90) u107 107),Z1496,Z1496⟩,⟨(R Z2449 u107 107),Z6508,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3470,(R Z7792 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z699,(R (R Z4797 u76 76) u90 90),Z699,Z699⟩,⟨(R u65 Z1694 65),(R Z5626 u50 50),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R (R Z6767 u4 4) u68 68),Z2646,Z2646⟩,Z3754⟩,⟨⟨(R u65 Z854 65),(R Z4947 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,(R (R (R Z5755 u50 50) u106 106) u107 107),Z1898,Z1898⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6868 u4 4) u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4091,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z977 20),(R (R Z4998 u53 53) u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1977,(R (R (R Z5798 u53 53) u107 107) u117 117),Z1977,Z1977⟩,⟨(R u57 Z3019 57),(R Z6922 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4419,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R (R (R Z5279 u22 22) u50 50) u107 107),Z1235,Z1235⟩,⟨(R (R Z2294 u76 76) u106 106),Z6080,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3318,(R Z7445 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z618,Z4671,Z618,Z618⟩,⟨Z1583,Z5514,Z1583,Z1583⟩,⟨Z2489,(R (R Z6713 u4 4) u68 68),Z2489,Z2489⟩,Z3589⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1760 u106 106),(R Z5667 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R (R Z6801 u4 4) u68 68),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4226 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u117 117),Z5029,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2018 71),(R Z5838 u50 50),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7051,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4478 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1372 91),(R Z5328 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2345,Z6260,Z2345,Z2345⟩,⟨Z3382,(R Z7627 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z651,(R (R Z4740 u38 38) u76 76),Z651,Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5553 u50 50) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R (R Z6735 u4 4) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3633⟩,⟨⟨Z778,(R (R (R Z4879 u53 53) u76 76) u117 117),Z778,Z778⟩,⟨(R Z1816 u107 107),(R (R (R Z5694 u50 50) u53 53) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2830 56),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4275 u90 90) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R Z5195 u22 22) u90 90),Z1129,Z1129⟩,⟨Z2069,(R (R Z5960 u4 4) u68 68),Z2069,Z2069⟩,⟨(R u126 Z3195 126),Z7126,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4564 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R Z5362 u90 90),Z1461,Z1461⟩,⟨Z2418,Z6424,Z2418,Z2418⟩,⟨Z3441,Z7732,Z3441,Z3441⟩⟩,⟨⟨Z683,(R (R Z4777 u22 22) u76 76),Z683,Z683⟩,⟨Z1653,(R (R Z5594 u53 53) u117 117),Z1653,Z1653⟩,⟨Z2619,(R (R Z6751 u4 4) u68 68),Z2619,Z2619⟩,Z3707⟩,⟨⟨(R u1 Z814 1),(R Z4925 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1858,(R Z5727 u38 38),Z1858,Z1858⟩,⟨(R u56 Z2884 56),(R (R Z6849 u4 4) u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R Z4006 u38 38) u76 76)⟩⟩,⟨⟨⟨Z292,Z4371,Z292,Z292⟩,⟨(R u71 Z1169 71),(R Z5240 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5998 u4 4) u68 68),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3243,Z7276,Z3243,Z3243⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4618 u107 107),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1530 126),(R (R Z5391 u50 50) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2453 u107 107),Z6524,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3501,Z7822,Z3501,Z3501⟩⟩,⟨⟨Z703,(R (R Z4829 u76 76) u107 107),Z703,Z703⟩,⟨(R u65 Z1701 65),(R Z5632 u50 50),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R (R Z6774 u4 4) u68 68),Z2651,Z2651⟩,Z3759⟩,⟨⟨Z897,Z4967,Z897,Z897⟩,⟨(R Z1920 u117 117),(R Z5763 u106 106),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2952 121),(R (R (R Z6874 u4 4) u44 44) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4055 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4066,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4981 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1954,(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),Z1954,Z1954⟩,⟨(R u121 Z2957 121),(R (R (R Z6879 u4 4) u44 44) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z298,(R Z4386 u107 107),Z298,Z298⟩,⟨Z1182,(R (R Z5248 u22 22) u106 106),Z1182,Z1182⟩,⟨Z2204,(R (R Z6008 u4 4) u68 68),Z2204,Z2204⟩,⟨Z3257,Z7300,Z3257,Z3257⟩⟩,⟨⟨Z515,Z4643,Z515,Z515⟩,⟨(R u126 Z1546 126),(R (R Z5403 u50 50) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6592,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3512,(R Z7844 u44 44),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z713 7),(R Z4837 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1714,(R (R (R Z5639 u50 50) u53 53) u117 117),Z1714,Z1714⟩,⟨Z2658,(R (R Z6782 u4 4) u68 68),Z2658,Z2658⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4118,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z5012 u106 106) u107 107),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z5817 u50 50),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z6936 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4434 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5290 u22 22),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6130 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3326,(R Z7452 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z628,(R (R Z4695 u53 53) u117 117),Z628,Z628⟩,⟨Z1589,Z5527,Z1589,Z1589⟩,⟨Z2497,(R (R Z6718 u4 4) u68 68),Z2497,Z2497⟩,Z3608⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4862 u50 50) u76 76) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1770,(R Z5673 u107 107),Z1770,Z1770⟩,⟨Z2694,(R (R (R Z6808 u4 4) u28 28) u68 68),Z2694,Z2694⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4239 u22 22) u53 53) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z5035,Z1108,Z1108⟩,⟨Z2030,(R (R Z5849 u53 53) u117 117),Z2030,Z2030⟩,⟨Z3114,Z7066,Z3114,Z3114⟩⟩,⟨⟨Z387,(R (R Z4519 u38 38) u107 107),Z387,Z387⟩,⟨(R u91 Z1378 91),(R Z5340 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 Z2384 126),Z6292,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3390,(R Z7688 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z663,(R (R Z4745 u50 50) u76 76),Z663,Z663⟩,⟨Z1637,Z5565,Z1637,Z1637⟩,⟨(R Z2556 u117 117),(R (R Z6740 u4 4) u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3651⟩,⟨⟨Z794,(R Z4888 u76 76),Z794,Z794⟩,⟨Z1824,(R (R Z5704 u53 53) u117 117),Z1824,Z1824⟩,⟨Z2868,(R (R Z6837 u4 4) u68 68),Z2868,Z2868⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5202 u22 22) u50 50) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u120 120),(R (R Z5974 u4 4) u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3203 126),Z7156,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z440,(R Z4583 u106 106),Z440,Z440⟩,⟨Z1476,(R (R Z5372 u38 38) u90 90),Z1476,Z1476⟩,⟨Z2430,Z6468,Z2430,Z2430⟩,⟨Z3449,(R (R Z7763 u28 28) u44 44),Z3449,Z3449⟩⟩,⟨⟨Z689,(R (R Z4783 u22 22) u76 76),Z689,Z689⟩,⟨Z1658,(R (R (R Z5604 u38 38) u53 53) u117 117),Z1658,Z1658⟩,⟨Z2633,(R (R Z6757 u4 4) u68 68),Z2633,Z2633⟩,Z3716⟩,⟨⟨(R u65 Z840 65),(R Z4932 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1868 u68 68),(R Z5736 u38 38),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R (R (R Z6859 u4 4) u44 44) u68 68),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4076,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z943 u27 27),Z4986,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1965,(R (R (R Z5784 u53 53) u106 106) u117 117),Z1965,Z1965⟩,⟨(R u121 Z2961 121),Z6889,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4396,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z1210,Z1210⟩,⟨(R Z2212 u44 44),(R (R (R Z6016 u4 4) u44 44) u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3291 126),Z7337,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z547,(R Z4650 u50 50),Z547,Z547⟩,⟨Z1562,(R (R (R Z5408 u53 53) u90 90) u117 117),Z1562,Z1562⟩,⟨Z2481,Z6652,Z2481,Z2481⟩,⟨Z3524,(R Z7851 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4845 u53 53) u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,(R (R Z5648 u53 53) u117 117),Z1741,Z1741⟩,⟨Z2662,(R (R Z6788 u4 4) u68 68),Z2662,Z2662⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4199 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1049 u53 53),(R (R (R Z5017 u53 53) u106 106) u117 117),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1996 7),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3055 121),Z6964,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4446 u50 50),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5297 u22 22),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2325,Z6188,Z2325,Z2325⟩,⟨Z3337,Z7571,Z3337,Z3337⟩⟩,⟨⟨Z635,(R (R Z4715 u53 53) u117 117),Z635,Z635⟩,⟨Z1594,(R (R (R Z5538 u38 38) u53 53) u117 117),Z1594,Z1594⟩,⟨Z2501,(R (R Z6726 u4 4) u68 68),Z2501,Z2501⟩,Z3613⟩,⟨⟨Z768,(R (R Z4867 u76 76) u106 106),Z768,Z768⟩,⟨Z1788,Z5682,Z1788,Z1788⟩,⟨(R Z2713 u120 120),(R (R Z6815 u4 4) u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4258 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1116,Z5041,Z1116,Z1116⟩,⟨Z2048,(R (R (R Z5858 u50 50) u53 53) u117 117),Z2048,Z2048⟩,⟨Z3118,Z7075,Z3118,Z3118⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1390 91),(R Z5347 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,Z6328,Z2401,Z2401⟩,⟨Z3425,(R Z7695 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4750 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1643,(R (R Z5577 u53 53) u117 117),Z1643,Z1643⟩,⟨Z2602,(R (R (R Z6744 u4 4) u44 44) u68 68),Z2602,Z2602⟩,Z3663⟩,⟨⟨Z804,(R (R (R Z4894 u53 53) u76 76) u117 117),Z804,Z804⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R Z5715 u38 38) u106 106),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R (R Z6841 u4 4) u28 28) u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R (R Z4300 u53 53) u90 90) u117 117),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1148 7),(R (R Z5225 u22 22) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R (R Z5982 u4 4) u68 68),Z2083,Z2083⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7169 u44 44),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z459,(R Z4591 u107 107),Z459,Z459⟩,⟨Z1487,(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),Z1487,Z1487⟩,⟨Z2441,Z6492,Z2441,Z2441⟩,⟨Z3456,(R Z7767 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z693,(R (R (R Z4793 u50 50) u76 76) u90 90),Z693,Z693⟩,⟨(R u1 Z1672 1),(R (R Z5619 u50 50) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,(R (R Z6761 u4 4) u68 68),Z2643,Z2643⟩,Z3735⟩,⟨⟨(R u65 Z849 65),(R (R Z4941 u38 38) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5741 u38 38) u50 50),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z2941 57),(R (R (R Z6865 u4 4) u44 44) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4084 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z4992 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1974 u118 118),(R (R (R Z5792 u53 53) u107 107) u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6899,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4414,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z6026 u4 4) u68 68),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3303 126),(R Z7388 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z599,Z4666,Z599,Z599⟩,⟨(R Z1579 u27 27),(R Z5510 u38 38),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2486,(R Z6694 u44 44),Z2486,Z2486⟩,Z3568⟩,⟨⟨(R u71 Z733 71),(R (R Z4852 u38 38) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1754,(R (R (R Z5659 u38 38) u53 53) u117 117),Z1754,Z1754⟩,⟨Z2666,(R (R Z6793 u4 4) u68 68),Z2666,Z2666⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4215 u22 22) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,(R Z5022 u107 107),Z1070,Z1070⟩,⟨(R u71 Z2012 71),Z5831,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7020,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4466,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1368 91),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2339,Z6244,Z2339,Z2339⟩,⟨Z3376,Z7613,Z3376,Z3376⟩⟩,⟨⟨Z647,(R (R Z4734 u22 22) u76 76),Z647,Z647⟩,⟨Z1603,(R (R (R Z5547 u53 53) u106 106) u117 117),Z1603,Z1603⟩,⟨Z2505,(R (R Z6732 u4 4) u68 68),Z2505,Z2505⟩,Z3618⟩,⟨⟨Z775,(R (R Z4875 u76 76) u107 107),Z775,Z775⟩,⟨(R Z1813 u107 107),(R (R Z5689 u53 53) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6822 u4 4) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4266 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u118 118),(R (R Z5047 u53 53) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2058,(R (R Z5954 u4 4) u68 68),Z2058,Z2058⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7119,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4555 u106 106) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1427 91),(R Z5355 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2413,Z6404,Z2413,Z2413⟩,⟨Z3434,(R Z7728 u44 44),Z3434,Z3434⟩⟩,⟨⟨Z680,(R (R (R Z4773 u22 22) u38 38) u76 76),Z680,Z680⟩,⟨Z1650,Z5590,Z1650,Z1650⟩,⟨(R Z2611 u118 118),(R (R Z6748 u4 4) u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3670⟩,⟨⟨Z808,(R (R Z4921 u22 22) u90 90),Z808,Z808⟩,⟨Z1852,(R (R Z5724 u38 38) u107 107),Z1852,Z1852⟩,⟨(R u56 (R u54 Z2879 54) 56),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨Z288,(R Z4310 u90 90),Z288,Z288⟩,⟨(R u71 Z1163 71),(R (R Z5237 u22 22) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R (R (R Z5990 u4 4) u28 28) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7244 u44 44),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4602 u107 107),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1497,(R (R (R Z5384 u50 50) u90 90) u107 107),Z1497,Z1497⟩,⟨(R Z2450 u107 107),Z6512,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3471,(R Z7799 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z700,(R (R Z4798 u76 76) u90 90),Z700,Z700⟩,⟨(R u65 Z1695 65),(R (R Z5628 u53 53) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2647,(R (R (R Z6769 u4 4) u28 28) u68 68),Z2647,Z2647⟩,Z3756⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4948 u53 53) u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),Z1899,Z1899⟩,⟨(R u121 Z2949 121),(R (R Z6869 u4 4) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4094,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z983 20),(R (R Z5006 u38 38) u50 50),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1981 7),(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z6925,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4422,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z6102,Z2295,Z2295⟩,⟨Z3319,(R Z7446 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z620,(R (R (R Z4679 u50 50) u53 53) u117 117),Z620,Z620⟩,⟨(R u91 Z1584 91),(R (R Z5517 u53 53) u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2490,(R (R Z6714 u4 4) u68 68),Z2490,Z2490⟩,Z3591⟩,⟨⟨(R u71 Z742 71),(R (R Z4858 u38 38) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u106 106),(R (R (R Z5668 u53 53) u106 106) u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u20 Z2676 20),(R (R (R Z6802 u4 4) u44 44) u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4227 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1075 u117 117),(R Z5030 u50 50),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2019 71),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3102,Z7056,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z368 71),Z4486,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1373 91),(R (R Z5331 u90 90) u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2346,Z6268,Z2346,Z2346⟩,⟨Z3384,(R Z7633 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z652,(R (R Z4741 u76 76) u106 106),Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5559,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z6736 u4 4) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩,⟨⟨Z779,(R Z4882 u76 76),Z779,Z779⟩,⟨(R Z1817 u107 107),(R Z5696 u50 50),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2831 56),(R (R Z6832 u4 4) u68 68),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z3907 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4276 u90 90) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5196 u22 22) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,(R (R Z5962 u4 4) u68 68),Z2071,Z2071⟩,⟨(R u126 Z3198 126),(R Z7130 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4570 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5367 u38 38) u50 50) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2423,Z6432,Z2423,Z2423⟩,⟨Z3443,(R (R Z7750 u28 28) u44 44),Z3443,Z3443⟩⟩,⟨⟨Z684,(R (R (R Z4778 u22 22) u50 50) u76 76),Z684,Z684⟩,⟨Z1654,(R (R Z5598 u38 38) u106 106),Z1654,Z1654⟩,⟨Z2620,(R (R Z6752 u4 4) u68 68),Z2620,Z2620⟩,Z3708⟩,⟨⟨(R u1 Z817 1),(R (R Z4927 u22 22) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1861,(R (R (R Z5728 u38 38) u53 53) u117 117),Z1861,Z1861⟩,⟨(R u56 Z2885 56),(R (R (R Z6852 u4 4) u44 44) u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z4007 u38 38) u76 76)⟩⟩,⟨⟨⟨Z293,Z4372,Z293,Z293⟩,⟨(R u71 Z1171 71),(R (R Z5241 u22 22) u50 50),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z6000 u4 4) u68 68),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3244,(R Z7283 u44 44),Z3244,Z3244⟩⟩,⟨⟨Z493,(R Z4619 u107 107),Z493,Z493⟩,⟨(R u126 Z1535 126),(R Z5392 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z6532,Z2454,Z2454⟩,⟨Z3505,(R Z7823 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z704,(R Z4830 u76 76),Z704,Z704⟩,⟨(R u65 Z1703 65),Z5633,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,(R (R (R Z6775 u4 4) u44 44) u68 68),Z2652,Z2652⟩,Z3760⟩,⟨⟨Z909,Z4971,Z909,Z909⟩,⟨(R Z1921 u117 117),(R (R (R Z5764 u53 53) u106 106) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2953 121),(R (R Z6875 u4 4) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4056 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4067,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R Z4982 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1955,(R (R Z5777 u50 50) u106 106),Z1955,Z1955⟩,⟨(R u121 Z2958 121),(R (R (R Z6880 u4 4) u44 44) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4387 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u56 Z1191 56),(R Z5253 u22 22),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2207,(R (R Z6010 u4 4) u68 68),Z2207,Z2207⟩,⟨Z3258,(R Z7303 u44 44),Z3258,Z3258⟩⟩,⟨⟨(R Z519 u27 27),Z4645,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1547 u90 90),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6600,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3517,(R Z7845 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4838 u38 38) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1727,(R Z5642 u50 50),Z1727,Z1727⟩,⟨Z2659,(R (R (R Z6783 u4 4) u28 28) u68 68),Z2659,Z2659⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4119,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1044 u22 22),(R Z5013 u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1992 7),(R (R Z5819 u53 53) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3045 121),Z6939,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4436 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5292 u22 22) u50 50),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6132 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3327,(R Z7479 u44 44),Z3327,Z3327⟩⟩,⟨⟨Z629,Z4702,Z629,Z629⟩,⟨(R u91 Z1590 91),(R (R Z5528 u53 53) u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2498,(R (R Z6720 u4 4) u68 68),Z2498,Z2498⟩,Z3609⟩,⟨⟨(R u71 Z751 71),(R (R Z4863 u76 76) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R (R (R Z5676 u53 53) u107 107) u117 117),Z1773,Z1773⟩,⟨Z2695,(R (R Z6811 u4 4) u68 68),Z2695,Z2695⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4240 u22 22) u53 53) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1110,(R Z5036 u50 50),Z1110,Z1110⟩,⟨(R u56 Z2036 56),(R (R (R Z5853 u50 50) u53 53) u117 117),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3115,Z7070,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z389 1),(R Z4524 u38 38),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1384 91),(R (R Z5341 u38 38) u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 Z2388 126),Z6304,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3415,(R Z7690 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z673 u30 30),(R Z4746 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1638,(R (R Z5568 u53 53) u117 117),Z1638,Z1638⟩,⟨Z2589,(R (R Z6741 u4 4) u68 68),Z2589,Z2589⟩,Z3653⟩,⟨⟨Z798,(R (R Z4889 u50 50) u76 76),Z798,Z798⟩,⟨Z1830,(R (R (R Z5711 u38 38) u50 50) u106 106),Z1830,Z1830⟩,⟨Z2869,(R (R Z6838 u4 4) u68 68),Z2869,Z2869⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4297 u53 53) u90 90) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5203 u22 22) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u120 120),(R (R Z5976 u4 4) u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3205 126),(R Z7163 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z452,(R Z4586 u106 106),Z452,Z452⟩,⟨Z1481,(R (R Z5374 u90 90) u106 106),Z1481,Z1481⟩,⟨Z2431,Z6472,Z2431,Z2431⟩,⟨Z3451,(R (R Z7764 u28 28) u44 44),Z3451,Z3451⟩⟩,⟨⟨Z690,(R (R Z4787 u76 76) u90 90),Z690,Z690⟩,⟨Z1659,(R Z5607 u38 38),Z1659,Z1659⟩,⟨Z2634,(R (R Z6758 u4 4) u68 68),Z2634,Z2634⟩,Z3719⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1869 u68 68),(R Z5737 u38 38),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u56 Z2897 56),(R (R Z6860 u4 4) u68 68),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4079 u38 38),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z954 91),(R (R Z4987 u53 53) u117 117),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1968,(R (R (R Z5785 u53 53) u106 106) u117 117),Z1968,Z1968⟩,⟨(R u121 Z2962 121),(R Z6891 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4405 u53 53) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R (R Z5269 u22 22) u106 106),Z1222,Z1222⟩,⟨Z2285,(R (R Z6020 u4 4) u68 68),Z2285,Z2285⟩,⟨(R u126 Z3293 126),Z7341,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4654,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1563,(R Z5411 u90 90),Z1563,Z1563⟩,⟨Z2482,Z6656,Z2482,Z2482⟩,⟨Z3563,Z7852,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z722 7),(R Z4848 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,(R (R Z5649 u53 53) u117 117),Z1744,Z1744⟩,⟨Z2663,(R (R (R Z6789 u4 4) u44 44) u68 68),Z2663,Z2663⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4200 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,(R Z5019 u106 106),Z1051,Z1051⟩,⟨(R u7 Z1997 7),(R Z5826 u50 50),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6972 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4450,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2332,Z6192,Z2332,Z2332⟩,⟨Z3372,Z7577,Z3372,Z3372⟩⟩,⟨⟨Z641,(R (R Z4716 u53 53) u117 117),Z641,Z641⟩,⟨Z1595,(R Z5541 u38 38),Z1595,Z1595⟩,⟨Z2502,(R (R (R Z6727 u4 4) u44 44) u68 68),Z2502,Z2502⟩,Z3614⟩,⟨⟨Z770,(R (R Z4868 u76 76) u107 107),Z770,Z770⟩,⟨Z1791,(R (R Z5683 u53 53) u117 117),Z1791,Z1791⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6816 u4 4) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4262 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R (R (R Z5043 u50 50) u53 53) u117 117),Z1119,Z1119⟩,⟨(R u56 Z2049 56),(R (R (R Z5859 u50 50) u53 53) u117 117),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3119,(R Z7078 u44 44),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z402 1),(R Z4546 u38 38),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1391 91),(R (R (R Z5348 u53 53) u90 90) u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2402,Z6340,Z2402,Z2402⟩,⟨Z3427,(R Z7696 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4768 u22 22) u76 76) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1644,(R (R Z5582 u53 53) u117 117),Z1644,Z1644⟩,⟨(R Z2607 u118 118),(R (R Z6745 u4 4) u68 68),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3665⟩,⟨⟨(R Z805 u76 76),(R Z4897 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1845,(R (R Z5716 u38 38) u106 106),Z1845,Z1845⟩,⟨(R (R Z2875 u117 117) u120 120),(R (R (R Z6842 u4 4) u28 28) u68 68),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4306 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1149 7),(R (R Z5229 u22 22) u50 50),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R (R Z5984 u4 4) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3211,Z7170,Z3211,Z3211⟩⟩,⟨⟨Z461,(R Z4595 u107 107),Z461,Z461⟩,⟨Z1490,(R (R Z5380 u90 90) u106 106),Z1490,Z1490⟩,⟨Z2443,Z6500,Z2443,Z2443⟩,⟨Z3458,(R Z7768 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z695,(R (R Z4794 u76 76) u90 90),Z695,Z695⟩,⟨(R u65 Z1689 65),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2644,(R (R Z6762 u4 4) u68 68),Z2644,Z2644⟩,Z3737⟩,⟨⟨(R u65 Z851 65),(R Z4944 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R Z5742 u38 38) u50 50),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u57 Z2945 57),(R (R Z6866 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4026 u50 50) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4086 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z971 20),Z4995,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1975 u118 118),(R Z5794 u107 107),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6905,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4416,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5275 u22 22) u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z6028 u4 4) u68 68),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3306 126),(R Z7393 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z609,Z4667,Z609,Z609⟩,⟨(R u91 Z1580 91),(R Z5511 u106 106),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2487,Z6708,Z2487,Z2487⟩,Z3569⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4853 u38 38) u50 50) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1757,(R Z5661 u38 38),Z1757,Z1757⟩,⟨(R u56 Z2671 56),(R (R Z6795 u4 4) u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4218 u22 22) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5025 u53 53) u107 107) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2013 71),(R (R Z5833 u53 53) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7032 u44 44),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4467,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1369 91),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2342,Z6248,Z2342,Z2342⟩,⟨Z3378,Z7617,Z3378,Z3378⟩⟩,⟨⟨Z649,(R Z4738 u76 76),Z649,Z649⟩,⟨Z1606,(R Z5550 u106 106),Z1606,Z1606⟩,⟨Z2506,(R (R Z6733 u4 4) u68 68),Z2506,Z2506⟩,Z3619⟩,⟨⟨Z776,(R Z4876 u76 76),Z776,Z776⟩,⟨Z1814,Z5692,Z1814,Z1814⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R (R Z6825 u4 4) u44 44) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4270 u38 38) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5052 u53 53) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2061,(R (R Z5956 u4 4) u68 68),Z2061,Z2061⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7123,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4559 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5358 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2415,Z6408,Z2415,Z2415⟩,⟨Z3437,(R Z7729 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z681,(R (R (R Z4774 u22 22) u76 76) u106 106),Z681,Z681⟩,⟨Z1651,Z5591,Z1651,Z1651⟩,⟨(R Z2612 u118 118),(R (R Z6749 u4 4) u68 68),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3689⟩,⟨⟨(R Z809 u76 76),(R Z4923 u22 22),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1855,(R Z5725 u38 38),Z1855,Z1855⟩,⟨(R u56 (R u54 Z2881 54) 56),(R (R (R Z6846 u4 4) u28 28) u68 68),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R Z4000 u76 76)⟩⟩,⟨⟨⟨Z289,(R Z4311 u90 90),Z289,Z289⟩,⟨(R u71 Z1165 71),(R (R Z5238 u22 22) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R (R (R Z5992 u4 4) u28 28) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7255 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z4607 u53 53) u107 107) u117 117),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1498,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),Z1498,Z1498⟩,⟨Z2451,Z6514,Z2451,Z2451⟩,⟨Z3472,(R Z7808 u44 44),Z3472,Z3472⟩⟩,⟨⟨Z701,(R (R (R Z4822 u53 53) u76 76) u117 117),Z701,Z701⟩,⟨(R u65 Z1698 65),Z5630,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,(R (R Z6771 u4 4) u68 68),Z2648,Z2648⟩,Z3757⟩,⟨⟨Z859,(R Z4950 u90 90),Z859,Z859⟩,⟨Z1902,(R (R Z5760 u106 106) u107 107),Z1902,Z1902⟩,⟨(R u121 Z2950 121),(R (R (R Z6870 u4 4) u44 44) u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4104,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u20 (R Z991 u4 4) 20) u28 28),(R Z5007 u38 38),(R (R u20 (R Z991 u4 4) 20) u28 28),(R (R u20 (R Z991 u4 4) 20) u28 28)⟩,⟨(R u7 Z1984 7),(R (R Z5806 u50 50) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),(R Z6928 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4430 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1244 57),(R Z5285 u22 22),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2310,Z6106,Z2310,Z2310⟩,⟨Z3320,(R Z7448 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z621,(R (R (R Z4680 u50 50) u53 53) u117 117),Z621,Z621⟩,⟨(R u91 Z1585 91),(R Z5521 u38 38),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2491,(R (R Z6715 u4 4) u68 68),Z2491,Z2491⟩,Z3593⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1763 u106 106),(R Z5670 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2683 56),(R (R Z6804 u4 4) u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4236 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,Z5031,Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z5842 u50 50),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3105,(R Z7058 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z369 71),Z4496,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1375 91),(R Z5332 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2347,Z6272,Z2347,Z2347⟩,⟨Z3385,Z7672,Z3385,Z3385⟩⟩,⟨⟨Z653,(R (R Z4742 u76 76) u107 107),Z653,Z653⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5560 u50 50),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R (R Z6737 u4 4) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩,⟨⟨Z780,(R (R Z4883 u50 50) u76 76),Z780,Z780⟩,⟨Z1818,(R (R Z5698 u53 53) u117 117),Z1818,Z1818⟩,⟨(R u56 Z2832 56),(R (R Z6834 u4 4) u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z3931 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4278 u90 90) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5198 u22 22) u90 90) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2074,(R (R Z5964 u4 4) u68 68),Z2074,Z2074⟩,⟨(R u126 Z3199 126),(R Z7134 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4575 u53 53) u106 106) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5368 u38 38) u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2425,Z6448,Z2425,Z2425⟩,⟨Z3445,(R Z7760 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z685,(R (R Z4779 u22 22) u76 76),Z685,Z685⟩,⟨Z1655,(R Z5601 u38 38),Z1655,Z1655⟩,⟨Z2623,(R (R Z6753 u4 4) u68 68),Z2623,Z2623⟩,Z3710⟩,⟨⟨(R u1 Z823 1),(R (R Z4928 u22 22) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1865,(R Z5730 u38 38),Z1865,Z1865⟩,⟨(R u56 Z2888 56),(R (R Z6856 u4 4) u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4010 u76 76) u106 106)⟩⟩,⟨⟨⟨Z294,(R Z4379 u38 38),Z294,Z294⟩,⟨(R u71 Z1172 71),(R Z5242 u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6002 u4 4) u68 68),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3246,(R Z7288 u44 44),Z3246,Z3246⟩⟩,⟨⟨Z497,Z4623,Z497,Z497⟩,⟨(R u126 Z1536 126),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2463,(R Z6562 u28 28),Z2463,Z2463⟩,⟨Z3506,Z7826,Z3506,Z3506⟩⟩,⟨⟨Z705,(R (R Z4832 u50 50) u76 76),Z705,Z705⟩,⟨(R u65 Z1704 65),(R (R Z5634 u53 53) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,(R (R Z6777 u4 4) u68 68),Z2655,Z2655⟩,Z3762⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4973 u50 50),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R Z5766 u106 106),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2954 121),(R (R Z6876 u4 4) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4058 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4068,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4983,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1957,(R (R (R Z5779 u53 53) u106 106) u117 117),Z1957,Z1957⟩,⟨(R u121 Z2959 121),(R (R Z6881 u4 4) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4391,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1199 20),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2209,(R (R Z6012 u4 4) u68 68),Z2209,Z2209⟩,⟨Z3259,Z7305,Z3259,Z3259⟩⟩,⟨⟨(R u91 Z531 91),Z4646,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1553,(R (R Z5406 u50 50) u90 90),Z1553,Z1553⟩,⟨(R (R Z2479 u44 44) u64 64),Z6632,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3519,Z7846,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4839 u76 76) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z5643 u53 53) u117 117),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2660,(R (R Z6785 u4 4) u68 68),Z2660,Z2660⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4190 u22 22) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5015 u50 50) u106 106),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u7 Z1993 7),Z5821,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),(R Z6942 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,Z4439,Z334,Z334⟩,⟨(R u121 Z1279 121),(R Z5293 u22 22),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2321 u61 61),(R Z6154 u44 44),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3333,(R Z7483 u44 44),Z3333,Z3333⟩⟩,⟨⟨Z631,Z4704,Z631,Z631⟩,⟨(R u91 Z1591 91),(R (R Z5532 u38 38) u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2499,(R (R (R Z6721 u4 4) u28 28) u68 68),Z2499,Z2499⟩,Z3610⟩,⟨⟨Z758,(R (R (R (R Z4864 u53 53) u76 76) u106 106) u117 117),Z758,Z758⟩,⟨Z1779,(R Z5679 u107 107),Z1779,Z1779⟩,⟨Z2700,(R (R Z6813 u4 4) u68 68),Z2700,Z2700⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4251 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,Z5037,Z1113,Z1113⟩,⟨(R u56 Z2038 56),(R Z5855 u50 50),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3116,Z7071,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z392 1),(R Z4526 u38 38),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1388 91),(R Z5344 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u126 Z2390 126),Z6308,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3422,(R Z7692 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z674 u46 46),(R (R (R Z4747 u53 53) u76 76) u117 117),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1640,(R (R (R Z5573 u50 50) u53 53) u117 117),Z1640,Z1640⟩,⟨Z2590,(R (R Z6742 u4 4) u68 68),Z2590,Z2590⟩,Z3656⟩,⟨⟨Z799,(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117),Z799,Z799⟩,⟨(R Z1839 u44 44),(R (R Z5712 u38 38) u106 106),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2872 u117 117) u120 120),(R (R (R Z6839 u4 4) u28 28) u68 68),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,(R (R Z3982 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4298 u53 53) u90 90) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u120 120),(R (R Z5978 u4 4) u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3206 126),(R Z7167 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z453,(R Z4587 u106 106),Z453,Z453⟩,⟨Z1484,(R (R (R Z5376 u50 50) u90 90) u106 106),Z1484,Z1484⟩,⟨Z2435,Z6476,Z2435,Z2435⟩,⟨Z3452,(R (R Z7765 u28 28) u44 44),Z3452,Z3452⟩⟩,⟨⟨Z691,(R (R (R Z4790 u76 76) u90 90) u107 107),Z691,Z691⟩,⟨(R u1 Z1663 1),(R (R (R Z5613 u53 53) u106 106) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2640,(R (R Z6759 u4 4) u68 68),Z2640,Z2640⟩,Z3722⟩,⟨⟨(R u65 Z845 65),(R Z4939 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1870 u68 68),(R (R Z5738 u38 38) u50 50),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R u56 Z2903 56) u64 64),(R (R Z6861 u4 4) u68 68),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4082 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),Z4990,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1971 u118 118),(R Z5789 u107 107),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2963 121),Z6894,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4407 u53 53) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5271 u22 22) u50 50) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z6022 u4 4) u68 68),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3294 126),(R Z7343 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R (R Z4658 u53 53) u117 117),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨(R Z1574 u27 27),(R (R (R Z5413 u53 53) u90 90) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2484,Z6672,Z2484,Z2484⟩,Z3564⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4849 u38 38) u76 76) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1750,(R (R Z5653 u38 38) u106 106),Z1750,Z1750⟩,⟨Z2664,(R (R Z6790 u4 4) u68 68),Z2664,Z2664⟩,Z3833⟩⟩,⟨⟨⟨Z35,(R Z4203 u22 22),Z35,Z35⟩,⟨Z1054,(R Z5020 u106 106),Z1054,Z1054⟩,⟨(R u71 Z2007 71),(R Z5827 u50 50),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6976,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4454 u53 53) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5301 u22 22) u50 50),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2334,Z6224,Z2334,Z2334⟩,⟨Z3373,Z7581,Z3373,Z3373⟩⟩,⟨⟨Z644,(R (R Z4719 u53 53) u117 117),Z644,Z644⟩,⟨(R u91 Z1597 91),(R (R Z5542 u106 106) u107 107),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2503,(R (R Z6729 u4 4) u68 68),Z2503,Z2503⟩,Z3615⟩,⟨⟨Z771,(R (R Z4869 u76 76) u107 107),Z771,Z771⟩,⟨Z1794,Z5686,Z1794,Z1794⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6817 u4 4) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4263 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5045 u50 50),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2052 u38 38),(R (R Z5864 u53 53) u117 117),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3120,Z7080,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z415 65),(R Z4549 u38 38),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1392 91),(R (R Z5352 u38 38) u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2404,Z6384,Z2404,Z2404⟩,⟨Z3430,(R Z7723 u44 44),Z3430,Z3430⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4770 u22 22) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1646,(R (R Z5583 u53 53) u117 117),Z1646,Z1646⟩,⟨(R Z2608 u118 118),(R (R Z6746 u4 4) u68 68),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3666⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4899 u53 53) u76 76) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1846,(R (R Z5717 u38 38) u107 107),Z1846,Z1846⟩,⟨(R Z2876 u120 120),(R (R (R Z6843 u4 4) u28 28) u68 68),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z4307 u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u71 Z1158 71),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R (R Z5986 u4 4) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,(R Z7192 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4596 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1495,(R (R Z5381 u90 90) u106 106),Z1495,Z1495⟩,⟨(R Z2448 u107 107),Z6504,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3469,(R Z7791 u44 44),Z3469,Z3469⟩⟩,⟨⟨Z696,(R (R (R (R Z4795 u53 53) u76 76) u90 90) u117 117),Z696,Z696⟩,⟨(R u65 Z1692 65),Z5625,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,(R (R Z6764 u4 4) u68 68),Z2645,Z2645⟩,Z3741⟩,⟨⟨(R u65 Z853 65),(R (R Z4946 u50 50) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1897 u53 53),(R (R (R Z5748 u38 38) u53 53) u117 117),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2947 57),(R (R Z6867 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4088 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z974 20),Z4997,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1976 u118 118),(R (R Z5796 u50 50) u107 107),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3018,Z6920,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),Z4418,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5277 u22 22) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6056,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R Z3315 u120 120),(R Z7440 u44 44),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z615,Z4670,Z615,Z615⟩,⟨Z1582,Z5513,Z1582,Z1582⟩,⟨Z2488,Z6710,Z2488,Z2488⟩,Z3570⟩,⟨⟨(R u71 Z739 71),(R (R Z4854 u38 38) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1759 u106 106),(R Z5664 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2672 56),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4219 u22 22) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1073 u117 117),(R Z5028 u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2016 71),(R (R Z5834 u53 53) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7043 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4474 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1370 91),(R (R (R Z5309 u22 22) u53 53) u117 117),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2344,Z6252,Z2344,Z2344⟩,⟨Z3380,Z7622,Z3380,Z3380⟩⟩,⟨⟨Z650,(R Z4739 u76 76),Z650,Z650⟩,⟨Z1614,(R Z5551 u107 107),Z1614,Z1614⟩,⟨Z2507,(R (R Z6734 u4 4) u68 68),Z2507,Z2507⟩,Z3620⟩,⟨⟨Z777,(R (R Z4877 u50 50) u76 76),Z777,Z777⟩,⟨(R Z1815 u107 107),(R Z5693 u50 50),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2825,(R (R Z6827 u4 4) u68 68),Z2825,Z2825⟩,Z3886⟩⟩,⟨⟨⟨Z194,(R (R Z4274 u90 90) u106 106),Z194,Z194⟩,⟨(R Z1128 u118 118),(R (R Z5053 u53 53) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2067,(R (R Z5958 u4 4) u68 68),Z2067,Z2067⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7124 u44 44),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4562 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R (R (R Z5359 u53 53) u90 90) u117 117),Z1447,Z1447⟩,⟨Z2417,Z6416,Z2417,Z2417⟩,⟨Z3439,Z7730,Z3439,Z3439⟩⟩,⟨⟨Z682,(R (R Z4776 u22 22) u76 76),Z682,Z682⟩,⟨Z1652,Z5593,Z1652,Z1652⟩,⟨Z2613,(R (R Z6750 u4 4) u68 68),Z2613,Z2613⟩,Z3696⟩,⟨⟨(R Z810 u76 76),(R Z4924 u22 22),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1856,(R (R Z5726 u38 38) u50 50),Z1856,Z1856⟩,⟨(R u56 (R u54 Z2882 54) 56),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨Z291,Z4370,Z291,Z291⟩,⟨(R u71 Z1167 71),(R Z5239 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),(R (R Z5996 u4 4) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7274 u44 44),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4614 u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1499,(R (R Z5389 u90 90) u107 107),Z1499,Z1499⟩,⟨(R Z2452 u107 107),Z6516,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3500,(R Z7813 u44 44),Z3500,Z3500⟩⟩,⟨⟨Z702,(R (R Z4828 u76 76) u106 106),Z702,Z702⟩,⟨(R u65 Z1700 65),Z5631,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R (R Z6772 u4 4) u68 68),Z2649,Z2649⟩,Z3758⟩,⟨⟨Z864,(R Z4951 u90 90),Z864,Z864⟩,⟨Z1919,(R (R Z5762 u50 50) u106 106),Z1919,Z1919⟩,⟨(R u121 Z2951 121),(R (R Z6872 u4 4) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4054 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4107 u53 53) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R (R Z5008 u38 38) u53 53) u117 117),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨(R u7 Z1986 7),(R (R (R Z5807 u53 53) u107 107) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),Z6930,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4431 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),(R (R Z5286 u22 22) u50 50),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6110,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3321,(R Z7450 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z625,(R Z4686 u50 50),Z625,Z625⟩,⟨(R u91 Z1586 91),(R Z5522 u106 106),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2493,(R (R Z6716 u4 4) u68 68),Z2493,Z2493⟩,Z3595⟩,⟨⟨(R u71 Z746 71),(R (R Z4860 u76 76) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u106 106),(R Z5671 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R Z6805 u4 4) u68 68),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4237 u22 22) u53 53) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1104,(R (R Z5032 u53 53) u117 117),Z1104,Z1104⟩,⟨(R u71 Z2022 71),(R (R Z5843 u53 53) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3106,Z7061,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4498 u53 53) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1376 91),(R (R Z5334 u50 50) u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u126 Z2377 126),Z6276,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3386,(R Z7683 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z654,(R Z4743 u76 76),Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5562 u53 53) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩,⟨⟨Z787,(R Z4884 u76 76),Z787,Z787⟩,⟨Z1819,Z5701,Z1819,Z1819⟩,⟨(R u56 Z2833 56),(R (R (R Z6835 u4 4) u44 44) u68 68),(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5199 u22 22) u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2077 u120 120),(R (R Z5968 u4 4) u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3200 126),(R Z7135 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4576 u53 53) u106 106) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2426,Z6452,Z2426,Z2426⟩,⟨Z3446,(R Z7761 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z686,(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117),Z686,Z686⟩,⟨Z1656,(R (R Z5602 u38 38) u50 50),Z1656,Z1656⟩,⟨Z2629,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2629,Z2629⟩,Z3713⟩,⟨⟨(R u1 Z825 1),(R Z4930 u22 22),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1866 u68 68),(R (R Z5732 u38 38) u50 50),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R (R Z6857 u4 4) u68 68),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R (R Z4011 u76 76) u106 106)⟩⟩,⟨⟨⟨Z295,(R Z4382 u106 106),Z295,Z295⟩,⟨(R u71 Z1174 71),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6004 u4 4) u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3247,Z7295,Z3247,Z3247⟩⟩,⟨⟨Z500,(R Z4628 u50 50),Z500,Z500⟩,⟨(R u126 Z1541 126),(R Z5395 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6576,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3509,(R Z7827 u44 44),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z707 7),(R Z4833 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,Z5637,Z1706,Z1706⟩,⟨Z2656,(R (R Z6779 u4 4) u68 68),Z2656,Z2656⟩,Z3763⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4975 u53 53) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),(R (R (R Z5770 u53 53) u106 106) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2955 121),(R (R Z6877 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4059 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30105 ok30105)
