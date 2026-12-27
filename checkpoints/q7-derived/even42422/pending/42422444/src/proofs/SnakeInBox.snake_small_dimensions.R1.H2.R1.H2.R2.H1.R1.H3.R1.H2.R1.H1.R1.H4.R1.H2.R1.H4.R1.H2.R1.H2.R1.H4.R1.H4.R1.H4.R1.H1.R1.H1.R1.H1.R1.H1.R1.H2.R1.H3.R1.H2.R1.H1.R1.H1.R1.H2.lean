import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s9918 : Store4 := (node (node (node (node (node (lf 286725) (lf 893029) (lf 1704059) (lf 286725)) (node (lf 1335331) (lf 3162391) (lf 1335331) (lf 1335331)) (node (lf 1531963) (lf 5771788316) (lf 1531963) (lf 1531963)) (node (lf 14027423888) (lf 112156629106740) (lf 14027423888) (lf 14027423888))) (node (node (lf 9740205138888510980100) (lf 1007735) (lf 108861046964236) (lf 9740205138888510980100)) (node (lf 15302230181) (lf 3162439) (lf 15302230181) (lf 15302230181)) (node (lf 4765294659) (lf 786460) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 1026920777310273590) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187975) (lf 8121147479) (lf 104464745218086) (lf 1187975)) (node (lf 1417261) (lf 3285391) (lf 1417261) (lf 1417261)) (node (lf 1477237857281687560) (lf 126450682888232) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 108203214782563847118798918) (lf 112157300195400) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10256632915856606773254) (lf 2105581) (lf 1704004) (lf 10256632915856606773254)) (node (lf 4362477609) (lf 3441021) (lf 4362477609) (lf 4362477609)) (node (lf 7449731147) (lf 11543150636) (lf 7449731147) (lf 7449731147)) (node (lf 66527500738601) (lf 868438) (lf 66527500738601) (lf 66527500738601)))) (node (node (node (lf 106663500660870) (lf 7315693613) (lf 262152) (lf 106663500660870)) (node (lf 12013838499) (lf 3244331) (lf 12013838499) (lf 12013838499)) (node (lf 12953559227) (lf 918834384642424860) (lf 12953559227) (lf 12953559227)) (node (lf 14966939803) (lf 8053768244) (lf 14966939803) (lf 14966939803))) (node (node (lf 614411) (lf 1007667) (lf 91269800181786) (lf 614411)) (node (lf 126455045701766) (lf 3490135) (lf 126455045701766) (lf 126455045701766)) (node (lf 55530236715075) (lf 983068) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007363) (lf 12214796342) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695879) (lf 16577781943) (lf 13960003622) (lf 1695879)) (node (lf 97318390292621) (lf 3252619) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 112158239719464) (lf 13893214411) (lf 13893214411)) (node (lf 135805324288199) (lf 15301640264) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 51129505521677) (lf 2105536) (lf 13960265798) (lf 51129505521677)) (node (lf 3691421747) (lf 3383707) (lf 3691421747) (lf 3691421747)) (node (lf 14027448523) (lf 918828889097732140) (lf 14027448523) (lf 14027448523)) (node (lf 15638249700) (lf 983136) (lf 15638249700) (lf 15638249700)))) (node (node (node (lf 4630618117) (lf 15906480301) (lf 11811553288) (lf 4630618117)) (node (lf 29140078370853) (lf 3391797) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015844192414) (lf 12214255644) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510321741) (lf 868404) (lf 6510321741) (lf 6510321741))) (node (node (lf 1663115) (lf 2023651) (lf 557088) (lf 1663115)) (node (lf 26940786647049) (lf 3391845) (lf 26940786647049) (lf 26940786647049)) (node (lf 98530627489893313900199942) (lf 4832264232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 112162668904506) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2214731789) (lf 206716307161204) (lf 7305703380186586021930) (lf 2214731789)) (node (lf 3288719403) (lf 3449251) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 125352379449384) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274597) (lf 13690994764) (lf 7047274597) (lf 7047274597))) (node (node (lf 6375612447) (lf 3211529) (lf 13960298570) (lf 6375612447)) (node (lf 12282388643) (lf 3489988636) (lf 12282388643) (lf 12282388643)) (node (lf 13893198023) (lf 11543511084) (lf 13893198023) (lf 13893198023)) (node (lf 61030076604459) (lf 15301804132) (lf 61030076604459) (lf 61030076604459)))) (node (node (node (lf 581639) (lf 16040902862) (lf 15570108424) (lf 581639)) (node (lf 55528894275589) (lf 3350935) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115624304816) (lf 6443040796) (lf 106115624304816) (lf 106115624304816)) (node (lf 193520556802080) (lf 100062672257078) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 112711552868493) (lf 991349) (lf 127554355527716) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 3408231) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 126457663250566) (lf 100062001020968) (lf 126457663250566) (lf 126457663250566)) (node (lf 127558718603428) (lf 112163071557696) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 3288604689) (lf 1007725) (lf 8781541985277836836906) (lf 3288604689)) (node (lf 7449468971) (lf 3187075) (lf 7449468971) (lf 7449468971)) (node (lf 129756131049612) (lf 983080) (lf 129756131049612) (lf 129756131049612)) (node (lf 7047274537) (lf 13691076684) (lf 7047274537) (lf 7047274537))) (node (node (lf 14966579355) (lf 3326221) (lf 8781695123058330501190) (lf 14966579355)) (node (lf 1499191) (lf 327708) (lf 1499191) (lf 1499191)) (node (lf 14027440332) (lf 100062001020980) (lf 14027440332) (lf 14027440332)) (node (lf 893035) (lf 1007624) (lf 893035) (lf 893035))))) (node (node (node (node (lf 548883) (lf 893005) (lf 9395339272) (lf 548883)) (node (lf 2885984291) (lf 3227927) (lf 2885984291) (lf 2885984291)) (node (lf 105015911211163) (lf 6442876956) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232641372183) (lf 112157300195380) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 106507) (lf 974947) (lf 13959790604) (lf 106507)) (node (lf 56628540153895) (lf 3457353) (lf 56628540153895) (lf 56628540153895)) (node (lf 13624729795) (lf 15301640220) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 12214599734) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302673) (lf 8121147447) (lf 11140628518) (lf 1302673)) (node (lf 26941055131661) (lf 3457393) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 8053653544) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 13690830920) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10256777031044682629126) (lf 2105533) (lf 14898937924) (lf 10256777031044682629126)) (node (lf 91880723694654925561987088) (lf 3473789) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6375989319) (lf 105564659515436) (lf 6375989319) (lf 6375989319)) (node (lf 8121032777) (lf 983126) (lf 8121032777) (lf 8121032777)))) (node (node (node (lf 872488965) (lf 7315497005) (lf 11006148616) (lf 872488965)) (node (lf 15235063971) (lf 3309867) (lf 15235063971) (lf 15235063971)) (node (lf 12685107373) (lf 100062001020956) (lf 12685107373) (lf 12685107373)) (node (lf 1818826) (lf 786484) (lf 1818826) (lf 1818826))) (node (node (lf 1155211) (lf 811059) (lf 10335322138) (lf 1155211)) (node (lf 26940786663461) (lf 3318163) (lf 26940786663461) (lf 26940786663461)) (node (lf 55530505183301) (lf 918828887084204072) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 918836585008037946) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695903) (lf 16577773750) (lf 122056931524646) (lf 1695903)) (node (lf 95119232770189) (lf 3375481) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980291) (lf 13690830888) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394278) (lf 868424) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214846491) (lf 3227907) (lf 122059079008326) (lf 2214846491)) (node (lf 3959857203) (lf 102260353220615) (lf 3959857203) (lf 3959857203)) (node (lf 14027448519) (lf 918828890037256236) (lf 14027448519) (lf 14027448519)) (node (lf 15638249700) (lf 1035953266674679908) (lf 15638249700) (lf 15638249700)))) (node (node (node (lf 73735) (lf 7449960551) (lf 13288128520) (lf 73735)) (node (lf 55528357437477) (lf 3424565) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581121) (lf 918836583665713180) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 983092) (lf 6510321693) (lf 6510321693))) (node (node (lf 42334217805837) (lf 2023603) (lf 13288128544) (lf 42334217805837)) (node (lf 57727649128457) (lf 3424613) (lf 57727649128457) (lf 57727649128457)) (node (lf 127007486173379) (lf 112155286732840) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304034852) (lf 12483035194) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 3288473613) (lf 206716307144808) (lf 11409063978) (lf 3288473613)) (node (lf 3288719399) (lf 3473785) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 15301640232) (lf 114912724082829) (lf 114912724082829)) (node (lf 57731273498665) (lf 125358016593996) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2080595991) (lf 3227913) (lf 15570960488) (lf 2080595991)) (node (lf 1387172460461703204) (lf 100059182333980) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14966972619) (lf 125355869110316) (lf 14966972619) (lf 14966972619)) (node (lf 109412288176133265261609034) (lf 15435907174) (lf 109412288176133265261609034) (lf 109412288176133265261609034)))) (node (node (node (lf 1368199) (lf 202317522370664) (lf 15972810760) (lf 1368199)) (node (lf 125905692565667) (lf 3522881) (lf 125905692565667) (lf 125905692565667)) (node (lf 140750441922736) (lf 589852) (lf 140750441922736) (lf 140750441922736)) (node (lf 6913040483) (lf 12214403126) (lf 6913040483) (lf 6913040483))) (node (node (lf 94567664820362) (lf 958565) (lf 8781695104366632828964) (lf 94567664820362)) (node (lf 102815948431523) (lf 3457383) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035941177349128326) (lf 12214255656) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129757741858980) (lf 12885770304) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 14026940557) (lf 1007709) (lf 11811717168) (lf 14026940557)) (node (lf 4362477615) (lf 3219847) (lf 4362477615) (lf 4362477615)) (node (lf 129756332400780) (lf 918828887084269612) (lf 129756332400780) (lf 129756332400780)) (node (lf 8121032805) (lf 13691191372) (lf 8121032805) (lf 8121032805))) (node (node (lf 14966841503) (lf 3162383) (lf 14966841503) (lf 14966841503)) (node (lf 104465887019174) (lf 918828887084204060) (lf 104465887019174) (lf 104465887019174)) (node (lf 114912791199888) (lf 12214255668) (lf 114912791199888) (lf 114912791199888)) (node (lf 7315742821) (lf 958496) (lf 7315742821) (lf 7315742821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 892973) (lf 180232) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 3277089) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844221098) (lf 8053489692) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12618104422856248672326) (lf 112158239719476) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 221195) (lf 974899) (lf 11140382742) (lf 221195)) (node (lf 88859811084653856798556166) (lf 3342667) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15235342531) (lf 15435874332) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 125356540198966) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695889) (lf 7986798679) (lf 108862791794726) (lf 1695889)) (node (lf 11068532859376786292772) (lf 3482023) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12175202411205714526218) (lf 589864) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 128108608643271) (lf 786504) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 102265185853578) (lf 1941693) (lf 15570108484) (lf 102265185853578)) (node (lf 106114751766673) (lf 3506557) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731143) (lf 94565114118188) (lf 7449731143) (lf 7449731143)) (node (lf 8121032745) (lf 15301640288) (lf 8121032745) (lf 8121032745)))) (node (node (node (lf 2483101701) (lf 15906676941) (lf 11140382728) (lf 2483101701)) (node (lf 11476983971) (lf 3457325) (lf 11476983971) (lf 11476983971)) (node (lf 12953559213) (lf 1026920777309929500) (lf 12953559213) (lf 12953559213)) (node (lf 1818778) (lf 15301640244) (lf 1818778) (lf 1818778))) (node (node (lf 1269899) (lf 679987) (lf 108861986488346) (lf 1269899)) (node (lf 22542605918217) (lf 3490145) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953832472922519257092) (lf 94565113888808) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876069) (lf 918836585679126586) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 1693419988264583272) (lf 127554489745446) (lf 1187857)) (node (lf 8707709976289488486564) (lf 3408249) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 927853687049044106) (lf 704552) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076843046387410583718) (lf 983112) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214846487) (lf 3482023) (lf 127556637229126) (lf 2214846487)) (node (lf 3557187603) (lf 1105992) (lf 3557187603) (lf 3557187603)) (node (lf 14966989007) (lf 94566053756972) (lf 14966989007) (lf 14966989007)) (node (lf 1908966) (lf 125352379498596) (lf 1908966) (lf 1908966)))) (node (node (node (lf 188423) (lf 1958118) (lf 1703944) (lf 188423)) (node (lf 55528894308389) (lf 3473717) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356162593) (lf 102261024309276) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241755165) (lf 837769594302578742) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000833945388945089052676) (lf 1859763) (lf 91270471270436) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 3457381) (lf 1400875) (lf 1400875)) (node (lf 113263053914246) (lf 426024) (lf 113263053914246) (lf 113263053914246)) (node (lf 129757943210210) (lf 12483117114) (lf 129757943210210) (lf 129757943210210))) (node (node (lf 2214731785) (lf 1007723) (lf 108863060230186) (lf 2214731785)) (node (lf 4228259887) (lf 3506553) (lf 4228259887) (lf 4228259887)) (node (lf 129756332400842) (lf 126451891093544) (lf 129756332400842) (lf 129756332400842)) (node (lf 8121032807) (lf 126457528238156) (lf 8121032807) (lf 8121032807))) (node (node (lf 6375596055) (lf 3260681) (lf 15973613678) (lf 6375596055)) (node (lf 169332575739954) (lf 112155286634524) (lf 169332575739954) (lf 169332575739954)) (node (lf 14966972615) (lf 11543593004) (lf 14966972615) (lf 14966972615)) (node (lf 109412288176133265261609002) (lf 15436021862) (lf 109412288176133265261609002) (lf 109412288176133265261609002)))) (node (node (node (lf 1630343) (lf 1657385143260479536) (lf 91268860657676) (lf 1630343)) (node (lf 11544076450) (lf 3547567) (lf 11544076450) (lf 11544076450)) (node (lf 140750441906352) (lf 112157300195356) (lf 140750441906352) (lf 140750441906352)) (node (lf 7181475939) (lf 918834385984782390) (lf 7181475939) (lf 7181475939))) (node (node (lf 81605370723245044590002182) (lf 958517) (lf 93469628776486) (lf 81605370723245044590002182)) (node (lf 94569476931722) (lf 3391851) (lf 94569476931722) (lf 94569476931722)) (node (lf 40136939708425) (lf 12885426216) (lf 40136939708425) (lf 40136939708425)) (node (lf 129757943210148) (lf 12885884992) (lf 129757943210148) (lf 129757943210148))) (node (node (lf 14027202705) (lf 893021) (lf 108863462883376) (lf 14027202705)) (node (lf 3288703017) (lf 3391869) (lf 3288703017) (lf 3288703017)) (node (lf 5302214727) (lf 94565113954348) (lf 5302214727) (lf 5302214727)) (node (lf 7047258185) (lf 15301640278) (lf 7047258185) (lf 7047258185))) (node (node (lf 53330676293661) (lf 3244303) (lf 53330676293661) (lf 53330676293661)) (node (lf 1107989974220161190) (lf 100059182432284) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 114912791199888) (lf 12885426228) (lf 114912791199888) (lf 114912791199888)) (node (lf 7315742797) (lf 1044925281758674980) (lf 7315742797) (lf 7315742797))))) (node (node (node (node (lf 1597603) (lf 7315693645) (lf 10334978056) (lf 1597603)) (node (lf 11476967587) (lf 3227943) (lf 11476967587) (lf 11476967587)) (node (lf 846779546229620890) (lf 426012) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12618104419007622332438) (lf 13690830900) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 352267) (lf 1007699) (lf 557078) (lf 352267)) (node (lf 100066766635142) (lf 3359063) (lf 100066766635142) (lf 100066766635142)) (node (lf 124258371551427) (lf 868380) (lf 124258371551427) (lf 124258371551427)) (node (lf 15369789603) (lf 12214681654) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695883) (lf 7986798647) (lf 111061815083046) (lf 1695883)) (node (lf 11068532859376786243596) (lf 3391859) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 113813212455107) (lf 112156629106728) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407277777095) (lf 125352379449416) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 18143888236557) (lf 17181802684) (lf 15972810820) (lf 18143888236557)) (node (lf 1466419) (lf 3539325) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 11543314476) (lf 7449862223) (lf 7449862223)) (node (lf 7047028777) (lf 868448) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 4630585349) (lf 15906676909) (lf 11408850952) (lf 4630585349)) (node (lf 1351717) (lf 3244337) (lf 1351717) (lf 1351717)) (node (lf 106115691405495) (lf 100062672109596) (lf 106115691405495) (lf 106115691405495)) (node (lf 1654938) (lf 15435874356) (lf 1654938) (lf 1654938))) (node (node (lf 1400971) (lf 111830139851395718072385586) (lf 11140382752) (lf 1400971)) (node (lf 26940786663433) (lf 3514795) (lf 26940786663433) (lf 26940786663433)) (node (lf 56630687899719) (lf 11543085096) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280644) (lf 918836586618650682) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1140957193) (lf 1693419988264583272) (lf 130853024677926) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 3424633) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 1035953265466703912) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 13690912844) (lf 1908841) (lf 1908841))) (node (node (lf 4228128799) (lf 3178761) (lf 130855172161606) (lf 4228128799)) (node (lf 12550856883) (lf 9329115242) (lf 12550856883) (lf 12550856883)) (node (lf 16040730831) (lf 94566053838892) (lf 16040730831) (lf 16040730831)) (node (lf 1908964) (lf 15301689444) (lf 1908964) (lf 1908964)))) (node (node (node (lf 319495) (lf 1958094) (lf 14898937864) (lf 319495)) (node (lf 55528894341157) (lf 3522869) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926222913568) (lf 112155286896668) (lf 175926222913568) (lf 175926222913568)) (node (lf 14966964382) (lf 7527136373262611120182) (lf 14966964382) (lf 14966964382))) (node (node (lf 81000834017446539126980612) (lf 16510632114) (lf 96768029491236) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 3539301) (lf 58827831877675) (lf 58827831877675)) (node (lf 126457193447558) (lf 100060390408232) (lf 126457193447558) (lf 126457193447558)) (node (lf 1062977070778040484) (lf 12483231802) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 3288473609) (lf 1007675) (lf 13960036394) (lf 3288473609)) (node (lf 7449485359) (lf 3539321) (lf 7449485359) (lf 7449485359)) (node (lf 1062963875027697804) (lf 868392) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7047274569) (lf 112158239965260) (lf 7047274569) (lf 7047274569))) (node (node (lf 12819095707) (lf 3178765) (lf 1044949476047650886) (lf 12819095707)) (node (lf 169332575739940) (lf 6442778652) (lf 169332575739940) (lf 169332575739940)) (node (lf 16040714439) (lf 11543707692) (lf 16040714439) (lf 16040714439)) (node (lf 109412288167125515646877738) (lf 983146) (lf 109412288167125515646877738) (lf 109412288167125515646877738)))) (node (node (node (lf 9740061023700435124228) (lf 202317388120112) (lf 9395798028) (lf 9740061023700435124228)) (node (lf 15302172834) (lf 3195205) (lf 15302172834) (lf 15302172834)) (node (lf 1597507) (lf 13690830876) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 12214517814) (lf 6778806339) (lf 6778806339))) (node (node (lf 1187979) (lf 8121147495) (lf 96768163708966) (lf 1187979)) (node (lf 102266058326154) (lf 3457387) (lf 102266058326154) (lf 102266058326154)) (node (lf 57729259970569) (lf 125351037042728) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 112156629106760) (lf 1892455) (lf 1892455))) (node (node (lf 1812127763) (lf 1711434936395595868) (lf 8781541988576371720240) (lf 1812127763)) (node (lf 4362477613) (lf 3416479) (lf 4362477613) (lf 4362477613)) (node (lf 6375989323) (lf 94566053478444) (lf 6375989323) (lf 6375989323)) (node (lf 7047258153) (lf 15435874390) (lf 7047258153) (lf 7047258153))) (node (node (lf 10625612834976808796176) (lf 3293455) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 135252682399910) (lf 112155286732828) (lf 135252682399910) (lf 135252682399910)) (node (lf 14027440272) (lf 589876) (lf 14027440272) (lf 14027440272)) (node (lf 7315742765) (lf 1007684) (lf 7315742765) (lf 7315742765))))))
set_option maxRecDepth 524288 in
private def p9918 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd860fc820307ad03160d281b4816f02dc062435d825e0f8a1adc25704aa0ed219bc453081e04f422a403d830600f2078c14b02a9020e041818e815b09240788236815702ac20580ad086905ee048811081e303c400440ab81560cda0b6c16d02f502ae05880ab08190cde21f80ad082104c60ce81308383084c0e042c787a206c205ec1a901790a260d882b5093d009e0688026848f08ec2494209812e12541b041f584260e3a0e1c1f90411028e0d082470426028c0e141e78476128a0b9c1e501c2079a0abc1e5066d02e612a83f6810705cc05440058106001414480b8821b068c0dc404786b60dd41ae403f83460432018c2c7052e03cc114822503e900ae0158031007e011c0ab41f38342084c0f9433183c60794198438384720cfa1bac20b07050b1e16b82c686d3016c0bf422d83f20dd20e6c1f906d1072e11680f481cf039c07940fd821e03f20bbc1cd039605dc09a447f81221292237c20d03750dd6102837486d3080c1028368886f090c1d343df88fe0b34115846e87a3089421b4381878e094a104c37504120fba190c23903e90c7e11f824107bd093e11c824e85ef065417b430386060f440ca8320860706440c9831e85ff0bfc1c0819506050bfe0c8819305fd129e14b822501e5125604a832e88f7125423d44a581d203ca241c48304bd0d6e0ff81fd06b5128e12a819d03f6121e24381b0892b03a424a439f84860e7a0ccc07d0331128624d81bc89270804249407783f601da249c1db067d122614e814d059a1224251824c87db067415f43c784fa0b320e0c12f03810dee250847a868308041f6433f8926094a171c24306f50b7612a839084a301f412840538046014a15fc201057d03f607780fc857f025415f41e7843e0b8c12941dd83ba079a154c1d503ca0d02145c1e7078e079419f41e783ce078c1a841ab80f2019205ec1ab0011023604680bc84a30b740cc402781720a2c013406380ea060c031411781be045a0c2c241030a0aa4128449f85a6094a241c29701ed0126126848501e9010602f8482803b00740248041093d128e11280f489430b341488482893f05fc20a449d833a07ec0d8449b83de07b40d181ba806b009401a427d852203da00ec01d04fa11a4039c13d08c100f6039803c892b0b34237c29101e5119e0708116886f12540794121824204b2056c0af015a10da13ec049008205fa029c0d700a609f2082c1090209106e233841b027a11ba19ec23d067912662068443027a1112133c20f04cd125e0d88495856a0a52241c0e901e90cf6149811085cf0b341488110857f077c0d8427f806200b40c7415f857e07ca02fc29700bd055e0bf815680bf0b5c126401b811a006a013c02701a209fa01ec05f007900a6014815f04f502ce059844c8207040c03242e582ee04e210ec21d05c709b416942dd855a0b7201ec01500790b860d4810d849208da072c0e5021a084401c80ce820b043c077810485bf016c0be42db847a09aa16cc26b04da087a162c1fb0589094616a825085a3069c0d280088593042c13342bf857e09aa163c25f04420942162c029004e01da0fac49304a101de0ce81f4806f040c03b401180a60544008803680a3014c0a8801100a10b061088158842f011410b42b382da065a092c125046d09de033807e82eb05d409c42338016007a10cc16b026907de0e3821881ff0a6c12f40fb81f608cc07f4051804609da01ac0510069007e009801e8043004c01041f584aa07da0f9c25503e904c612a81f2806f008c01b40a5803204c200bc0170149018e00a806280c3005403041458052051207ac23d01e903de11e80f681e708f407942538472094a0d9c23b036506be11d81ae836308ec0d842af85a20aca14ec2df058d0016164800484f70b6413d429b853a0a6a14bc29d052d0ab615782ac85530abc15442bf858a0afa15dc2c505750a8e16282a2856b0b1415a428585820a1214fc2db053d097e173825e85bb0b9412f42c785ba097a135c2e304bd0536170825e800b09ac0024111847a0442054c0310299006e00d80a8817f00bc05f40bd805e02f201dc02b007501960168064826f007409b4139803a04e2152c12309050a660d28126851b0a54131c2c50519033610880cc827708440aa411b803a04ea08cc11b04c60462141c299054909de13b8036807b00f414180628557037406f833c84f709ec01e422f85be0b1c117428b85560a2a13bc2770079032e06581c88173009c05c424f849e124e12f82cd05be0b72167c2d1059d09fe13f803c892308f407580f4822303ac079407780ee0442042c08501390a1e164828684e70b24139448f847a03cc242824e806b01ac033803d006a09de13d82d904ed09f613e803c85070a0c164827c85030b64140448d812a0d82161c01f007a0b0c13742a185b20a82245c28105b209ba15ec2df05790b0e16c827a814f006c04280a684db09b41614007800e0272242c2cd05230b7c14842e981160022149c25f090a0a4a128c23904a10a9e17482a689130b441494181841a05520bcc179008a06020e4c02f010e02f2083c10b020d04d600e8134838b07140e48236890f097c159848585a20b82045c089011608da241c01d02e204d2240c16d02fd11fe11c824f03620b34158c2df056111f612f828d058a0b8a23dc23904860942126c2390499) (ReplayFast.packedGroup 6 0x11bc006400385020a840c181630006018a0c2c421080604f420f417780260064209417582ce0594235415f888a058c22540e38266038a08dc1750236062a058c11b016205520a9c153034e07020abc1a102bd054e1058008828304e400640f9829603e208ec125036903e607882b30315025e1c880950722025c19640c784c2099408e40bd854a0562056c1cf07e9023604680ef017902360ff80ac8083076c020825503f60234063824307460c440c98312818f0104046819d03f6095412682cd052208ec0e5822f01d20e8c1548310811b01040fd825507160c1c17182e880830e4421b8041074d01de086808d001a031c181834b02ee0d5403b40c7801a031c0f283550461031e18183d3077e0d54063407780ee0d32063c07707b902361c38307032a00341c68207066a07841204075811a041201fc0dd018d00360068293021a096c0ab800d006303bc01f400d821a094c16982bb001a0f641e783d5033e0f0a006c157021a094c16682d304da03e411c8203001a0d441638324801b080c18f825305960a9c169826d05460b34148839107c20c9c1f983cb02a604bc0ca82ed044e05040c381850062087c03a800c82a7054c193425b86b607341818382846b07e410183ac83fb07e4101831c81b303641c841f186a20e420abc047041e1282023c10d039a07f40f8804702f2055a0fec10d008e07c41028253090a0a1a0abc37104a60b341488287046a096c0ab824303f90a1e048847f02ae00c2023c10d008e0bfc120c2dd070507c608681f102f206dc11ac4010705084e18a823483fb0aa4190819105f5012e025806483e30814101832a83bf07e41a041cf86ba0f320a3c409086204f421941278476121a071c147024d034e0b5817e80af117422d813d0821000602b80d301c60a3c1398287000101ce23480730829066623a847103e2115a0b9c473082a04fc23040bd85c202b605e80ac80ef0904127404980920e9c0cc817300ee04340248139011e073c1c08378839f064c1c082fc833305cc024810d04ba077a03bc04902ae01da0b9c10d01b309541094077821a012412a838304a607f40e782d5072e0e741568198802f090c08680168093090c0868049002f01041c84005858a005c03b80d9000901261bd8049021a0e2c0fc8255055205cc1784049821a01241be42c383f20a72144c1f9055104e6106849b0271020e041818c842f025425241df84a60b3c12a8239042e0e0c0ef828906720aa41794289833a07ec04a82888553064c1c1428b85fe0a72122c13d0831085e17e838f06f1082e0d281c082bf09540af41bd80260b0a02cc05905dd06be12b833c833f09140de41298252067c0d7418f841a063a0efc3a103260c320e8c33f07dd073e18481fd061d055e0ab8193032a0e720dbc2f7068e064c17a415786120644185410d82ae04320cbc08f032d055e0f181d103ba073c0d181b7011e0cc423d815683a3073c0f1831903a20b440f1820b06ce078c1bf81e3043a08e40ef825f052e11fc1a2420b83c6055e042815683bf07e41028364832f09fc0e781df03710216042810c82ef09541ab410d83c60aa2042c28b0346073c091810d039e0a2c0d18249000e02140bb410d8516073c086416f842e05ba0c7c27f039e03140da81a70011023604680fc80f3065c03c818e83b3082c0ec43bf84aa0fba18cc3c9062f0dfc10081e506890ba60c9824e85a30b440ca8193077d0b4618c8191062d08fe211847102a2118200ec01d05d102f600e80bc815b007405641df803a0b42004c01d001106c60ef81b0843b09541e5400d80ae00320dec1a10379084e0fc838283ab075411f81f904260872024c0e9009106ee0d2800703750d0e23981dd83ba0a2e0ed828a83bb077414581df06850e7e1cf845f01b211421cfc0d101ae116201ec241073d0096012803c85ef064417b4375808a0dd21e8c043009605fa173c2e70499024e1048335012612321d5c05d02fd01261218048862708e4244429383460a4a119c1f9072106c610081b0809f013c11942358756064c189423183f60f62052c1f9064d01ee03d80a483ff052c0d540b783fe02da059c0af016505c60278170826305a40984031847a00c2092c231046a04921c7c19302990dd602181968437080c10d421d843a0932135c1a308dd08ae1fa821307ed05be0b7817e83b300cc0ca847d018d028e0ec80a28363025411e826b04be0ad414b822b03610d5610381fd07dd049609281368213042403241f383f207ca149c20f03750186149847e8077016c01d400d80c2122c006402980e200a201ec16300790bbe03780d504f502960b781968007000c052410783f20bba017c20d005500b6017802d01de041a128c19304a10d4612a81fd032a0a720f2c1e103c90b060a582c0862b06440ca8314869f069c04d846e867f09540fc832085db03b407a42df83260a7202fc24300be1292115c22b01e50b1e109821a8357063c0d5818a83cb025411141d18346070610681b4836f083c0db41bd83ae070209cc20d037902c60b58138803f02c400f835103a20d52058c1e503b607541a7401f83be07641f5400d801a02c400f417180160082091c20f0369046e0b881230235088e16f8223058d0b7e1ef824c82a708e40ca833e8263054c16f401d803a0bb200bc1fb0261000600f8001002d)) (q (ReplayFast.packedGroup 6 0xf6a022c001076d010e00083e8808300041d7403f80020e5201ec001065100ee0008348806f00041b6402d80020d7a012c001060900860008360803300041fb401580020ea2006c00106ed00161c98001800a000402e8001001a001400a8105028209fc04381c90012083c01640158002016c1668291000a043400a823906b6006401d814100820c7c047803700420b9c16f8213004900660028141000a00640224025847207f414e402180b60b4c136810d072200f40fa821a801b01240028269007e010c012820f001a023c02d82cd047201ac01082c90425010e02181f90775010e0fc83e70092016c16b829b002a119c03e80a480830034047806c807f0164116804900b60b4c136819e807b016c16682bd05220f641c383d5022207540f983b101c202d408283b8807700041a7805d023601840a58298803300940004005800a0c8c08683ef07ca0efc1444015802a006401282f9002a016c1668239007607c4199403b80ee023c00a83c700b500b60f680c4802b0cd400b807f03c6005200cc00506a50056047805f06750016020800500ee0054103808500b60b34158808f036604ac00b40158082016c16682b103b6001403b808f093a0f62002c03b000a010400a8041007a016c1668019011e09f200cc03b04220014085804101de00b404281ad019a02ec004801705c202c400c401584220b2401f80c9002900fe0ac815b02d20eaa00cc1e900a100560828268800b005c01e804100b60b2c15382cd057a0a4415880850076030401f825d0252088c04c8043008e06ac0e5814301ea08940768005002a00640c382ea808f010402d82cd007a0a4424840438082016c1668291007a12441da403f86b6091a01ec04100b60e4412a82cf07160c1c0c980128077010402d82cd0562021401d8093093900ee04b8041035a0214050802783de10e2012c04b0045003e10681ba800301ec0238073041a0004001c0bd02d60da2000c07b008e01cc1e882b300fe023c01e818f049a0b34148804d005e083400b8147007e00041fc841300061012000c01700f6011c03983d1056605bc20d8175028e01fc047803d031e09341668291009a0124011802f041a015400780f9031a062c0a4800900ca042409883ab010e04041cf8000801f0acc01f802f041a04f41ff84270007060c00180f90135000e047803b030a0e0402180690601000600b8057030a051c08981ed014e06fc0018027013a0304007800100a6105c20980250809009e0bb8081010e0cdc0618001004e01c420b4073802e06041528072808f01ec04181a5008e048c0f68179002e01cc152813300f1020e0bc807f002e01840458089049601cc0e2817280ff050403dc04100f60e9419182430326074203dc04107c901e603c818a80df01cc00b406783ae005a01fc463082e04f42354033806600fa00bc06f00f60f241e68239043a01fc00b839900b60b34148829d0342019c026407f821a08e410e81f9009e093c166824300b60e6a03dc317079901be1e281930635008614e825904aa00841c8406d8466044411a404b80ba07b2022c007008a012c041406b8522095c088828a806f00dc1c54067811e04e2010c0850041018e1028091035d018613f800880bb068c031808f00ba016c166829103460924073823680bb021402e82ff01b10176017808c80b70214129402180420884114848e80b30aac1b180e1065d014e216842b027a101a028c465048a11b2022c0070089013e12a82c2801f0464063800e809b03dc119400b840a002a022c0a90355010e127802105c500de08883b2806b066c10b809503a6125a014c1a901c5008e0178152800302bc0004021847205ea009c20104760532008c09306a60dcc048838c801f00dc067400b847a0182001c4490006002c007816d0315003e005800302d205f2005c14f085e000c20684430016034c24c400b80aa003c0108271053e04840968445023e0862001c449009a016c20e840d0016000c01084990022113c02e843f081a016c20e8003009e058c05940038022113c206804500061264221813f03ee1132001c003088e004c0e04003885e00442278023054a000a009c42f0022113c011804d00ba10fc02d841d081a09d4142826f0026010c01480d501a2110421e803500fe019c0818428806b017406d843e804701c4037844b00f61102001c44504ea0a14008844f081a004c217805b083a017421f804d000605740af844700f606242208429022a09da001c26f00460164220807b0896000c2124011881a016c20e800b009a004424c8021002211140b280510896017421f80d7081a004c02d841d004610bc026826f00da09ec035842880230144225844300ba10fc06b840d0026016c20e800b085e011409a82a5023e111c0b08151006a0514214828300da09e402780dd00210146217807100b610742068167009a017421f80d70886004c029827302e212640558219054a111c02880c1000d05c60b8840c80db09bc02e843f01ae1034009805b083a008c217804d037a09ec0368424837b05840c484468157008c206800b015606f20e0c3750895069e1018250807f081423f8091052a098c01f40fd803603f20d0c1f904060f020cfc10d043d05ee12f84a7049d02de06e8091016e0a340bd409b813600220cac23d0905058e0e382e480c7) (ReplayFast.packedGroup 4 0x7a003c01100c207b40338007042a017421d8017024a06e200bc06100ce07b40268479002e01540488036800f07b40088007026e008c030806703da007e0bc805f08ed00460f5801f00c200040cd8011000a013415f803904020adc14b8111008a006c01a40118002066c00880a103860ff40328126809f03cc04780408063003402680630089000e1528155000605e200dc041003600c408280bb013d006e082810f003603ea020c00500a608f4032801900b207e416d82b5009e041405a804d00820fb412480730001013e11e8065002a013c0388293000101c6032805903620132027c019009e0ae4038806080a7014c009c0590002004c1578019033a001415f804c80a7042c134826680270194009405181d20052013c01103ba009a020c06100ee006201dc0530076014405b804080ef01740ab4035802a00d40264073820a00c407e407181460132036c03f01e900e600080950009005e097801680130d3c01c800880d7045c1fd80fe80d309ac017809a80cb010c0c9803c807308440a582c1031600e424080f0807f03ac074803e800300041f8406180020fd202fc00101590176000822a80b700040834059800202e202bc00103bd0156000838880a700041b5405180020e12026c00106b1012e000836e809300041de40478002))) (q (q (ReplayFast.packedGroup 3 0x440a5800b00220844015801900ca0104047809b03ba079c000401180420164005800500060144032823d04be0a5c027400b80ca000c002800d002a013402c800a801f000c023800d000a013400a80330079000e00382490006006c03a40038006003c1078005041a0064018803b036e06441c583b3016e012a007c003001e08440508026801f0c0c026800500020d6c0d84003800605e400781ef0685003e2508003000e068c0da8179000e01bc15281c70032066402380cb047d000e003802b0026000c037800f00d20d3c01480bf01ca05fa007c00704d60924007801c800f0044003820f00c207b4033811d0046) (ReplayFast.packedGroup 2 0x194009822d0032095409c808f032a00b41c5802500fa01aa003c19703b1000e02480018016000c0038011001e001401f8065045a0d6c11e825f052e03cc047826b04120002007c00f00230194008805b0042002402b40118016000c002823d06b6097c14b806c8017002c008801503160dd4240813a802b)) (q (ReplayFast.packedGroup 1 0x4c0018001008e00bc00440018002000c0298049007a0d6c002823d034d000e001800b002607340328005008e003401e823d01be016400382d88017) (ReplayFast.packedGroup 0 0x86))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9918 : (runProg 5 (evenMask 217) (s9918,get4 s9918 0) p9918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h56 h63 h64 h76 h84 h87 h90 h98 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u108 := (R (R (R u106 (R (R Z2183 u98 98) u105 105) 106) u110 110) u122 122)
  have u74 := (R (R (R u106 (R (R Z2187 u98 98) u105 105) 106) u110 110) u122 122)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u76 (R u74 Z470 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z479 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z481 74) 76) 106)
  have u75 := (R u108 (R u76 (R u74 Z576 74) 76) 108)
  have u80 := (R u108 (R u76 (R u74 Z585 74) 76) 108)
  have u68 := (R u108 (R u76 (R u74 Z587 74) 76) 108)
  have u92 := (R u108 (R u76 (R u74 Z588 74) 76) 108)
  have good : Claims4 f s9918 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u62 (R u56 Z2783 56) 62),(R (R (R Z6551 u28 28) u40 40) u92 92),(R u1 Z6 1)⟩,⟨Z811,Z3422,Z811,Z811⟩,⟨Z1447,(R (R (R Z4943 u78 78) u90 90) u107 107),Z1447,Z1447⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z5366 u90 90) u112 112),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩⟩,⟨⟨(R Z163 u12 12),(R u57 Z2938 57),(R (R Z6994 u28 28) u92 92),(R Z163 u12 12)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),Z3642,(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5041 u63 63) u78 78) u112 112) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R Z5488 u112 112),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z3021 57),(R (R Z7588 u28 28) u92 92),(R u71 Z319 71)⟩,⟨Z1076,Z3823,Z1076,Z1076⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5133 u84 84) u100 100),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2634,(R (R Z5659 u100 100) u117 117),Z2634,Z2634⟩⟩,⟨⟨(R Z514 u12 12),(R u126 Z3201 126),(R (R (R (R Z7743 u28 28) u40 40) u92 92) u98 98),(R Z514 u12 12)⟩,⟨(R u56 Z1200 56),Z3876,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u7 Z1993 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2681,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R u62 Z2790 62),(R (R (R (R Z6783 u28 28) u68 68) u80 80) u92 92),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u65 Z845 65),Z3521,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u126 Z1530 126),(R Z4955 u78 78),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u109 Z2336 109),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u109 Z2336 109),(R u109 Z2336 109)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u57 Z2944 57),(R (R Z7322 u28 28) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z966 u84 84) u87 87),Z3722,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1715,(R (R (R (R Z5056 u63 63) u78 78) u124 124) u127 127),Z1715,Z1715⟩,⟨(R u121 Z2547 121),(R (R (R Z5508 u63 63) u124 124) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z329 71),(R u121 Z3059 121),(R (R (R Z7592 u28 28) u40 40) u92 92),(R u71 Z329 71)⟩,⟨Z1105,Z3854,Z1105,Z1105⟩,⟨(R u109 Z1899 109),(R (R Z5146 u84 84) u124 124),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2647,(R (R (R Z5697 u63 63) u100 100) u127 127),Z2647,Z2647⟩⟩,⟨⟨Z667,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R (R Z7749 u28 28) u40 40) u92 92),Z667⟩,⟨(R u57 Z1239 57),Z3881,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2007 71),(R Z5264 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 Z2818 126),(R (R (R Z6829 u28 28) u68 68) u92 92),(R u1 Z42 1)⟩,⟨Z875,Z3564,Z875,Z875⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R (R Z4965 u63 63) u78 78) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u62 Z2362 62),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u121 Z2955 121),(R (R (R (R Z7445 u28 28) u80 80) u92 92) u98 98),(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,Z3776,Z982,Z982⟩,⟨Z1787,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1787,Z1787⟩,⟨Z2582,(R (R Z5541 u63 63) u127 127),Z2582,Z2582⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z3094 u28 28) u44 44) u64 64),Z7636,(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z3861,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,(R (R Z5181 u84 84) u124 124),Z1931,Z1931⟩,⟨(R u56 Z2667 56),(R (R (R Z5737 u63 63) u112 112) u127 127),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z714 7),Z3352,(R (R (R Z7754 u28 28) u40 40) u92 92),(R u7 Z714 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2016 71),(R (R (R Z5297 u63 63) u112 112) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2735,(R (R (R Z5862 u63 63) u124 124) u127 127),Z2735,Z2735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z6846 u28 28) u68 68) u92 92),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z3613,Z884,Z884⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R (R Z4995 u78 78) u100 100) u112 112),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R (R (R Z2480 u40 40) u44 44) u64 64),(R (R Z5450 u100 100) u117 117),(R (R (R Z2480 u40 40) u44 44) u64 64),(R (R (R Z2480 u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z289,(R u62 (R u57 Z2966 57) 62),(R (R Z7529 u28 28) u92 92),Z289⟩,⟨Z1044,Z3786,Z1044,Z1044⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5095 u84 84) u112 112),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2610 u98 98) u122 122),(R (R Z5607 u63 63) u127 127),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),(R u62 Z3181 62),Z7672,(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z3866,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u56 Z2673 56),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u71 Z746 71),Z3380,Z7832,(R u71 Z746 71)⟩,⟨Z1341,(R (R (R (R Z4920 u63 63) u78 78) u84 84) u127 127),Z1341,Z1341⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R Z5320 u90 90) u112 112),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R (R Z5991 u28 28) u68 68) u92 92),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u62 (R u56 Z2786 56) 62),(R (R (R Z6721 u28 28) u68 68) u92 92),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z3425,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1487,(R (R (R Z4945 u78 78) u90 90) u112 112),Z1487,Z1487⟩,⟨Z2207,(R (R Z5369 u90 90) u117 117),Z2207,Z2207⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u57 Z2939 57),(R (R (R Z6996 u28 28) u40 40) u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨Z926,Z3656,Z926,Z926⟩,⟨(R u65 Z1698 65),(R (R (R Z5046 u63 63) u78 78) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),(R (R (R Z5493 u63 63) u112 112) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z3022 57),(R (R (R Z7589 u28 28) u92 92) u98 98),(R u71 Z320 71)⟩,⟨Z1079,Z3829,Z1079,Z1079⟩,⟨Z1871,(R (R (R Z5136 u84 84) u100 100) u124 124),Z1871,Z1871⟩,⟨Z2635,(R (R (R Z5662 u63 63) u100 100) u127 127),Z2635,Z2635⟩⟩,⟨⟨(R Z515 u12 12),(R u126 Z3203 126),(R (R (R Z7745 u28 28) u92 92) u98 98),(R Z515 u12 12)⟩,⟨Z1203,Z3877,Z1203,Z1203⟩,⟨(R u7 Z1995 7),(R (R Z5246 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u56 Z2683 56),(R (R (R (R Z5816 u63 63) u107 107) u124 124) u127 127),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u62 Z2792 62),(R (R (R Z6796 u28 28) u68 68) u92 92),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),Z3524,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u126 Z1535 126),(R (R Z4959 u78 78) u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R (R Z5402 u63 63) u90 90) u112 112) u127 127),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u57 Z2946 57),(R (R (R Z7354 u28 28) u92 92) u98 98),(R u71 (R u65 Z221 65) 71)⟩,⟨Z971,Z3756,Z971,Z971⟩,⟨Z1724,(R Z5062 u84 84),Z1724,Z1724⟩,⟨(R u121 Z2548 121),(R Z5535 u112 112),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R Z7594 u28 28) u92 92),(R u71 Z331 71)⟩,⟨Z1108,Z3858,Z1108,Z1108⟩,⟨(R u109 Z1902 109),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2661,(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z707 7),Z3321,(R (R Z7751 u28 28) u92 92),(R u7 Z707 7)⟩,⟨(R u57 Z1242 57),(R Z4385 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2010 71),(R Z5266 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z5855 u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u56 Z2826 56),(R (R (R Z6841 u28 28) u68 68) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨Z877,Z3566,Z877,Z877⟩,⟨Z1606,(R Z4968 u78 78),Z1606,Z1606⟩,⟨(R u62 Z2364 62),(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨Z267,(R u121 Z2957 121),(R (R (R Z7446 u28 28) u80 80) u92 92),Z267⟩,⟨Z989,Z3778,Z989,Z989⟩,⟨Z1803,(R (R Z5077 u84 84) u90 90),Z1803,Z1803⟩,⟨Z2586,(R (R (R Z5571 u63 63) u112 112) u127 127),Z2586,Z2586⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z7644 u28 28) u92 92) u98 98),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z3862,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1954,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1954,Z1954⟩,⟨Z2670,(R (R Z5742 u63 63) u127 127),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z716 7),Z3353,(R (R (R Z7761 u28 28) u40 40) u92 92),(R u7 Z716 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z4906 u78 78) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u71 Z2018 71),(R (R Z5302 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2740,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2740,Z2740⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R (R Z6847 u28 28) u68 68) u92 92),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z3619,Z897,Z897⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R (R (R Z5001 u63 63) u78 78) u100 100) u127 127),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u57 Z2509 57),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R (R Z294 u66 66) u78 78),(R u62 (R u57 Z2970 57) 62),Z7566,(R (R Z294 u66 66) u78 78)⟩,⟨Z1054,Z3789,Z1054,Z1054⟩,⟨(R Z1817 u107 107),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2611 u98 98) u122 122),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),(R u62 Z3182 62),(R (R (R Z7689 u28 28) u92 92) u98 98),(R u71 Z364 71)⟩,⟨(R u56 Z1191 56),Z3868,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z5197 u90 90),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u56 Z2677 56),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 Z751 71),Z3382,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z4926 u78 78),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u62 Z2777 62),(R (R (R Z6309 u28 28) u80 80) u92 92),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u62 (R u56 Z2787 56) 62),(R (R (R (R Z6754 u28 28) u68 68) u75 75) u92 92),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z3472,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1495 u125 125),(R (R (R Z4950 u78 78) u90 90) u124 124),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2210 u44 44),(R (R Z5371 u90 90) u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u57 Z2941 57),(R (R (R Z7217 u28 28) u75 75) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨Z940,Z3670,Z940,Z940⟩,⟨(R u65 Z1701 65),(R (R (R Z5050 u63 63) u78 78) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),(R (R Z5498 u63 63) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z3032 57),(R (R Z7590 u28 28) u92 92),(R u71 Z322 71)⟩,⟨(R Z1098 u30 30),Z3830,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1893 u45 45),(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2642,(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127),Z2642,Z2642⟩⟩,⟨⟨(R (R Z646 u73 73) u78 78),(R u126 Z3208 126),(R (R (R Z7746 u28 28) u92 92) u98 98),(R (R Z646 u73 73) u78 78)⟩,⟨Z1222,Z3878,Z1222,Z1222⟩,⟨(R u7 Z1996 7),(R (R Z5254 u100 100) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 Z2684 56),(R (R (R Z5842 u63 63) u112 112) u127 127),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 Z2815 126),(R (R (R Z6808 u28 28) u68 68) u92 92),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),Z3531,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u126 Z1541 126),(R Z4960 u78 78),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R Z5407 u63 63) u90 90) u127 127),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u57 Z2947 57),(R (R Z7355 u28 28) u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨Z973,Z3762,Z973,Z973⟩,⟨(R Z1734 u42 42),(R (R Z5069 u84 84) u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2560,(R Z5538 u117 117),Z2560,Z2560⟩⟩,⟨⟨Z334,(R (R Z3092 u44 44) u64 64),(R (R Z7595 u28 28) u92 92),Z334⟩,⟨Z1124,Z3859,Z1124,Z1124⟩,⟨(R Z1920 u117 117),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2663,(R (R (R (R Z5707 u63 63) u100 100) u124 124) u127 127),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z710 7),Z3335,(R (R Z7752 u28 28) u92 92),(R u7 Z710 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z4510 u63 63) u100 100) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2012 71),(R (R Z5283 u107 107) u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R Z5858 u117 117) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z6843 u28 28) u40 40) u68 68) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨Z879,Z3568,Z879,Z879⟩,⟨Z1614,(R (R Z4972 u78 78) u112 112),Z1614,Z1614⟩,⟨(R u62 Z2368 62),(R Z5429 u124 124),(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨Z269,(R u121 Z2962 121),(R (R Z7491 u28 28) u92 92),Z269⟩,⟨Z1023,Z3780,Z1023,Z1023⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2607 u98 98) u122 122),(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R u62 (R u57 Z3129 57) 62),(R (R Z7645 u28 28) u92 92),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),Z3863,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R Z5185 u84 84) u124 124),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u56 Z2671 56),(R (R Z5746 u63 63) u127 127),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z723 7),Z3355,(R (R (R Z7762 u28 28) u40 40) u92 92),(R u7 Z723 7)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R Z4910 u78 78) u84 84),(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R u71 Z2021 71),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2741,(R (R (R Z5868 u63 63) u124 124) u127 127),Z2741,Z2741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u56 Z2900 56) u64 64),(R (R Z6961 u28 28) u92 92),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),Z3620,(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z5008 u78 78) u117 117),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u57 Z2512 57),(R Z5457 u112 112),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z317 7),(R u62 (R u57 Z2972 57) 62),(R (R Z7568 u28 28) u92 92),(R u7 Z317 7)⟩,⟨(R (R Z1072 u87 87) u117 117),Z3803,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1822,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1822,Z1822⟩,⟨(R (R Z2612 u98 98) u122 122),(R (R (R Z5652 u63 63) u124 124) u127 127),(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),(R u62 Z3191 62),(R (R Z7690 u28 28) u92 92),(R u71 Z370 71)⟩,⟨(R u56 Z1195 56),Z3874,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u7 Z1990 7),(R (R Z5204 u90 90) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 Z2678 56),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z774,Z3385,Z774,Z774⟩,⟨(R Z1389 u92 92),(R (R Z4937 u78 78) u90 90),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u62 Z2780 62),Z6395,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u62 Z2789 62),(R (R (R Z6769 u28 28) u68 68) u92 92),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z3501,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1498 u125 125),(R (R (R (R Z4951 u63 63) u78 78) u90 90) u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2213 u44 44),(R (R (R Z5372 u63 63) u90 90) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u57 Z2943 57),(R (R (R (R Z7249 u28 28) u75 75) u92 92) u98 98),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z964 u84 84) u87 87),Z3716,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z1706 u98 98) u105 105),(R (R (R (R Z5053 u63 63) u78 78) u117 117) u127 127),(R (R Z1706 u98 98) u105 105),(R (R Z1706 u98 98) u105 105)⟩,⟨(R u121 Z2542 121),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z326 71),(R u57 Z3033 57),(R (R Z7591 u28 28) u92 92),(R u71 Z326 71)⟩,⟨(R Z1102 u30 30),Z3835,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1898,(R (R Z5141 u84 84) u112 112),Z1898,Z1898⟩,⟨Z2645,(R (R Z5696 u100 100) u124 124),Z2645,Z2645⟩⟩,⟨⟨Z654,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R (R Z7747 u28 28) u92 92) u98 98),Z654⟩,⟨Z1235,Z3879,Z1235,Z1235⟩,⟨(R u7 Z1997 7),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2685 56),(R (R (R (R Z5849 u63 63) u112 112) u117 117) u127 127),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 Z2816 126),(R (R (R Z6819 u28 28) u68 68) u92 92),(R u1 Z39 1)⟩,⟨Z864,Z3547,Z864,Z864⟩,⟨Z1580,(R (R Z4962 u78 78) u117 117),Z1580,Z1580⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u57 Z2948 57),(R (R (R Z7413 u28 28) u80 80) u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨Z976,Z3763,Z976,Z976⟩,⟨Z1773,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1773,Z1773⟩,⟨Z2581,(R Z5540 u124 124),Z2581,Z2581⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3093 u28 28) u64 64),(R (R Z7596 u28 28) u92 92),(R u7 Z335 7)⟩,⟨Z1126,Z3860,Z1126,Z1126⟩,⟨Z1924,(R Z5178 u84 84),Z1924,Z1924⟩,⟨Z2666,(R (R (R Z5724 u63 63) u107 107) u127 127),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z713 7),Z3351,(R (R Z7753 u28 28) u92 92),(R u7 Z713 7)⟩,⟨(R u121 Z1274 121),(R (R Z4716 u117 117) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2013 71),(R (R Z5296 u112 112) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R Z6845 u28 28) u68 68) u92 92),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z3570,Z882,Z882⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z4991 u78 78) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z5432,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩⟩,⟨⟨Z270,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z7512 u28 28) u92 92),Z270⟩,⟨Z1032,Z3783,Z1032,Z1032⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5090 u84 84) u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2608 u122 122),(R (R (R Z5586 u63 63) u124 124) u127 127),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R u62 (R u57 Z3131 57) 62),(R (R (R Z7647 u28 28) u40 40) u92 92),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),Z3864,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1974 u110 110),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u56 Z2672 56),(R (R Z5748 u117 117) u124 124),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z745 71),Z3372,(R Z7825 u40 40),(R u71 Z745 71)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z4914 u78 78) u84 84) u112 112),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R u71 Z2022 71),(R (R (R Z5312 u63 63) u124 124) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2744,(R (R (R (R Z5871 u63 63) u117 117) u124 124) u127 127),Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R (R Z6993 u28 28) u92 92) u98 98),(R Z162 u12 12)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z3633,(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z1659,(R (R (R Z5011 u63 63) u78 78) u127 127),Z1659,Z1659⟩,⟨(R u57 Z2515 57),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z318 71),(R u57 Z3020 57),(R (R Z7578 u28 28) u92 92),(R u71 Z318 71)⟩,⟨(R (R Z1075 u87 87) u117 117),Z3806,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1834,(R (R Z5132 u84 84) u100 100),Z1834,Z1834⟩,⟨Z2613,(R (R Z5656 u100 100) u112 112),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z398 1),(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7717,(R u1 Z398 1)⟩,⟨(R u56 Z1197 56),Z3875,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u7 Z1992 7),(R (R Z5206 u90 90) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2679 56),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R Z779 u12 12),Z3388,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z4941 u78 78) u90 90),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R (R Z5362 u63 63) u90 90) u100 100) u127 127),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u62 Z2781 62),(R (R (R Z6539 u28 28) u92 92) u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9918 ok9918)
