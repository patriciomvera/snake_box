import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s37644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 8191246162823429537812) (lf 57349)) (node (lf 10805829787) (lf 774704901304713244) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021443) (lf 116554004594740) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678058756990325784612) (lf 9150621013826612281444) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 9740205152082650513412) (lf 3391869) (lf 936836690403262496) (lf 9740205152082650513412)) (node (lf 125355399856260) (lf 9372062967922403770396) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 1035947767908483126) (lf 1663051) (lf 1663051)) (node (lf 1144042963649282222) (lf 1103478676869480486) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 3288604689) (lf 94567060389932) (lf 999903583229689918) (lf 3288604689)) (node (lf 846773498580123812) (lf 1053958868151468072) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 102762974726246480931749908) (lf 8634031099575349706824) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089087) (lf 6493992579054663139336) (lf 2089087) (lf 2089087))) (node (node (lf 87970997764232) (lf 14630469643) (lf 87970997764232) (lf 87970997764232)) (node (lf 104466222563498) (lf 128654404042796) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101304989) (lf 1035944469373567060) (lf 15101304989) (lf 15101304989)) (node (lf 3211553) (lf 6051252709085342334988) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204357) (lf 3178841) (lf 7305703369191469744150) (lf 1204357)) (node (lf 10625756967207516225552) (lf 954848888547098652) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670170696942895236) (lf 1117015860944044084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 127008828350631) (lf 1103490769484300296) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 80999653353768227677749252) (lf 85765531074571) (lf 7231979450987862016036) (lf 80999653353768227677749252)) (node (lf 26940786663461) (lf 426024) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 900825484362317888) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 134703731900490) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 125351036878859) (lf 909835983359918150) (lf 1812111379)) (node (lf 11745452199) (lf 1053965465221333032) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 9150593976835685220424) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 828759097586614280) (lf 3293443) (lf 3293443))) (node (node (lf 120407194820755) (lf 1008922873824018516) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216672815) (lf 1144008871808516140) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025195727) (lf 8634103163766457532500) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195179) (lf 7453250294686092181516) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3375461) (lf 7010483408616565243930) (lf 1409359877)) (node (lf 15101075617) (lf 9150485866255372320796) (lf 15101075617) (lf 15101075617)) (node (lf 1035941177349128326) (lf 1008916274136809526) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282128667113555558440) (lf 738671711003901972) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 385041) (lf 3489988619) (lf 855785095410728998) (lf 385041)) (node (lf 10994736874783047434250) (lf 126450682740776) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1513262256791076880) (lf 8265096213702441074752) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2007253) (lf 5903588682303826657288) (lf 2007253) (lf 2007253))) (node (node (lf 29139004465171) (lf 136348770959414) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751766673) (lf 94563771777068) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 139652204838996) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 7674737322161552801800) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 1008926172627337306) (lf 88521223397525) (lf 88521223397525)) (node (lf 1441187619047604256) (lf 116553870131252) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 1144037459110920278) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 7305586274501646270484) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 7010501426313609642016) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 981870486714236956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899512329) (lf 981901273039798326) (lf 4899512329) (lf 4899512329)) (node (lf 1925351) (lf 1103473178908606496) (lf 1925351) (lf 1925351))) (node (node (lf 1695883) (lf 123154362794024) (lf 936839988938145830) (lf 1695883)) (node (lf 59926672416781) (lf 1035937872303685672) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839151171) (lf 9371981922920320254016) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 6051207670890045292552) (lf 2039929) (lf 2039929))) (node (node (lf 10256777031044682629126) (lf 981894679258415176) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638307680295) (lf 1144008871808253996) (lf 34638307680295) (lf 34638307680295)) (node (lf 999920078253867210) (lf 128657893703776) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277079) (lf 7231790286609372577804) (lf 3277079) (lf 3277079))) (node (node (lf 8117288054694580748428) (lf 1144039658134208523) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4765294659) (lf 109956934729780) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 9150612001129799385178) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 7305649324896429572116) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548869) (lf 3178833) (lf 7305631311597431685142) (lf 548869)) (node (lf 10671579287) (lf 8412490002516081475612) (lf 10671579287) (lf 10671579287)) (node (lf 11953940559313576148996) (lf 1117009263874179124) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134155788370116) (lf 9150639029324633423974) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 13490069641) (lf 3506557) (lf 7305658340891777351716) (lf 13490069641)) (node (lf 56628003282983) (lf 11543085096) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233317385788735498) (lf 1026943867054456886) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007735) (lf 1103486373450989606) (lf 1007735) (lf 1007735))) (node (node (lf 10805715085) (lf 1035922481624170540) (lf 108864000032838) (lf 10805715085)) (node (lf 846773498580074636) (lf 123151745466408) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1098999269653364884) (lf 1008916274136924232) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783967) (lf 7674584199774221926408) (lf 17114783967) (lf 17114783967))) (node (node (lf 101165808386184) (lf 15033524320) (lf 101165808386184) (lf 101165808386184)) (node (lf 104465551409306) (lf 8043735273822407524396) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332690034775) (lf 8265123246295321624660) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 7010483400919983849484) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204359) (lf 3359067) (lf 999900282413105174) (lf 1204359)) (node (lf 123705863954589) (lf 1116978477548355612) (lf 123705863954589) (lf 123705863954589)) (node (lf 56629748359235) (lf 1144039658134208564) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805189808295) (lf 1103463281961631756) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887652997285959254020) (lf 954848892238331932) (lf 882795693897973796) (lf 9887652997285959254020)) (node (lf 57727649128487) (lf 123151745187880) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027448519) (lf 9150485886046581620800) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 1103489673596534846) (lf 2023635) (lf 2023635))) (node (node (lf 3422773267) (lf 136348770959412) (lf 999910174930747466) (lf 3422773267)) (node (lf 1433767) (lf 1117018059967332392) (lf 1433767) (lf 1433767)) (node (lf 8120885333) (lf 9371972920119112007752) (lf 8120885333) (lf 8120885333)) (node (lf 3547567) (lf 792708308187611144) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 1117009264881107028) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 9150566939844758159404) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862815) (lf 9150639019429028773972) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391789) (lf 936849886958714892) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483134469) (lf 3539301) (lf 720660609754202138) (lf 2483134469)) (node (lf 2617548835) (lf 123155772080156) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 1117002666804314166) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930564976683) (lf 1103496267847827476) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 647179) (lf 105562444922920) (lf 936849888703545382) (lf 647179)) (node (lf 129204227498147) (lf 900825483422728232) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448521) (lf 981890277923536960) (lf 14027448521) (lf 14027448521)) (node (lf 8121147479) (lf 7305541231908302716936) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122309) (lf 12885426187) (lf 46732801122309) (lf 46732801122309)) (node (lf 864788446912544912) (lf 1035922479140732972) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357961290) (lf 15435874390) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244303) (lf 8191291192222633558024) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186389) (lf 1144034161180262490) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421857) (lf 125351036895284) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025212065) (lf 1144039658134208598) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522869) (lf 7010456383720266088468) (lf 3522869) (lf 3522869)))) (node (node (node (lf 73735) (lf 3424627) (lf 6494001599448057430048) (lf 73735)) (node (lf 29140078370853) (lf 1116978477548617756) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874249) (lf 1053958868151468086) (lf 57729796874249) (lf 57729796874249)) (node (lf 2089191) (lf 1103473179177041956) (lf 2089191) (lf 2089191))) (node (node (lf 1433759) (lf 125353654517800) (lf 909820590197129258) (lf 1433759)) (node (lf 11068532859376786292748) (lf 704552) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916691) (lf 13422477384) (lf 14295916691) (lf 14295916691)) (node (lf 16712106168) (lf 8191029983444245594120) (lf 16712106168) (lf 16712106168))) (node (node (lf 86871553228934) (lf 1035937874786959432) (lf 86871553228934) (lf 86871553228934)) (node (lf 11437512784544503578646) (lf 8486367059599694495788) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999919527894007962) (lf 128658162139236) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 8191020978444014092300) (lf 3195163) (lf 3195163))) (node (node (lf 8117414157133615890572) (lf 85765396955164) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5570617411) (lf 1035937872303685684) (lf 5570617411) (lf 5570617411)) (node (lf 15772459235) (lf 9150639022727563657306) (lf 15772459235) (lf 15772459235)) (node (lf 3547567) (lf 7010510426915794632724) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3293521) (lf 7305649325995941199894) (lf 286731)) (node (lf 14966579351) (lf 10469408796) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182403) (lf 125351037157428) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 1103464381204840456) (lf 1892455) (lf 1892455))) (node (node (lf 221195) (lf 3408255) (lf 765702103586127908) (lf 221195)) (node (lf 88859811084653856798556166) (lf 1008900880973791272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053955576127045770) (lf 1035953265466703926) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1007715) (lf 1103489672254357546) (lf 1007715) (lf 1007715))) (node (node (lf 11879456905) (lf 425995) (lf 7305793463174249873470) (lf 11879456905)) (node (lf 4228259887) (lf 139646433148968) (lf 4228259887) (lf 4228259887)) (node (lf 5839151175) (lf 1117002666804428872) (lf 5839151175) (lf 5839151175)) (node (lf 140204243140798) (lf 828753600028393480) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10404368998033136959498) (lf 15704612970) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953559213) (lf 8634031084182186917932) (lf 12953559213) (lf 12953559213)) (node (lf 53332690001951) (lf 9150566961834990714964) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227943) (lf 720652913172807692) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3539291) (lf 855766399552307222) (lf 1335435)) (node (lf 10805813393) (lf 8412580074508629049372) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821732469624815622) (lf 900825483422728246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 134702523580428) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 95118293049477) (lf 981870486713761803) (lf 936838889426518052) (lf 95118293049477)) (node (lf 57727112224777) (lf 139646432870440) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972619) (lf 123158187999296) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 134703328591940) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 442379) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622121) (lf 1117021358502264872) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510256201) (lf 9372062992111659581512) (lf 6510256201) (lf 6510256201)) (node (lf 3227913) (lf 999900281473581064) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 123154362794070) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117023) (lf 9150593961442522431532) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144037465621479582) (lf 1026940568519524438) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3522861) (lf 7453340366678639755276) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630814725) (lf 3457383) (lf 7453250302382673575962) (lf 4630814725)) (node (lf 11208532131) (lf 136349911810076) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 14630469686) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355992207350703931434) (lf 1103478675795738646) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 81605370723245044590002182) (lf 1138728) (lf 8191210143922015158310) (lf 81605370723245044590002182)) (node (lf 15771984035) (lf 1026926274868150312) (lf 15771984035) (lf 15771984035)) (node (lf 14027399313) (lf 8412697187890150195264) (lf 14027399313) (lf 14027399313)) (node (lf 8523800631) (lf 5903624711100845686792) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295408787) (lf 1008911876090232843) (lf 14295408787) (lf 14295408787)) (node (lf 3557187603) (lf 11543167020) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825607806998102042) (lf 123159932829786) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178773) (lf 5682263784414951669772) (lf 3178773) (lf 3178773))) (node (node (lf 88521223348365) (lf 1053965467167572064) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557105825) (lf 12885426228) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709958095008) (lf 1144050653250650198) (lf 123709958095008) (lf 123709958095008)) (node (lf 3522871) (lf 6125039689778361270292) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122439) (lf 3408249) (lf 828759099197227040) (lf 1122439)) (node (lf 55528894275589) (lf 9150593952646429409308) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912455614601) (lf 123151745466422) (lf 114912455614601) (lf 114912455614601)) (node (lf 2089135) (lf 101166076616740) (lf 2089135) (lf 2089135))) (node (node (lf 1187857) (lf 128652189450280) (lf 999900284157935664) (lf 1187857)) (node (lf 103915728511147) (lf 15435874344) (lf 103915728511147) (lf 103915728511147)) (node (lf 1744981) (lf 126457259802696) (lf 1744981) (lf 1744981)) (node (lf 1007725) (lf 693629116385280008) (lf 1007725) (lf 1007725))) (node (node (lf 10805764233) (lf 1144024265575612488) (lf 10805764233) (lf 10805764233)) (node (lf 12819341483) (lf 900814489246040108) (lf 12819341483) (lf 12819341483)) (node (lf 6241869853) (lf 136354877866086) (lf 6241869853) (lf 6241869853)) (node (lf 3326235) (lf 6125012663782550487052) (lf 3326235) (lf 3326235))) (node (node (lf 4228128799) (lf 954848888546983964) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 704564) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 8634103170363527299168) (lf 15772442787) (lf 15772442787)) (node (lf 3260741) (lf 792714905257377812) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 7305658333195195957270) (lf 548899)) (node (lf 53330676293661) (lf 1035913683047710748) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 1117012562409111604) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214755541699262988326) (lf 1103478674856214536) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1269899) (lf 3539327) (lf 855785095276511268) (lf 1269899)) (node (lf 1035923583015338118) (lf 1144008871808172072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1144042956669141046) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 134701986414640) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 5771788299) (lf 7674737355146901635140) (lf 14027202705)) (node (lf 11879702699) (lf 1117012562409111592) (lf 11879702699) (lf 11879702699)) (node (lf 7986667591) (lf 9371927884122838220872) (lf 7986667591) (lf 7986667591)) (node (lf 3227907) (lf 8191102041038283653128) (lf 3227907) (lf 3227907))) (node (node (lf 10537361555) (lf 16644137080) (lf 10537361555) (lf 10537361555)) (node (lf 35738356211759) (lf 1008900880974135340) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364418639) (lf 8634085149367948017748) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408169) (lf 6494001588452941152268) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597603) (lf 3277151) (lf 6051252716781923729434) (lf 1597603)) (node (lf 123705863938193) (lf 7822320292945868685340) (lf 123705863938193) (lf 123705863938193)) (node (lf 927851487757353094) (lf 13422362678) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500738633) (lf 1103503963892465676) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 774704907479523466) (lf 1144000075715018763) (lf 7010555472807673069606) (lf 774704907479523466)) (node (lf 10920940892388331913224) (lf 5771804712) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1827023) (lf 136352327729216) (lf 1827023) (lf 1827023)) (node (lf 958549) (lf 134704133898320) (lf 958549) (lf 958549))) (node (node (lf 12013756563) (lf 119852807667723) (lf 12013756563) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 864785690750517292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1549291054145634376) (lf 125358553464916) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3178765) (lf 7305793433487435923464) (lf 3178765) (lf 3178765))) (node (node (lf 10478164982626875818004) (lf 128652189450326) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1581121) (lf 9371981911925203976236) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1026943867054456918) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 936825695286984716) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221568645) (lf 3359083) (lf 7453340374375221149722) (lf 13221568645)) (node (lf 11476983971) (lf 8412670146501176623132) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 15704342582) (lf 5436416069) (lf 5436416069)) (node (lf 129207784521898) (lf 134700241584150) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1433745) (lf 5771689995) (lf 7674737338654227218470) (lf 1433745)) (node (lf 26941055131661) (lf 954873077803057192) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 8486511185782886891584) (lf 5839167571) (lf 5839167571)) (node (lf 17114800375) (lf 7305577260705321746440) (lf 17114800375) (lf 17114800375))) (node (node (lf 117108525670533) (lf 1144019867529101376) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387172460461703204) (lf 1026915279751790636) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066955) (lf 136354072559706) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326229) (lf 6272559594774731063308) (lf 3326229) (lf 3326229))) (node (node (lf 121506840682637) (lf 1144037459715145824) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194305052832) (lf 1116998268757737524) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1859683) (lf 9150593986731289870426) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 7453205263087864905748) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122313) (lf 3539321) (lf 7674701306558673305632) (lf 1122313)) (node (lf 125905692565637) (lf 9371972895929856196636) (lf 125905692565637) (lf 125905692565637)) (node (lf 936859236700815496) (lf 136347495612470) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114685647) (lf 1103492970386636836) (lf 17114685647) (lf 17114685647))) (node (node (lf 5435957261) (lf 94561490010123) (lf 7305793455477668479024) (lf 5435957261)) (node (lf 103915460059277) (lf 116554004594728) (lf 103915460059277) (lf 103915460059277)) (node (lf 6241820741) (lf 954873077937373256) (lf 6241820741) (lf 6241820741)) (node (lf 2007261) (lf 7305631303900850290696) (lf 2007261) (lf 2007261))) (node (node (lf 12416458901) (lf 1106006) (lf 12416458901) (lf 12416458901)) (node (lf 12819259563) (lf 119858310889516) (lf 12819259563) (lf 12819259563)) (node (lf 15101305051) (lf 139654620758136) (lf 15101305051) (lf 15101305051)) (node (lf 3473693) (lf 7231817308207136849932) (lf 3473693) (lf 3473693))) (node (node (lf 6375596059) (lf 1035913683047612444) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 15435874356) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 9371981940512506298464) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 7305766418486741418004) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90117) (lf 3195211) (lf 891794097059708948) (lf 90117)) (node (lf 10805829783) (lf 94568469331996) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 1008922871206674484) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076771388835266596) (lf 9371981942711529554020) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9740205152083120300038) (lf 3416479) (lf 999887085186564128) (lf 9740205152083120300038)) (node (lf 1026915284114751620) (lf 94561490010152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 1053962166686400566) (lf 58829979639883) (lf 58829979639883)) (node (lf 1712305) (lf 101166210785318) (lf 1712305) (lf 1712305))) (node (node (lf 5436088337) (lf 1008900880973791243) (lf 107764488405060) (lf 5436088337)) (node (lf 792728653582860428) (lf 1117009263874179112) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 117112149942421) (lf 9150539933640156676168) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884832141406) (lf 828752500516749320) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 101165808402580) (lf 14630871130) (lf 101165808402580) (lf 101165808402580)) (node (lf 104466222563482) (lf 136350985551916) (lf 104466222563482) (lf 104466222563482)) (node (lf 14832803997) (lf 1053958868151484500) (lf 14832803997) (lf 14832803997)) (node (lf 3244321) (lf 6125039685380314759180) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335429) (lf 3227993) (lf 8191147084731138834454) (lf 1335429)) (node (lf 10625756967207516209168) (lf 85767678771228) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1026937276495052932) (lf 1035953265466703924) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 1103503963624030216) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887580933094851559428) (lf 864776894657298443) (lf 7305766427282834440228) (lf 9887580933094851559428)) (node (lf 22542605918217) (lf 116553870114856) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 8265042170506912530496) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 134704134553680) (lf 2007251) (lf 2007251))) (node (node (lf 5570207763) (lf 125353654517812) (lf 936857581124190278) (lf 5570207763)) (node (lf 12819226795) (lf 1117015860944044072) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038389123694614) (lf 9371954905720602493000) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3318163) (lf 7010555456314998652936) (lf 3318163) (lf 3318163))) (node (node (lf 14698143899) (lf 1026937272601968724) (lf 14698143899) (lf 14698143899)) (node (lf 11732417495893667069982) (lf 8265123224305089069100) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140202833862875) (lf 9150611997831264501844) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244331) (lf 765688909446594572) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 7231844337501482516506) (lf 2483101701)) (node (lf 123708011454609) (lf 116558702215196) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 1026930672914726966) (lf 1646665) (lf 1646665)) (node (lf 13282196222757367775272) (lf 1103478675661520916) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 647185) (lf 9328558120) (lf 882806693175001126) (lf 647185)) (node (lf 11745468587) (lf 128649974431784) (lf 11745468587) (lf 11745468587)) (node (lf 12396644407632502259728) (lf 8412670166292385923136) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023543) (lf 6124949611188743929864) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122323) (lf 139647037456438) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460909) (lf 981879282806980652) (lf 12953460909) (lf 12953460909)) (node (lf 51133398212635) (lf 14630469718) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326221) (lf 8191246156226359771144) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397517) (lf 1026940571136852058) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187619047604256) (lf 5771804724) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510321697) (lf 1035953265466703958) (lf 6510321697) (lf 6510321697)) (node (lf 3424565) (lf 6051225691885624573972) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 7231862355198526914592) (lf 13221666949)) (node (lf 1351717) (lf 1008892084881113116) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 1008922871206674486) (lf 57729259970569) (lf 57729259970569)) (node (lf 2089195) (lf 134702523744288) (lf 2089195) (lf 2089195))) (node (node (lf 1302663) (lf 123151745089547) (lf 999890383721447462) (lf 1302663)) (node (lf 59926403915789) (lf 1117002666804314152) (lf 59926403915789) (lf 59926403915789)) (node (lf 102157552558725185994768402) (lf 9150639008433912496192) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1693419988264583272) (lf 6124994647185017716744) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256777044239291965446) (lf 1026930675263766600) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 105564659515436) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867162) (lf 136354475212896) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293463) (lf 7305577262904345001996) (lf 3293463) (lf 3293463))) (node (node (lf 8117414157133615939732) (lf 1144042957541720170) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033730115) (lf 981894675969933364) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 9371972930014716657754) (lf 6913024067) (lf 6913024067)) (node (lf 3473729) (lf 738671709728833556) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155655) (lf 3211601) (lf 6125057705276382412822) (lf 155655)) (node (lf 12819095707) (lf 9150359765465805717532) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115941660810297348) (lf 1144030862041055284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134155788370084) (lf 9372063010803357253738) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 900799099506311300) (lf 3539325) (lf 7674593222366639472676) (lf 900799099506311300)) (node (lf 56628540153895) (lf 954857684640038952) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314800843) (lf 1035951066443415606) (lf 129207314800843) (lf 129207314800843)) (node (lf 974947) (lf 1103489671985922086) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1116987274916986924) (lf 111063023288394) (lf 11879456909)) (node (lf 1433647) (lf 125351037157416) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 1026930672914841672) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783935) (lf 8191093033839028895752) (lf 17114783935) (lf 17114783935))) (node (node (lf 1269787) (lf 15301640203) (lf 1269787) (lf 1269787)) (node (lf 1581245) (lf 8265096202707324796972) (lf 1581245) (lf 1581245)) (node (lf 69825498701915) (lf 8412697198885266473044) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309861) (lf 7231844329804901122060) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3391835) (lf 101165136936982) (lf 1335431)) (node (lf 12953329823) (lf 7379562406379015110684) (lf 12953329823) (lf 12953329823)) (node (lf 56630687899719) (lf 1144040757645852724) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108012517094375590) (lf 1103466580496564236) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 86321394720901) (lf 85770967367708) (lf 7674737337554715590692) (lf 86321394720901)) (node (lf 57727112241161) (lf 125351036878888) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966989007) (lf 116561118134336) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 134702925938750) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 139646432870411) (lf 999913473465630800) (lf 10134659219)) (node (lf 1564847) (lf 1144039658134208552) (lf 1564847) (lf 1564847)) (node (lf 6510272585) (lf 9150620998433449492552) (lf 6510272585) (lf 6510272585)) (node (lf 3383707) (lf 855785093397463048) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236565) (lf 1144030862041055243) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 8412724198492798189612) (lf 12953575583) (lf 12953575583)) (node (lf 140202699612319) (lf 9371999948313946046548) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440941) (lf 999900281742016524) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630618117) (lf 3359079) (lf 6493992588950267789338) (lf 4630618117)) (node (lf 2885984291) (lf 125354795368476) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1144024264971190326) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355992207901063921738) (lf 134700107366420) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 385055) (lf 109960223064104) (lf 999900283486847014) (lf 385055)) (node (lf 15772000427) (lf 12885426216) (lf 15772000427) (lf 15772000427)) (node (lf 15101206735) (lf 1008911876090413120) (lf 15101206735) (lf 15101206735)) (node (lf 8121147447) (lf 630578721601978376) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 12886040640) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466419) (lf 1116987273641361452) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 15704342614) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260687) (lf 936823496263729160) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230805) (lf 1144034160575987723) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691389105) (lf 136347495350324) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025113761) (lf 1117019159478976598) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359031) (lf 7305604288900155785236) (lf 3359031) (lf 3359031)))) (node (node (node (lf 188423) (lf 3539315) (lf 828753601639006240) (lf 188423)) (node (lf 55528357437477) (lf 8412697168098940895260) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047028745) (lf 1117009263874179126) (lf 7047028745) (lf 7047028745)) (node (lf 1892559) (lf 1103475378200330276) (lf 1892559) (lf 1892559))) (node (node (lf 1695903) (lf 126450682626055) (lf 999892582744703018) (lf 1695903)) (node (lf 11068532857727317475340) (lf 14630469672) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 119860189937736) (lf 14698569923) (lf 14698569923)) (node (lf 1040507) (lf 675614717875765256) (lf 1040507) (lf 1040507))) (node (node (lf 10805764245) (lf 1053952273028038728) (lf 10805764245) (lf 10805764245)) (node (lf 11437512780695877238806) (lf 9150449846254446313516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810525) (lf 136354743648356) (lf 1810525) (lf 1810525)) (node (lf 3244315) (lf 666609717644263436) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 864776894657396764) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 1117002666804314164) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 9371999951612480929882) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 7305658332095684329492) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 6494001593950499291158) (lf 548875)) (node (lf 14966841503) (lf 85767678754844) (lf 14966841503) (lf 14966841503)) (node (lf 125908377215173) (lf 136347495612468) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273252903) (lf 1103469878763061256) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 352267) (lf 3441023) (lf 828759099465662500) (lf 352267)) (node (lf 88859811120685952419553286) (lf 1026915279751708712) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1053962173398212746) (lf 1144039658134208566) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1007699) (lf 1103490771766001706) (lf 1007699) (lf 1007699))) (node (node (lf 14026940553) (lf 1138740) (lf 8191246185913173721150) (lf 14026940553)) (node (lf 3154468903) (lf 1008926169741606952) (lf 3154468903) (lf 3154468903)) (node (lf 5839151127) (lf 1144024264971305032) (lf 5839151127) (lf 5839151127)) (node (lf 3162371) (lf 7010510420318724866056) (lf 3162371) (lf 3162371))) (node (node (lf 87421711769747) (lf 16643981319) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559197) (lf 9150539918246993887276) (lf 12953559197) (lf 12953559197)) (node (lf 52232909938767) (lf 9371927890719907987540) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260711) (lf 6493992581253686394892) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3162463) (lf 8191246163922941165590) (lf 1597579)) (node (lf 12953329821) (lf 8486367050803601473564) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821735768226848774) (lf 12885426230) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755017) (lf 1103489670241091596) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 6346382602072256233604) (lf 981870490002604060) (lf 999889284209819684) (lf 6346382602072256233604)) (node (lf 57727649128457) (lf 109955995058216) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695947) (lf 125357211287616) (lf 1695947) (lf 1695947)) (node (lf 1108019663920054450) (lf 1103496271203270726) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403111059) (lf 116553870131211) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 1144042956669141032) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967253) (lf 14227783764) (lf 8120967253) (lf 8120967253)) (node (lf 3260681) (lf 101164197412872) (lf 3260681) (lf 3260681))) (node (node (lf 51129505521685) (lf 125353386082390) (lf 51129505521685) (lf 51129505521685)) (node (lf 17114325167) (lf 8486529189186280128556) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161129118) (lf 1053962166686400598) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178801) (lf 7674755338759085572108) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 3539303) (lf 7453277323980437848090) (lf 9463472261)) (node (lf 11476967587) (lf 139648446742556) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 15033172022) (lf 7047028807) (lf 7047028807)) (node (lf 15772442827) (lf 134702523662358) (lf 15772442827) (lf 15772442827))) (node (node (lf 1187979) (lf 116553870016523) (lf 855775195645329446) (lf 1187979)) (node (lf 8633859947400709554314) (lf 1035933474257109032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101206673) (lf 8486484164185122619456) (lf 15101206673) (lf 15101206673)) (node (lf 7986798679) (lf 6124985639985762959368) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670547) (lf 1035933476740448320) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466531) (lf 954857684640120876) (lf 1466531) (lf 1466531)) (node (lf 122610379350219) (lf 125358956118106) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195157) (lf 5903624713299868942348) (lf 3195157) (lf 3195157))) (node (node (lf 103914654638229) (lf 1053965467436007520) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115288670369) (lf 105558888153140) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976714698912) (lf 8412724223781565628506) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162431) (lf 6272613642368306118676) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1237127) (lf 3424633) (lf 792721502327144480) (lf 1237127)) (node (lf 88253503491431971867082756) (lf 9371954881531346681884) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912455598217) (lf 125351037157430) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114685671) (lf 1103486373316771876) (lf 17114685671) (lf 17114685671))) (node (node (lf 1140957193) (lf 136348502523944) (lf 101166881767472) (lf 1140957193)) (node (lf 97318390292621) (lf 15704342568) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933397) (lf 128656283091016) (lf 5704933397) (lf 5704933397)) (node (lf 1007709) (lf 6051252706886319079432) (lf 1007709) (lf 1007709))) (node (node (lf 12416458903) (lf 1144024264971190283) (lf 12416458903) (lf 12416458903)) (node (lf 12819341467) (lf 8265042159511796252716) (lf 12819341467) (lf 12819341467)) (node (lf 6510321749) (lf 139653412798566) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 6272586616372495335436) (lf 3375389) (lf 3375389))) (node (node (lf 6375612447) (lf 85767678656540) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 14630469684) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 9150612004428334268512) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 999900282278887444) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 8191102048734865047574) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 1116978477548339228) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026937276696404162) (lf 1026943867054456884) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13208400238713586106406) (lf 134702523547656) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 1400971) (lf 85764591550471) (lf 891813892295540772) (lf 1400971)) (node (lf 126455045701766) (lf 3624304680) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465227) (lf 1144050653250650166) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 134702926594110) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252833928) (lf 9328836660) (lf 8191246189211708604484) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 1144034160575987752) (lf 11879702695) (lf 11879702695)) (node (lf 5839052823) (lf 8412724213885960978504) (lf 5839052823) (lf 5839052823)) (node (lf 3252619) (lf 747672311913824264) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 17046683659) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356211743) (lf 1026915279752052780) (lf 35738356211743) (lf 35738356211743)) (node (lf 105784551419033653416149022) (lf 9150593983432754987092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457321) (lf 828753600296828940) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 6125039693076896153626) (lf 7158066364012550996100)) (node (lf 123708011454621) (lf 900805693153017884) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486430125394151096454) (lf 954873077803057206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 134699570495500) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 774704907278172292) (lf 94560953106443) (lf 7305703377987562766374) (lf 774704907278172292)) (node (lf 1400875) (lf 119852807667752) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 139650862661696) (lf 1712209) (lf 1712209)) (node (lf 958517) (lf 134705073422430) (lf 958517) (lf 958517))) (node (node (lf 14161240211) (lf 123151745204235) (lf 14161240211) (lf 14161240211)) (node (lf 11215908654132681310224) (lf 900814488306352172) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1549304248285167688) (lf 126458065109076) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3195149) (lf 7674728314962298044424) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875817996) (lf 136348502523990) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738356162593) (lf 9150638997438796218412) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690051105) (lf 1035951066443415638) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309873) (lf 5682272796012252938260) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000375941) (lf 3391851) (lf 8191246166121964421146) (lf 10000375941)) (node (lf 12013854883) (lf 8486457122796149047324) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874309) (lf 16643981366) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742821) (lf 1103472078994309146) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695889) (lf 9328836648) (lf 8191246172719034187814) (lf 1695889)) (node (lf 24741897609229) (lf 109956934729768) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 9150593972437638709312) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 7674512142180183867400) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 1144019866924613643) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387172460461703188) (lf 1035922479140749356) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066907) (lf 139652607492186) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 6493920523659648335884) (lf 3162391) (lf 3162391))) (node (node (lf 103914386137229) (lf 1144037459110920203) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194036617376) (lf 1144019866924613684) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6913040483) (lf 9371954915616207143002) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 6493992585651732906004) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 8191210140623480274976) (lf 9740061023700435124228)) (node (lf 94569074278532) (lf 9150620974244193681436) (lf 94569074278532) (lf 94569074278532)) (node (lf 110514207752328) (lf 139646433148982) (lf 110514207752328) (lf 110514207752328)) (node (lf 17114685615) (lf 1103496268921569316) (lf 17114685615) (lf 17114685615))) (node (node (lf 2214731785) (lf 94561624227851) (lf 8191246178216592326704) (lf 2214731785)) (node (lf 103915728511141) (lf 1008922871206674472) (lf 103915728511141) (lf 103915728511141)) (node (lf 6241820693) (lf 8265096218100487585864) (lf 6241820693) (lf 6241820693)) (node (lf 2007229) (lf 7674566185375712411656) (lf 2007229) (lf 2007229))) (node (node (lf 12416360585) (lf 704523) (lf 12416360585) (lf 12416360585)) (node (lf 12819259547) (lf 123156845821996) (lf 12819259547) (lf 12819259547)) (node (lf 14832853205) (lf 981901273039814740) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 7305604284502109274124) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 1053928081825529884) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 15704342580) (lf 15235375299) (lf 15235375299)) (node (lf 59930162274341) (lf 9150639026026098540640) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260743) (lf 855765300040679444) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 909808495569223700) (lf 155653)) (node (lf 12819112095) (lf 7822194192156302082076) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021381) (lf 1026937269984591924) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076773038304034852) (lf 9150639028225121796196) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 9731907717) (lf 3441021) (lf 6494001601647080685604) (lf 9731907717)) (node (lf 125355869642884) (lf 94561624227880) (lf 125355869642884) (lf 125355869642884)) (node (lf 12175256455500754599946) (lf 1117012562409111606) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1704112) (lf 134702523793446) (lf 1704112) (lf 1704112))) (node (node (lf 5436219409) (lf 1026915279751708683) (lf 936857586492899398) (lf 5436219409)) (node (lf 846773498580123788) (lf 1144030862041055272) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510330671253) (lf 9371900862525073948744) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884832141374) (lf 7231862342004387381256) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 101165137297544) (lf 15033491552) (lf 101165137297544) (lf 101165137297544)) (node (lf 104466222497946) (lf 139649520484396) (lf 104466222497946) (lf 104466222497946)) (node (lf 1008927827197329564) (lf 1117009263874195540) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3277089) (lf 6272613637970259607564) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597573) (lf 3277145) (lf 891813891356016662) (lf 1597573)) (node (lf 10805829789) (lf 1026906483658768412) (lf 10805829789) (lf 10805829789)) (node (lf 1026937276696404100) (lf 1053967664244621364) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16577781927) (lf 134699302060040) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652990688889487364) (lf 10469212171) (lf 8191210142822503530532) (lf 9887652990688889487364)) (node (lf 57727112241189) (lf 5771788328) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989319) (lf 8412616123096857378880) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 134705074077790) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 126453166161972) (lf 999907975907491910) (lf 1812127763)) (node (lf 1433771) (lf 1144037459110920232) (lf 1433771) (lf 1433771)) (node (lf 6510272597) (lf 8486529204579442917448) (lf 6510272597) (lf 6510272597)) (node (lf 3326211) (lf 7305703361494888349704) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 1035944471856726100) (lf 14698111123) (lf 14698111123)) (node (lf 11732696719620923834398) (lf 8412697176895033917484) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025195679) (lf 9371972926716181774420) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 7453277316283856453644) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3424613) (lf 7305631313796454940698) (lf 4630585349)) (node (lf 8265006124671624773776) (lf 10469687324) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453701) (lf 1035937872303685686) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757233557544) (lf 134702523645972) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 253963) (lf 9060139048) (lf 891813892429758502) (lf 253963)) (node (lf 129204361732267) (lf 136347495350312) (lf 129204361732267) (lf 129204361732267)) (node (lf 1513262256791027728) (lf 8634031095177303195712) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 8523817079) (lf 6493884492663606050824) (lf 8523817079) (lf 8523817079))) (node (node (lf 29139004465157) (lf 139646432886795) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879686289) (lf 1008900880973856812) (lf 11879686289) (lf 11879686289)) (node (lf 52232909840411) (lf 15033172054) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 891787499989942280) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682651) (lf 1035947770391609434) (lf 121506840682651) (lf 121506840682651)) (node (lf 175926222913568) (lf 119852807667764) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510223393) (lf 1053967664244621398) (lf 6510223393) (lf 6510223393)) (node (lf 3473717) (lf 6125012668180596998164) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221798021) (lf 3359091) (lf 7305649331493499338784) (lf 13221798021)) (node (lf 29139809902627) (lf 1026906483659030556) (lf 29139809902627) (lf 29139809902627)) (node (lf 7047094345) (lf 1026937269984591926) (lf 7047094345) (lf 7047094345)) (node (lf 1925327) (lf 1103489671583268896) (lf 1925327) (lf 1925327))) (node (node (lf 1433735) (lf 125351036780551) (lf 792726999885283370) (lf 1433735)) (node (lf 11068262641749675245580) (lf 1144024264971190312) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698586323) (lf 9372062987713613070400) (lf 14698586323) (lf 14698586323)) (node (lf 16712122612) (lf 6493929528659879837704) (lf 16712122612) (lf 16712122612))) (node (node (lf 84023517546408279781031942) (lf 1026930675532202056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65425170161703) (lf 864785692227010604) (lf 65425170161703) (lf 65425170161703)) (node (lf 999920078253801626) (lf 139653010145376) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326231) (lf 7453151215494289850380) (lf 3326231) (lf 3326231))) (node (node (lf 8117414157133615939724) (lf 1144050653854679160) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5570601027) (lf 1008916274136809524) (lf 5570601027) (lf 5570601027)) (node (lf 6913024035) (lf 9150621008329054142554) (lf 6913024035) (lf 6913024035)) (node (lf 3506497) (lf 6494001592850987663380) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548871) (lf 3244369) (lf 6493992586751244533782) (lf 548871)) (node (lf 14966579355) (lf 864776894657495068) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 119852807929908) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099004218327990436) (lf 134701181263908) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1138699) (lf 3359103) (lf 8191102056431446442020) (lf 1138699)) (node (lf 56628540203047) (lf 94563771711528) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768067) (lf 1053965465221333046) (lf 129207314768067) (lf 129207314768067)) (node (lf 974931) (lf 134701315325990) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 3624304651) (lf 114361558171728) (lf 14026940557)) (node (lf 3288719403) (lf 126450683002920) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 1035937872303800392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310257855) (lf 738665112659066888) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10404098780955983101962) (lf 15301959780) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1548461) (lf 8412670155297269645356) (lf 1548461) (lf 1548461)) (node (lf 53332690001999) (lf 8486484175180238897236) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162407) (lf 7305631306099873546252) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3440987) (lf 7305766419586253045782) (lf 1597575)) (node (lf 15100813471) (lf 105563585773596) (lf 15100813471) (lf 15100813471)) (node (lf 98530627489893313900199942) (lf 1117021358502264884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 1103469879031496716) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95117487743109) (lf 85767678558219) (lf 891802893152731172) (lf 95117487743109)) (node (lf 26940786647049) (lf 126450682724392) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712335) (lf 12885606464) (lf 1712335) (lf 1712335)) (node (lf 1859795) (lf 1103490773510832196) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 109960223064118) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 1117019159478976552) (lf 1450033) (lf 1450033)) (node (lf 8120967255) (lf 9371981927318366765128) (lf 8120967255) (lf 8120967255)) (node (lf 3178761) (lf 891813890416492552) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236557) (lf 119855827861590) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114341567) (lf 8486511174787770613804) (lf 17114341567) (lf 17114341567)) (node (lf 1144037465621479630) (lf 9372062998708729348180) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3457325) (lf 101164465848332) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483200005) (lf 3408231) (lf 7010501423015074758682) (lf 2483200005)) (node (lf 2886000675) (lf 126454307012636) (lf 2886000675) (lf 2886000675)) (node (lf 5436416071) (lf 14227767350) (lf 5436416071) (lf 5436416071)) (node (lf 13355992207901063921706) (lf 1103469879702585366) (lf 13355992207901063921706) (lf 13355992207901063921706))) (node (node (lf 647199) (lf 1105960) (lf 101166210678822) (lf 647199)) (node (lf 11745452195) (lf 981890277923356712) (lf 11745452195) (lf 11745452195)) (node (lf 15101206729) (lf 1035933474257289280) (lf 15101206729) (lf 15101206729)) (node (lf 8523800679) (lf 5534689829625983565832) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981059645083369476) (lf 105562176667712) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3691421747) (lf 1144008871808237612) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357895706) (lf 16643981398) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293455) (lf 999873891047030792) (lf 3293455) (lf 3293455))) (node (node (lf 103914386186381) (lf 1026943869671735392) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389089) (lf 139646432886836) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709890896033) (lf 1117021358502264918) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408183) (lf 7453178241490100633620) (lf 3408183) (lf 3408183)))) (node (node (node (lf 319495) (lf 3252619) (lf 7674593220167616217120) (lf 319495)) (node (lf 55528894308389) (lf 8486484144393913319452) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912455614661) (lf 1144030862041055286) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892527) (lf 1103478676735262756) (lf 1892527) (lf 1892527))) (node (node (lf 1695919) (lf 126452897726504) (lf 891813893100847152) (lf 1695919)) (node (lf 11068532859376786243596) (lf 15033172008) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569875) (lf 123158724870216) (lf 14698569875) (lf 14698569875)) (node (lf 1007723) (lf 5903651732698609958920) (lf 1007723) (lf 1007723))) (node (node (lf 10134659209) (lf 1053952273296474184) (lf 10134659209) (lf 10134659209)) (node (lf 16711688377) (lf 109962706092076) (lf 16711688377) (lf 16711688377)) (node (lf 6510321755) (lf 139653278580836) (lf 6510321755) (lf 6510321755)) (node (lf 3277083) (lf 7305586270103599759372) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 900805692213231644) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 1144024264971190324) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 9372063002007264231514) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 747678908983590932) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3277139) (lf 828753600967917590) (lf 286739)) (node (lf 8191210140627843104918) (lf 981870486713958428) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 139646433148980) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400238713586335814) (lf 1103472077786349576) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 614411) (lf 3473791) (lf 7305703376888051138596) (lf 614411)) (node (lf 88859811120685952352403462) (lf 1035922479140667432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173196812426) (lf 1117019159478976566) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1007667) (lf 1103486374122078256) (lf 1007667) (lf 1007667))) (node (node (lf 11879587985) (lf 116553870114827) (lf 891817186803892286) (lf 11879587985)) (node (lf 4228243499) (lf 1026940568519524392) (lf 4228243499) (lf 4228243499)) (node (lf 6376054855) (lf 8265123239698251857992) (lf 6376054855) (lf 6376054855)) (node (lf 3187075) (lf 7305658325498614562824) (lf 3187075) (lf 3187075))) (node (node (lf 10671595675) (lf 16644104312) (lf 10671595675) (lf 10671595675)) (node (lf 12684992669) (lf 9371900847131911159852) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451415) (lf 8412724220483030745172) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309863) (lf 7010501415318493364236) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3211615) (lf 891795196571336726) (lf 1335443)) (node (lf 15100813469) (lf 9150449837458353291292) (lf 15100813469) (lf 15100813469)) (node (lf 127007083520195) (lf 981890277923356726) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500754985) (lf 1103492968776024076) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 702640716170477700) (lf 1026906486276390940) (lf 828755801064947750) (lf 702640716170477700)) (node (lf 10920940892388331929636) (lf 442408) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14966972615) (lf 126456722931776) (lf 14966972615) (lf 14966972615)) (node (lf 991349) (lf 108859503738950) (lf 991349) (lf 991349))) (node (node (lf 12013723795) (lf 116557561364534) (lf 12013723795) (lf 12013723795)) (node (lf 91880723694654925561987088) (lf 1144050653250650152) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8120868937) (lf 119860995244116) (lf 8120868937) (lf 8120868937)) (node (lf 3293449) (lf 7305766411889671651336) (lf 3293449) (lf 3293449))) (node (node (lf 51129505521677) (lf 125353654517846) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114325151) (lf 9150611975841031946284) (lf 17114325151) (lf 17114325151)) (node (lf 1144037465621381278) (lf 1117012562409111638) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211569) (lf 8191264172823892541452) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 999900282681540634) (lf 10000343173)) (node (lf 12013838499) (lf 954848888681562140) (lf 12013838499) (lf 12013838499)) (node (lf 4899528713) (lf 15301640246) (lf 4899528713) (lf 4899528713)) (node (lf 15772442795) (lf 1103489670912180246) (lf 15772442795) (lf 15772442795))) (node (node (lf 1187975) (lf 116557561364520) (lf 7305793449980110340134) (lf 1187975)) (node (lf 1417261) (lf 1116998268757737512) (lf 1417261) (lf 1417261)) (node (lf 1008921229322158224) (lf 8634058116775067467840) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798647) (lf 6493920521460625080328) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295474325) (lf 1116998269764829248) (lf 14295474325) (lf 14295474325)) (node (lf 1466515) (lf 94563771793452) (lf 1466515) (lf 1466515)) (node (lf 121510733439179) (lf 126458467762266) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227925) (lf 6051198665889813790732) (lf 3227925) (lf 3227925))) (node (node (lf 121506840682645) (lf 1117015861950873696) (lf 121506840682645) (lf 121506840682645)) (node (lf 869299194305118384) (lf 981890277923356724) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709957996704) (lf 8486511200076538052698) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244351) (lf 7010483405318030360596) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1368199) (lf 3449251) (lf 999900283084193824) (lf 1368199)) (node (lf 88255274378863047984037892) (lf 8486529180390187106332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114362699792580) (lf 126450683002934) (lf 114362699792580) (lf 114362699792580)) (node (lf 15772475599) (lf 1103489671851704356) (lf 15772475599) (lf 15772475599))) (node (node (lf 2214731789) (lf 139647037456424) (lf 7305766433879904206896) (lf 2214731789)) (node (lf 103915460059301) (lf 16643981352) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132995624981) (lf 136352864600136) (lf 51132995624981) (lf 51132995624981)) (node (lf 893021) (lf 6125039683181291503624) (lf 893021) (lf 893021))) (node (node (lf 12416376969) (lf 14227767307) (lf 12416376969) (lf 12416376969)) (node (lf 12685041819) (lf 116559775957036) (lf 12685041819) (lf 12685041819)) (node (lf 6510321693) (lf 136355146301546) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 828747003226963980) (lf 3391773) (lf 3391773))) (node (node (lf 2080595991) (lf 981870486713860124) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 15033172020) (lf 14161600707) (lf 14161600707)) (node (lf 59930430971973) (lf 9371972933313251541088) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162439) (lf 101165002719252) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 747680008495218710) (lf 1106053)) (node (lf 10625756950164884652048) (lf 900805692213346332) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 954873085387358340) (lf 1035951066443415604) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15504007367) (lf 1103486371437723656) (lf 15504007367) (lf 15504007367))) (node (node (lf 1663115) (lf 85771235426332) (lf 999900283352629284) (lf 1663115)) (node (lf 126455515504774) (lf 105557411659816) (lf 126455515504774) (lf 126455515504774)) (node (lf 5436465223) (lf 109964048269376) (lf 5436465223) (lf 5436465223)) (node (lf 111830139851395718072385586) (lf 134703329247300) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 119852807651339) (lf 891820485338775620) (lf 1204243)) (node (lf 12819243183) (lf 1026943867054456872) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470487) (lf 8486511190180933402696) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260675) (lf 7305676339897124077576) (lf 3260675) (lf 3260675))) (node (node (lf 14698127515) (lf 116557292945492) (lf 14698127515) (lf 14698127515)) (node (lf 69823350956087) (lf 1053936877918928940) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424395685918) (lf 9371954912317672259668) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522857) (lf 747674510937079820) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1089541) (lf 3342687) (lf 6272613645666841002010) (lf 1089541)) (node (lf 12953329809) (lf 8265042150715703230492) (lf 12953329809) (lf 12953329809)) (node (lf 1035937878814244998) (lf 109956934729782) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731139051561) (lf 1103469879568367636) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 139275) (lf 94567328481320) (lf 8191147093527231856678) (lf 139275)) (node (lf 10994466657705893576714) (lf 123151745204264) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396644407632502259728) (lf 954868679890862144) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040053) (lf 5460866824533992112136) (lf 2040053) (lf 2040053))) (node (node (lf 7748434236364146507923) (lf 125351036895243) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 11543150636) (lf 11879702701) (lf 11879702701)) (node (lf 1549304248956272712) (lf 128657088397396) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3244301) (lf 8191237149027105013768) (lf 3244301) (lf 3244301))) (node (node (lf 10478164980977407000588) (lf 139647037456470) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 109955995058228) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338129) (lf 1053965465221333078) (lf 6510338129) (lf 6510338129)) (node (lf 3326257) (lf 5903633724897170210836) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074117765) (lf 3441003) (lf 936833391868379162) (lf 11074117765)) (node (lf 15235080355) (lf 9150539909450900865052) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 17046683702) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 134702523695130) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302667) (lf 119852807553035) (lf 891803992664358950) (lf 1302667)) (node (lf 26941055082509) (lf 1008916274136809512) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 8486529200181396406336) (lf 5704933395) (lf 5704933395)) (node (lf 17114783975) (lf 8191020976244990836744) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 13422878792) (lf 1237015) (lf 1237015)) (node (lf 11363716796102272647188) (lf 1053936877918666796) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245001371) (lf 125359358771296) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 828743704692031500) (lf 3211543) (lf 3211543))) (node (node (lf 121506572181645) (lf 1035953267949748324) (lf 121506572181645) (lf 121506572181645)) (node (lf 869298094524989600) (lf 13422362676) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7181475939) (lf 8486529214475047567450) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 828752501322055700) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 8191246169420499304480) (lf 9740205138888510980100)) (node (lf 125355869642914) (lf 9371981903129110954012) (lf 125355869642914) (lf 125355869642914)) (node (lf 114362699792520) (lf 1008926169741606966) (lf 114362699792520) (lf 114362699792520)) (node (lf 17114652879) (lf 1103503965503078436) (lf 17114652879) (lf 17114652879))) (node (node (lf 3288473609) (lf 11543085067) (lf 891809490222497840) (lf 3288473609)) (node (lf 97318390243469) (lf 1026937269984591912) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704818709) (lf 8412670170690432434248) (lf 5704818709) (lf 5704818709)) (node (lf 1810621) (lf 720650714149552136) (lf 1810621) (lf 1810621))) (node (node (lf 12416458889) (lf 1138774) (lf 12416458889) (lf 12416458889)) (node (lf 12819194011) (lf 125355869110316) (lf 12819194011) (lf 12819194011)) (node (lf 14832853149) (lf 1008922871206690900) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 7453178237092054122508) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 1116978477548240924) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 16643981364) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 9371999954911015813216) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293511) (lf 7305793440084505690132) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 936830093333495828) (lf 286725)) (node (lf 14966595743) (lf 8264916049926136627228) (lf 14966595743) (lf 14966595743)) (node (lf 11953868501719538221060) (lf 1035944469373550644) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 125909316706469) (lf 9371999957110039068772) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 13490004101) (lf 3473789) (lf 828753601907441700) (lf 13490004101)) (node (lf 56627600613411) (lf 864785690750451752) (lf 56627600613411) (lf 56627600613411)) (node (lf 12175328513094792527882) (lf 1144034160575987766) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 958515) (lf 101166210834470) (lf 958515) (lf 958515))) (node (node (lf 9731940489) (lf 1026915282369413164) (lf 999907981276201030) (lf 9731940489)) (node (lf 846771849111306380) (lf 119852807929896) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098999269653364932) (lf 981894675970048072) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14093884496544902398014) (lf 7305649318299359805448) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101165808402568) (lf 15033171979) (lf 101165808402568) (lf 101165808402568)) (node (lf 103366039781530) (lf 954857684774584364) (lf 103366039781530) (lf 103366039781530)) (node (lf 1826911) (lf 1144030862041071700) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 828750301761896460) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1138823) (lf 3342681) (lf 909828289865531414) (lf 1138823)) (node (lf 106113677910173) (lf 1035913683047727132) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 1117018059967332404) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 666609718516678668) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652997286160605194) (lf 10470121500) (lf 7305793448880598712356) (lf 9887652997286160605194)) (node (lf 26940786663433) (lf 119852807651368) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448523) (lf 8486403099391829803072) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 16443179112) (lf 2023651) (lf 2023651))) (node (node (lf 5570224147) (lf 136348502523956) (lf 936859780147445834) (lf 5570224147)) (node (lf 12819226791) (lf 1035953265466703912) (lf 12819226791) (lf 12819226791)) (node (lf 5839167561) (lf 9150611991234194735176) (lf 5839167561) (lf 5839167561)) (node (lf 3449251) (lf 8191147077034557440008) (lf 3449251) (lf 3449251))) (node (node (lf 8043492070650799079562) (lf 1053958870366240852) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732696719070564040734) (lf 8634058105779951190060) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202833862863) (lf 9371981933915436531796) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375405) (lf 792710507210866700) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 7453205266386399789082) (lf 1409392645)) (node (lf 1335331) (lf 119857237147676) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 1053952271081603126) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 1103489670777962516) (lf 1925227) (lf 1925227))) (node (node (lf 385035) (lf 3624206347) (lf 909828290939273254) (lf 385035)) (node (lf 11611234467) (lf 139646432886824) (lf 11611234467) (lf 11611234467)) (node (lf 123709085573321) (lf 9150539929242110165056) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 7231754255613330292744) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 12886007872) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460881) (lf 1026915279751774252) (lf 12953460881) (lf 12953460881)) (node (lf 50033349713947) (lf 15301640278) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 909801898499457032) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 1053962168901124186) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421881) (lf 123151745204276) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025212113) (lf 1117018059967332438) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506485) (lf 6272586620770541846548) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3391859) (lf 738678306798600224) (lf 1105927)) (node (lf 55528894275619) (lf 1053928081825906716) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436416009) (lf 1035944469373550646) (lf 5436416009) (lf 5436416009)) (node (lf 1925295) (lf 1103496268653133856) (lf 1925295) (lf 1925295))) (node (node (lf 1695879) (lf 125351036780555) (lf 101166479114282) (lf 1695879)) (node (lf 11068532859376786292772) (lf 14227767336) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916739) (lf 116561655005256) (lf 14295916739) (lf 14295916739)) (node (lf 136905708437688) (lf 7305586267904576503816) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10671546515) (lf 1035937874518523976) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544503578662) (lf 8412580083304722071596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990912328639266970) (lf 126459138850916) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162395) (lf 7674512144379207122956) (lf 3162395) (lf 3162395))) (node (node (lf 8117414155484147122316) (lf 774704900767809564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033746499) (lf 1026930672914726964) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 9371981937213971415130) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 828753600833699860) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3260753) (lf 7010501420816051503126) (lf 155659)) (node (lf 12819095703) (lf 900805692213329948) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 123151745466420) (lf 125907571876035) (lf 125907571876035)) (node (lf 134155788124324) (lf 1103463281693196296) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 106507) (lf 3383707) (lf 747687705076613156) (lf 106507)) (node (lf 88858040197222780681601030) (lf 981879282806915112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982089117834) (lf 1117015860944044086) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974899) (lf 134702523826218) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 109960223064116) (lf 122058139566174) (lf 10805715081)) (node (lf 3288719399) (lf 136347495612456) (lf 3288719399) (lf 3288719399)) (node (lf 1098999269653250196) (lf 1053952271081717832) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114587327) (lf 6494001586253917896712) (lf 17114587327) (lf 17114587327))) (node (node (lf 85232590831888008332066826) (lf 15435874315) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548445) (lf 8486457131592242069548) (lf 1548445) (lf 1548445)) (node (lf 69825498701911) (lf 8634058127770183745620) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211559) (lf 7453205258689818394636) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3490139) (lf 8191210135125922136086) (lf 1204363)) (node (lf 123708011454623) (lf 864776896133988380) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 1144050653250650164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 1103472078054785036) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95118293082253) (lf 85771235803164) (lf 909817291662245924) (lf 95118293082253)) (node (lf 57727649128485) (lf 136347495333928) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893198023) (lf 119859653066816) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 1103496271069052996) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 1105974) (lf 12013707411) (lf 12013707411)) (node (lf 26941189365801) (lf 1144040757645852712) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120885321) (lf 9150639012831959007304) (lf 8120885321) (lf 8120885321)) (node (lf 3211529) (lf 936849886690279432) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 119856096297046) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117039) (lf 8634085127377715462188) (lf 140200686117039) (lf 140200686117039)) (node (lf 1008928926708908190) (lf 1008926169741606998) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506477) (lf 7305766414088694906892) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630683653) (lf 3424615) (lf 828753601236353050) (lf 4630683653)) (node (lf 3422871587) (lf 128653330300956) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874311) (lf 704566) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288167125515646877738) (lf 1103472078725873686) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 647215) (lf 327691) (lf 7305766428382346068006) (lf 647215)) (node (lf 15772016811) (lf 1008911876090232872) (lf 15772016811) (lf 15772016811)) (node (lf 123709085524113) (lf 1116998268757917760) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800663) (lf 5682263782215928414216) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537312403) (lf 981890277923356683) (lf 10537312403) (lf 10537312403)) (node (lf 3557187619) (lf 900814488306368556) (lf 3557187619) (lf 3557187619)) (node (lf 104576584816600607743361050) (lf 17046683734) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326223) (lf 5534689831825006821388) (lf 3326223) (lf 3326223))) (node (node (lf 121506572230797) (lf 1035951068926492768) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557171377) (lf 900825483422728244) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709958095056) (lf 1144042956669141078) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424567) (lf 6051252713483388846100) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 3375481) (lf 747685506053357600) (lf 581639)) (node (lf 55528894341157) (lf 9150566931048665137180) (lf 55528894341157) (lf 55528894341157)) (node (lf 110514274869385) (lf 119852807929910) (lf 110514274869385) (lf 110514274869385)) (node (lf 2089167) (lf 134702523777060) (lf 2089167) (lf 2089167))) (node (node (lf 7600842271574581133446) (lf 126453166161960) (lf 936849889374634032) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 15301640232) (lf 97318390292645) (lf 97318390292645)) (node (lf 981901281160872082) (lf 125357748158536) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007707) (lf 7305604282303086018568) (lf 1007707) (lf 1007707))) (node (node (lf 12416376981) (lf 1117002667811340360) (lf 12416376981) (lf 12416376981)) (node (lf 16644571321) (lf 7822320301741961707564) (lf 16644571321) (lf 16644571321)) (node (lf 6241869909) (lf 128658296356966) (lf 6241869909) (lf 6241869909)) (node (lf 3293467) (lf 6051225687487578062860) (lf 3293467) (lf 3293467))) (node (node (lf 2214846487) (lf 10469310492) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 14227767348) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 8486529217773582450784) (lf 15772442819) (lf 15772442819)) (node (lf 3227973) (lf 7305703368091958116372) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 7010510428015306260502) (lf 548883)) (node (lf 1318945) (lf 1026906483658752028) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 1026940568519524404) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400238713586335782) (lf 1103473177297993736) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 1155211) (lf 3506559) (lf 792723701350400036) (lf 1155211)) (node (lf 95668720124038) (lf 1116987273641295912) (lf 95668720124038) (lf 95668720124038)) (node (lf 8634058124478159274122) (lf 1117021358502264886) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811091) (lf 1103489672657010736) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 9060401204) (lf 8191291221909447508030) (lf 14027071633)) (node (lf 4228243495) (lf 1053962166686400552) (lf 4228243495) (lf 4228243495)) (node (lf 6376054807) (lf 8634058121173113978952) (lf 6376054807) (lf 6376054807)) (node (lf 3195139) (lf 7674593206973476683784) (lf 3195139) (lf 3195139))) (node (node (lf 120407194837147) (lf 16643981323) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 981879282807259180) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 8486511196778003169364) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326247) (lf 738667311682322444) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3244383) (lf 999881587628425238) (lf 1597587)) (node (lf 106113677893777) (lf 109961632350236) (lf 106113677893777) (lf 106113677893777)) (node (lf 127007486189767) (lf 1026926274868150326) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273269289) (lf 1103496267310956556) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 774698310208405636) (lf 1116978478823964700) (lf 828759099599880230) (lf 774698310208405636)) (node (lf 10920940888539839889416) (lf 116553870131240) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1695943) (lf 128655746220096) (lf 1695943) (lf 1695943)) (node (lf 958565) (lf 134703462809670) (lf 958565) (lf 958565))) (node (node (lf 14161207443) (lf 9060401206) (lf 14161207443) (lf 14161207443)) (node (lf 11215841098488869093392) (lf 94561624293420) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120967241) (lf 123159530176596) (lf 8120967241) (lf 8120967241)) (node (lf 3326217) (lf 855758702970912776) (lf 3326217) (lf 3326217))) (node (node (lf 10477894764999764770828) (lf 126452897726550) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1144019871287591070) (lf 9371972904725949218860) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1144036915530023070) (lf 1144034160575987798) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244337) (lf 909804097522712588) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 101165405372442) (lf 11074084997)) (node (lf 15235063971) (lf 8265096193911231774748) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 15435874358) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 1103496267982045206) (lf 15772246187) (lf 15772246187))) (node (node (lf 1302673) (lf 9060401192) (lf 882796793409601574) (lf 1302673)) (node (lf 26941055131685) (lf 13422362664) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 8412724209487914467392) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 7231790284410349322248) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408773) (lf 1116998270033264704) (lf 14295408773) (lf 14295408773)) (node (lf 29140480991253) (lf 1008900880973873196) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 128657491050586) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277077) (lf 6124985642184786214924) (lf 3277077) (lf 3277077))) (node (node (lf 103914654638221) (lf 1117015862219309152) (lf 103914654638221) (lf 103914654638221)) (node (lf 869299194305118368) (lf 1026926274868150324) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709823778976) (lf 8634085152666482901082) (lf 123709823778976) (lf 123709823778976)) (node (lf 3277119) (lf 7305631310497920057364) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1630343) (lf 3473785) (lf 101165808025632) (lf 1630343)) (node (lf 125905692565667) (lf 9150611967044938924060) (lf 125905692565667) (lf 125905692565667)) (node (lf 936859236700815496) (lf 128649974693942) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15772475567) (lf 1103490771363348516) (lf 15772475567) (lf 15772475567))) (node (node (lf 3288473613) (lf 139646432772107) (lf 855780693203468336) (lf 3288473613)) (node (lf 95119232770189) (lf 17046683688) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 139651399532616) (lf 46734814781461) (lf 46734814781461)) (node (lf 1711434936395595868) (lf 6493974564656153624584) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10805747849) (lf 14228217940) (lf 10805747849) (lf 10805747849)) (node (lf 12684976283) (lf 11543429164) (lf 12684976283) (lf 12684976283)) (node (lf 6241820701) (lf 139653681234026) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 7010456379322219577356) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 1026906483658653724) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 15301640244) (lf 15235342531) (lf 15235342531)) (node (lf 59930430971941) (lf 9150621011627589025888) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211591) (lf 7231979442191768993812) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 7010555464011580047382) (lf 1138821)) (node (lf 87046201075363972919820304) (lf 10469425180) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026930679425286276) (lf 1053965465221333044) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007335) (lf 1103489669972656136) (lf 15504007335) (lf 15504007335))) (node (node (lf 1155085) (lf 85765396856843) (lf 101166076461092) (lf 1155085)) (node (lf 1035923583015338118) (lf 109955995041832) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 7822320312737077985344) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 134703463465030) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 119856096297012) (lf 936856481612562500) (lf 1543675923)) (node (lf 1450159) (lf 1035951066443415592) (lf 1450159) (lf 1450159)) (node (lf 47834326425623) (lf 8634085142770878251080) (lf 47834326425623) (lf 47834326425623)) (node (lf 3285391) (lf 765686710423339016) (lf 3285391) (lf 3285391))) (node (node (lf 10671579283) (lf 981901276328181844) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 1116987273641639980) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658223678075989245982) (lf 8486529211176512684116) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162411) (lf 7305676342096147333132) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3514795) (lf 828750302701420570) (lf 872488965)) (node (lf 15100813457) (lf 8412616103305648078876) (lf 15100813457) (lf 15100813457)) (node (lf 1035941177416278150) (lf 981894675969933366) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500509225) (lf 1103472078591655956) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 253969) (lf 9060122664) (lf 792724800862027814) (lf 253969)) (node (lf 90068884478223274941366282) (lf 125351036895272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513254010252492816) (lf 8043735284817523802176) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007269) (lf 5682227753418909384712) (lf 2007269) (lf 2007269))) (node (node (lf 1220629) (lf 126453166161974) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 954857684640104492) (lf 12953460911) (lf 12953460911)) (node (lf 1549304248956256328) (lf 136353669906516) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3260685) (lf 882780300735184904) (lf 3260685) (lf 3260685))) (node (node (lf 10478164982626875768844) (lf 139646433148939) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 175926223028256) (lf 442420) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510338081) (lf 1117015860944044118) (lf 6510338081) (lf 6510338081)) (node (lf 3375413) (lf 6051207677487115059220) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 6125057710773940551712) (lf 13221601413)) (node (lf 15235113123) (lf 9371900838335818137628) (lf 15235113123) (lf 15235113123)) (node (lf 7047028805) (lf 116554004594742) (lf 7047028805) (lf 7047028805)) (node (lf 7315693613) (lf 1103472079396962336) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433739) (lf 119856096297000) (lf 909818391173873702) (lf 1433739)) (node (lf 59926672416805) (lf 1026930672914726952) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107619411) (lf 9371972915721065496640) (lf 6107619411) (lf 6107619411)) (node (lf 139654621749478) (lf 666607518621007880) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 10256632915856606773254) (lf 109960223178824) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387172460461588500) (lf 1116987273641377836) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 120410684874907) (lf 126458870415456) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 7010429357724455305228) (lf 3227927) (lf 3227927))) (node (node (lf 6936696433977169445004) (lf 1053967666459263076) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 954873077803057204) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 8634103167064992415834) (lf 6778806339) (lf 6778806339)) (node (lf 3408193) (lf 7010501419716539875348) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605864921497911300) (lf 3375485) (lf 891800694129475616) (lf 79791760605864921497911300)) (node (lf 1026915284114751620) (lf 9150638988642703196188) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114362699776136) (lf 1026940568519524406) (lf 114362699776136) (lf 114362699776136)) (node (lf 17114652847) (lf 134701181108260) (lf 17114652847) (lf 17114652847))) (node (node (lf 5435957257) (lf 11543863340) (lf 999895881279586352) (lf 5435957257)) (node (lf 103915728511117) (lf 1035944469373550632) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132995510293) (lf 8486457146985404858440) (lf 51132995510293) (lf 51132995510293)) (node (lf 16376365244) (lf 6125057697579801018376) (lf 16376365244) (lf 16376365244))) (node (node (lf 828750302433935496) (lf 14630469639) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12013887643) (lf 126455380754476) (lf 12013887643) (lf 12013887643)) (node (lf 15101305045) (lf 1026937269984608340) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 693631315408535564) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 1144000075715117084) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 17046683700) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 9372063005305799114848) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342663) (lf 7674737328758622568468) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p37644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x464946c4ab01dd1c8e39180a48eaf21843ab528b8776086a944c09324314a1e3fa872c8927027424951d78626475a942c11924fd4a0e40484c2a5031fdc401c87d100549fe04d831901dd1d1603480d10e8a21ec396807f000e0a12903c34501dd1fe6068920702c11d2606887450e9221ec436872d0ff201f4004842c892f027424b527d80ea0c6c077527b88ba12f2938c1f7012249c2930c06924c149e61dd8a2aa4ef12ac2db527586c64792939c4b90b6d49c60928363243149be36b913e8927129c249526d807e0292935d21b0f451c6e07e84a10e35499e24d806907ce499a934c06924cf1144217526581fa1294309871aa4c703443a4921b00fd4986004807c8e9f1d3c068525f80d2058292ec5c122a9496e90d880c8e370acc22b80690e3549663a280d0850b0a14148524ba4960342433c88310ce1a7292bc5b90985495603482a3008601ea929c34307b1494690d87b6a49f03ec153830f23c949361dd833aa417170426151e580d2482c41d8795051e005400391e4a41701a439a87632415492e3a587d790c21f5a8f5c0d123d60882924c75f0ed547be00d80d123de1c5a3d2c83b0f49491e18f86808fdf21b43f7524584a60c123ffc7db0ffd490e41d876e8e471c8c068524184a609ea3a3c74701a147c606891f10319455606884c322aa1d1291fd21d043548f603480f3014201f491dd21b0e7948e6092815ea46f15b426f85890a95473e03a91ce857b024c15e522b8d6a48aa91ac333078948ce40987db0e8510e603b84a907d610e2918c10b05fa0d22906c09702160bf4906429786360a5a917c6e30dee21c44418880a45b1f143cdc8630f35473e18d91cea4571b143715229912220ae441882aa44f1b2c371836705520ef2439c87510e51d363a680d0a44b13342eb48179106205a383c6cf0b1e1c1a911c62d22791d4e3a9887d0e5d488625680eea43f12e42d947a181a247bc3d0479f90f61e7a3c8c86d0f2148763c1921b90da1cc2909c06d054e484a90cc06b01a2481c0b25217813a124a90ac6bb06b2471437140b7812e02da909c04100f51cee43e873aa3ab475419b513f8d3a1bdc89f88648e571cac383520d80ba02ca902c87d0f411e36036920c8e471d1443d87388e2b1e343ca87150e461cb43fe9204a4231d24068471b81a21d143a487150e361cb43fc9205a40a01fa907c86d0ff148361268290a41701ec002815ea413027425380ee8e3f1c7c068475f90da1d7a903c75f10da1d2238fc71f0e951eee39187baa40b0024217520390f61d6a900c06b008603ec8ffc07b23a703448e9872ca3fb0c9c8fdc075052d1db6430876ca3f309b46dc47618fea1dfa38fc71f0ec2057a8fbc097016947868f0878ca3eb07d40af51f390f61e323b4c87d0ed11fd643d87f4a3e31da48f7c87d0e8d47b63bf821ca3d7474c3bf51e981ae0d228f3c76110c21e4a8f2c15f00f6478e3ad91e190f61cb28efc78123bb21f43a9516b813a45aa8edc7230f294766448885b9106216a142c79501a21c8c3a6427d84fa008c14251d7849a0a3a8eac0d10f66474e43d8744a3a301d419391cf84a20a5a8e6c07707d610f28e5c025239300e413d514d80b2453289bc6cd111b1c14395c88d0e5621fe43f86f68fa31b1489b47298e521f4212ec25b04ba1aca8e3c6bd06da1b9a8e2c8710f83220c3e051c3901212fa8e0c117048946fe8b7803aa37b1b4438351bb8fba1f2e44787caa37308641df51b78dd61c1a3e1c52d17351c9e3e183bf0e4e1f828dac88d111e1efa8d9c35b22e31bdc8b887c2a3630d34145836690d321a434e481990ea2062414c829111e1dca8d7c88f105146b608a83488dcb1af437251ab8476175a8d4c7270f9e0da240fc88f103d469e1c1838506a60b4a8d2c777234721d43e151a1868e0cfc077519f84be0c94169519d87261bfa8cdc32105a5182635f8608a3331b441ce8366a32f008401b841ca32b09541298386a3270e0c1c3809b04a60c8c1695191896a457a8c7c3ad0705454e1f99152a31b027425783f3092d462e5738d3f0c7634e28c4d17f1e96114c7a05187871a0e1a8c2c0d701b616ba8c1c4b50fa708442d743a586220ce41d287b310f61f4a8c0c3910dfd45fe232844d1e8945f603b8438a2f700240028001093a113428d842d02c245e63fd917790c21d828bac0e101ce00ea8b9c6f7108a45c643a8884a2df095412b86b2a2db01dc2578438a2d712c424b51698db216b28b3c0770dca1b6c22051658d0a0c7c8b1c4b901dd4586255915f840e16ba260c49b098120ce43d8832a2bb035407182448dd31af4374515b8d7a1b64373515981d209128abc0710222022a8aac87b1011454e04e84af091d45462e686fea29f171c37f5147813a0fb48a345b1895201dc23683eb087516b62d880eb0b594536038811308e6022a8a5c2070b9612ac2d9514980e212a4238843aa28f129c2475145895211c421c51438dee0ef444088830fbd450637b8829227f223c43f513d8d6a1b8c2ff913b90e2210e4418842a273189c14f44c7898e133c07751378dc61c144379135911e2232899c13b034d44c635686a90c560ca414b512f89ce13a401d429f84b20c8414f4ca3a25e14b42978ca2a25f328429b8cca99b7336c61e853718e1336e296852f1881333e6678cdb0a5632a2896c28b0569) (ReplayFast.packedGroup 6 0x9341b191bc8bdf17c42f75343895616d29a0c037025e04c499fc4410c3b187431186b2a67b160c37f43f787ee0fd435951f181260c548f847a181260c543d0533ba3c20a428b0c36322c2479c1475339a49a107299bc3d10dfd4cd6254843aa04f05c481351bda37a0b02999c49f10014cc6039820f01dd4cbe1e786fea65b00fc22e931ca657119c994c07d264f1cdc40984c2a64b06bc051532380b602da990c5e90c114c7e18f8348a52b01cc94a531da5d601f298dc0ed09a94c6608a915109a94c5e2a08190a62b172c122531380b647da985c10b00ba4c2a988c395060d4c3e1d580eea61b0c74109928ea6170bf405b53098426458a983c3e108594c1633280eea60704ac0b452a9841e01cc9545301843a028c97fc73b0f014bf61488019085d4bee25a8440a2c70cac8b152f9896a10fa97bc5e90cb14bd63aa873ca5e70fac978c4b522f94bbe3b3818ea5db00fc03d52eb8e5e1cec05144c590261312974c4a922f94b9e1ac87c10fbe0ef2972c5c504394b8e0b092e1a2ee1c7296fc4a909a9076e0ed86fe83bb04340ee91f6a5bb0fac8be52db87d6107296cc039083d4b5e35e86fea5ab05849018750a3db20048f652d389fa052a968c1a902b54b3e3ab871ca59b0fac22052cb805609ea92fc2d9007e497a964c61108814b1e02e91f6a58b45bc14152c3a43601fa960c7250f7d46f68de87a2a57f0f8421752bd8952110295dc05323ed4ae63f386f6a56f133434252b5896e03ba959c70f0b694ac6387929186560eda93dd1730c0549c608480b6a4db04348fb526b8ece0632934c10d016d49961f58420a4bf0afc935807aa4b31bdc927c7e7077d075e0eb81d90dfd49361f883ef0d6548f60fc8800816b017405a520b8f961efa900c11709a946f63c891d6a2ff016c0e880b48b2707fc2c94723811e1c8a142c06d05091cae375872a8e37025438d5167861e499238ac06f0e29333e0f79200911f03fc93d488b893e482a444c3112499221e18b9270910b023c91e47d18dd61f42441c6bd22cd21f66518cce90f701dc948487583de497a436c1ef249d21ae24e926890d3023c936486380c209ea430c6eb2379217e233917e80ff01a403f407b80d201ea040c069010101f6034807c810701a404146518dda1942327c6ed0c9d1936376864c8c971bb432545518dde15422a6c6ef0a99152637785488c031adc30046038d6e180a0c6c09103190a3e036828e814b023c05240a9811e02a215fc093057d063e048818e832302440c8443180de10c2217c06f085d028604780a0890f0254243442d80de10b2219c06f08650a560368294852301b4148429380da0a4a0b2c06b02c90586035816082c701ac0b1415f80d6057a242c0950909028e04780a2814f023c053435d8d760d721adc6bb06b50d7e35d835e8a031ae428043598d760d62160c0930581122604a84888dc71ad437147038dd61c0a2a7c6ef0a9d152e377854a8e0b1bac38246058d6e18122fec6b70bf917fe35b85fe90b321d4434484f90ea213a3e7c8750f9d211643a8844907f220c43547a991061ea23bac8830ee91c664368718904721b4411475590da1d52400c87b24b11c4e43d87128fd321ec40047e78fd21f9a3e4c7e90f911ec63f487b08f3b1fa43ce477d8fd21df2417c83f105d206e41f881a8ef720fc3bd485790c6217a428c86310a1211e43188468e4b223c3924855911e2162425c88f10951f6e3ed8856907b1f6c41e48278fb6209a409c7db10251fce3ed87f2907720ec42a478b90761e2a271c86109c520e64308838904b2184412478590c21e1238bc87d0e2d1fb643e87ec8f1321f43c446f791161bda440c8890ded21ae44086f690cb221c37b4815910a1bda34ec86b0d391c96432869c89c72054271401b8e4a006a390c72100351c7638e801a8e331c6400d47178e2e006a389c713003548fe07d8069247d4abe0fb83150745475e03691d6a3eb049403591f4a54f07b4953429780ea0a5a91bc6ef246d1c1e3758706a33f026c8cf519b8136466a8a2c0772289123e04e848e8177025c05d460b8d7e182a89cc0752271124604e8490892b027424a429b80ea0a6a14cc07505310a7603a829c85a7026c16945098d82142221dc077087505a603981688167025c05940b9812e02e2307c6bf0c1d183635f860c8a1f1b04287450b8d82142a283c6c10a0d1436360850c811701c404546e78d7a1b9a899c0992265069e04c81a6887b01dc21e443f80ee10fa956c6db0dc945b61f9916ca557015c8ab429f80ea0a7a954c32b244148fe91f807aa54f024409081ab031917be2f7803aa54b1f143d6c8630f591cc6398886d0f6e4932951c2a72499484e07e921283c30e4418041df83c21bf40ef4fd99fb206b40d58f649fb33e3c0d78fd8a4970c4408083bb066948e61508336a2c307dc03683632471165e2e5916086730eec19c40b5812e042405a45938b2648640b285970ec61f641d345938b2a164c92583a6a5430c4419c444180ee1102921c2070b691f6641d87d88f2b490c3ca48078fb6201a94fc7390ecf21ec3b3475b8eb621ec941529d806e108a94dc099041a4a3a94cc5c509794a5e136913ca52b080c077529381ae036c2db47a18f420b023a5c3250d01151e03880570115150e2a38543227d03463a580d0a523046425480eea51f)) (q (ReplayFast.packedGroup 6 0x1dc03a8071089a119c78a5033a5820d62462d03311894346a0e8358a0673ba4372501ba4a20cda774c0e701c65232462d0d1118a01cc03b903300ea406c77490370c260aac95688eca91f1fb420348c5a91e0db403a807721a2146c86d8ee901ca038ca4888c506c6444ca4983b6a92301d403b90db05564492774c07700e601c4774851b1e854346a479493292226f407280e300ea0db44a683b7126e0e7486854938db21b92a47d48f2925525628d901aa92701cc03b8075220e40a4865851b29231b9436d89b7126e0a2c46b548f81ce038c373948d8db216d20b2c29523ce0592a45c39d10c252261de94878fce2262a42c2a11e513c061548f009def3bd41548ef6a90701d4038948320e63bf2a41c07500e241a477a82a51de541a615582b320d152061778348a8ff0eb4845c38b07b13fc62be86fe9dab3fc476a82ab1fc93c2684582ab1e1151f615382a3212551ee1518f4aa8f301dc03a94778bce18aaa3ac07700e23cb415390eca8e7039c06a84d4a8e3155c247503d8df640f2930c7330ff61144930842ca6b707c49ad47158e2a0a42a33c38d07054a7e07c81f9035e1514051929f28cd51be1f08447085951b62c18506a58712f4961880c900b126c24284070fde2012839d073054e41baa35c0db01b21c3c340546987da123aa33c121035e063aa32c25d23f5518e2a28190a8c30fec359545f8aba454aa2ec3130529516e031847d083d516609b8168a8af07ec0b25455820e022aa29c6b328a312cc32983fb0921513e432944d90ae192a7f0c07300e209040c04fbf9fc2146c7df4829905206eaa25c38b0dfd4af623d92bd08fd512634c835ca88f17742fe54458b02174aa21c20527a54c8e99181e2a883179c30453af8c16182403293aea87f15b42c58548a87b103c20b803aa53b008494e543b8cbe09ac19982eca8730e741df543780be02eaa1ac28b219950ce40a91a306b14cee99d807ea863439c7d682d921e550be04e809b0d4e1962a16c6d50bc244faa15c26b0c0950a62ed86b7227d3f1e2bc8fc6a84f15c44c15425812e007c04d803128470a041835421812e026c182541f8bfe507642387c4a8370e4404b809b06860c12a0cc34d06b5502e1c980970132502a9d9c13f03cd27767e781ad1ea923a64ee88e90c5a23ba4eec6350c7627727e9d3b30ded3f1e04e80990b4615927c2c09b1f8e3e140d681af1fa53e167e3809701363d640d58f84a817160411d81e49323027404d865d0cbe26427dec09d013215eca054fbb9f763d3c0d68fbca82f1f2440e540b89ca159a9bec01f006209ea81ed359060d3f1e04b809b01323dcc81e81b11f8d4d8e2509362a3530c1c7eac01f00620a027c4d37d0c9926464c892f713193dde7bb940b1faa06bc7c45041a352224a7bbcf7720813f263e48fc8a82b162c2a5523b807e01f491d8868a82726242998976a82308cc1eb540f812e02642c0823503c9503642c88929f9321e43714f779f9206c47bb540b835606b47af54038636500aa04c6bb0f8220fc171835ea26f1bac32e9136a80f1acc12f8386a80b024c186874ca807094414c5401a4d20e548fb53ff80da092438953fd822a0f4c1a453fb824a1fe29fcc095094620029fbc2b321994fd618b81ff24213d262df85c51e914fce3668704a7e304549f7c20501dd4fb608a93eb840e03ba9f4c4b7087d4f9e7d680471fe944ee89d86e2a7cb177430153e3a7a603bc04c8386a6a34d442165229a452152a9f0c11702123d9a9efc03f01454f762a28484a7b704940c653d9863a0d229ebd25b097d4f562e584d4a5a7013c96953d381360c8c077475388c213f43a9807ca7a3047c0928f508ea71d4c0a553cf8fbe0efa3fcc06b0ff149260fa818d249205829e6c24b05b60af29e5c209026605a221dc4af08754f26326839705760e029e3d1a30fc14f1644885e110cd4f0e1ee930d0bad4f062ed85fea77f15fc37f53bd8afe141a9ddc6ad0c114ee61cb83d6a76f0c8c1db53b589ca141a21dc3f308754ece3be81bca7631af4212c3950dfd106e20d802508494ebe1f6841ca75b1b949d5c6a70c154ea61a687c906b14e9e40d8880a74b15ec2728508a6e3196c9b845518b2a15429d1c4e50a194e86209850ea73f04542e7820722c94e761a6839d06d14e6e43288570c9d0fbe356860b0c1201941f7841ca7330b2c8c353978d4a1bfa9cac23b07ad4e4e2be938ea7230ffc283538f833a158a9c6c4130c1115362c5854ca71717b42f5803aa6ef15d49bb538989ca1582903c33d240d4e1e10b85d0a70b0e3437f536f8ade4dba9c1c67101dd08e611c822901dd4e060aa8508a6ff051c0de537d90ae21929bdc2cb07014de612982d2a6e302540499370a6ef02440479375843206ea9b9c4ab09a603ba9b8c5dd0c9d4dbe26d854ea6db01b43fe920f23b648440088290a6d7025c08480eea6d3008413d536780be47da9b2c06105014c5608b9314a6c70f9c22b9361885e4a1c03f535f840e045c946535d836202829adc31107760e8a9acc6bf05014d5e02280fd0566118c03f534981ee4d229aac58103d14d4e022844b085e4d46943807ca26702642d385a301de00a40d3455b8ab644ca9a7c0a125fe08729a6c1fb06c6057a92fc0fd054e0c4c126925ea69703e49a4c04b01494d1e396807ea68b017c05b51bd8626) (q (ReplayFast.packedGroup 6 0x26de3f088730dc648ac36389bd0cd226da7f5c51b027e245c0a3899d0a123be635486e48f171e2c13a4ec980e6061242fc1fd084314840b040679df2217c47080770842019c23590fc80cf3b2477c88e110be3fac07e813f0886039c06a807700ea019c7ff929f08d64374890830f24261cb49ea8fef22494a7e016801d1ffb3f048a34fef83fa4fe27f5c07700e611ac81a4ec990be01dc7a44421884201dc09f844301ce0354016801d1ffe3d2426a9319083a107c2e685090d5a182c17d8ec89e5307eca574421888601dc2108f289e6b0a8c84a4f1d80ee007401593591ced3be64708edd827e3b72764c01d2595217e03b807111c23cb442f8ec89ddf06c476bc0f501453b260388077088600b400e8ec909e213f420e8f389d9301c403b813f1dae3bbc76480d5003a47dc038807700e63bbc764813f030201c403b8e2103ad3bbe038807700e63b9c08f8ef91dde07d496a8f8c9df3011c038807700e63b9c08f80751e2a03940718029034e06a40a587510eaa480c39e934d02c23cd405f81ef06fa028477c8f1d05aa0b649fe8f249daf4e944ce485f80e201dc76b885f1e813f069d2841c9f1b011c0d7814a9e87052c78fc7550ed53bee027929e9db306c49804ed79dae238409f8ed89de3011c07a8f8c9db33b6476ec07100e6060276cc07100ee01cc77385cb0a2e3d0a76bc07100ee01cc77385170a5614bc46289d49d9f0d8c436492f85ba0292480c38f034d23ce3e4835e91c32384221802d003a23cc2c0857f083a00a400e815b00ee01c44808ed908c23ff2480c455088e3b5a479ced111e6161c03b8901125e3b3c0bc8ef09d9f05e42ea48e191e62384480892f1d9e3b742c38071089a14542e789b102f23bea76ec07700e2161c0398f411dce16f428b85cf13613b3e22a80771ffd2386767845511e63c7c768858700ee01d447094b91fd523864798f1f1da2161c03b807311c252e47e048e191e6238478f8ed10b0e01dc76e94b91fdd3b7676782a71dba23ca855c6e3238a0d6a812c0fd054e0c3c40087f90e5a001403d4f1f9d9e238403b88f300ea01cc22a9025218a51d476ec51711ad3b3e03b807127f63b3c768c44328e53b3e4798ed11d9d3b6e229845f1e713b462c394b89d9f01dc0388ed091c301dc03888e11d9e3b4676c84531dbd3b3e470845500ee3b6a497c077125e115476e492f80ee01c47688ed891c323cc2c3807100563c7ca5289010b9e3b3c0bc88e1125e145422689b11df716fc77d48e188aa01dca4690ab0546235c29588e0a94b01dca5294ab0b0e110c07380d502f2174426a54a58b0e01dc0398071294a05e42e894bd1dce3be428b85bf136152f6038851508a626c42df8efca94b01dc03893fb9e5a114c7994f1f80e23c7c9fd8e1b0dfd4fee03b94aa920301dc480845508ce441278fcf1f11e53d26230846b22393cc622a8f2988c23ab278fc587088601dc0bc85d128e63bc67668fff125d3b3622a807700e24622497c58700ee01cc0388ef91e923b9c28b89b091e723cc22a892e9d8f0934142492f9d9a5294479844300ee24bc230846722323b1c882478d86261e32767c2fb10c524bea528ecd11e63bc42e5807300e2061c479846b294a3b3477885c700ee3adc37f892f1d9e4452497c07300ee40d403a90dd06c624ba767c3c71d9e524c1b74ef1888601dc8838461297e446a479d4a51d9a110c03b807111e624047788f4108b23b1c79c4ef1920201c4221844d088e3cec763d4bd02f2175a480c07700e23cb42268f2e91e752947668f31088601dc038802d003a2404229845f1e72107c341807100ee38848a780751e2a4fec15488f300560e3443148f38c164eb447985e70c6623b2480c4430b8e01dc03889011de25304a618ec9088e3b1a778c0710842530c765490180ee01c4a638f45088610848a7868300e2172c77e80f500e63bac28d8f29071a3bc478f82d912013bc6072802b05a60ddc32b8ef0a98f01dc03894c59e8a111c79f54c381aa0074a0086fea98301dc0388e21088e387a9fdc07700e25302778c07500e601c42298eeb1e363bf47a38ef10a360c3c0f7809509424feaa60cf2908a63c9279ecfc928311086016801d0d821afc2104f31888601dc0388f311e86111c79e94bfa97252f6016801d0a0a1072a5cc1790ba15296a5288c529722752a5dc7c1283152e629789b0a91b01dc03a948d21b142ae23390aa9fff119c23591229dbb3ffc23490029d9b3b3403880771db23b6e23590029d9b11547664ed1889a3b6a766c0711dba01cc76694a529723b44226851b1db6172c4d854b980e201cca5bc217030152d63fd920f22ee48440078160a94b16e4a5254b38bba196c2ff54b18bce182aa42d4851e3517f62ed85fca95f0c5c93a54ad8f820d7aa55c46b293f115488450458ac2069a7c6c1b1293d3dee7bd9045035e3e327bdc1b103563deaa54c6bf0dfd529e3628702a94b231429b852b1375528e1f384849ddb07d49fd4ecf81ca038c1e383b69d831f041ac4ebf9d7e3b4475e81ad1d9d3afe75f8ec1035e3bb275fc1b103563afaa50c26f0cbe1812a4fc0a325eb4bd40a553618032001c9b0549d86921a12a4dc04500fa526620487ed0e5d50ae32f942a87bb0e441a183dca5cf0d3497354978db651e2805c51b20154d4e1f09352a923422415690baa91b) (ReplayFast.packedGroup 6 0xe74a9643c18efa1f9c10c838d230e0e040c5839726ea0f0404f832d0609338e32d8d5c985b196c6b54a7f84c60c1a493c65b14951946a278bf68aab0aecab6838d0902249c35f957928a619a42aa956f270a155ca91839714fe543469b8cab148646e43ef885b1a7617843284a7faa46560cac08c2d14fe37ec0a38ce2ab070aec240958117fa294433481471ae2316c2f094190f8a215c32855818cd20a7cac0836f0cd227bc50f943514995606334957b028e14cc6af8aed18a61b1c31a8f3caaf714cc5fa5453924e0b1cabd945305de55fea28860aaaf755ec01b957d89661242abdc5e70c16182413c83ed22ea1242abcc579270955de27681a50ac555d613693c0aae314a4532556f875a546c3888557231f1aac8c75511894e1242a7dc62d0dc5514e34284a70e951a4e3e387c910361bdc34985008aab1af436c94f725ae0de42aa9452a9e353bc28054ed8a663572493c2bb0902249c69c94fb1a79249e15d838d0902249c96b857929da53ec6a585251ac153b66ae85251a8d249eab786bb0576120449394fb1aea53b429485350af2173c2668d0e924f55bc15d809d090255c42bc95110ba2173c08b84a7099a249ca7855718d760aeca769547aa8e37caa88d5112ae155be24082bb2ade2feaab9c3f3095e1242ab8c5630d62519aa88c37d2a2153b629985291b7a53b46dc556fa9f62fdaab6c57d033a5442927d24f1131533ea678710aad731841ce8d9294c714a453155698d7e4e12a11c01d0056508aab3c36f02fd559637685dd0cb645ce8b985fea89f1bb42ee865b289d558e31f8633164d55866eb955f8a5a36caaaec09d225e141c28483ed02a600eaaadc6c1270954be36785950e55338e53f8ce3043254baaacc0eb076d555e2c78db0aaab0fb4283555387224b5aaa8c85d108a511aaa7c6b50d6e309a4b5c5370a5e36f2493c92712d653b4033896292d7019c4b549278d6a1aec493554d8226022aaa5c4d910b155262968d7eaa8f14946e355458c762ccaaa1c69b06b15506368839d0e0954fe11280eeaa7b20bc44b8702aa770feca9cc3ed0c11097e12f82530c1554de29485351a1d54d62948dbcaa670d349609418aa63082409981a6aa5f0e5c64b952d8e4e5062a80c6eb2a0154ae43886e2aa5308640df53a7a74e14025decbcf073a2ef2878c7bf06b141c687790710b8243c267cc52d0a6e33e2a93d4ad10e153f6a7e8500aa4b340c2958d84aa471c443559466aa430ed4a8d52978c764a5aa8fc52d182154760128280aa371c4434f86fea91b52340c3551986820c2295cd2b90781545e2158614aa2b094c30655138d923052a88c5630d464e12a87c7c906b554366cc8da90a5a360aa85c857112a1c12a84c2790c19541e42c885caa0b1ad435c8c08aa0708040775501907e21c4915539b8dda4e6a487c067121d53fe362913ca34b46941af54fda82e0d7aa7dc6b729d953e626c88e0a9ef1b6438854f5825a056a688c5310a66149468854f384020912a78c2c3034603baa76c6ed0cb653b2a77c69b06b553b62ee939a9fa71ae40a38fd2a9d714cc2928c12a9d31364a1652c381fe4b0a9a7c0f5269d47c60fb91f08f4307dc3d0530181fe4c02930c0f51db141ce07f9260900b0f8c4025069a0d241caa1ac63528694fd603693f4a9cf03ec10e54e5862a0e9a899c20d2265458618b9160a68312dc9a05163812e458a7c6c1211f1924be024892e9e9311547a4546383f2518aa71c0f901454fc618e93f0a4930494924535d808e4d722a8c4df0aa115362b6854ca65b03e499654e1862a0af2445c103111522260808888910b00fc44247d18d6a1f42a64c57b29914a7e24d929e93d308344f454df841a3b72777c0471ddd4f9632d93e4a9bb0e7443052b184264ac2a00c10d28014c56103931490d303cc434518f8716463aa2ac05328a9156e106855a83bb016c0ee519f8caa467aa6dd4d529b602da9c7d21709220fe49c754db8046009416980ed092153660ce94d78ac61ac41c354d581b2036c16980390921534e25c94d1864a03baa67c6ab0701533613782eaa99721cc371544584765112a64c19d2595531e12891fa9233153c26f8918a98718c4135865f2781530618d829ca97f00d401082808e931d24001801326a152f6128829aa9731abc31554ab8bd2182aa52c0fd0e2952461f08430a91b4c0c0c45361821a02e2925c2d724951c569b08714a8eb12e4109870f0b655176126945ca8e701840ad54058afe14228c4c119022a17527ffcfff23114fee1c382ef23254f565f38cfd028e28fa7ffc4551ffd4c662018ad6a2c701c40839162a603119c94c52bb820e4aea96ac25304fd4b2e2728562a53f0f8c242519b876e0e2c1c34f3584b2466a500d491054e3cd2028c05108b617e420449e9896215742d949e793ce27a4500826d141127a6134826b142d279e4f389f704de27a2909c581084944861658300936326c44d0c9a10a5a26724d8c5330a5226c2470c34d227d019e470806708aa01cc03884531dd53fbe153830f23fd3fae396807a9db3011c76c4fe1a3b60a42178c2f106913b762ae81a69da307bc08087f89d9b09ec30649b7857a1e94a0248e180ce3b34470806708a6146c09f8edd042e3b442e685cb1fc208d44a688ab1fd626ec29a899d0a121aa44db83bf072e1c4449b839d1379)))) (q (q (ReplayFast.packedGroup 6 0x1bac3778dea85d71aec40a886523461eb41ae82eb013e4ecab20c2692b3d58ae3ef83c4837f0864b1581be87f70fec304563f8ae615b46c7563d85ba0d7ab1dc575149d58e69159637a27a21c434c8ec0ac6b1a3c86853a984de4ea2b19c56d1aad58c60aa850eac5f0db43745391a722180ab16c52d1a9558ae35d87770efa468c37b869506b5343e29685371a1d58a632f961caaab5554ad5454989be1522aabc58b2aad589e2b68d52aaab0dcc272857b2aaa55f2b12c39d0e0d588e137826d152158866ac856d1ac5587e2c594dcac3b09bcaee561b84de09b454b56198b2a162c6df5617ac2e37642b88a70ac2f15b42ba8a6eac2b0e1c1c1832305a5584e60b856d183558461368a94aabb160caae55a9871a56a2b07c63915912a3e1378a8ea7370e1415d939aac1b062cb05c39707095826232845f08a64462b03c6af070157b68d1884506ba57b430156058af6512ab01c63b1569580609f81bcabff15ecafec6c1289557ee1f68063083d57e63638d72abef2dcc2978b98abeb14bc6dc55f384d22c72af8d4d927c957be2978c0eabdb0ffc09f850cabd729442ba8d62abd335742ba8a4aabcf32c42ba8a2cabcb0864a1c55e397ea15d450855e18af61394aefc06500c21432aeec6bb2751576e1ce9142ab270ccc8a151d9ab2647649f955cbab9634d2aecc65b1a71575e8d1959eaa2b545416955d1aba2365aaeac39d25cd574e32d913b288d57462968d80ab9f137c6c255cd84da2b9aae5c56d1a6d572632f883eab8f136cae2c4d91b69570e137826d150d56162999584ab8315bc6a955bf8bba1bb435c88e116ad54562f69514ab7b15bc2b98dd6ab7721143f055b98cba2202adbc6cd0e0556d62ca8db8ab6709ac89e55b18ade15cc6a84ddb8ade15cc6ed55af8a523702ad6c53319110dce1b995ab8966485aad4c1a7076e0e12ad3c34d18b5569626685d4ab4709b454c559b80460a5aac8c6db238d562e2c78702aadf068c1da85630d521c42911c5db0d8e488aaa4c34d0daa1c92a8dc5331839545e2f09516a9f755246ca54d9a83a0d7aa27c52d1801513618f8684a48f491c342538f8bb2098c30550a58a5214d468450a383160e22720c35f06b61a6c34785010bf21b8a328c6bd28951556358838886e71554aca83730ca234f4a9084811a7217745ba90a5189919462aa959517de0dce2aa83731c8219448518a4f09023904a908a4b0bba280c50f90a584de0d348528358a1472844720c57d0cde4e3a328c5550ca2428c0a385770d7235a4ab681a918b22e04a0c826f09661f2424886f7007200dc012828302b63902851c5550ca2120485150a5a89a1f12851d5210dda15dc35c86f70f92513c807c14728323152493c52918e519465fd84810aee1942325c6c729f50dce2aa9595124e1554a8d864b1a822fbc5ba8d3d0ad655cc69c826f29b234fc35e92d7289632ac2598491007200941fc82830ac634cc1b98c4d27960e7480790a50a42428aa6ccd3904de177437a86e10d8a462c89e464ba9b215dc508959529b215dc52784810aee292c2ee86f52ade21743254927924e34f42aa9595124e12045f786bb2b15249ea8d94d92b22293c2aa95950aaa546ca6c959114225364493959aab4309bcacfc34d06b1249e35c86ed124e205442286f70f92292cacec26f2b2e13f49f2559b940653662be838f29b156462aa95950aaa5644acd8bfaa8c30fe4a30559b828e1ae45c0956d1ad235dc13786eb2b3323cc37b55918aaa5654ac885550d721bb4a9086f70f92051ca0c8b5118aa565e137835eaa43196ca9055918aaa5644acad57d1d9b00e40128eccab27178432555918902194635c8650a9b7536c04e938f071e06740f280ed01d6469c11983b6ab030e3c0ce85630d461bfaab7d1a30aee280c13784fb06bd4ea69d486f6aadb35a432f8b80aa4709042e855218cba2df2a8dc5550966124401c9453864a0b4a766c3fb07da3b322aac5550ad60e34ab695232a3654849c283b30d46158c1be9453148755bc52185751a6d55be2b985771491548eab6838d0aaa15ac96b84812a4634f469f8a43071a15ac96b86f50aea34dc6a095790d7e34e42ee956f10e2216c325556fa31648aaa91c38d0ad64b5c2bb8a511fa714a45224555871a0274ab685552b023f4c96b8557070a0e1c35783532b2255bc3378491005a481c0779523060955beac0956f076d564606b80eb092200941f691f7060e563e304828094ab14b452a558d843249627e9cfd31a7a3f4c5f78d3f0d761204ac495790d7e562ea278d38ab1334dcac3c52d1a65514e04e85790cde124401680ef240e134c182936b0ba53f4e2aa94531fa655b41c695812b0e15e4abc94d70d4a068c1c0958d1ae9561ea9a8dfa9fa7514c1c6956d0aaa55bc7e98a2d0dda0e3452485792af21a9435f8381124e0e5c35c86f70fce4e1e9c383bea847196c6594fd38dda0e34ab685550d72560404e95870af255e4a6b86a50d7e062c0d183812b16051cac68c2d0dee3f4c3be809f03720c14a1182172b11563629485350b9e129c26684d312be4f8aac5cbfd0a5214d42e784cd17c156262e984a7240d561ea298d632b0b14a46a255838a52303aac0c0d901da0cf42488305004a47daab7c3432a5b0c04182805d23ee548e0868684aa1b14cc52854538a664dd62928d4ca373) (q (ReplayFast.packedGroup 6 0x4ecc6e48de31c0e2edc6148c9309be15b432e86bb069a50b4ac88e028c9f32ec8e3864e974f0d3435b8db709ae57b2327cc7d1976589c64396a52b62193a547c26d151d193e327956d0c9e1bac35b838f107e205444891a3174e162c89f941099071bac41f88910b1650441cb887f235e48dcb06818b0136469c18c836d07a92e9e64195a1174d193e37586b7071e196c2ee88151b1a193cb368b771b26313a6c6c65b0dd61adc6c642eb84de0d341754c87ac4e32eca498c7d2d4a321c8e3c583238d364e13795d6990f4ecca7c96a90d6e364c40a85dd190e5a9c2928d4ead53373c2928daaad4f361c63684df1b6f0d3436b88589b2715cc2b68d92990f36dc6438d932a970d3436b954aac4f31f4b1396a52d4d44fe1cb913ead4f0e3ca7c8bf317f61bac35b85dd0c9e59b45f856a599765a8e35e93c4ac4f524c5ff51c7a38e1aa49c055a3ab462d32a08c70710c231da89fc36d282132eea6d8c7d1976589ca498cb31ada555ca7c8d4717ee1b3c35d872b073a315265dcc7d2926536cb5194f9197615b435b93b3071e20fc448913f0b16537462c85dd0c9e313cb36c56d10fe46bc41f88910d9e1c1c91b96a50a8544fe2b686b727661bdc3e48bff170a09bcacf8c5c99774ecc1c78cbb0b1615b435b8cb7195a177436784df0e5659b489f96a5872e062c1a58382ad47524ca6d8caf1ab6350c5bc8bf30b1e09bcb3a8c50ac1b48dcb068706ad430ffc30156918e8e200c94f568f8d9e1b44639568184de0baab3ad4dd236b46d4acf550baa1619362ee864ca9b7524c0ce838f2cae1ac41c394db19f64edaa03d4072c290dce1b98564a9b715f40ce94db0ac9595e2be819d071e4e4c2b38cfb2ce9592e3d88848ac7f15cc2b68d8aac4b1bbc3768ddeac3f450491b55b98516185aa0ad237105e5052ab5c4b929ed559625885aea56b01dc95a552588062f72937c34d09be49baa7cd5212ad953a635b9564a8cb0ca4a3254338c12019413d54158dda56e29e2c57d28954e3e07584d4a3931f7c91a5137a26a1c1263ed13718fa2fd289bcc7d2ca644dc5f751938d561b9289bc52517e1379e8ee87f69b5f46bc2a54c7d9b5e58bc63e41e780be079a63ecdaf292631f26c6c6f70f922de4628959f04d22baa63ecdaf071e31f466ac57d25ad3316a1e860898fb36bc956838f1b5e4b5c2b58cc5276631f435d9653226e22048c9882f03163354b488de71b26321c6db85e10daa53e266ac6bb110220bc41f889119aa36348e4834d2a82334ca748cc8a3933204637858f2b6d44de9d986bb2cae5a0cb45968f0cba162c26d834d0da22d8c5bf93c529b937ae03291c9083936365c48d8d197e55ac89b4cd5a82a162c65594dd1899331663e8daf2ca60e3cb1f93b30d764e3c41f888123262244417818b198a37ac91b8dce998b58fc662941519aa320cb128db2a71f4ecc35d96572d065a2c65b968f09b6162c1a686d129ba22443e08867271e567a662cd8f198a587c63453b7870e4edc1c144ef806a00e42774c7d98fa524c6d74c7d871e31f46d79681286637f43769192a8675a0463e8daf071e1bac8c9d5250d764b5c8c9860b0ad60d2c1319432a7730ccca454c7d9b5e594c1c7819d1bae592cb4095b11a6e062c35d883f11223594b508c7d0da20db496b81c527721c12b50c6bb110220bcb50564b833a375cb2996812b62592c6b256a189b6152c2ca8d44ac971aec41f88912c955a7e2b98beead37036c2da4dafad3636bab4ec83f11221c0ab32c3ad2cc9382e37586ed1c155a6e2be9650ab9712c42484daf9b5e2ff46d796532b965a662998beeab97594cac1d583180536be6d795caad2f0ca48fd5695869a46caae5d5cb2d274dd46b155cbaca634fa6d7d5cb1b5e14ccb298daf0a5a35ea6d7d6531b1214a46d755cbab0a572ab48d2371a9d572eb29968b0dde1aecad88b75102a468c626834d06b209a457355b1ab62572ab47cc592d1b19745a8568b9a7a19745ba527183c649c40f35689804600e420e4dd78dde1bb46eb56878cde16bab42c5331ac9464ea9291930c154ece37693b2ad07355c32e8b78a82b136ca0a56819ac219745bd495d80ce2572b3ec6ef0dda363ab05c6cb0d8e319aa92c6af0bda5852688c333077933ee06e960a804f0264013911699f333ec6888cf92a494296b39838084c300ac13082cd01dd33ee67d90a52cf933ee6be8d9b0a5e33eab3fd3cb030d59f669085271b7d57e636295f8acf714b45f05679983259de2968c0caceb12c42da511787060e1404d9672a0f7026404d8384a0f341e488b85c520f541e62df85bd20f159ce1a98355007559c611881e9020e0602b37c5ed04c159961c2809b2cc946ce35d91b2a31f463cb2f566d8dde21fc8d79237195959ae37786ed1bd159a62b68c50accf0c641695665875a469c1928384acc71b243658c70acc30e048cf86b2a3bf052c8ef821cacbf0eb4388565d87da1242b2dc703236a0d6ab2cc6bf06a617b435956579aee19745c253c98bc24f249f956559aea19745c156538b0659461c794a8ac63160cb18564f846e0f62a44d4890e0959361348358ac9732c4aa08c52ac9318acb23c4b722f9582e0748213234d1a36aa0839d2911193e2b686ed10fe46bc43288570b161534a1f818b0d2e1a34327872b0576582ab22c2632429590e8b7827aa767) (ReplayFast.packedGroup 6 0x54e424752978b021bfa6c1c79f0efd0d0635f8d83059617a432c84b3013a123c01682cb072a0d049378385032a199c077526f87524c3a6c1c57d23010d061ca80af06820c125c3c4b508f9135e36584d696df2dbc29a852916e12dbe5c3852f16dd3406a9b8d010a5e360a927cc9f0a5e32f21abc3570a0148a626d856f1af5434631d8a9ea06709bcb1c4dfd81b2035c1db4dfb8b9e175c2d3823887fb0ff4b394de98996134c9f14ddb899a11f26d7c56f1a7936ae18e83b69b3b1bac3768daa9b330e741de4cc989b613646644d93912655026c6c4df177535f62348e149af736bc43f4cfbac960bb2646c6cf0da231e263ec39d249e5502612c8031015307e367859509be48a43814bc7871e0ed40ca838297771adc5dd4baf880633d25d1c4db2b9d0d762c1850885d70bac1ae93b2973b15cc69c49d18a5a36c21ebc34d1af50d761ae8c7d05d60dce2968d4686bb31f417583d71ad50bae1eb82eb0d620d2c1a983551b1a2e7460f8dfb175e323413783590f9221e41ae85830d96274c4e886e30c72142428383731a3d0d766c682eb173a307c5d7865f191a0d746cc8dfd0dd658749d495bc973b0bac3588d89173a4dd41ae8d8d1afa2e8c6c98bc7184a09bc2b78b8a978f1b142ee865b09f633ea5d1c65b178e2e2c5ab8ba30d96136cadf4bc78cb61bb463b961d18c52e769ba8d8d168a2f1c3658b9c9b1b0bac35890331b13160c9c04d7da7520baa6bdcd7b0a110dce0ac840d00750bae17583731ac135ee09f91b2974f58d42ff43739af60dcc175865b0bba2e9c5cc86c9252e2a425d3c3731af617743768ba705d6160cb3184d718a535ee17583d71ac52e9e1b982eb174e2ebc137865f26ea0d746fe86c52c7218ec5904c778cb61bb435b8c7699f74a5c57d4c77902a468c422959c984b36245d1826f09f52e9e1ae85dd0cb64dd41b982eb174e1b1494b8afb0a522c225d3d5af1b392e766378aa886e72fd4175cba705d614b461283730ada1bbc5ce865f2c3a31da5d3c2eb184a0dcc2b6838f174e162c67d852d16ed33ee362865b0dde1adc137872b102a22041cb91a3105e0e0c1ac818b0d36152a5d3c2eb0a5a30941b9856d0dde50b42c18b770cb61adc1378815234621141af93e5027e2e9a60cc65f1831325e409878698df177432d94da984b0bac5c4c52d17e10dce1b98b89172f1b045c8c58328952e261b982eb0e1a15f41ae96570d46512a386c52d0a6635ea27fc52d0a662e1a1b9cc2505d6325c36286eb06e6160c3868d7d0cbe31bcab085dd2cd2135e137865f0d6e13fc26b8d8c86e7309464b870105d60dcc5c88b890a522e5a5c8c6eb0cbe31bc2b9852d172130961eb8c25192e1c041eb967906e70e3c0ce857d276e33ec1b94d8d84de0d341ac87c5108e4e4264bcc97285a0bac38696831b1a1bcc5bc95210b0609bc0aa95610bba376c26b869b0a1a0ffc86893e49bb71adc27f8c509b1b31bc6bec52d172d31be296956118de1bb4b0e4c97a85a0f5c612c70d2cf1306635b826f102a21148d1835f06b204fc34c96a10a192eee137834d1b192e9e1ff850e85d72e9c1eb94151776062c1754bbb8ada1bbc2a094110d6e30645dd826f173e137c6124c19a8221a5c2ee8d7d1b992eee2b686ef0a82504435b88152bae376a175c3d7174e50542b686ef26ea160ca0886b7071e0e1c15d82eb0bba30641378b5f24de2e7a175d41117760bac64b4c19a82a15b437793750b060f5ca0886b7102a468c60c959f16bd30661c795a72d012e9e9ba83d728221c34b358ba91bd236d460c826f190a17742c186b7174e588440a470d833a0e3c1c186c109ca5324b2b870d280d548636486cb18dd536e31d95b2a85b4dd41ae94178a6635029bac3d726ea358a42cc34d0da22162a0ac3d717f94ea61ae86b12cad4dd61eb93752751504632f865b17754ea61eb8d3e86bb0d749d493b398fa35729d4d3a918fa0d742998d38a7530d741eb8c7d1b4631f41eb9546a58348cc25e513f8fd21ce26dfc63b156d36deaa8864c936f0c344db4d9b8c5a18ec58f4d7dacd61adc61285dd2c3e37a2612c815110236dc417923719092e4635b8b8718be30946bd435da0660f5c5c8835d1afa54d4376865b1b3613ec1378529173113ee27c84fb2be1366e35b88150a52468c5cc95a118e135f68198bf486bb0f5c6fd8bb11b7e30841378c8f09b2177432d86ed0d6e0d3436b835d11c12e466cc8d9b1716300c6be8b910bba09bc364913d0c5a19a46cb503398fa53e4819853307ae35d41eb903317fa15cc35b86ed0bba20548d1913f04de2e7caa58b5ea27f0f5cacf8c5aa0670f5cac38d3e9723197c32d8b909bc70aec1734ddb992e2d7c63c94151909320ea0b850087af0f5c63e8d5d07ae320c6b044ff869a40ca1aec5dd0dda1adc26c872510821efc9f284ff06b9364e6ed8d9c990f1b3c26f8595245246da641c3d716f60f5c64185dd0dda1adc5fa8c5304de0d34acf87bf1aa2321c6a24d8d8dae4b04acf4cbba9ee55ac2d74c8789be1b5c3924c83ad46536a612c56d2751193e13795a287af32eca498c7d071e193cb528c8707ae1aec6128ddf1b8a15b4ab68c82984b0e3c63e8cbb0c9e5a94a498c8707ae5a3c9d991c72a421aecaab963f2d390f5eb4795572c262d1c612865d06da08cc8e383d7180a0e5c35c872a990f))) (q (ReplayFast.packedGroup 6 0x107a7fdcf5f1e9e3d5c8de8f589fef45342eb4fe98fe61d0a7efcfe91fbe3fdc7fc8ffb0bf2184c1528b269f2b015cac74759a0c241340f684fd02424b4c3ac8755104e1e0c29f821d088603d4a2a8f94a5cb040c97256f9a97e05a2190c259064247eab7bcdef1b3e14cc70056f5895e0fcc22056f388e2022a9b6d36d085e004c00c8284a533113494c56eb80d601b41b552e186d65bac03592e089c31d7c38c84e12b4558de194829c974f58dc3458ba6ac6f58dc37156f181fa406c03f4b6396ee2d8c5c18a890c6a18ec31f8b7f16fa2db4a2084130a522dd2b77c49b097d482e032828296c72a245a88b6329262e125b1c6e5167a0d3437486a70db62dfc318828b16fa182c131836d16c64664905959eaddb133423f56eb86ce0dac0fd8160a81b50348db56e98962123a41ac59b031e1da441a56e790a22252b72c38b070a0f6410096b2adc715c441f56bd8bba211c42b96bd0bfd494e1c89252adc30194ade56df80e6445c099803aa8fb1b44a3e56dd8a8a413aa52c30f29494106368904110c15b6e16782c305d5498e0349262adb3097414d56d78136025c18188bcadab010409081ab01f65b4e0c796a100f95b460fe85172b455b3e252946ead9b127428d946e829b1d748ee814ca51b044c038821325195b0e04d832101dd52ee25083e70859520e23692f2a68f04840f6818ea373118498e515d8b7e07cca734ee98266537a3a9c0410ea527960fa816087930f2437f49bd87c2111c4d6c4fd080d25e608684a723ee0094247495f8af64b2a4aac28b0c35253607e807e926f0a8c9a348f5ad86261449b894d0b1e23d24a6c8bf0dca26ea49bc8bf129a24dc4de494d8dca27924a1d4bb112124de296898491eb23144ca48bf92aa1b64462895f0d523ba49c989ad00e601c48ae8181135a45744c289550db2231449b895f0b7e1b844a6869f01ca0354014801d005604fc0ad93b50af6019c4a1841305024e141a49483117e46e447a4955930a25e44d6807300e225548ae895986de061a4aac6a9137636244d4494d930a255446286d912b2163c4a656cb8d561aa42b186fd07055b260ce96c7871e0e0a4d6d6c313595b1632b8490ad8726144bcc52d12f15b069c282eaad7f051ca0c49c981f6086c90e807c935b58bc4ca495f930a27242c7858b1359250e4af858f12e124de49b858f12854ffeaa0953523314d1e02193ff268d5af6326826305760c029bdc38d26f55aee20993b493ab104ca2049a9936226a429289d4ad73512c95854e58c4e0a6aa23c1f729c9193632d864ca2c7196ca2351218426458a497c38d224103de07b892ea6bb03d49ae53a98afa4ea29dac57b2769553e35d954e91c31aec47045438dde150a2c9c06b0b25489e35a92268e3f01ac38f54b580d652d29a8c45d008a01f2839d07308a245dc43a8017000a4d42776c0911dd95ade3308490ac7b015c8df562bac720baaa04d63d05c31bc417094092c5558f641f88150fbe468cb1e83c4ab931adcae456ad8af25ab2b5ac06308395ace08b9220a70719bc9c156b1863e4fb21d7c3b1075e03bab57c24307b15ab62d185d2aa3302bca8c42298b9e175c1149164ad57026404e8566ad531aa4355813c804f0e3c06e80df076e009ab53c107016d5a962f584110c115a8e6e88d310a4e36b2a9cd5390c1d5a863b4872ead1f18943595683872608ec9aa568189b61402b34c5870ba1594e2f682770c155946b2996509e5743041518f2aaca359a4b2856798bda182ab36c03b0332445ab34c58119f14e1e10293b6a49f161c9c34ca1a49e14a429a8ca0a1cf427c7d682db21cd595e0458180ac9705549d2563f8d7e58e61c79296ac6b026404d8386ac4f34fc2b98d62ab7b0274ade562184260e0ab0fc5731955587606980df06914ea60cd93a8ac2716d42b2560d9d9a1242ae2c0ed2b8937aea208deb29614e3e06b938eaaaf17a430595bf2aad57c619982b8a3d303a48f455ed9e424c7aaebd2412b9f17a4adf55c581b60d22a71c04b29c550ce357825528654da601a9368ab7f019430455bd87da00eaad9c3ed2b5f12cc24755a782c2003c40055a3823e0582acec34306110fe61fc848e9bb31ab43064db5ac3236d42c78dd88e4f1c9c1ac43fd8d621abc1fe55058d765412ac8c32b0d014e76368939cab0f148477651758afa13b40cd9175285b572c2b351758afa50b42b18491033645d2ab6cba32b8a3642a3ed59f24164e720cbc1970ac551e635594792ce527664ec8f0328fa421a15ac269056955ae09b86b2aac3113c2348f2caaaf17a432c92410c1549a602f9268aaa308440c34f2181b2036c34049d993b23c82aa5c4ab09a943dea9f8684a1a743dc79b82a721a542f679285211dc93c9e79390bd05663c62793c2a905563c9aa9fc4ad09a940960369024aa7310742f5860a93b30ab41508f10939327644e485891379089679990f3054e43320c9c193029e08940ef5537844a0852583c58f0b162c1a790d0b728fa3c823a4c06f0e9154d63e78892a9b7160496b54d7825e04c43594c8d8d8a3232118c2312a7d53269c890b705563c82a16c57d0ac146d68da9540a82b0a2c8cc5407849a1e829d9c42b220d37de591828b1bed4ea62768562a7230aa41598f1086830e54165834126ea06742be94d727034ac41c253758bd24c3e16586590966) (q (ReplayFast.packedGroup 6 0x2640ef8fbd0dc21ad444088a7012e02640ef8977126a0dbc7ba48819f863ef44d38533139a14d42bc922512d9192604b809903be3f0c44e8fbd1f8619244408147134522064408fc28c933f0c32488819186248a324c8e9116a3e1404b809903be3ef44bb8fc30c9222044d1c9a30c762352440c6ed0d6a3e2c440881510e2206c8d185291c8226d2478c09d013602641c283890dfa1ac42b348e99f8623a433089df0c7623c2461c63b1185273ea1388a692ef229c2bb8976939b3f0c4e9975b0cc2273431689ce916b027404b80991fb23f3482381b11ef9227645a863b113924d67e68f850dda192444091b3102a206c34d834d23460d7c131860f07fe140449a4fcd813a025c04c8fd91f995e1620993bb277926262bf93a09213506cac682eb0d5e5dca483c9890ada260a45ecfc3117a18ec31a8907296224224c6cfc3131a18ec4685311812e026c98848e991d23f0abc1c27b29615de64c88b629fa33f44a6e561381c2037404e80992c2556a6019917c9fcb0aac1598fe4ab1b0e2cb1a47db804e56a2322c03f0c8a424c3ed8736a07315d4ac64fc3aef226624eec9dd1f853e067c09039035e3f3abc0d1930711421615582b305624212bbfc0f324753e0e0d78f829f8b09ec357860a9ef73dec7e2577d812e026cbbdc38d060952e635594b8aef3037c06e809b01321b94b1786ab0db20edc1c457779eaa17e47b057758b6a3c062bc85669dff3c0477f5773813a026c32c5771835a0872bb7d20f085d5db607080dd0b695dae04d80992ecd5da604d8099071a0e12bb3c38b07095d9607080df29264ab434055278c7609b4a93922aaa1f0e4ca54468fa2c6574c424868f2a1d5d8e37a96b18c765ac2bb0c38d2ebe0b1c852575f8076069488b575d806e0b2c1aa92f7230e12cc0d2848eac6758cc6b0575b8136027497b550988325422bacc2cb071a24bcbabc3072eab042c8fb575386a205041ad57518aea20faba7ce251d72114475b572f84a25392760d295030922ae35286fb2c6908a611488ab1d4d365676086990c0122ae6ca972f11555d1e35e86c12e8e3002ba4c55d22bd3aae928833a915736540be88ab2e9208a435e8e251cb23a6402080fd00fa1cb4901973d1d560f341b7572f8d7a0f4c1b748ab91561af43608a3a849f092412783589477110c67c491b9b4609b458148ab9236365411a88ab2e5e5d3c29a8147147622bc46b574f8d8234caba6c6cb1f92567aba5c36f1d4d246e6ca823511561af43608c011826246c29a88d717c15d266ca822902e63a9a994c0ff26515d1ea758c0eac472aa460d826b168957ceb1195f3175536566ca86bd2e8e14cc6a65747ae8e36528fcd1f916115d1e6a286f90d7a353429a922519d15d1634c83589b2b1b0462f86c118021af43608d8504521b2c37188710f823654acf57438d7e015c140825304fa1beca2a92ab06095cc63fa88209b2b1afc3608ae72e6209b46bf4c038d7e1b046ca8afb04da300a943d28729755c9632f9724ae8308ec2e8573f88da3ac2b9ec1fb2b455cee07f9350ae5f1af4b974beb8d7a1b046818beb028e2902b98c6c117dd5cbe60986bd0d8236140a38a68ab7326c44dd526589a656e24d9c6bf0d82499246dc15d0309235e37c939e84531be435e97311366235c5528b0f11b6051c29a853313e62b6c1148b08936726cc35e8d4c84535cbc266822893671be435f85350a6618ec6dc8d0b136a26cc9cfc4cd256e4e7c91257318d7a1b04b988d84ae732a7c0a389ecae6f134434257358cda5acab99d45503015cc635f86c11afe18ec57c572f8df25cb626795b9847e175a4dec04f1379267637c86a301c2245eb5585ae91571b044ce88ab028e245a916c6d52b710ad691682b4a31f081c100918eacc30dfc2ad9660ae570d3436a828b2c9a185c425c84b0f7d5ca609694deae4f1b041ca933cae4b09bc5d35723858e461a96cc02325b15ac61368ba6ac4312e4b585485841a588285fd0bf290a3c3285fd0bf054e0a8c84b50bfa11e0ab485f57218b82087ab8fc06901fa0c340685701807200c40158023071e429219ad701055a0cd2819c6c50cbe40cab8ec6c10af61bfab8dc58b294d477e08f81ef23bd5a9e37e8304a933014cb53503f80c6141a7bad499207e3dd2b8cc7b7066d5c5e2c1850cae2b026c19296b2a93306c47ba4f71836206ac7b85487862e0a4a97fc04507c65264849c0f300fd412e821909f21e60a848665043a0860abc15290b6a087424c15490869faf0ebc3884fd1a90e50e27c5c6b90aee20fa7bccf79035e06ac7c54f799ef206c48214fc59f8a3d8a7c3cf871ead3f2e012808a9f8b3f5c0d68fca9f0f3f140d68fd09eeb3e1c0d58f749473111c27e8a38a07f06bc81f5049836206bc8244c2796522abc1378a96979309a41358c26966f2cdc5e4826916b12cde136826b166d088e1118f969fb7015cb214223a0ce3f8c07a81b11dde4bfc1114ed981ea3f6c82581ed1db15c4e1538f9cae03010cb8057118566020ab87c04300f9028601f80a0ae1b3c3422a90acae1704940b05709824a063ab83c39303c95c162589468ae0715040d34335a4a20cd28f5c31123d55c06156807aadff146c29c56fd88da10e2b7dc3e7094210baac7c03f00f9482e253965ca37b15fc2eb504d80424132830c06500761044905504d806e) (ReplayFast.packedGroup 6 0x4fb425a84b1093224dc0b98d8d1c7e39240218b0c9b1b01041148b0d1d66146c72b4b0d81fe4caa49bc0790d7e52fc08e8035030a04cc8fd8e5d1d4639bc74f8ea11d0a024407f846707ce24da4f1c6bd0d8233e422189e30d7e52fc35286a3161a04f40b98c039cde28e47224b0da9e606a40e188851c5238bc51cc91b0451278e35f94bf0d7a28e448d836f1cdd246e35e86c11236278c292852d1811278e48d86bd13c6300a48dc6bf0d7a246c60185291be609b4591491b8d7e1af436085250a5a246a51cc6bf04525d1c71f8e491c7a17148fc49c7868a008451c808b06861afca5f86a10d3e1af43608b0d138e3634315846f06de39bc74e8e850bf20a9457e8b290a522c2a6c6c035052d34b628b8228961b00dc5868be7896e1102586c345004228e4341808b0d7e1b0494e8474953f372c31d8b0c94ff33f42948d0a94730d0c519c6bd06de386a515c1670279278e2948c2093bf486c03e49cda46612fa4e1d73915b110e64e6843913863ac42298eac9387110c4dc49c1853e500c1834439887227344e084430d7e1b0420d8eae8873270c4e6844313be10e470f49df88d6273422186bf0d82274e20d8eb0939b118422f8e251386111c75b49c78d7a5d2a4e2c039004a40f24e1c9c108860d14045802500b2270c9748eae9387110c4e083450116009422f92e91d71270622c89c09367017c4d949c188861afc360841b08ca3ac24dcc6bf0d82106a4dac7f9296a26be00b842c934f269484f90cd05463cca4d2c9a505560a9478149a5a10e0ac478849a38cc253024cfd18704160e024c6c22d0ba925de2e69200924708b42e848e991d2248c76282a91d85248e15582b31f3123a67d397131d950896a6482248447524c35e88e90446453c491496da0d23bdc77e4961a86609f24a9d05f05563bca49ac2b1054a3bd2492c6af0caa466a48fc5b32c2603ba111c2230dc91d6676a87591dbe0a9c7f647599fca0aa476942f1a17e25b44a9422391d22574a4986ab285e248c3339373042608341c488e92926248c374866709a6088c1e782f08447249436d829f285e23a44ae94931246199c9b9820d0426084437485cb09a616e497c891f0dc20db40c09733229a151c99089350eb23dec7bb8f8112ee088c2298ac9194a18c4653475983be25843ac897720c6419451c8fce92ef0eec4bb47599fbe1d6485049779db23e4a4b0c223145627ac31b8a32926b23a4a49892309a650bc4ae866726e6084449285cb03024534990820d2e66151c36d829f04264be448f86bd126a077c37e8961270a279a4b0c1df1ef63de422384fd27aa57345ef493583be1bf435e8fdf270a279c7bd8fbb1f0e146c1b18b371571249637e86bd270a247c474949312461ba41b6813f0cae1b6c14f942f12ba199c9b985a525f21b0c2c3817b2aae106c13e8925126a3d244b08f0508be5c324b0c27d053e25b44b08ab4927f2a74ae18ad0923f1b9448f949311d2248ca17895d0d4e199c9b985a50db61b0c35486fd0b0e1af428391470cb21a0ca2586fd0d7a4e1449f496da17e0abc15882a51e1d254e8428efe927f1bf4283850900c604fc14f9147229a4904aab8925126a254c4b090bf127e18f466e8c23176609a4b3a496195420d34b2d4953956a42fc49f863d192124d64a9893519262b1c31790be92a7380c597863d217d24d649a8b2b127f18dc85f49358c5e176c85f8b1b15622c4454c86ef1b19249649f8953124a34b457289351a51254e6228c43126a2aca49fcca7194a2b2449ac631217d2496aa0889110861f04a0c8be917ce2ceca618a9e924712ac9c785b4923f1af437f971d0afe45a2474c6bd11d21bfc37286ab0cca524c48f8579290a16da48fc8e90dca1aac332949311df52142da48e992ba1994a2686850dca50bc9f686ab0d52524c35e86fd0bae5ae48b485b5041a237e2b386570711235634288d18222230e02c808a917b4ebc20d48b58aa65c123edc5771a751926018801f01a6037c7e186e1116a230c32482d506921f6c477829904f60dbc82147db8c92263416a801f00625e0a324c8b5118619242a088bd11a2037c06e8033005e007c04d89530cd21f6a468c09701360e3453f80df01ba5da4bbe8397076e0cb4334892525ce24fa45ec01f006209ec45e48c3a836263400f80311f8a563245acfc30c6a2342459c46d0c1122a62c082352449227635a91429103051c72046498c922204454889d003e00bc0ad857d0132025c457c38f03c9227600f802f0c9222a40ad88811f8622744578fd52882271431a88de915f267c01985331382160491296b4913b3f0c44e801f005e1924454815b26221afcbad962a91533ef44c146498c9222064c18fc31f7a504c10b8fc301c2027404c8241046a3f1c2bc85650ace172c35186ad2ee62204bbc86850dfe491c17d94b1131922064548881129522a637586ed13c522067de89770d6a20fc3ef83bf072e23c2324c6491f86220444ec9c30c76237a440c649123e3f0c44089af0a5e14b44b08989138122067e186b5012e02640ef88b32eb6271ca1388af133d19263248913012e02640ef8fc311522204bad80970132077c7de89771f861ad444e8935116a269a44ed41b003e00c40a39783113922be0a3893491533ef44548529115d22d629489b8913b3f0c46a8635134922067e1975b012e))))) (q (q (q (ReplayFast.packedGroup 6 0x38b62528e2d1ed139be07f807e9cd704142614e6785ae48e2731d59b0115397604082ab05623d5c72dd4c71ea9395e8fa8f509ca711bc4614e4f80da1d3c142880700321222722c37906e219e49fd4e3d81263b1a71cc17d1eb938de9058f609c674c24718c6491ed538b6250849d1eca3d9c04e928c9b1b15748c64cc7812602447ac837d1ea1300e001801126752f663088207096a01dc3138f571ed60c3c15486490cda4d7c0778f67021e3af42348c0317b23d92601c09509361d125eccf6b021e3af43138f57055218441038e29198e3d7c5ec8f4f18060d8c7b0948723c24d5a663c207096a1c3c11f85b498070fac3138f571ed601dc32496211eb60aa471488b52b96191c32b8ffb040e0cac38783c9076d2f660b49459026a187251cd2751e9d271e4e38f5c946b3d74519c17508aa3af24e3c1731ea607b49e58f50938b05d47ae49c39a224f1cb26499f8cbe2e123c4c38d133d0bf66638a35028e2f620cbc57d032d04a609482fd0f12384c4e2817902e6383c70882290a36145c7108e2300ee270a4e2c1291c361e261a186bd06de0bf473181711ca61e2472280710452146c28b8e9f1d4a270e10384b5138d24de7278e77138a38fa3c4c2fd02f605dc73142fd825224dc35e86c1068a0d0c1b78a3305fa01540b6808b02b6394c22181a903de1a0c75181030b8a4b943c3881304e6130c74f849909363a84ab983f30cc2110217ec68306861af41b78e4505aa0bf4718935d0e7e1e140d882170df21afc75187891ca6175c60192e503d65be23c4d35d0e7e1e140d881ef25c912fe24e84be85fb0d0c35e836f1c8a04a451982170df20bf4a2a8e6f244a28e221cc4b729ca189c01c844084eb07bc28d816284e7127494c412982520d0c7164129887204a417986a51c7a04a421c80971386010c1a2833d068609cc94a820309323632139c6c1126e10e4094827300f20612139c1d117d504a64e1812905623a9a094ce6301f6270c21c82f31d1e092c0218345065a0b5403d872d0e5e1e7c3b3878904ea09cc71981a91c6e04fc0e38e5d29c207b491f83bd0fbe1f041ad8129031938de03c81889c674d9c74e85f91d4d10e61a184391c6238b635e836e887338b407f84391cb538b621c8e36938b146c11449c38872395c07f89c31c5a1afc7ea89c5067a39ac7338e3326a21cdc40984bf0932127c24e8e391e3a4fb2733c9c31cce38b2735ce5705aa03fc91d4e578872395a72dc2d52475395e4e18e379cae1a0c71b4e5785aa5dfa716c9c305aa38bc0798439247538ae24f89df8b7a2c324e1c2fd13be270c715844308ba26cc73a4e2b938638ac17e89c5067a38b40d481c303a2396c71f8041024201dc25b807d26d61cb40f5926a9c5b270c03b89df1c560bf41798e6b0126025c4e28069126e1b0419e8beb1c7e01047168023096e5884a72936b1cfa39a403e81eb093e0c4c8e94e2d868a47da4e1c9df097638ac17e89c500f224dc36083451cee114473f8e2d08f2395c4e18e3f17d7016c0ad49c38d7e1b045f593d50c76270a72bc9c505e61a9471ec1c3230d38b622882fd012e1afc360805f1c5a39e42119367005a06a40e181d12c42396c71f8e7d024201042a281f92da538b602f86bf0d8238f24efc2fd13bd38ae17e80ff13bf1a0c73d49c5867a0d0c4e280fb01e6397c9188e2c938b10e44ef86830d7e1b0419e83431c5639ec757923105de01944e284229c57277c49b86c105aa38ac72b8e671cca38cc44281a9036251cc7234e6785de271435f86c100ca108a72bc6c11cbe39d47178885035206c471f8e4980c6056a715c9df0d7e1b0417e8e7500be38ac71ec3ed084538ae4ef82fd1cea017c1798e6b1cbe01a449b86f90d7e1b043518e79093638ac03e8005008238fc0ad81c70352396c2b391f1083607b473992251c921dc40c785451c793926409888b1c7b51d473e4e2b8936278e39b88132601277e341833d06860b5402289e313be0bf473d845d00fa486c39b880d1c565bbc73c4e2b85fa39ec49b833d0ffe204c4458e7d096238ac71e8e7e9c5715042ae8e2b1cb538f62479153242e00e41ef8e770cc20a6424e842f1c6b184c7344e2b83da1b0403e96d50e6638fc3c2805b02b606a497249df85aa0d0c19e868313c6011449b86f90df61b044ef8e371c5e117417789c500fa1cdc409888b1c7212e4b778e35091e15042ae8e2b03ca07b4b6a94731c51277e49b82d50872011471e89df1cf538f602286c100fa221439781a903621ceca39934b1c91278e0228e5f1cce48c422e8e2d13bf4d2c4ef873c938f1afc37d8345240e49fc04b91a8926f1af41a1836f126e04ac4e38343068a1afca5f8e6f0086278c014802f240e38f4720c079030d38f624c814f1b1b09142dc84cb161a3a8a4f1c0eb126e04ac0968e5d0d7e52fc73789c7006a1be4351833d1b1a084c75285631c7a3a744f18249052e3a1271ec6bf0d824a724f1c9c7005200bc19e8035126e04ac35f94bf1cde04b472e8d8d27e2398c07d8e530122010c034811d006e278c39692030e26217c1f18e9f1d421104330918c9b1b394c74d91fb1d0a0a8c124916093c710e4b874937938e01e4014802f068a0cf41a1893713c603bc35286a302ce04f4100818093c71af436084c9099633e249bc6bf297e00a401786f905aa278c2dc85d70b9e) (ReplayFast.packedGroup 6 0x10ee1498f670f2e096c7ab81eb04060804102843b1e9d1e5e07f810322910a2630882751ec60a4c7b382891d7a38e47a9887508de3dac7b085c50f2e09d47b196f505263d9c12d8f5700da07ac0748f6507c612f4406880b10121fbc401880100a2121c189830f1eaa191c7ac8f5b04a60bbc169487584ea3d8c075843e851321d412d8f57062e0a341448f5f23ce41ca43ac25b1eae3dac15589e5000621d23cbc095231909d63cb82931ece09d47a782031ea608447b485c10baa113428a8d088f2f0a4c7b382751e9e08247a8809103d6096c7ab806d04063d4c081820f1ebe0c5c1088f6908863dd221dcf5f1ea24f4418b83632109108640684c284eb0a4c7b3849d04b63d5c28d82751ea638e410082051d7a3d447af80ff110d09d61498f6702063f9413a42938526418a13ac25b1eae09d421091a88863271475e42939ed610ec75e8e391ea6096c7ab81eb05520c3c0808e57088611c42398f631ec2184c1f0936d052612943cb8f690ffe08447fd84309caf096c7ab8f6b055210ec75e80d7229a022c2a38f612eee00943078adf089245147b1443b9ed6096c7ab82ab087603ec7a98203040208147a78f511ebe0d8c72b91610ec645dc00391db0e6642fc3089486887710ec12d8f57055607ac8f08f630c26115c9b683171ebe10848f3d1e3010547868f08f65012a10ec4f2c25b1eae0aac8f38f6908d6020c396921b24064fd47af820f04163d3c7a8851727a227928f0c25b1eae0aac21d916d08da3d840228875061e418a43ac25b1eae01b40f591ff01223d44104820b23c110ee12d8f57055603ac06191e71ed212942518f631eca0fcc43a84432d6e10ea43ac0c323ce3da42528f6310ea1cb404151e784b63d5c0f5821104263d3ca578f5ea3c328e47af4293819e096c7ab8613094a0a4c7b4821104263d3c8d4c3631ebd21d68f987672406033c12d8f57235218443c6829105263d6400a91e11e9e0d8c7af820504263d4c7b4851710e947860f580eb041208447a88f6909463d941f98657262e125a8d4c0c304b63d5c0f591e11ebe46a47b48211295e3d3a8f0c2131ed246a6251918dadea3d928b4c10101fa45267a98e391d7910860f5820f0416084c7a793d108423da285fc07b010203fc23184571ece3d842d88f629caf080c1008e56a0e7083c1058e579cae3d3a12dc25b22d23af212dd0bf04b6080c7a980fb00d208447b4820f1ebe41cc0f580e900f61cd490d87bb23f60c841288f591eaa492c7798f5b093e452285fc0e90086396a12dd0bf22d252dc7a982050402096c12c8388a2d303a48fd832104b645a4109820d071145a6839832101d247ec12d80d7004610e47b191691e9e022c28d8e391ea63da42df95a5161145a61078209071141ce8b48f4f138a41ca8b4c0e9053a189c07491fb0046035c839808b088638e47a983211eb2024c1288f55053a18440f58f631ed60abc7ad851b0d063d9c081849d086626d43fd831522ee3d7c0b0820b27a145263418f66a0e73dac75e80e920e542fe07491faa1431484219508581221c7a839c2b11cb541a632382c0866b3af41598f5f07760c4407d94c71eaa010c19a82d505ae3d6412c9139053e0b4c7b186110cae4d8c7b24ccf999e419619080931eb1418e3418f5a9fd70a1440080071fd5417e07f9262a08709647ac82511eaa00e4018802b1f324c247b485211ec63eee3138be69f330c347ad8fbb1f313a7e74f86112c6d40f610781689d3f030481e8f5b239e3a7c7aa503d861a3fb27fdc51b1e9d3fb61908f589fcb09cc40987649fbf045494a4fd989360f8c2434fcf88e23f2c8a44fcd86c6475c3cb87ff0a3652420b2c3bb0441003e0fd806b06c6003c90892190f22005414a400f801e00440b24fbb8c4e3d8c7b580f101b6035c06c80d31f763af4089810f1dee3d9c7a98f5b061a0b5c15783370f7a204c1394fbb8c4e3d8c7b580f10086115c158807f0e6a3eec3dd8f5b061a0b5c19b4fbb82323d9c7dd849d1f8b189c7b14fc382d204d4ab54fbb822a3d4c08c8f6700863dac23489e31cdd3e6608c8f671f7603c40888ebd02323d9c08a8f531f323d5c06c8fc51ec63f0c14c4fc5822a3d4c0888ebd03de01a408c8f6701e2036c06b845120e61484b878f690e6e486c4098ef31ebe1c3c92b85b49f8700e406d84409f77126c24e8f652dea3d8a7ccc09303de0c4c1518ccf295e127c7ae8f5f1ed23e4e1e592b09f0b0c3416b82bc820b07f40f98f4f1ea605c40828ebc9ef31fd489c829f1ec6184421984571ed53dde19684bb042e022408d4f75893e497278ec44301e23d9c0898ebd1e1f5c447b54f0584261c3c32b97750b6d3c0e8e88f548033005c00c816123ce0a423fec7fb0ffa45dc8ed8161002a0a4277fc80d10121d7cad34ef780e204440774ef583e20c444004ef381260c549084ed982e63d7276ac0c3019a127424d849f1ec63d947b4809d2dea58845ec8f5a9da70c3c1898f5b250a3d62763c3f722893b161558f6a9d87030c06693e1022a127424d849f1eb63d8c7b28f6917b25bd2759d1e101053abe1f991449d5b20244454ea5885e3a8e3098f6a820b11347ad8105055a010c03f872d0fea12e42598f691eca1454a5d4ea1821e4f8475e844d055a010c7374e9f8562010c9b14e8f82d23d3a73cc38d060d39ce8be80db0115)) (q (ReplayFast.packedGroup 6 0x3af47a981ef02be1c7c8bb80030e66395a068c03501a23d6c0cd8f57057b0c6c3138298833712dc1b08f4f06c603447ad81fb0ee200bc18f843b1d7a3dac24491e481a30d847a781fb012601ac3b8803701a23d4415e8f6505823d5c1b184b70a861f5490883a3074e4d6c24d84a307721c047a98f671ed24c540cd914a858312dc71480d11ea204e409d86210f410af60688f51027604e401b8e29095e0af43c78f56857b12bc0688f5106c23d3c0fd809300d61dc408e8037049a0d8c2a187a30faa484416082bd07460e9c32383331b1a475c7b487930b3245dca2b45438f224b24a2e40d1823a0d847a781fb01a206443b880930c3a150c7ab83630b263da401b84410c2251743c98bd90fae4d6c7a9461d896a12bc7b485451ec903461b08f4f03f6024c03587710eda03442188f570932150e01b8627088110c63b787d90f4a1dac3c8824d06c653841478333255d0d8601b8543210a0d8418f8f5b06523d5c218832b1ebe45a43b88f5d02ea3af4519817301061cc47a94431854e10c22a1c36106523d5c1928f59049a0c7c7ad916906563d7c07681331ea204dc09a87711c52184430e8f631ed60aa42a1879505211e8601b84408f1f188422046538106110c8be43659eca1844b7a4361801e0d847af8133026e04d471487a1146a0d9449286b286cb1e841b28e29001e04cc09a813706c23d7c51a86531eca201c017802901de03c47a88771023a1e3c1db83b923423d6c19d87b50ed2518c7ca46538ca6195c3c786b2946b1e841b283611ebe04dc09a80371c525644308861d1ec628d42488f64946b201c0178029001e0d9407780f11fca3d5c0998f510ee2128451a81ed1ea638e49f0844d0e2a3af251aca3526d91e860178029001e0d9407780f106c23d7c7f28f5700da04cc7a88091026e04d43b8811d006e38a4385870f0d663da40fc87a11eca128c068876d28c5201e01783651fca3d5c3dcc4891ed51e8632984908f1f1c2c8cd4365a0e6271c24c8fe51eae01b40998f5101221dc4068876d06c91956155808286cb04741b2436182663d4408e87b90eda0d841b2c4b909663f2c7b443618f721db483981331ea207dc1cb8fe51eae024409b81350ee200bc01a800f1c520d84308861d1ec63dac24485431eb218a41b286470cae3da47b284a50a8a393a2a1c1f70ee2047401b824d1c7a1e340c884a10f1e15047b2920520d2125a244c00f05520aac7ad8ef71d790d9631486550cae19cc359977523510d860178029001e03bc3dc876d20e604cc7a881f71fca3d5c08e80371e3a45841b08f6522924c5c8b54361806e45845f38f6320e604cc7a880910ee207dc7f28f5700da04d409b802f0052003c0778f1d0e9e201c3a687a50f721f5c3b68397023a00d47138e2907ce122431486811eb21c04384824d288e538435987a103220d941b085d90cba150a244c06d001e38a432384890a8246a43598655217d46a638485b6a2c341cc0998f511fca3d5c01b802f0052003c0778f1d0f721db408e8f691f963d44248914980da191c32b90bfa80e3d6278ecf1d1ed21294842cbe71ec53c760078be71ec612747b38f1d09423d9278ec4d32b96198c2da47b9a0e604cc7a881f71fca3d5c0368091026e04d43b88e2901a21ee424e849b1ec63d9430e96f48f7300dc09a81370e6604cc7a881f701221dc47f28f5700da41cc068802f0052003c24c80ef1e3a3da43dc8f6727c24a3c0898f531eb64a8c75e4f1d9c52127c2528f671ec6046430e843d1e3a3d6a839c029005e003c078879701de12b47b34629a8ce0b4a310c6210c521aca3b8c30b006a47ec3b84fbb806e3eea7f2c03523f53f2ea318f649d4b187cb474771861600a40178035001e3d5c18783131eb63d647528771240e0b4a3b8cf5706263d6418b8f5f06fa3a9400787711f2b3da4782c70f1e0a13b42db47719eae0c4c7ac86571eca191c18b8f5f06fa3d441878f5b001e00bc1858ea51dee3af401493f11ea6033c08e80370a8a518c3b587712436201c244800907ce3d8cb23844305253a967ab84b31eca12dc7b183e709723da40148ed31ece0c4c7ac83171ebe033c08e837d1ea2518c3b5920f089a3a92769c00f095a3b4a76cc1fd03e63d3c76c8f529eef07cc7ba4e5780fa11a47b5494d854e25324f2c42f241e203444547bd8f2e1ef41398f628f7b110c25d888b1ed112ee1f984bb1c5211fca2891530f7a15647aa8be70c4645bc7ca48878f2e3d9443ac49b09791ef67b582af0c92110c03b87bd1ebe3ddc98447bd8b8a1e5c44484c50f7910ee25b800f063e38c477b4295863e4882149c0fb00f90a2604982d723a9096ea5a842c80a33dac97883f31eca0fac7b083df04b63d9c24d8f6708b61e5c71c8f530b8a12f440687ef00a23d5413ad2ab0d09096e97881131f95003e12d8ebd001e110c1498f6701ae230c22c8f6084b7003c14984671ecd003e1498f67001e09d47b1849b1eca0fccab9866117cd003e1498f6703d610ec7a9800f1ebe083c10582131e9e4f447b4851702c221d43b2400f85263d9c3cb8289001e10ec7a9825b1eae01b40f58317052a3d3c1088f751ed10a5612d8f5700da0a4c7b38797001e07ac18b92110f220d8c14a80150e3d003e1498f670f2e096c7ab8091018e3d44104820b041a3d3c7af8f690a2e003a43ac8131115) (q (ReplayFast.packedGroup 6 0x6440cd9062832338c40078191063e4a3a0cdc0c3019a003c03a8f571d9e0a9c0338f5f01064ac439983b90f0a08842dc819a83233d4c75e8f5b050a3d5c15e8ebd03220cd47b542bd9ea63af424c800f03221c3c2da800f26e50a160c8800f1d9e3d7c9b9819b8e1e12642da419186520cac7ab8ecf1ebd034601b80d11ec606447a8819b0932129425082c11ed1066e0c88f5106c23d3c3b8811d005200bc007819b1ed210c42c98285097203bc15e8f6727c24a6c7a98ed11eb50af615e85991ea50af61e3859303363da415e80d11ec638e42268ebd0b3e18763ff87370105167e0688f63089a066c7b48431097206447a8803729760b061608f64878f0f1c7ab819b1ed200a401785991ea638e4b108ebd054e3d6a2ccc593050a066c7b482bd08620d847a78771023a07bc3fc4593892e10c41e38f5706c23d3c3b8811d06560c947af8f5903f60d8c9444497a2d20c7c7ad443181a23d8c1b08ffa878f0ca40c88f51027604e401a8e291d4a0a621d3c4b12e910e8e25882c18aba123a15ec029005e003c078879701de12ac7b3419b83363d6c1b08f4f03fa03447b185210ee2047418f90730ff20a160c88f51006e0a120cdd16903223d4401b819b050b024c04a8f591eca12cc32b81a5092d066e1b08f4f0ee207f40688f630a4204743fc419181a23d8c1b08f4f0ee202441d38f5b22d206447b484a52b0d06461d3828503360d840c596a901a23d8c0c884a11eca5144315419185823d7c387802f074e3d6c15e8029001e45a41d180ef06c23d3c0fa809100d61dc408e87470ed206442a0929285830e9c7ad819b1eae0d847a7836305810e9e0cd8f5706c23d3c0fa809101a23d8c3b8811d005200bc007831f20e60e8c07781191ece12747ae95870e3e3da41b18f931ebd0e8e1b08f4f03ea02440688f6300d61dc424c84b3097212b43a78f651ed23d9c3ff83a2850b0d847a781f5012203447b1806b0ee23d6c8b483a70e9e1ffc14284b3097212b47b28f691ece0e8e1f38521089a10b2142cf5b22d20d847a781f50ee2024403583a70e9e20f40cd8f57050a3d741b18f5f057a062c01b8021005200bc00783c71ed210c41d180d11ec60d847a7852103ea00dc380859f0a8215142478f64886303447b183611e9e003c0c58f5b057a0a140cd8f5706c63d7c7ae83c71ed21484017802901de45a40fa8771012201ac1d3874f107a1d1c3b4811d006e10c4380859f0a8215147b28657092d10c679086571f950f1e017802901de00dc010946b25620f1cb398f05070d0e9e1b08f4f03363d5c14283631ebe3d6c15e818b01a23d8c01b8021005200bc0078499094a12840778f691eca1c3ca358657074759cc8cd42859eb60af40cd8f5701a23d8c1b08f4f005200bc00782c11ebe0a1424c849d1c5a03bc9f08ebd10da3d4a142cf5b22d20a12160c2bd22d2066c7ab828501a23d8c1b08f4f005200bc0078499093a03bc7b3811327c23af47678f52857b45a40cd8f5706c23d3c0fa80d11ec61dc408e8037001e03b419583251ebe3d641b18431050a064425284a10a823da47b284970cf616da14bc70f25250a161b08f4f012207d408e87710e3d066e1948fe481a30e8c75e82bd0c22066c1b08f4f0ee200dc014802f01a23d5c1b18f5f050a02fc0fe81ef03ea3da47a98f51096a0df49f88f591eb60934153829123e61cb4329428581a23d5c1d18ebd1d8a00dc01783611e9e066c1b18f5f0ee20af430882c107463af414b800f1eba0e9c7ad83cb10f63d9c3cb83b71c7a3d641be8f5101220a143a2824908863d54722917c874f0e8c75e82c1057a18443b8803722d20a9c25b917d0886300c3a24297863a0c8c7ad8f5922d20a9c71e40d1806a0a5c19091fb1eb63d64193916901a23d7a1d1c19b06c23d3c01a83a707463d7a1d3c593057a00a4017800f086e02241d34593806e0084739454381b645f2160c54305823d7a2a1c19b06c23d3c01a83a386c65a5c7ab42c185823af424c8029005e003c1d183a7865603ba1d1c089022601447b3849f1ed10b061608499005e00d400783a301b23dac15982ab1eb649f47ab43a3a3f63b147ab42c18582030c24c80370ca50b0603c849903360d847a780290e5a47cc1608f67093e3b547b48fbb1eae3dac1b182ab07463d7c7ae8f9302350b0624c811d019a0d847a7872d2406058403c819b1ed6145c7b482c11eb60acc1d38ec303010e9e39691f301861264014802f001e03bc1d18f57064e5b0c7af80d11eb10e8e15e861103360d847a78029001e0d8c3c68f5f27a63d62160c3611e9e00a4017800f05810af601b82bd08810b0698681191ebe49f41b18f56857b0d847a78771023a126425a84af09523da47b28f6703fa02543cb87f906c23d3c25a85171ed1066e0cd84b51ed20d847a7849903fa12a47b38797023a1dc42578f65012a1c7a0cdc03722fa110c16091770e66150c75e819b1eae0af47ad91691e1d0af601a82bc8337150c75e82c122ee1ccc3b191db08861dc41d383a31eb6030c0cd454385821d9440984431c7211c42378f531ece171444387bd08763d6a1d1c4430ee23b141d1807e874f0a9c4a683a3800e0a3a160c3611e9e00dc71482c103ea3d4409c813b267d0b061b08f4f023a057a0cdc31f06c23d3c3b8811d005200bc00780ef10f63bdc07881151ece) (ReplayFast.packedGroup 6 0xb47b180511d7a00640828f57054e06440688f4f03f63d7c007807727a63d64187916903361cb439a91f30f761e3419b8e670c220b547aa91cb0881066e1448f67005a3d8c0288ebd003204147ab82a722d20a540418f6108864b720c8c2891ece06440168f63003204147ab830f00a23af4153916903363d84022845d24c6300c04a836483370d847ac809b032200b47b18077003204147ab830f00a23af48b48069001e0fac0cd9211012a3d9425794d08583110c8b6419b805a3d8c160917d058200b47b184af1eca025421e861103350d861448f67032200b47b18019020a3d5c18780511d7a0a9c8b48069012638f4908861124360a547b083eb087a0b060288ebd003204147ab844305810a56022845d1cdd0a260c8802d1ec601dc00c81051eae0c3c0288ebd054e45a4034800f09523dac32480ef064a3d640498289242238f490d861126ae16c47b04289805a3d8c03b84a9001e3dac32480ef06560a247af419b832200640828f57061e014475e82a722d201a47f5419183223da400c81051eae0c3c8b480511d7a0a9c06882951ebe00b47b180771c65064600c81051eae0c3c8b480511d7a0a9c06882951ebe00b47b18077001e127c2518f671eca0cac90440d181a2003c0b4402d81a2003c0c880cd02d200b20c8c1051eae3a8c0288ebd00320a9c187916903363daa016c3611ece00640828f57061e014475e82a722d2003c7a7802d0c223dac2568457033612947b481910b96146c24b82a706c6521c3c991f322ee1cb4a2b8005129900b67a783611ece00640828f57061e014475e82a722d2003c7b5861308ae263ca52871b22ce3d947b48191005a3d64759878c805b5c5432b802d2b950d8600c81051eae0c3c0288ebd054e45a4228849d1d461c52144c1fb0511041619481051ece01d47b5800f0c924882082c0750032014475e800f1ed6192415980ef06c212dc7b1810505310d867b58fc50c22014475e8469003245a42598f6524ce1ffc39b971080333d6c00c8f6a8513271c7a740e586325202036c4511cdd006600c861100da53047ab406d8032192400786131ec60c7c95a401980a23af403680751eae0aac4768f5d00da0064072800f079619a41db401980a23af403a8f57055601cc00c8f5f062e0a5212ec25d0531066e22b871480db1924007831f01de003c324819b1ece014475e84b31eca12dc7b192670ffe1cdc234879700da3d5c03e80511d7a010c8e78f5480db014432a8ebc80a3003c0388f6b0c920a241e380511eb60c7c33580ee80a30f1c144861100a23d8c7b5864900e20344007806d1ece12b48a680ef1ec20ca4192832b08923d5c7ac8f5f05523f34747406d878e0a2430880511ec63dac3248071001e1274227806d065203bc25983611eca20341f3976e878f3dac06c81111eb610ec7ab83c7055e396a1e3c28908763d5c312861f001e38a41e38fc31e9d0f1e21d8f571ed604447ad81131ece01447b1844f093a03c4144861100de38e47a9807101a207bc2448e6b101a2044404920f0f7610bc1e384331112004c1f38f611ebe20047b28059208656f2244c28902263d9c0888f5b01e2036c30880511ec63dac71c8f53001e16e42e08f6909120c4424bd2b31ebd12260f7844f093a01bc24487f51002004c2174489889e12748e1443b80a23d8c7b581131ece04447ad80db01b21924244843a851301447b18f6b0c9258dc7ab828901b2036c088811309123d6c7b3843b892e12ea144c0511ec63dacb1b8f570c26192471c8f5300e2003c0368f5b03360c7c2c98f6701de3d9424e844f09720f9c4f28f6880db3d5c0288f6b0c9201c400782a900da03bc25682891ecd01b67b582a900a23d8c3098e391ea60c941958f591ebe167c3c6405180a201b425b8089087d014621d8f5b1ed6189c7ab82a900da044c7b38e391ea627147a785c500a1093602b924080db10ec7ad84b71ed6192471c8f5300e2003c077830b06520c941958f571eb23d7c154824d00da1844148859f8f221edc444406d9c723d4c1958f5f03e20c947ac809308763d6c7b583291eae0aa4036830b22d216647b388890f66200424d918c8b33044c7e744bb861e127422786131cd62034907879125f901462cc8e391ea607bc187806d1ed645a42328f751ed20144237859f093612ec7b2459f861e01b48aa4599861e3dac04a80c900223d941f984af08ca39ac406879125920a42218c49d03de113428d8431002626d2218c44d0861164e259831f1ded125e71c85c51ea510c60f7851b04b50f1e24e8445257d0d8671c8f53093a12e47b4844d0b8239aa144cf631eae0c3c3cb8499096612e47b28f69089a0a24751936c851307cc7a98e390a2a3af430e94ba820b0cb425c8f6900de1e5c24c825104b23d547ac830d020a0a2219ac0d1001e146c74742c1854e45a490d8082852b3d3c0fd8a38818317a430640198c9245a47ad87971ece003c24b887b1ec63d3c28d8f4f0c9245a47ad87971ece003c24b887b1ec6115c06180bf01820a547b4928f095601d47ab84890c2600643fe842e852b3d3c32491691eb61e5c7b3800f092e21ec7b1845701860b0414a90a100ea184c7ab42c188ae1fec3ff91770e6e217c0028e5c852b003c07887971ece19248b482951eb50af60f993f8850b05740c0419b82320a520c8cf531d7a)))) (q (q (ReplayFast.packedGroup 6 0x3b562bb937e9da70a9c9fb47158942528a267c6a10e29125e26784969cc704447314593813a164a484d40b12113b46079958e83c30d0c0f0499d81ba2672762c03f21253b0e28a96ce9d7b06ac9a340278066009a759c57b27111c6e0e0871a9d5704349b34ea380e258f2130c35304c13a8635d92b89d3f0e3cb364e8f8cb6542a349c6b90d2539e6010917490b31aec42c4e738cbe5332013c01f004d39be1c8959c9b6f196c6db4e678716599272ec5ab2add396e2be95809a3318e4ab14d079a0e34642c78d149caf0e2c88b4e4f84fa0a0412996a69c8b04249b34e3d88da4b7a220c55d088138e603091be9c6f03d4bb84e3383ea5c2a050c2d90141107e02f83ed083d38c610593d29c5b0c9432b93789c5338a422a844d088e3cea714ce2908c211647a04e29a232119c79c47158d4e1abc38a4e27960218ec6d047b38f660c226c6c57d2d8134a677c8d8892ab18dc4aa4cfd8f9e0d9a67dc58f1469333e1a39736998f0d0c3d9959c98071b6ca3b94b117b30ca4a63411b811202bc08d4a3988fe4b3423e4a3584323f42519d4c32b7648d24aac6d70856255221dc58107264f0c21d49e58b0246aa4e3c6b52a0127162c0974092a74ed49059388929b176c9164935895a033a492c68307b124062bf952291db1b049df48af8c6e0a2c86e48878972491a1eac39107a90c9e193829f070121b62eb914d0301219635b86b919f920f61c68308902358843424807a9b24f02193c32705311ffe8dd83668ffb1b2c3ecc6b5245d1f5e13685fe8fab213c9164357902e1aec1ab88668f7b012c2038fe9014517fe35d88650dee211c3e485fe8f73197c13788430f8217feba285fe8f6f34c4691852d1a251ed68d080508f6709f492282808bdf17bc32c47a5807259223cac2130e1e1e5445784b90f4306742db479783de08723cac57d0b0251d234ec5db0da61a723c9c62d0d8e48523c8caef26322b9a126c2ef0499030e29c882110461fd43c1842d019a030c10e478f894a16fc28a842d2e6214e23c6c7f70e5e10b4061807c8ee311843b7d15d243a0a4a3a9c1210ea51db625193dc83cb079402d81e28ec701a47f7474f81a6037412247478e9656441c0474587225c72398c12d034d1c7e02d926c8e3704b410081a68e2b0fdc21e469195ca18ec69446559b6a37fa329c26d09760d7a313ccfb0bfd18961658e788c43210c3e094490bfd187eae794aa8c3b187430f89530c4217047844621a11a0aac785461f926a0ac41528f190b823c5a30ec61d20ce42cc2e090b08c3b187430f82a320de1704871461f9dfa17047a6461da8f643822d8c3430d09167e33393048b3b1a4489e44bba83a180224bc23f0ba91226480838085af027425893ea803300647d38f9705ae3e8a220c20d2ac910ee1c9939487ab0d0c1ea44338cde4994077442f85ca4a941ac43c788264eec28543658d4e4e321b0c75502950cde8b89640866b0b44a1e932086270da428b8860852b18ec5844291873a3442144c2130b690a16165865883f70434059419b871e1b0499e41058dde1ae491440d1893e07fc40040cf86564fba028c39307b1006600c90e505b6425a00cc2dd05b24242008c1032665003e0078f5701a23d3c008801900a2473c7aa8f991fd901460078f5700a23af40cd8011019e00640788f5b02360c340828f591ec63dac14f8e9f0c223d949a986571c6d003e7ae80511d7a066c7a9801901e207ec7aa92550e6e204c00883171ebe03547698f67019e036c0078f6b08d2222c2618f690b724aca0fdc011062e3d7c1878f5b07960c4c7ac801901b2003c177825305a6198c1db419b8022006408a8f5b061a3d641878f57019e014475e81051ec6066c39683351ef1066e00c81151eb604147b1801106223d7c1878f571d423c0a082c011061a3d6418791391ead004600c80d50022041476a93e0820b014406882851e9d0046008819b1eae04140288ebd23a20a52082c289020a1cb43cf80d11e9e07d47a8801103363d5c66381fb1eb60df47ac8f0304963e12144c01103363d5c663801901e2014475e8069051247fa0cdc19b003203c419b8f5b06c20ee4755819b003203c40288ebd00f60414001829086c300440688f4f198e0a440fe92b11ed1041600c80d11e9e07bc7a993e101e201440828ebc85230cdc7ad819b01a23d3c00c80f101b6014475e8069100248448ff90250e5a1e4400380830522110c2158611087e3d8a19bc19b0022331c0fdc0d11e9e006408a8f5303de04647b380f100a23af403488010e5a04120cdc01901b6036406987b8802303447a7801901e2014475e8f5f03f600440cd8f56802303447a780511d7a00640088f5b022a3d4c8e78f55199e014475e91cf052b3d541588f6a8023014475e8011055a0a9c19b8f5504a23d5a008c01901e2014475e80d11e9e3d7c0fd8011295e3d5a008c0511d7a0044144c0431eaa094400c80d923f500460688f4f1ebe07ec0288ebd00d2006407891ff1ebe03447a7801901b2024c00180111eb20a247aa8253066e0a5439691f3051e531c7ab428f86c60a3a19bc01901b2014475e82a723f63d5a14ac01901e2014403d8ebc851303447a78f5f00a23af415690651eae0d8c463419b9d8a52ba0c8c5c10b3904162338082805b14b42998cbc803300b47b18191003212d476c8f688033) (q (ReplayFast.packedGroup 6 0x4182910c01d2e69486600e9714a14b007485248d7803a235a1d7c01d075d484600e96b2a40f00749c15205803a58828ffc01d2dc93a7e00e8e9e8463007411843fd803a0ff28fcc01d24dd37a600e8de8a3eb0074b395117803a445a8f8c01d2ab9479e00e943ca3cb0074a2151e3803a49fa8f0c01d27d9476e00e93d2a3af00749f151d5803a4fc28e8c01d240d46ee00e936a8473007411c51a1803a4dca8b2c01d26bd44c600e9308a25f00749865113803a4a6a878c01d251d40be00e91a09f0b00748b240ef803a03ba263c01d098d00ee00e803a9bf700748974881803a44c240cd493103121961368ad6903333d46fd8cef10ca01cc68b8f79107e205443891a3103228dc4408bdc9ef3198c68e4dfb803a0e3ca0785812c721a945e386710865376e32f826f212d349e00e8dfa9a3f197c5b64d1d8cb633ca68bc577146d342e2968d0a9a1f09b42ed834d2a9243c2681c6691a392ebe1b6915a936318ec56b49a98c7618b45704995871a46ea039c0730dd633da4aec2cb2c0e0a1205dc0bb286e017406048f587de1582466c5291a2501cea498072918b149467448bf871e3fc2039c0730dda198c6808d2e81c7340c5d78d2680e7524c03980e301cf15ec2d185cf0cc6254a071c6630dda01c46974075803a168c7e3914880e71bbc37686631a2d01c66878d1e80532f746738147146d0076014801d06da00a400e8073118a161c47a83ad29ed00ae1a6813f21550076466895d1bb60074015857b135100ae0148ddb11ea22fc07380e30b5e597a00ec07500e2007401589b1132a0a044d34995932a104c7bc860e93632654360802900ea01c47bc89b0935326a4adc49b1a65e0bc24cac9951bb626c27bcc01d005609ec0148391003a00ac9ac86fe9ec3484c05b4073805201cc0388241030d3b262bc86fe92e315ec9d1496f8546404a4b3c6e50d5250124b1c96d036223a24a3c3971f0924b609280d4921f127421648cb8a82123a06ac541031d019e1ca8300805300a403380d512de243c4658967125a09b49d68962925b019c014892d01aa25bc03a80711196259c178832d121e251caea897092cf019c496890f069a232c4a3801d0056098c140959f292e1efc4b387cb282a25c6a4989709377444c81749a1869a3de24c2c5db0ca501de8f18e32805300a403b807106de1b9423e84cd117d03567b08029805226146ed89a101c6035403980711d92061c0aa8244930b1ba44ca402989e200a4299898500e601c48e840298dd213c403980711376061c0148235135147468e881869bb7257403b80711bb5474611a8028a39f15fc2e751c38afe48928dfc2d1070d079e03181e6a3774e5c9cc4e0186fe1aca695d1bb237e380431e8d2aa37f18dc3188d26a3772b8c594862f165946de36386cb158146ae35786ab0d6251943154ec980e23b2234dc69306b61a5434d93a6a25b18c489651a98b06143a895c10f1186143a5ccc6c129ae140c71c4b8b8bda094430544ff89fe2e642948b8a967f14cc59f508380aa022a7b7d5f32c4527767b789dc9f030264a814f6f9f0206c40d58f6ea0eb1be42e750559f5a06c483b49b5a1061714895454388de473212dc3eb08de150a009c9b50026096a7bec08f012a3df22acc55909620fe215ec5c105793eae83a8fab035a41528d3c38d07013d3e3648f4ea31b126c25e9233014945d62bf850ea1eb146c87a50fb8a36145c87d51138a2e146c88951719e2e142a8b5c4df197d102e27e804f081545a627684eb0075459e2948533161145860239324a297504c4cc51498e22174449a85cea2734bec23b50e589660a12870c05d050142fe2158f7a9f9f3af4b508fcea1630e34850c2cb0609425e35d8577028e5662849c465138d12262448388a12312ccb62508d834a13b409e50858136534a840c091247941ce28b8e32857b126c08182bd250541be6788d3b0806359a80dc0fd0566406c9ab46018bb609b43005069ab6a37d2833c3ad20cb0e2c1c05063aaaa3aca821c6eb2bb940b62df85bd210140963278ab11ff709ac1368b4c9fdf053c0ef4fed80b2108a7f5cd3f0aee294260acc150a52302a7f4d6210e213f9628d94ba9f9f010407d807a9f9b024c18692109f971a4c1ad4fc5957a2b142998ab69f3f024c0478f9e9f871c5494094ba9ec73d8cb29943c8c4f197c199826b0c4d3eee28a851720593e9e6b5865f17053e8ea088bb50cba38127ccc65f16c53e56a5882fb0d093e4e37e939e8c0318c43004f858d9a162c8db47ff8ffe0efa7bcc6cb21553dd608785469ed71b1c31a86e29ed30dbc0c1483d9d5620f24a1c94329b93d9e7af81809ec73d8c3044f5f806e00940ad4029803a00a40388f5e9ecb3d9431d863f19493d96b078ad09ec74e2c13c860e998b594c6624f5d9eba1e0a7b0c6e106dd3d7e0ad81849ebb1d7c7194f5ba32e39227acc0f325d93d5e10b96689eab03d40524d77853e0bc26b2c65b1aed0c5ea0b8d64862b0c5c18a90b49ea70dbc1124f51826a40f27a7c6cb0d8a31ea78ecc8d0dae326a78ccdb51bd93c5e0a8815700753c3e83d91a69c6f07b471b49538af6254a49ac11712693c2e0f696d48ee301143b8428f862e0a3a218c103086109ce08182729e131b3cac54f058726593a781c0932e3d3bf607e97109cf300d473c4ed98726546242cc6eb10b1) (ReplayFast.packedGroup 6 0xf5c91c90630b4a468440885d687af01cc35a887f07ae44d45e7954117d928fe652925d147d346e64f86c11a363d962bf944a9a371b844d896511bd63294a58826324ba28fc61c4ca596da19746794a3f80e61ad437b87c92b3e48fa4d8cdeb13611a4621980730d6a1a447b2839d147e18ec56e903913d928fe51f8ca51a354f0e36093bf8afe4e129ddc57f274f1b048c05105821a0c12797d5611e5e115c88253a38cd616c4737810d09a937ae31f8deaa50b08042e84deb8a5e2ba26a2c57118a1344e29b852f1a8928ae0cf8a2a9a0b4da40d34ca18ae2354a64fd2850cd252c41318deb1942344c64f8d0518762f7c56c93bb069a4e9caea4d138c7e4e8a650d2851bd652c413186690a6a14a46508c3d1a2646d45f053a7855246663df87cb233137ae9d38deaa77730ecacf8bdea74f4a14a5894410dc2594435f85b126b219ac9c28977232e3d6c929903d03014e8e2978af89bd737ac942539f871a1e2418083050d4a484c96353978a5e14d46bf5395822e3e029c5c39529510a6614f8298a713017403081e8a707179ca3b83eb2c9146762c0919ca5673fdc0c4431b8dda2cca14cc29906360c028b3d167256532fe2948d4e87871c1444c87e707864dfc6c08c87197d4dfe2948caca6e73c5ca0251718ae2355241ec83d0c1d36ee20996309613104c8b84afb961236042968afa961314cc2948dbb0c6a2c226cbc17b25792bee6cb863515f536066c0863515f1330633380ee94c700b466585291981295e5318a5695b72b6c2968adca3834e3c8e0536da58e0c128b8d6a50c92182435685ed22e14dae31a8cf0a6c718fc3198af0a6bf1abca19860aa6b716246fc5359a29a09d29a9c1851eea060a9a8c5b1126a0f529a5c5ed1e2d4d1e06d80eb04894cfe2bf86c102aa08d48d485d7071e4e1493481e89adf196c6b7533da2d215a2666ccd90a5a333299dc6eb0d6a20fc44894a6a6672c5431a8ddca62314cc98896f6a65718b431d8d9b0a662bfa992ccdd0c6a2b4213fc039004a09fa991c4ad0d0613447c083d8a62318d457e4d199a324c4298cc2412449349669293170a5a2b7e56f8b1ca61b349498653179616370e31a8dc2a6232cac31a8e02a61b359c31a8aee9a4b18b431d8af09a3318b431d8b2e953f1b843168a9e95bf18d46f749a99a3226a468c8d2515bd4c260c1818700aa5532982c24123794bf69919706a4ff192493f52f98ae62bb2553ca8f154d4bb606b969a998f0e4466352c98c924afe8e88684a573133414a52b589921344077411b846203bc8e8811aa5672be42968afa852b1b848c594ed0a5214cc14a44978c92133424b898d24fd4abe54e863b17ad4a961f59646a54715ac68e887ea53b16d494cc20d0acd438618090e106094a1694289b08d231a4431f9298a53704a48f452998c722caa713d5d91c4d347668e8ceea07f40fc284528fa9f220fa946c3bd065a1a12944d18909a61a12942c63f0c7214d457e49b1936233ba940d5550ac149fe33680ee8473160411c9224a4fb2fb431c8c28a4eb084c077526f847e033a03ac57900e9131e2bc85d70ba21694263526d8aee15bc535467d8cfe19f4077526b82a600ea652c07320723292446c6eb1119381e37586ed1c0d492e2968b0a85db06d41765239a4ce28da68bcd1719cd43461a696449ef347e48524f57a4b23d5c3954d1f8afe1742466c8cd1a09342632d96bc9a0f341c2c585951a11342e2198cf69a07162c7e846778476014221dc23b281610ec4e246758cea19dc0774b73875a198cb2f90f122be08349298e668867524c2194ae1871623b24b4c3ad24a6463c91c4819a2ca2042219ccf5103210ca4b2cd1f19dd20667bc8cee886710cc4b288191a06342c5b989692d6219a45704b7380e618b43638b731a1b15d43ec4d0b9032066c9364d038d6a1b0403993850ad620fc438864b1a0614b468649698cd22fa24b2cd0b086720644b286c10afe4e1492580e721a25ac44f6926b0cd215fc9378969086549ae039862d0d8e49ac3ec50d180e62f845f18a0f0d9215c486887d892cb20642bf896524de10ce3388432a4df16a4491524b871e492a936ca0f2d6227b2686c6691a19349631a8d24905320a42a744d78bba135a420c84110aa1932935c0e724cf15c46755265943a15d4620525d946e15d4676515981b24562442c1af1109495e2d48710a4ab1aec8a0524b82aa160c11a81e90bae49a48d44b7397ca5c945b94b71abee14b45b8523facf62f9291ec5a9225a5abc903523baec61f5a91cc38b075a5dac89683d9047a481a896c347240d3c161d6976b00a23c1411392069a17342c68d4d27875a5dac1c5823b07b20cfc69350f1ad0e597a693c9c51a4e16a48784d278b02349a5ccc6c90fb1231608580b890332064673479d84d6530c19988490f3a44b240cc819118a33b200ec01d1731421600e90849f0300747c05169803a45a28a4c01d229145c600e91709c73007471c4fe9803a3fa278bc01d1e2d3d8e00e8f629caf007472b4f93803a3e4a662c01d198924d600e89349c630074718443b803a10ea408c01d102117be00e85ee866b007419a42d7803a0b5a3dac01d0f6910ce00e84328b3f00742cf5209803a4822919c01d2dc1033e00e80cea45f0074bb0522d803a5d7a914c01d2715247e00e891e9faf00747eb5061803a))) (q (ReplayFast.packedGroup 6 0xc2438f92bb07873b040c4423987860f441eb8649110216c44598f632ca6008401b823901da03ac33783b71d3d08e61e183d707a219244598f63047222041aa9247178e4b22459d30d04730f4444085b107860f5c32482391ec619aca588685067a22cc8e8423987860f5c324866b0cda08e414a4afb80c2077a440c3c307a20f5c32484d10992311c1e88b6307ae1334370836f11022bea459d23103252206b2986bf099a179ca2088b3229a46ac44086831d4a08948b34c47846647e49294b63a5720f5a54fcc1b0a66301244ec6cb0d8e324224bc52918e10f0e1e883d70786035c06d84d125910f0e1eb849707a219bc26485b10cd6192444e8f6315f603ac7c285d5042e173c2bc856b1f264adc1968021006e57e407683b7222e062c5b183c3197e35021e1c3c3073a2a7a5b1d37f19552a7e54f8529157218d463a4a9f9b02307c630489d87a20f5c24b866f0cd613242d88c4b16c634648468adf256e0cb454f8529188e389c1ce889c9fdb338c6f84f8783464cf2782c39126da078224bc3d7092e3c147f6918b07ae0f447c3838d07a13fb624b8f0507ae3fb48c5c4cd0b5226327f6c66915bd221e8e882ef0f11125e1eb8497110d067e1c680370042429488b82c3033e03ba24bc3d707a23fb48c586492962484495b8f93092e4744177820d270148467f694b104c60f5c1e886491ec600dc01091f70dc2462c1b78f4f071a51e49088305058603bc0b3819f28ce0e5c0678183027e0c5c382958511221f041af924ba89e560a908c38d23a2067c9fd518b8c923d8c01b802107220d0c8fb83050e9649fc8fc819f1cad3fb61eb8fed110f221c57d4fed87a20f5c370864923160dbc14a84cd256e235c24b91d1040e08447b481871ebe021c7f6815b268211d28c5c3d707a20d0c95b82949f0f19247b194a9006e12447c385849e0b19249034d258d4a46aa443c4cd248d0f461eb83d1110e3c148c58b091a49462e32484cd239e470c3378a390b52043c9034d2587a2349254fca9f262d3c161eb88871e0a462c33784cd07a248428c5c3d7110e462c782503b86aa0ed40cf83889f0f13b42d581a10ad13e0e7bd86131ee33e1c7b88f83207548f6ae08d388d271a4c69c5227a9da53ea908ca390c921a14a2691e91ded462e26686491f2609042ea870f247931063638c40a20b479c30450638d7e58aa5cecb9d1ab9221e1eb83d120c6133434288872bd92d8e3708b62910f133412088870ba9418e78283d107ae418c692508da64a18b431d8ad2a0c74e3420983c70bda218c3074df99b4e14cc6fc4fcbaa36301a7bcc35521193c161e88afa95bf4cac370931115bd366e8a6860e95bf366c56f4e71ad3e2fd2703ce0718a510d621a84749c0f15cc62643d187a20f5c45482eb07a1341e50f857518a5294e52985771a81327e655857714592d8e379863b16c52f0e576857513dd2d8e8c586938aee292a26bc38b1ef10f461eb84d70d7e2754334944129620ffc131869314ce290c95b8b63148615ac6a08bef236a1bfc65583d124492d8e2bb8fd294cf31342bb8a1e8de72b9c2bb89ee8d272d8c379869314ce2a8e5f7852917e1299e35a834d2c821f248d18bc30a522a8c64f8a6697875a2c6ce86f69547051c2948fcb0cba352a349c693178214a45e14693943e31340a3835f0d26197462c46f3956a2a8435a959f0f92468c55186f313f6327e376865d10292a8eb458b010dda1bda379c1470d2613ee32e8af289af2a8c26b8a890c762df226bc56b07ae135c31d8c5517ee57a4b2092250f82085c3ef9235263232ca26bcab515de2bcc550856b0de609bc26b84fb15cd2a8ea7c8b630dc22a8c1b7827d0d6a327c683863b1c0e2fec95786ed066622741ce86691851381eb2082690f9239c437b4d0795de2a8c370836f193e09f4550962904de39c2551c3d7193e1ad4551863b1a0e20548d196411bd631dca8f8c1a9bd730142948c1095470f5c5518c771a36341cb148dbfa4962c7268dcaa90a5a2a9263bc24123852a8e57986b50dda20548d18c77154658a457e4c7798ee27dcb5f8aaa98ef31dc5504d078cd2312a64fcab50c763152625c6eb0dda55147034c479b7e3192621d38f2421215643f889110aa4f22620c6c90d9631d2348c3431e090f5e34883d70c6a2b5a1ebc69107ae33c256dd36d060121f61d795908f6f47e41ec4691a6c60f5e64f86910b06556c1eb469187ae1a442f38c9f2ca61924a848dfb2d4a4dcc1eb86910f6e37ac64f85e72ca61924b52860b0dc20dbc2f395090076098c1c68c3910fa0e5c88b96df025a4d4a43ecbdd0dc20d34acf87bf0f921f0443e8adb0f9621e43ef92268f6f327c6f583d70d221924b2985e70c165a94a848dfb26e61b048fa86b30dba182437093590e8a16c48c0866b240214149298181072e057466d923f0f6e0d346839040947f042418249b1a20a43da348c3d71bd6327c360838d11da26c451f86f50ad646043484a3f993e37ac1eb89b1071a23b451f8d1d0d2128fe3658deb08660f5c64f838d11da01cc36086b50b624604335920127463474951925304c61bdc89a83970f921c14acf927c936310cc1c688ed1886311c9328c411896196c99d85870b16418c61f43d79bd6327c4d88ca52962098ca2084190dc2192433496511a3630e451f857f0cda09ec12893830d52) (q (ReplayFast.packedGroup 6 0x6c1f888738472244c35a86ed102a21cc7a786e292271ad4376881510e61b8c483c66918810fc632d8c548037006c5fd82390d960fc437188710f822e04b20801b15e50fc600d83f1120e1b2c11c86e310e21f044898bfa920f4f0c4834a0da8aa0c22483c01b120d244e52796bf1a79241eb168d608bb31a5c28043f180360fc437085c31a9614a469e43f1ab0a006cb938d3c860f026c04b830682374ad408d43e5972a14a45d043999b4a14a46e442999f7a241a016c02d0a6a14bc600402d97c214a45ef401b805a006c14c8aa306e75e1451742999192093c91f83c7271a05440ab89132451093e29b95ee805b0dcc11c802d00360a64506974d04c61bb4b3c824f07310e6e2978d32873308e4ba6826329621b2c37188710f8221dc42883e52d7e3f4a127d74d04c652c436586e310e21f04a0c804d10de1f2c1a696eb10f21f9c37086b5099a182c95b860f251a0a6c2ec83f1065a2f9ca28839b07320dbc39283c52212442c88690cd0246040c1f3849d012a093c8f743738472006c14c8a0d0d961b8c43887c1283204fc3708372941b1b2c37188710f82506409f974d04c6283452a96bf2b112836506841314c737642854a0d9a2633a42968cec85331b2c11c86e310e21f04a0c974d04c60d3400d886f0dda418c1ca97272cf20a64279c58129510a66a5886cb0dc21ad430585d906de459c14c8725286a13ccae843e59a76339c69983e50bc245aa4c4c0ff00f90f9669d828b15cd0dce4c4836f07c9006e11c8373003637ac36586ed0cb6574c50684f90fb1283632d86ed141a22043fe4a0d980214bc5ef88a9119355ec925401b8d961b8c43887c10dc2006ca0c9227027e47fc69c96bf2ae11f0e9cb8a7e8b8705548ff43738d9600b411c86e310e21f0437686b506e6170c5068a63267e232494745c38d9608e437188790fce21c43e086ed17a61f0c6df865d246a59043fe85c318352f4e37686cb0cb61774ae9913d00361ff41ff8f6f0ada4ed4b3b43738d824efc1b94a63827e45821b9c2392e4e0dca506c57f0d9608e4ae9801b07fe143c5068a2f97ba14bc5f848c9a74a2c221b9c3730036578c464437386e63572464c6ed0cb61ff21f2c57f0a1e298c89592b2805b00b411c88c907ca1b2c37188710f82318c6558c9f145e2f4a64fcc630a5232aa631d785193a14bc6564c61999231821f2c3e5005a08e436586e310e21f046318bd714625afc6614c638cb61bb464f87fc94c750140c4818509d208b40b443e5919200b41f24a0d8afe48940bb96ec87cb08e436586e310e215fc35a83e5027e4e9428783ff2ba6318c53143e58d961b8c43887c10dda1ad41f294190cb6574c506883f07fe15c49da8bd4919323246514a638dda508c41f48c9847248444648a62945f5afc51748c988260f1c4ea8435271a055cb528d9702a252f491490cd199a0a2c4645211805a08e4af386ed0d9632cc32d87d8a2c70e3c8b1402d805a484409f86cb04721b8c43887c128322f42908c6e123ff160411a8f692796078c0ef85d10bae0844a00802102d1458e2c0823502aa4e840f191a927961064b389656805b32c401686cb0472328c8b1952aa3af1394a16895ea2c758c41ff884322c636ec659485b98ca2f04bb18ab689c71b2c37687d887cb50645eb401b8d961b8c43887c128325d34026886f0f960d34b75885b0dda1ad432d85dd26e2574c13391d71f161ff443397530ae20f9438e801b09c61fcc2978406a3af0134371887110b61bb435a85dd26e2574c133886702460f9496792d2a3730a8457c51ab80c24b528c5c26d2b3d45ae215861882a705640a9922887a30a9c1e85161a8322fda59cd5c3127e09ac59c4a4d9a8a287a523ca4d148d3a9621e83f50a0d34ae0798ea4833f00bc0cf49a9935234aa852c0f922c13c763648f1c814303cc050459d8d1216720c8c49f0321361e0818d8692bb0e344ae4e79806e39e27bec0911ef90c4e367831289c30df4b304127824e1382846c6bb28113e263768f889dff1baca064ef5aed647fa1e0c57507811d8e07e87629d8301ac77f4ea5809646e241ac1f9106909860188260866b026c19a469d8d6e1a722cec6f10b39389e0808ef4802307cc008419183e60642478c8f12459361e0f997209b035da49174d57a0f6429252bca110ae22fca52aca570a66295265fc6b3249a140cb5a4cbd84721f6263ac40318992336466852f0a6a361a631ca310ae233421d9c3b50766475a630d16b1979312e52785711aad311eb1d8d6096c74be45734b099942292a24bcb09092e318a584c5330a5a317a3e1c7c317552aa6b4c8aa8916722cc4f74a4d8ada2922459c57115d51f6e3ed8a4c910328442bb8bee87af293c2bb8d3c86371bac18d43c3831204ac0c3423987ae08e458483c3261910d6209860e874b0eec1d243d1861e5bc21e1c23903360f0c11c83d107ae27543248881086a19ac443835311660a0221ac3d111020d141c683c304721b041eb86490cd61bfc8e88b6323ee0c1c1638649188e141421a8f16988f37ec285840d145747d4515803a96c70f5c11c83c311671054043847e91031a141e1c3d70992134411c83d11102066c1e148818c9249fc8fc822b24a50f0e1e883d704721b841b78683071a132426889d50c922b6c16182c711020a0402b80610785220632484d10992) (ReplayFast.packedGroup 6 0x244e5ce89130dc621c43e08a9f14c659044e38b2a94c745ac5d5464f9a261b8c29988711ede3afc3e089132b3e306a2fec8430bfa18144e3864f1855281e6a9865f16f121ce1ca8872940b03e48c64a038dde1bb4aaf8dd692d735242968d5e80e325ac03841578af606940ab49dd8bd256cc32c46898dd61bb46e740c1a47e030227dd5852b1113ce65287d882a71ab40a99716892f106401d439b847616041c992fc849f12e42da402b80560e6ca55801b0d2252c412781e0873752ac1cd82eb005510a60a78180873700ac27983932459093e2d88145895a1d2a015c02b049e3134015824f245a051473784290735051624b94b10056093cb058f2b028a1bcc5a78b74828b52ac127802b2d16125ca58967905363cac27d814514b628141458269211d13ee79584e316010516015824f29565a2c79589c71a8205141cdc39b19cd0516a558497296248b40158f2b0d7e182c667860f0852051433786af0d4e0eb420b976b0e22467c90384ff0032439c106820704d21a0c8b189dc892f00ac1278bee8853333c9b3860e849f14a429a94ab0056093c9168c3d028a125a127c4292af652ac91684290a6a14a45f08145a962133495b860b289a1a9c1278681075a5dac0a24429a96259e414d922d1e561b2c37188710f820d34855814713de590450183431cde4aec1784369938e2332127c4b9048256920a2d257225905060a38c832d7d00ae21a8141245a0e446228f2b028a39bc1a19455049e0f641cb8cdb0d960d34371886f0f960da40ae802b0301093e722917f14c505166228c0e8283311479584fb296205040a28b45049e1a2436386cb1a0e3072127c6e310e21f04b20964d1a0e1a543ec4145988a0504a588f2b17d21b1caf187d9049e01ca0a0d4b109f631148db8b1716e252c46228f2b0a6e281c5ab8903175a1b2c1a68f3d1ed605140a088710f82567c1328428a36f303c8db8537295632928dbcc531abe59048e28f6a88530a2c43787cb10ee214430d895508524b825a7cfc92c812d165bd853700e649743fe8b4e962f2cec29b8b4489f73cac62294b1236e2a845e184fb138e1f6437786950dda42ac09f93a5162e198c58d44fba95613ec5444f658d7e512a622d22d0d7e3d92121c22f048530763fe8c8b0a6e31125f4cbe90a6e3072607cc0f0a6e59ea925c6fd061148febac805f0c49303e607852f17c948c610680eea45f08b411f859ea45b52ac00d521184d25d328ffc189030a080c0b451ef8d12532a166c2cd09ad475e32f8b50a2e7197c54450999f322bba795d4ab047138a679590989b4b369c6d28e291609417e689852920be2dda714d4c31729248e1168923042221b2219ce2908f210ca8b5c53317193fde04d8649012e3fda8b1d33902f628e28b0c17708f93fde00c82f12dad3cde0be8ff697032e0479b513994023c541508f2490832104a5947898f12069a33dc4cd2272175233cc67b0cf203ba2b9c57316e90c8e06c833d06462b6a89eca510ae23562895c26b19454416289836aa203551c6d14dcb84321ffa64acdcb18f21b4c64a4dcb8daa1b5c6e5505f8cbe351a814c52518d53f4e8b38b23161e14945814fa9823213527a7d31510213d269149104915f10ac4574f3382d20602797ca7114ba14945344f199bf650126cbd32104711406ae38500970f2e1c51c44c79b2e131a071c99101c5382635b927a8c07180c9f285db1c113b6e3848eb280db5d6402d86248087010c0364d2f9a5e25924cfc99f1ad9131e077822d098d1a2e3458ca29d7f197c5bd4c2d985a35d26f6c6eb0dde37b26f5d6150e620b4e07482d31b9937661c083b71b9b0e0410583869b6b149c52e4da9932218cc8374d978dfa5cb26bfd551291935160ce857d09d612342b34cfd81da5562382c6d10e0a33f44494d3b8dd65a72697cfa70a6a344a680d6091a02447c226911c9a2734e432f8b749a0311642239122999b5d5c1804991999a34046d148ff932223fa680c4031ad533362018d3e999355f42b44cc38aea3542651c6b722e519566da86551e3216246e84c9fa39a3ffa151c2a31d7d31d67ff92db18c7318c235845f08ca3cea524cf491db629224b1c9630eb1053608f814d2b45318e631846108b23d2a631cf3f08ce447a54bca970c7a2ed2492c3af12490a8e4ee82a31ee12e0677583631e350f765c083dc97e32fc47884c01a0be498c0798fa897e3431422890c897a731d462a4ba1867e0f2c16990648487090c9034b81a8364d42551c33b24a201ea53fd10120520d8c8654a679a0237346d485271a5d293e07d822094933d24a624a45a93e3cca517cf2f1e664434228910894471e6415c49078a5214d467448738afa52a22e1c5c31a85216e6a385291a71170e2b88a4487e349b46c5857114b10bb637a9235066609a417643739afe15dc532415789ca475c1f6856680eb15c4524401b8036316403a801b189e14a462640e78fb2241c7a7407587e228bc00d807522c61b8452693b501ce3d3c11c86e310e21f049d2841109ca05447de81570076596436f813f2962098c1af837287e3006c1f8968d10e50fc651780750d7e4efa03ac0750036315203ac3f1145e006c11c807514ce216c29a88a9187101d637085c3149e1b0c3648f4f00ea35145114a4faba60ffc9da8a4c945f006c629852d189d244ead68c6487e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c43791350036550433d4243968e1bcc43b806d04c6090c4388843296619845fd487790ee2d3a121d22b17fe090c13e4877977e196c5fd88770cc22fe243bc64b10ee21444a68aa0969f01b4131922317f1216e240943e80db01b40158b4f057232cc5fb801b18aa216c6a34b4f805601b45fb8b4f005601b415c8d6d16df198c00d4b4f857200ac0368cb31496315459e839d027e051c69c8d47274a354c2ca8c8703563f4259ed4190f7e2c5e89a954090b7216c3318d6c90b700ac0368b090d260d341ce93a5027e1f66a0c87bf062744d43e583128d6b1ad43ef87e123de20fa2fdc4fd15cd0da60a3835f0bf653c2036cb4f00da5d8c5b7863b0572006c42d8bbf0d961b8c43c87e706d219ee3318bfe86d30e746888789167901b65a7863b0572006c370867b06de01b436586e310e21f048c583690c4a24bc33992bb2982269a1b4c63b167a2c5c3ec406d85721b841b7863b00362efc13696b106d21e240368b451fb919ee5a7863b16e2317433d8bfe96e30ae45a78b6f0c76006c91589c710f20da43f38b711b322de6196892e96e32d3c15c801b177e549c3c48b4496df2d3c15c8c330d9618ec5e88fc923152d3e15c801b169e18b45abc66115e12d3e55a86cb057227bc00d86e310e21f0455097252d7e2a243c48ae6968f2e245fa4b45943e051c6264b3f81d2167a46dc34d28320dac09f88da962f197c59e494d8c622532554c5f3185901d62b68074953f0d943724a938dd63d5a548c6bb2a6513861bb84e0824f01ac0934a8b81ae4e7a414c571105122762bc85d69103040c7bb42e18dea0b82310c3431e09167606e8f8687631aec68742b985721edc310859d0686506c76c85f50762481a2cec88105721edc310859d05d5220615c87b71a4e18823dbc663047119ee136974c8c430ae431081e10cf639ba121d41b0cde090c92983af09a616c233dc3ad0586494c8c7866f23751886310867b057200ac3db47d984d60e6a3dbc66329f21edcb589725152214b454647b79a36198c5fd8669188231bc59e436986d222048eb467b8056188415c95e90cc619a4a7c867b2bfe489a33dc89d2c4a1f62310c2b90b3a0e2c1d68e672ed6188419f8347225a44cc075918f124a1752310c3ad071609041ec459d8cc60ae615c862104710ae631082b90b3a2bdc0158d6d1aca5ac215cc2b90f6e08cc33d478985965d6491f806d004200944b889130d5e1e249cc4913850a439424747b785720d0c3db922b10e21f0436286eb0b3a24bc48986c1230215ac54582b90b3a1edc1a1892f12261b048c0856b0e8a48ac43791350d8a1bac3ec802b1fda5c6c6a94913a45621c43e086c50dd6290c4898a8b8fb2196c579918b18b1244e52186c50dd600ac3ec8fed122614ccaec49138a6636823dbc2b9048219ee92983970fa116762ce8bfe8c43188415c459d8b3a19ec379c2390d1718b431d8661155919ee15c859d245621dc3108bfb07220d0c684464f86f237a2310c343125d18161a192b68b3b00ac5fb439b8b3a1a2c3ec42b985720e6c2fec66104710e6e0158605073619ec3db439b80561814327802b0bfa0e6c30286c10d6a1bac91588710f820da4310903317ea5d445c88a108c4300ac302922b10e21f041b486eb24762cf2302caef0c42244a1cdc02b0de617f4015839b12262e14b428604873700ac2fe82b90736271c33094f88bfb17f401586f2933f5074a5045fd8bfa193c2fe802b122730a46499211176d22063658fc88c9f2e14b928bfe8c0b5c9460545fd95c200ac91588711086193c2fe8605206650ac440858126312206a928bee8c0b48ac43887c10c0917f691588710f822df41b485fc8c9f48ac43887c11102193c1b4885b138d220691588710dd6220442d95c8910348ac43887c10d26271c6898a4b201e2fda42dd7631101193e5c68b4714125afc5ac42b980561b8415c864f1a3226a45cb8c7710b6244c5e186eb1b7e18b455696291581244e549862d1529216e015863b0c6a359a327c02b0c9e1bce37987b795322cacb928ab08de72bbc33dca8920662a82327d5f90056193c4cf867b1ff6488c6159725177119ee6148c93169e2eda327c2b9005657f491588710f821bac35a856b0c420da441f4621a45621c43e08b7d0c0b2fdcb208c548bfb5ac459e42b980560ae456f82b92bf200ac327913b122618147b785fd0a662aa46d290331515181630293c11f9637e491588712066188427e8b8e8bfb3dbc135826d167d17d6119805089ff044c87b43e5992e222a1cdcb9d2ec639c21b4c65f23ae462c59e42b985720e4ca07824113ca271426984cb073608343db42b980562a7c379824109fe57e435a83692b4a161c15c8d190bfa34ec2fa885a85731bcc1b482412b4a417c4e3839907ca305457b826b0f721e6493993190dfa0904ad28211042619ec1ec8079065a0ae21b4c6e1135234bc1b4467b9ece19ea52bd17315dd1bce34986f32ec6295a580c48b2aa92a7e370802b0af24c644d487c316de2334819802c8f6f0e2c81787b694c723149b0868489ff0ffc0158a6315be57e482f91672276244ca1584fe94c700ac20d83ff0bfb0904afc86b5263256942b585870bfa346469d8d1321323e642948dc28bfb216c53185fd10e248ac57b83e5182a50ac42487c92c8231b42948c7a94c7344c32f852916ed) (ReplayFast.packedGroup 6 0x42c487094bf0d22017412b91950bde4394a384a7b8d22244a534c2392e99295611c94fe892b0dbc11e925283730274a9d81b9092a123c51bc0db01d6167a0dcc1370d0a54ec0dc86612af926ee13c82770075163613c8d80837306e42c6825514d227a409b809d0346555458085e9063e3bdc51c93ae837355fc131858d0aae157c12a8a6913d2062ca9d8137013a1afcaf09577289648a4304938d11a210f49c98509027e3ffc5ee925d06be1f1c3bd8a370372327410c8cec8b1b1634305858d0c1254ec04e806521220bd24b6ca551e5d1636a9d86ad0bd2572c66442f5a3ea0e2212ac13728a212cc304946907da424412a93af013a1afc7c98ec884ab12cca268685013a095408a88111f02257a12ac6850c161afc76482fb0af2174c2ae81a192c20e2209bc4a707f617a499082f528d204dc266857909a622f4333895f250a48220b3d6931a7d04de04e84a707f617a4a55932128d20fb4032816703421634372938d08e604dc095803b1c920954b644137a7964c84a5580650bd2395c8fa86bf0d6604dc43741a18b1a0fec99081670dca52ac17a84a728d213442f4938d08e606844b68f79246525b699094ab0342027435f916f0abe167c10a818504560dba0d0c3ed0bd2027435f94d71c7239242af95370b3d059e2c684d107f617a49c6932108e652ac253946905ea29a404e86a902ce00d42cf81971c925b2c10082090301059e33084a728d2027491981a10cce4ad40b382152d521b7c0bc86e883430684474c667256916361fd94ab16fa531c2c6475992da258c3ac88e9008e4bd49ae458d87f64c841f684a70d7e17a4a559469117a139417a895f165a45f433084d50232044c08680f10af648043238a6927961b7c96b90910b1a4e940e4838b13763c9c47490eb1e9a438c92f90fe93772ba44dd8a7b15662c941ce8ace956714ac5648ae5146a27b253dcab30a562af22c6c95f27960e2c2c6896d14f61d8c28a85bf16e11d8e3b18bd71e8a0aa478a4bd785660a9c86e4763a1fa3c9415590ba8b1b2ba428a8f9f0b221d8c2c68a008ec7145c77345918a2e40622c6c58d1f5e3ca47b6458d95da00fc2c8858d0ec52cb6359916f027248ca1fdd51124160fea17ac09d05ea29a49a186672341156607d808285eb129c99094690aba52ac1f685e90ab229a435f8207042216949c784730cc24244bc082f494f7434c53d82b3055642e253dcf2305523c4a17ac6df22de48cca6b818084bf0bd412f827a94d3198c5eb42a385462cb457189fd217e2c3a151c2a31452282c50d8a69148229ec134842b051642225ebd53b2af9251e9298391147d11e64a386090bd617a4a888478928f4c84ab944bf902612fa49fc947127e2f5c1348b6698df0ae400d4c459bca32141458b18987b09f435f96392bae0baa612cc63266a2922610d3990d5e0a1260ec19d1fe21a948c34c1b8d765662607c155071e08d49aa4c09980a309494f48cd919a5a8a602c49b111d12fe22284be935f1fa494f4521a4061fd429084a5135e217a5f4c04500fa5cec07d906c89df13bc8b74be19ada31541ce8cb2940343ec8118515204125be4b78a0117c20a8489c851b1dc52f86783851b1dc1280650082ad054e402a5b8cdc118e20e7466543f787ee2f9a4b7cb710a3640344b78ee4978743d480f4bab9f7626ea5c8d38728cd2e3635b86b915f92e2677c850a970b0b4c0d3961496fb036498d4b7babda1a125b8d13921292da686284a521952d9620981530c112d5e35695091bf528fe51f8ada96a33d7c95e4b4fa71a0f1cb52934a968f1b3cadb96e72a2d2d1627286c12bc2590a267c4cf239a1822555c6bb15552d0e35c86bb18091c1e071841b21510f06165937b07820e5c44c870696732e4c0a38a0a963709b4a744aa7ac222d22547caa7151e09ac5a141e796d210ac5b241598b0605640f3971683f701740fd4a61984253ac60445738ae62dea523c5f320dd25ae2ba856d0a5a298203aca4700ea330a4a3c5f3167121de07480eb0d0121be1b791fe8c0b06641c342b9857208e437085f310ee21bc30288798cc226a243bc2b90472090c2f9886f2e4e198456f46918072547215cc2430be60ae434886f28573090c2f982b90d82160c8c086f28573090c43783430bea0e5c15c87d1062d0ae64378343048617d415c85f3072650942c0823b2712331c0578877099647e243bd131288921be2f986f384fa0ae233dc65f2255192e1658dd88c5b1fa494142438be6090a1cdc6eb0dde2c6a121c39b048619ec325862d003619844b5464b80da098cba6806d04c65c9400d8c53143e30cc5a886f30f26192c1a5887905960f021cdc39b0c5a18ec5ab82388737090c1cd868b8d964344036439b8cf6090c036826318a6341ca748c590cc2098c62b86c729d23164299839b242a192c62691d7069621bc3a2913518a2198c9bd894718b919ee121806d0cf61a2c13196032b3e1efc89a9603047218b43318661196a55046b9468b8cf601b431c862d047209f4302866119e119ee33d824300da098cba6801b00da098c5d391d70d161bce3308c568d1701b4131864b10e21f041c6835f11da2d1233dc67b048601b41318ba70cb65d3462c467b8cc2090c0368263174e01b4131974d00da098c62b91d70c964eec4388b452959090e121801b0d16090c5e88bbf0d96)) (q (ReplayFast.packedGroup 6 0x23c10d90c92196127c5de80d917da1fa40088069000200347888111216e31ac8638a05090e0b5416e82d90c8e421c9bc90b498d701a4788808922d92fb65de821b219203c49414bbd8436432406d844308b2113486192dd21892e767f38ae395ba431a10dc119021a044c85b8f9b1e22086c7698f588437044c788821b173a5bf45714b9d9e222d8e862845721992b8e8618463219927b623590cc84371cbc39d81131e2204347cd803f022e41ac08c90b701e2086c0f881ed21820294827421b8e661e14397873b0e5a1d9c0898f11022e41ac0868f9b023242dc07889ed1fce06c410d80a1077642d4860837d254e413a56ec1a9035a413c0968edc93db046485b810d1f36044c788872f0e7629bc4f64a91a9be413a537d77f01ee0b5416c9087148738b485a49ed8e5e1cec0898f11021a3e6c08c90b7218e290c86289ed08da0894861934925fe03dc16a82d90be6421c8d590b493db431c52189ed2189290e39687f502263c44034810d1f36023c08b906b023242dc06b84a12976389c28a90c121961c3c269824e93db044c7888119216e3b4c26989ec945316fc86549eda7d233a431186e715ba14b457149c19da23c42052c0a505b20df485a499597165a5a479c8092601219672586fe8ae715cc5b1886504d239c2432ce711c0e15cc43288f316c60cccad88a430dea590497387c5072e1eb41c7819d1bc60e12432c865148615aca8782b9173921962b58a4307264b5cb13457390ca15cc2b58a432762589c52182b91c0e2e74015834104c629a47384865ab622194b138573148615ac00d898d833a2652479d61f196121962b98a430ad64ec240dc4db028e2a4234dc9dd2641176635c869a8a030eb41a183910b6212b48fc9591021a4282241c2c306090a9695a85b081cb206c2ec40b5861a2202019c6eb2bb500be36a86cd193500a62e785790baa00a404e84b3245e485a014c0e50baa00a4324922f047100a62e780330b02039403685d500524c847ea922e805317548e785cf0b0215e401780e500da3dd405a82a500521a1437e85b9090651cc38d812f27f5120e0079005200e3b7c6638ceb19e6120c5864033854a00a42ea85cf0b02039403680b5005e3dd48e785b91eb6019420e800f00660fac91782392006401c76f8cc7093a2c32152c5d50b9e00bc2c080e500da3dd48e782a500ca31d2152c02f0baa173c2c080e500da3dd46314029a39e173c2c0802f0051039615285010baa039434283d30dd11c1e64f8c6281cb173c37e944d25121a1437294930d5603946ec4501854a098c01785cf0af216042b591cf0a0217cc0718bfd14a235643838d3e903b28a40a38c6a8a032ff48e782a504c600bc2e785790b0215ac43289ed005e33d428083ff28820a942ea89991ae223cc429844708be263411f922f240e35d46bc85e10d9a1852280c2a50b9e15e42c0856b239e27046c88a6f028e23cc40e85009383473c15285cf0b0227044f6cd3f028e29424e0c56b11e62074b408d3e91e7098c479486581c629dc6f08da30e0f136c0a394fc854b0a944328d6b054a21945fe91cf005e0a944328cf515ea18f4136870690cb00bc8e7841b0b9e15e42c086fd0baa4ab4a2686850dd2524c1e9817327fa05f49f48c63060e33a44c6922f02f20edc68e8bab13822f84674886519ee2ef44f6814715b12ef6039826d177a30c463083b1194d2ef603991b51876425c50e49c1977a2fb2432cfbf10ca2f72152d3ad005e0a92442caf517fa09a45c142a5a9621a1430788d1239a3ffc67a402fa56e22142ea85cf0b02320c722823f131a0904017806d0dfa4c7c1838c9723a2109c335847d138205f43748af5221e432c152909c910b173c2bc8c832b6617542c0823f048200bc0368c87110a325e2ea85cf0b02320c722898d005e01b437e83070612474425b866b08fa27040be86e915ea442486282a52135321e22185b9084e145429e88210fea1484a5d847d02fa409a641c5d5131a173c2c0802f0dfa320c23a4c778a2a31da641c23f096e320c18391d101de0c9451f4c83847e0904442d31f256d00be2e78579192e56cc4c68c97256e46242e78581241a0c7c8e785d50b722214374817d27fa00bc23e4885931a17541208c97256e46242e785810af21bf48e790750b72483418f8443235a039416a802f08fa05f40bb8cc30c924b24903866b00ca0edc36f84ef0502103c6ab402f85aa110c25b846f1f0203bc964802f28e622140078fb71f723b2c24d8c82910b331c643900720ba22147a54c87940a44a47a38c871619331e01f80471dbd330e88693e7221628147d64c97a56e46242e78581241a0c7c2bc85d508ea11fc25b915302fa05dc7c08241131a46b49648ff5221e415c886910b1f5a3bec8814c87893e128c8934c8380822c3263bc4471d861fec412853c984f232c0c74bd7a27e028a5e4c4ab24e92ed635686af02792d0e35b8b428f2b44843ca4b718a8216b259cc1ad1f591ed659c8b4a846f1ed411b80ee965b30f43054b0184fa39fc564cc2715922f24b0d8b4a95cb08e43e84ac996522f245da4abd8426476a1b4c369279d2186348848e81830d0406043678da20d9ca9a88609567179c36d8bd92c91205e14582b5ac820ccc15a4369902e1f047c5857706d10f5624a83d48bdf0a2c15a964084af0e2c165834303c2) (q (ReplayFast.packedGroup 6 0x19045de8089000d012600090c300061904835883b0436432407881a90092044408390b71f36538c39f87850f2a43041dd85c5043d0126024904f0352000486180030c8241ac41d8bbd043643240788f1117d20114996872d0e6627247cd87670f0a042c10e90b70b720eec8c290c10a823d440c78125202901260d480012186000c320906b10761abc35586b1177a086c86480f11d0a0124788806917d24cb490d8f9b02160cbc85b8e0128be42d4863849b1f9901260d4800121861904835821b219203c40888107216e3e6ca71825b0e821eec3ca90c107764a82003d0b720d643041ed9278800304d478881071f36044485b80030c8241ac41d8bbd0436432407880d70b8a01240d684bf209e431c12d849b140a0dfc0008007136e42d2024c1351e22000c320906b1076086c86492e50f0e204c44e804907d609cc862489d84364324320906b000620ec97287810e7604d478881071f3603c4051483b83e207bc86086439ea24052024c1071f36000c35586b101a63a140248047210e3f9c0978ea2826b190403c8135030d12fe0d884be826b000c06b813502d1190632090c301a6036c06c91e1216e035c8dd8f9b021e3c445de8ed10e5e1cec01f80030d561ac407880d31d0a5dfc07b80a305aa096c84381a9209e019496281af23ea10447af8fe68c83034c06d80d923c242dc06b91bb1f36043c78880030d561ac45de821b219203c47428641209e4cb4bbf81af05aa0b747f39087025e018471c92c507be17cca4d464181ae036406d91bb1f36034c8f090b7021e3c445de825b2efd15662a0855884b7000c35786ab0d623a1416c825a8ab34a7c863425b9c0242d2021cf11177a3b442ac8f9b02160892006cf11007e42dc0478bbd01e23b4c93140038436432432090c5093a010c7cd825b1e220424835810b216e00345de80db0c860a4c001883b21821c3c14b889d051120ee0348e2711e5190e10d90c90c82431424e80431f36096c788810913c641aa320cae32186096c78880431f360424835810b216e00345de83eb25f6184486682251dfa1cd43dd883b1112190432190c105721c3c6fe4ae384b63c440218f9b021241ac10d90c90b8a2ef41ff832f17d21cdc4098c05218e11fc8b6404381a6036c00680d915c641ac8f090b704b63c445de821b21925dfc16a82dd05b2421c85a93790cae010c24d90c695c7096c788803f001a2ef410d90c90b8a0a4c39787370e76204c5de821b219203c406b8eef014612f47f3849b15c512fe56e8fe684b700345de821b219203c406b8107021e3e6c83585c504b6430c25f81a9036206b47f3904f15ba1cc4316d0c70a82126c316929e897f041c7cd821b2192096c861810f20d617145de80f129c613143a1425b897e096c8624a43902609ca25fc21b21921274087906b020e3e6c0068bbd04e62034405920f10061cec7778fe7097e002421689c18a3622060b69014897f041c7cd810f20d63bbc7f380f101ae028c25f81a910d706b42a0876d8e62413a25fc0f101ae3bbc051871517390cbe0838f11218a042c85b821b219203c48669357097e1cda053d6ef218d003610d90c901b6035c06c90cb093e00342e0906b021e46ec08a8f111f3642dc021cbbd0436432407893d718e9003610d90c92196127c5de800d218a010c7cd80a720d6043c08a8f11216e00fc17c90c7090e281419792c285f3043c788803f022a42dc10d90c9093e2ef407884bd2586202c4ec873b10d20b5416c8a42857b05ac80a40a7811e01bc10d90c9177a220410d90c9093e31ac7888111216e0c4418690c1216a2fb440588030e76029c86383e70eda320a053c0f101b2195c07b908726f20b541be8c87014d02965de921b1da1010e00690c521960be486383e7021241ac08590b7020e3c44037821b2192432c5de80a50086430a052c49f008a3014961880d10160af49c882ad0fde200c186840910823f62021d0c7012a0424835810b216e01bc10d90c9177a010c05a90b48087017c08581070436432406c80a500860bdc9bc955725a9010e78889d90086421a052c7371026029217cc21b2192127c5de80f105f2130a052cbbd0436432424f80a485f3042483581071e22086c8648bbd01e220349078011021642dc0838f110436432406d8e8506220c3486090b50cae1244a6a83df28c20be4435870b0c221d1a006d0cb001a270486383f3193e3e6c0858c96993f432c00689c1218e0fcc6358f110222325e85b830d212242d2635c21b2192127c5de80f1264e31aa643c1ad209d31ae5de8ed09383086c864849f177a2fb4406880b2436200c63590b7021604444e08f9a98d72ef410d90c906220c3486090b518d63e6c64390c318ea096c7884c87a53e1514641c37d209d31d67698ec498d72ef40838f111dfa43325f6cbbd04364324052c0f10979003610d90c92196127c0068f9b020e042c08490b7014a3c44835821b21922ef4078801180d22034404921b0022000c03e40a5977a086c73590c8801b086c86490cb093e2ef4078808f001a405403581fd22a90036047821b2192432c24f80f101b60364069800d20d6043c7ef8f1100d22fb484080d1209e4304788803f216e2ef40788ed10e5e1cec05244879e2200fc03490b7011e086c864849f177a03c450284bd05b2202485a908101a2413c1be90c0801b) (ReplayFast.packedGroup 6 0x87e370812f2186000410f906b0b7e31dc95690c5087a10fc01280eb0116523210fc17702d63c4480a84610a2e33a2097c00100c6087c8628421219614540974421819633e410f90c507b643242268ce91382146c80a816b1afd0f6e8ad84ab2686490c108930885f353d482742978ec252ea097cce908aa04ba10fc0cb00c64b6a09ac8c3030d032e09f84f10196432410f8297218a0be480a837f07b63c4407f813507d610840aa818717ca28f410b83f90a72208441292030e6638cc768970f234a06da1fcc51707f1108614b90c5026a0fac06590c9043e16f41fcd2f1219504d61ed8f110196432410f8297218a430c9da81652e761cdc4098c0502690f6e10f800121050dfe000845908ce430c788806301150be606590c905f2119c197c16d1e210be606590c9043e0a5c862832f219616f40aa916d05f10cbe97993b523050be686390cb1d663454a9896dc852f032c864844d043e33a428a851b21964054108930284b709cc835421f82aa110c06590c909e2000410f90c508ea11f424e936702ee05b47cd906b202a03e42e296ff1046108210fc6e9219a19245a781550196432410f847f02ee41ac2e28d630486357210fc155219a032c8648001081a4d9c2378f9b17ce3c4401f8649000210dc10d8e2b2195086e6bf8207248619fc07741658b8a16f48359191219504d68b690c68197000409a90c301964b7caa590cb218a111c28a8ce8819704d486180cb218e0f8c2788001088605549898f9b0096101c3f587f30fea1cdc7688f1108e205b48628fe52029032e00084a709aa110c09a84f1276a123c1fc849322a600e401b802507be141c86291f102ca146c065901482cb07747cd90c50886433423d81ff02ee41ac3c790cb29be08448279015035a492209ac13508e643340b29147241607fc10d81a312bd086e103955083ff1924000859e82cb04d42398f110886000471e90c50a0a140c27890c702ca07fc86586630b5a4a649a141ff87ce14543c7810920d645fc7cd4165826a11cc0b2418dae6214ea0b2d0cd04721ba4341822515e904d6000953e825f022c788410b847235c2084c45501b1041e719904e81b34a1c76840cb82d641ac3c787d3219502d628d8ce8814b1a0c85b4049adfa4312021c17720d5003619290b4800f03e44e680a28007127c90290ca8003001c7cd81071e22042c85b800121960034835821b21922ef402180032169010e03480930169000e0038f9b020e3c44034810b216e0004865800d20d607cc10d90c90b82127c00186af0d561ac40788e851c020de482790c101220eec8f540078002432c006906b03e6086c86485c1093e2ef407884bd101e1e1410e80431fce0034835800701ae06a40d6876c8087086c86480012196003483585c1093e2ef4078804703624b04051400d8002432c06d80d701b246ec08a8f9b216e00347f380430ed6012412d904f03f206bc090818c8093010c39e80d701b2036c8dd8f9b021e21a4788404381ae036406d91bb1f36043c0528f10801b043c08a80070002432c38d904f03f2089400180d701b2036c8dd8f9b011e043c788803f022a42dc10d90c90002432c24f8bbd18020c4418690c106f242d2003c00100061ac42a08007001a413c2b186fd00863e6c0d681af20d63f9c0878115216e012403089d9210e0c2416e8a888093000c2a08007001a413c0218f9b035e3f9c097800112be4b42021c00100061504006895f209e001c0d4810920d606ac7f3812f17d5003610d90c90002432c24f800306f643041bf81ff216a00347cd81070216042478890b720d63c0c2e083bb0f0a293a006c00306f643041bf90b50002432c0ff821b2192127c078800d216e04447888069014a3bca006c00306fe42d41bd90c1062a000486581ff0436432407882d9001a3c44087906b0b82010c0b2400d8436432400090cb093e03c4034803f0e45001e10d90c90002432c2de804920d6045408780071f360004865800d0196121c17c90c6801b03c410d90c9177a0004865849f000e3e6c024906b021e045485b81390006166c09a90151ea24304188800c827320e440784c2826b000428b90ca81a34b04a7140498002432c0f9821b21921704078821d00870004865821b21922ef41f240078436432400090cb000603c4083810b02123c4485b906b00d217040038f5121820f6c1dd83111b0e1dfc06885d512a1001e10d90c90002432c084906b0b82041c07890150f2e1e0c90d80428003000c5de821b219203c4320906b1076000486180071e222fa4022872d0e5e1ccc3b3873b0f0a04e4827804929c6272410e8f9b0b72042c8c290b70a820eec0c790c1024a190a024c00121862ef410d8641000e3c445f487330f0a000c835883b01e204d47cd810b216e01248c285b904420eec14b90c0809304d47cd864120d604e482781ab1fce000c097800100924ed45f541398002430c5de821b0c82001c7888be90e5a1fa402480032192035c09c81a729be156209ac00121862ef410d8641000e3c445f4872d0fd2012483580032192035c0d684bf209e431c09c81a70a824a7a003c04900021904835800301ae041c7cd8007035a06c48278fe70272069c02a93b502b5001e00090c3043643240838f9b00061904835883b29c61ce43b380071ea20dec14b9015125a413a003c1110092)))) (q (q (ReplayFast.packedGroup 6 0x413c00285b908c23b4439987851c6e05ac83540a3838241ac04c804b035200142dc800101461cfc3c2821d03e607c4865913121810346002804b035216e4051873f0f0a1e5c065c23520d501de266916c80273b4407992ea800b004c002906b03aa074c008ce850dfd001606890c3025e0044009807702c211ec37480cb02da40540f790c50a36015406890c307c201bc03b8f9b0096023c0098005013a04bc7428fd3029e04dc0e392e3024a413c0e481cb0dfd071e12382651e920a0484341619f3603d402581a9088611c498e8f10826f2324530407780260584008401380024c4c06586e91fa6004405280771e2205b480a817720d63e6c07a812f002211c4221813703de431428d90cb16d214842df8013035b1dfc1988220826f01dc788817720d6004437480cb219a3e6c00280d1026e4c8433081ff15be35c41068631209e06b453b41379ebe544203bc12f01a2430c09b81c700ee04bc03c80d1000a11e4a5f41c780f200443418224826f01e4065813728e6269a09bc0d1218604bc065947300ef43342218f9b210e17e40368644800b01dc7cd80cb000a04dc00880771f3605860ee8e8503b504de0958bea80ef4334324800502da0344097847b1e22430c86383e30022110c69580f32efe526c16a85f30bf2421c030816b25aa41ac85a81ad05b2413c85b8209063e21ea002d0c701a2430c0978443219a001402d805500c23e6c7889087134e17e497f4005a19a192480a80d1002204bc06580050a2e146c86590c5095611c403b818722ca490c33f8b5080ef3c4406890c3035234ac7cd81d1030d001680a90c701a2430c008812f088601dc23890c529761fdc3fd873b22ee38cc8278005035207040e3906b1f36012c76b4005825e110c0088471218a52ec3fd91771c66413c0bb906b03de0584002812f088652ec3fd88250fee1fb406890c307c63f0c204854104861cc429e820d145101de80a80d1218604bc22180cb1e22011403b81070e5a480c71982f8820f3c440408ed1044a269c9068f9a80ef03448618045025e110c0d48d2b1f3607440e3906b209e01dc14940d1802204bc22180cb00c611cc2368f11218a034480a851b026e431c06c94bb1f361fec7559177038e041a09bd0cd24160fb4211813703fe058e102818681a30044866864900c6032c00080d124160fb42538423026e2cfc99840d1a18e04bc008816b08da43142398f11088603447558f9b01b214540b140d1825e00440b5906b08da431486384731e22110c0d480d102c735fc86540d18a2a0a5c8ae4011802219248664011802204bc86481630b8a45848354011a192034486181630b8a41ac00890cb040e000425a92430cfa4b320b1c0112196034486190c9025e00040b1816b202a09cc24e849b218a431c237809d05ae433400182250dd2199c11c8b2284e700448658163040e0344861800104e6146c86283eb096a4bec86692430c9219f2139c16301a2430c03180cb059a431413981f5209e0704a7a42cd8022432c10380d12186018c864812f00020fac23784b5219a3c4432480ff01de0c2c776904f025a0704a7982cd007509ce864812f088645ec10d872d04e62624788427382ee058e06890c3219204bc221906b02c611bc0b690c5202a146c24e81ef04362024139421b8fea480c216801702c1058e864906b02060044865812f08863c440b184c51f363b440c881870e6e08444098add10ea431a0b1cf11219241ac0978443035206447cd8163030d06460818ed10e5e1cec9ef416383523c4400890cb219204bc22181c7209e07b497287830f02486c3b48293000a063c2a0918308f90046864812f002206a40b1901502da3c4410d819120d5086e0b182bc8323110c1f2915c82c700440d490c9093e16f4097844303fa145c10d8f1102c6480c0c8816120d600143b7421b802206a486480d1218604bc221846f218a121c0214011a192127c2de812f002241ac0b5901503220f6c0b1c44302c5064628b81fd240620cc839859b209e150438d416381fe127c2de92828023432406890c3025e004480a82170886061c23790c50a423ab2008d0c90b7a04bc221816d1e22222c0f98103101a203c008921b0f0a3b44041970f149e3e6c1989087241a42da068d0c9025e110c10d90cb0b7a127c21b906b01a240540b68f1102735cec39b8813111d03460f98103093e16f428b81390322166c2a080d1209e1d6c83940d1825a03440d384bd0416203476090c10ebe0e840b140d18352071c0688f9a8273040c09c4437a192086c865849f0b7a05ac80a8517086e07f4827871b0a82166c0bb88371e22486cb9d44378436432c864816b202a41cc8bb87332e760f6e0bb8f10843712fc83581770002032c09783ff097e41ac8648f1108ee0f6c25a843722b6452c7af821b25f512fe1ff812f097e40540b6847e897f43242e28103025e110c25f84c3209e04b410694df0c5a069a261c4bf098643242e28e371f36131600093128987432409785c50206110c2628786897f07bc86481a925ca1e043b4873b29c63e6c0e393db209d121e08185c10a421dfc3cb443fa6263e6a1edc1a903a24cb47cd421f869a4664a0c412f819633e409790c30002456c10f83db2192420c21bc5ad0a823c44b9d872d0fd24a7c86384b1248655442da421f843e432a210d0831e21) (q (ReplayFast.packedGroup 6 0x4c2c84389a50bf22bf203bd0c700063f9c788804100ee38ac86440778b0e000c7f38f1100820004253807709aa110c03e872d0fea480cb68901500f6482c71e90c516d2433428a81ff03d6083c3a490c10cae0c5203dc4a70006430c76190c52ae6062404e80010cce4a5203bc09d00063f9c7888041000201dc03d872d0fea480cb689015038e430c76190c52ae6454cb7a85412796413c7e78675045a41aa0e3c003228e482c9d284cd117a17a420d40779e22000c03b9147274a071a03bc0031fce0104861846100fa1cb43fa8ec300ee43120e3c4cd117a106c30389a683834a1c03e40138086028c0018fe7008e004a0c8c3ed1f82454a0c3c44d0582431200bd4e30e7a1d5407c84fd25a6005c3de4043a19203e40018fe7008e010c861845909fa538c3de873d002e0d82021d0c900063f9c0238043218e126c00384652199010e0c383eb2192000c7f380470086432c2de849f161a3c448a9805908de3f02021c18705824324021906b03223c44237916c8087061c16083eb0002010c0c7c09d1da2454c1d185410142413a0c3d0c900063f9c02390c5089a1274003417782e240520b5c08f00063f9c000811f03fa1fe4ad1830b0eba3e0439d8eef20d502860018fe7035e0484396872f0ece1cec0c780031fce06bc00081f903ee432c86084b123ca4754050413580063f9c0d58121026a4b4c7888139218505860018fe70ed64a9a0aec31f065642dc05a90c082730fb402c84731ff904d60018fe703da4b9486480fb22ba1d4c86590c32906451c862854108aa3c2a097c541228d04ae75790c4816b0404945405b9d86379c969403f8d0a4aac305400d80063f9c1088207041a4054835904f03561e5a002d73b24b63012001c005007e003480a812b016a4324097816d1e22000c02d412f8afe05ac2eb40b5825e4314254813522fa04bc86280b5007e00141fa93bd1ebd04d62668004801b00340978139218904c686180d188be4332006c0b521860004006844308c21082006c15d025e431405a803f000a3a140068e411e2201540ad857f0a0e1aa43588ec72379003601f80050002003486585cb219205dc7888003087d0036006904f000a16e428b90730eca45dc41387330a7213c41ed803f1da2016e5f58f9a801b02d48618131219604d40bb8f11001a432424f80d0801b00fc05a871b276a05dc788812f218a00042548f8102b60c2c02d80611f36421c768872d0f3e4f3400641358262057409790c5000a00042ea818700aa5bca098c09902ba01ac09790c5016a430c01f8001096a0834a6f873101de431c2a0830b012a04c4835818703de015404584712192126c0819690826302d486180050b72172c0bb90c918123c42097c0b5218600fc00285b9088e04bc278857f0a0e04c409a90150a365bfc41087f524061484a5d8e3321962a448634135800a04bc05a93b52186111c01f85b9000205aca98906b209e05b4788804501f601f439987851c6e10fa097c0b52186111c01f800126263e6c09790c7026a40540b68f111a563b44084872d0a2a1fa40b590cb0e2a41ac108886a826b04bc86384a1000200fc9898f9b016a430c02583e1088e00142dc851b260e1fdc3fd87ed104a1024121853c825f000401f93131f3604d48648427000a16e409790150a3605845b485cb20d60704b94904e83833d7471b412f816a430c223803f02da3c44768872d0fea3b0c8658ee9025d058601f80b52186111c00285b90a364c1c3fd9177104a38cc29e904f00da04b4a394135816a430c22380050b72127407c80d1097a3c44406816d241e5b3480a40b5807e001409a90c502c243247558f9b0382431c05a8f110212145486585cb1afd02d60e38135218a0584864847302da02d480a41c7826a43140b090c908aa028a0e0c161219204d4862914d1e2211540b090c9229a3c4401f8eab1f3604d486280631da21cb439992030f0a20940e084f102b604ac0969015209e146c71941c1807e00142dc96ff0a72405428a812b02d6432ca6f81c682c304d4862803f000212742268161101a202490d93131f363b44788816d02ee4054835851b03de086a0b0c135218a113424e81c102c23c420e3d04f1c6e41aa0e0c135218a05dc12d4161800a16e407f84bc826b0fac09a8f1108de05b480a83f902c243241bf8ce882c304d478883eb228904d609a96fd219104d609a8f9b0272000e2338ed10e6e204c39987850e5e1cec079803f000a16e425e849f0936432c86394df013a29bc82790b71c6e000c83541399d0a4d0209ac001007e4c4a068c0050b7204e201fce85000a00fc7cd800100b63d82051d14d1e21010e7298f10807f001401f80d1026a413c01f906b00863c4405190c3000a026407981a90b720004b7e90c508aa3b4439787330e761e1410e915d03e2432c86084ab1c6244bc050d0b5014242da09ac03f20d6010c78880050b7238dc3c1921b13da3b42068c5810bad00fe02180a3218606a400281c1209e0af40fa803f0b96432c839875d0ed25c242a08545228e431a01fcf112192433401f84690025010e02181352192001405190c301a206a42dc82170baa053c862844d093a22040f787970a36086c3bf414f88de4bca09ac0a321860004239816d02ee04d2068c0f50195028e05180f301ea010c78840a381a24054051832f025f) (ReplayFast.packedGroup 6 0x4486384a300063f9c22180432186013c1f184bd101a1fbc4d6404380d24314221800d00863e6c00590c90b8207cc0018fe7000211bc788809f00a501a62218011218e0f9c005800d2192170408184a3097a2034024920f121d003600690c30027004486380031fce002c034904f2796004a034c121035615149698f1f1d79012628a800a801b00348a680491e210036006800b03e6000c7f385bf0146014e0208293243a539a006c0031fce06a40d88eab1f35002e00890c72196002c250849b218a43240069483218500368658011218e002c25090c5001a000c7f380531e220104149872f0fda13f41f1840680a7432c00890c700161284862849b219211c4009821125d200dc0b440138006085c0c1400d88864bcc098400ba196002c00680772191003600589ed1e2200348a690c2801b0344005c013218207c48658011218e02540018fe70002002c788804101f60a4c034873306220c543c290b7210a0284006820d1f36171482782f3219206ac3a992692185002e00990c12196085c0018001014a002c0298315210a08440c1400ba196000c7f3806b001601bc80a90c5029e430c27e807a814b040c08080a480a7432c25c8013218207c400890c7012a000c7f380010e9a20043dd877f01423e6c04b8053016a06a40d580b3209e0b5410680ef063e0ce485b40b583e20044863809510021dfc05a92e5014b42dc34190c8814307c40018fe70362010c05a80a480d301a405040b988a64332050d1d30525027e0d4936680f7004486383e300063f9c02784070fd61fc43f48757090a052c2a081a9035654c48274013842e000c0c480031fce004c86184fd2196000489091311f3602647788121209d004e04f80a3013e004c024c4550091004e0018fe7219601ec7cd81b1002501ee000807a813f000486580431f3601ee04b913080ef110c22c844d21864bcc862404380063f9c0d8804280bb1cdc40996ee80b74a742d64047a576484ca4c40118006011c7cd805d00a6016c00890c308de0642008c0770352016c1f984af013e413c00890cb03f2000c7f3812125a61d443b38c2680ef011c7cd805d00a600048fb405b808e3e6c02e8053000247dc00890cb218a14545b4805d00063f9c04f904f024206a402d90c3027243242de88350a8256ca02ec0112196011c7cd84811d0a3c4403b80a101fa03ec86490b720d601ec98590c508aa075c28a80031fce3aac03690c309fa063476140118962000c7f3809f209e04840238f9b000203348618011017202dca4c81a9004a3c449698753091e1d4405f854125dd00460018fe7019a430c02784b1013e413c0908091008e3e6c00082d500220094029805d091e572c78890870a82191c03484611e1641ac16b830b058a42d412582bf0f46486c38c973b00fa0f84864807b2189004606690c3008e3e6c00091f70352035483581d9002103ce0b88f1081ab000c7f3809f209e0484969875502c100461ca8010819b011c7cd80011d0a4d1445a842526cd030e09081ab1e864a9a04fc09f21961574258820d013a000490b867924e5027e04f90c9008e3e6c2de80c3019a070c83581f3020608743c38813030e222a066c0471f36120404f90c925760282061c0471f36120404f90c9014206a495d40a19e2203fc03b409f808e3e6c24080011d0a027c86580a10aae030c0d492bb26c23c4403b80fd01f642dc835933705fe4544a7940c38142157c7428001008e3e6c04f90cb0186065c10092bb1d5641ac78887712185030e050855700064e9400080471f363f9c90480c326c23aac96390c300da13f452e838d25ad030e0508e850002011c7cd809f2196129c04e848103864ea483581f3018612440668f1101f601da066c6470616014ca4c803b05aa0b1412390b5057e360c0ae40c38b7e000c7f383df07da0fcc86190c509fa111c28a80c281433a1400080471f36027c86584a700063f9c4bc946922a6123c0e190c3218a0f7c83584fd088e1e3a04fc09d0aba08342498979039a453c33c921e808f000c7f3809f008e028483580f5036204ac02190cb019a413c2ae9147218613f406a901523be16e422040d58aba129c7749217071e4d5433189e8819b028483580031fce06c4021812103da05843aa92d3026a430c3c091470ed20352050c09d00063f9c0668f1101e603e486284551da205ac82781af0ea60284021812f218505ae0668481038e432c2ae8597090203340e390cb0aba3c4407c90c508aa12c407990c9008606a4774915f0396405207cc481019a071c8658f1107e60b040c740cd819a0fcc8a280cd095e000c7f390c9008606bc8278171202a03e4a2f90ca81f303e424f851702d505360008e52819b000c86280cd218604e4864844d039103368628171202a111c86283e100063f9c27e806f008e023c000811f0a360744865820703a651bca4880cd2b46053497190850eba1d941a790b50fda209c125840b0f2614ea0e9c4fd008e523c3fb41d1ada245e476141c9a18a000c7f390c9008603e40d481af209e05c480a81cb074e432c2de81c8839716e40e490cb0aba537c01b96e8839312742909282825712040e380031fce03d40f981b10b7e010c10e81390f06430c9078ec30255071e78880f300ed01ee0018fe72ae6454c9d2916d08da11c486190cd26423c4427e80fd216e))) (q (ReplayFast.packedGroup 6 0x1abc35380591a3e4ce20b0c14d2556015c34284d30115057682b8b3920ed053609580192b49052e6748cf50a52339a095c14b025605340b085a723a21a140a7c4d3240d05360a5810701d6083410985a9029a053c92394b11f2a0bbc1c2414f842600640a59253029d053635f814b0426484c00c92530422035c0a692b70d0a20f42a38958829b524c095810702c24ab443b414b82964ab4083812b0296524c43b81608297052c0ae812b0b0e05342d48cb90ce21c3c8d08d590cd235c40838d4d0da65954b3580190d7e137c57a8bfd1aea2e0c44286bb0bc20cccb1c913d14a205941af8147237a34fa0b2c7c50f7e1eb48d7872505ce152c1a582bb21450536949812b020e0584898820d10ee52c407c81a08297052c949812b020e49cc898820d10ee52c407c9766829704ac2d4814d02961a120aec107003605742e38685097200ac08380f902560d1c8179131041a5d9a0aecf6502b9058694992771f090576083801a8257038406e85b702ba00c4069801f02561c3cbb4827a82bb038406e94930b6d053e2e386bf0dfe0e348f4414d8b4e16a4817414b8ce24682098cc6715fe301cb208b8e805f20745e5401980321afc01785cb0b92204434293370dfe0becb0e402f820e1afc01484cd0b9a04c40a6814b126a58e435f83c9072e00bc10b89cf270a192447f899912961ad41df414d8d7e45420a5c22d046a041c37e85cf099a04c400c86bf270a03e468281a08273145c892402f8032041c35f802f0996172c2e683fb29264ab437286a90ac21d2cac88877270a1aac9b48488805f041cbb28811005100669d6802f003200a2017c139045a08fc11a94b1020e172408f84b9009242140778329005635c4ab496552c1a52a42c39273005e052c2ad83752cde0534a828feb1a7635e20a6d3b508224dca0a5c5551e0104e6116823f0257481c0158998803308b411f82350b96173409593ab0056132c388914923b61a0c41e80970c920062098c953026104d62f5860c82630fec47a412b805635e41208cb9042e31f462d411f81be038434041078c3e17a430481070af256cc2f482852aad041e2f494ab0d7e1bfc083825f0cb1041e083975b0d0a134c2cf85e90cce182495b8255117a56cc5e4820b2595041e2f4975b0d7e0c7c083811f0c121994ad984c71d91047e08385e92eb6182412a88bd0cca1a0c8ea91bc820f52ac2f4865905de555a081c3ab211503fe2e480288087010c56a40fba1fa437481a907f222a3b3c7a240f984a6514a079cb3715362a141378abe81ab40945958bb704d230a2068c9e71ede086449f40cda3f24192065cce51bfe086454040bf8afa4e143528e5b25625b2205cc5e9050a09dc13c975d091a00ea05ac2392ba502ce1458000814f1ab4303850c814b02c418240a3a88252c4601806525b5028635d8336813f08e45cc407da56a4afa03dc57d131901de1998069873a522202ed3c110921f241ac86950bfd014e2c0806c80872cc43768b2305d640e44fe4041adb20bc200cc0191215004e00d8998802340b44da400b8d8e00ba002d16f0c15000e06e820d176a00ea000c0011e22001422180031fce0104009800b218611b486480ff00fa1cdc4098011014d002e002844300063f9c0008f110082002c8358e8500a61cbc021405380063f9c27e80011e22004486383e3000a0104221948e800b00040098003000a45f401b91fe80873b447cd81d7020d001602190c300023c440098011218e12a425a90c921961174b9d800519d21cb42c489ae8087000c7f380011e22010400983eb2dfa45f48648499096a277c86540018026053400090c90026004486380031fce430c02783e308b213f420388050fd61fc42a087e9104a3f6432390cd047214fc2dc816480034534005906b02ee000c7f390c309fa004486383e3009e004c238800b20d60004866845f080e1fac90196d1001a432a009c00b20d6010c0b88f1116c6014c0098011218e4314005906b1d0a03640eb8f9a80a7004c02190c5001641ac00890c700063f9c02990c902e23c445f8804101fe0702029c013001641ac0218011218e43141f380031fce05c47888041021211547cd878d1d561fb44de90c28027002c83580430406431400180530a2a432c03480132192165c9a193a522b625b4005906b0406000c7f3800102d24f2c010904f035e47dc7cd4013a18a010c005906b00a605c4788845500063f9c020801301fe430c03e872f0e764f2c82790a500b901a686285152196002c83580430022431c25085b90b96432422680f300063f9c020932880bb39147cd405380a6431402e81a9001641ac02182030022000ca2c816927960d7408e80690afa159a034c5152196144428c8f1108aa000c7f380410022431c1f3806f001641ac04a8e831d0e16b42cb915b219204dc07f807d0e5a1cbc3fa871323ba5bec2f2834f02961c9443385250a521efc3e688db191d017600580ca80a7002c83581710087431480a851b202a004486390c5008602e4a5d404989721c3cac8404380063f9c08f80010ff645dc42f8e332e7a432c82790c1013244c2009c011218e5cec07f805c801b172caa5400b8026430c021800b254a003486490c5089a004486383e7241e00348648049121d002e006800b219217040818011218e203426040438016003486485c10206) (q (ReplayFast.packedGroup 6 0x1a240a781ec81cf36740a7967c816b006403ac4fb18de02d429680e71be21bb43648075005a32f2073c02b04c602d42968c5314d22fd205ac075005a08e405a8c7109c636f205ac075005a08e429b8ce9016a5aec50180e6816b01d4637802d047231cc2718dc480eb31bc0c385370a5a33a40fc8155005a08e40368263016a01d46e241f9878e351a0c3c23917ea314cba68263005601c205ac97d169d01d6a748d4680e3338c6b0402d80e201d40fe80b5115200b205ac07100ea07f437081ff030e1b140fc807100ea08d40fe856b244a1f0c05a97630f2107fe4548a66830f07e40fe8071030e053c1cc8d4f0a523054bb18b04830f061c0fec071267e01d20c3c18700e2006491e4187830e36bc0f6cdb30a52363a0c3c239030e13e42b795212ba5061e03a80711a6614bc4548ce680eb061c03a823903fa1b243718871108607b462541fd80ea07f40c38a132ec627ca0c3c075030e170a0fec5711a85061e03a80710a5e061c0fe857124ce32844c18b4e830f061c0fec01907e1061e91c8b09114e2d3a03ac075030e33cc2978d4a830f01d437a81fd0bba07fc0c38a5483ff01c40a782390dc223349d293b5027e0ffc3479513016907f600d807503fa1b042b5944a83fb01c400c87c280eb08e403a86c903fa4ed41ff841303fe02d45fb820380da098cba68c5483ff01b4131823917f635a437a8ba683fb01c40fe80190d2507f6038814f03f901d6038814f00ea07e41b981fd8dea01b41eb8a5304c6177452a41f9803201c203ad3b50826090c6a3407180e201d429b852d12d607e4674407580e201d4038857304724e9409f81f917ea268466d41f98ae64ed41ff84e5274a3ef4360840d0826311c03681572bd238e436180b480e315ccb25857303fa15ac0ff80711b12055427384e90a1e0ffc0e99663016a07e4afa8cee83ff15cc0fe85731b7658c4b19966307fe02d46ae41fd8ada14b4b258d4283f300ac4dd82ea83ef0d34b3a839d29160a841b341f58dee38243e4974483131afc0c4962a83e3176c8c5826d0c62507a0f6c18729650396136835f0ca603943e341c7838e07ae00c81c283cf210c1368d9481735d6c05c40778da201da066d58d019902961ca80a483bb037c59f41dbaee6167a006c117001907566208c9483a70a642b941cd888636a20a0c5770281072e1b6843a839315d416e82df037d071ea2094b118060fac559414585de051434241c19bee323a0d5c1ab03860f741b681c106865cdc0e3419f895a067a0e1c5b1095a506c900850124a506ae2d89441229a2654336941b095a0f740d5834307220db40e48b23038603bc152810d2952594453889630a0a3d6a0e1d41b0b6207241d592528357506c0e18669288219842d8866b0cda26540e49253072e2b941d58b25072216c48a694a90dc20d0ca0d80ef054a0434b288d2314e606ac2828962839308ac91041c38dc20d0c0e081c3038f07242fa81c6839316c425683dd0686506c19592a9079a0ebc3409321229a43dc0e384291ec5071e2d88343107a09e4256965328360e4487b86211ec60c9401b80ef212208aca5492530b0a2f24718933c83870f74370941b0a0212520e0c34328362d3c87b850107a906ae29a8d36834358dc78d4197871a192a0c8cb652ca1063e0959650831b0e3419e848283131afc2f48b2d278a1a6a05cc0b90181061e131806c830709b419987b9144505ae1c88343136216c20a7c5791cba05acb568fc7029d05ae0b58fc70cde49ba0b5c6630b4615e438886a9250105362098d968257104c99041078cde481c2d58fd680cb1b5c40d4019803204ac2bc9225029a04ac2bc81610ac2168c09585790d7e019401296a52a724e148e54065825615e435f9385003204ac0a6857902c2158403284d3030e5aac2d285a1234245f478093cb2c7e041c0b5818314925ad4436418399d232940b086bf19ee1b3c0c141878a8e366a0c1c5610b0e512c3368cf71a2e32743818d3b11261ae434387cf18762b64a0a8cfe82d70194095857902c25aac0a685610b4a16848be8f010b0e1afc7648019020e14249de903f07160dd40d2813f229a48a401d948d0c161acc128836f04c61b0c956868302d6327467b870311221f041af818d167505ae0c3818902d632dc2f08183150e079c3b1416b8e06224444987c1109e0d7c0c6816b150625545a0418d977e4ee455041898e0622443e0835f17f1061e62e8d7315ee22bc6a7418397a22b2c61986372e5505ae5ad8b5d16aa05ac5424065825615e40b0814d0ac2168400c8107248e52c4a208065237a10720a6d53b029905de5a58b930f6a17620b5c637168d058627283ee829b04ac2bc8019020e572ca8885d28297051c2ec412b8296059435386e502960594095814d004a179c21e80190ba2008c2bf85810baa05840b5802b0c1e3aacb5a8181031254c41b78e6f05360a8a0b5c14b02ca04ac35780190ba21bf401080230b02041c13c8b8482cb56fc305414b829a04ac00c85d10afe16042ea928902c254e40a5860902ca052c304812b003217442bf814d232e5a24a9c92890b021b947ad86ab04f6595ca98903d28cd0596b44827b1eb606040c4816506dd052e00c814d02c204ac2e8857f2a721a9c2f586e50bce10f43038a4902950596a0d92a924a505860a6812b00321afc0b0860b0c1e) (ReplayFast.packedGroup 6 0x184c88340afacbe43c41c59484812b12ac91840938c6255d2047c019071e06741758d450bd205945968298811b024c463808f11220234aa08093017a198c47b4093811e21c405e80af0126025436586e30c7618fc0c789e112e600640958316831f02340478095018b2244aa040958126023c43881b71289024e057808f10e206f2048d6a51225023e4888095015e02443d4808f01260314015898b1ce623f2062c263018a262c3ba80bd011a02bc3708019130e063c9bb88a4818b1f04acf87a9011e024c73988fa812b0244057838d12f614b44768986812325d40628095012220ac9b78775017a023c4c089111daa01ec45240c5839e031447e82630f520234047809305ca0ccc46741cf93161ea4046808f012623f4739943b118102360e780af12920ae40eb89e1127a1b2c04687b70dc5075e4a481cf015e0ae4046922b047219844c7863511cd073e04680af039e06f40e78019011a02bc7b5898f03ae17f491541d7815e276c29689be839f006405788e30a5a23620dbc1b7015d0716331802c837b19a47b5898e836f48ac7b582390cc2263a046c949011a02bc15c898a817700640958584811b02ec0db81bd011a02bc0158019038a0bdc0b541c58d7e512c05c81cf038a3df20e7c5532aa9071605780b904721afca258095011e155c7db408d815e02e411c802b011a02440478ccf1ec64b1c0d28f7e837b02bc1a186e1011a17d4b2883a903770eac15241b790e220ac35f944b0ad606ec057802b04c606da0ddc091012a246448e41b790561f0404880952b3e24e4aa1854e818f00642c240bb818e17a40c486bf2896024404780930176555c76680c9045a155c7b940c98cae555a063c0af2b2a031c07c802a818f02bc11c8095012643a2062c02b015d02f601680af839e075c05788f903ae02bc45d81d7015e23ec0eb80af057a02f448193770eee468c4cb959f2316098c9d68904817b02bc0eb8997017a032406280c70032241447d92ad069a22ec4c7918b04da18c414586d50bb61f143df88470f3621443e595750c020adc30c836b0de2112c3a4851f076102be15e808f012606f40db82170432238c05787790f5a00644738e73118102be46382bd0122023c05788d31daa2302057c2bd015e0244047857f0ba2161c46081bb11ba07142b8960083774e940a7813f128623da0dbc1bd057a02440478291037606dc2b88577027e23749d288d2852306f4463877723460a44131959f11810a463bb91a3037a231c4cb88c12b424eb447341bd857a02440478093066606f414882e90dea06ec3bd87e5246906f60de8269057a08645fa81bd04d209ac00c8920837b0ccc15e80af0122023c04982e50f561ebc8d1877b26ee0a4410b81bd1daa0b041af893b126604fc9d281c485231eb43f19234837b0af4199808f01260b943d7877b26ee1eb43f187a7235e02bc0488095042e2fd448682911256053c48e82bf26de06f4166891485830d340478093066609a421741d783ae524c4cb42bf923a15c444f41d783ae02bc0488095011e0b044e588b905ae26ac9b788310efa0afa16bc2d70582276c05788b903ae272c2b88091012a023c4df84df0a9e20a441882170efa06f4166c13f03890b0616b8987059a0b0416f88310efa0e34048808f05b23b5448842df812202542a8897a85b3265c35e86ff0afe25d2160c2d9105e0b0216cc1d7015e0b6445842c1815e228416088a3112e550216cc091012a154445642d7857a0b040eb8091012a023c16b89cb12b6086441484df137d0b5e0488095039e4ddc3b991af0a9a0b360eb8980857f3b5449542bd815e22920ebc9970d7a075cabc898683af0e3415f41cf858225220e2c57f237a45d4a028eab228e17442ad8f7c815f265c16082c5038a26044888931015e066c4ba8091012a4dbc41691a311fa590446741c5871e3352057c0af011e025416680931f423df41be8195057a071465d85ac838b4ec41668095011e02bc7da80931f423df41be94f7038a073c0eb8f8e859b0af405795ab0c4a0d04a288a7a83af025404784ad1f6617044c341cf815e023c04a8f7d01263e841be8fb1032a0af41ca808d0b663ed496b91d1133607147d28f8f0776253c2c58950815f073c1668701015e0b5435e80bd018a02340488095012602fc33195ab03ae414482382f320a6481c1da83a520b10b361ca8091012a33544cd8987129226042a6858b105e225ca6e89308593084c48f41cf839e4ec2162c38f29b50b06b178996857f5c744ba852512f50af62be93b0854713ec0cd8242853347d41c342978be609f211bc051046d0a4e5288cb90432358a123c247050109ce5208c49195234c451a8d2084cb160c9d3425f84322c7212dc15103010956922830884970dbc6b88af50166316a123c0390be20b2411642418686251a11fc03b23ea5c8a116d5af0cb1089e2ed86310cf5014611380508443323478e8dd0843b0a2c86d420989ca49da0ffc32129820c020fec4b5110507e64cf95a083db18c440341878612015c72740e78ad6141c2b940b5a3aa3fa204fc6b7155501d689883d8805b00b403a8ae1003500b60c385291a7a02d403a81870a52039c016865b013d02d603a81870a52039c05a802d1b42576404f41879a9602d40f68187016a00b411c8c6f0ffa31ca0f6c65b1a8d061e03a86ef0dda))))) (q (q (q (ReplayFast.packedGroup 6 0x1354a20866109e25a942829253022626ec1cb811d0eb22b5c0b58ae50a5635320b5c537166904860d080bba8363d8c66785b1004200dc25684d712d216c4256941b199e028c1a18391064a02ec8fc823681770c9400c86bf0dfe02ec2c289d50d01028e1c8941b10e6028c19181bb003205ac1ee80a3079a21cc3a281df296239bc09094550d5a13b4306903d035d077e4b480a306fa0e443a2941b003209e413b91690242179c33593af06f223bc2b4412192d2028c1be81210ad212cc32b9590824302e402440a3872221cc120925312d2506c00c80a31ec606e42d884ed064a4c8c09085688147077c3a280a303d5077e1a1801907aa43da0d0c01902d505b62f4975d05964bdc66293ae82af59049e39234818f0e3406392d681e309bc07841358372555a083c63116350036331800d0036055c33480030032010206cc34d138502be1b7816c8083524c1b78fd304020002006cbaf0082333c3378107082e02dc331960d0cd24b3409a80af02ae00640018a391fa6036411c83ad2ed608040008e67279600340d087630a3635320d0c3cf07a62492006c00d1dc5036601682010342437c7ce800121ba036428d901d279605bc0b98f7103be25b2100cd7103820a2c8148c78826b2ebc00180191475041e307866301f24d7c8338669026902be05786090d4e086a057d35f229a513434281110692198c100914d0d0a51340888349075a5dac9af8019020e02ba10dc6bf0c1e18243568fda82af2e2c334829a826b524c331963701690106001801919f100769ec90f6800f035c8f490f6800b104409a4003800610d49be8b4f0007001c10d866300321afcb5290f701a6000c272801d12e210640ab9229000a00ea001c0070d0a006487b81130cd208cc10d86bf0006182c01586ad00822bd2001c0070d0a006487b8113043608cc00186bf26d2258411a8607197e21ba11ac00712c24da400c90f701ae034c33186090d5a17b40a992292bbe069c37e9614816b006c1254007ad4a001c4ea841317ce00fe3418474800f00fc003821b0006587400ed6a51e2e17b400e403f82aa00fa00ec60b003a182201fc19b000f00643378fa90466198cb52917d016a08d44628007052233d4b52866f00323ea4a268a2f255600fc77b860f0bda467c81d8496800f00ac11c92ab145e44248868ff51f5a4f9c24e9055000d0a460168998816b006410d866f000602d40cd874e846b000c1b782338dca086e36e86630006006c353938d00325a94305843d043602f636e86d91ae20dbca5e80010e1206dc05e421bad4a198cabe8eda8007198c00186ab04031a9c30580f920cd05863058019255613fc01f40038d7e58141d682010032198c10d81610822106435f87110cde16bc10896430c1617b491481510005086e04c8e6682c3104c00c86b102c202ba100c6bf2c0a006433186712a2a19bc83386ab16e507fe5e48f8483af198401641d18a6e34da0e7c27d00d906be7248180835b07dca3e851d0761023604692e2835302348f64127811a049a0cfc08d0e3906260468716830f023439041718cc252ac4d4416d831e35c20aed4bd03fd048625c924281ef0e2c4b0838081eb33f414440bb817652a2078c65f0bfd02a632f826f283e567a042d455030d012e1af86f50f8a211c04940179ab6005ca498d58807b463ca3f401796de00f400b802b17c6098c61f87b72e9900f65b78017009600f40c4404b96de005c331803d00da03e44b09066807b19bc667941b0b620ebc0cf8f62802f0ae46a9400d85560acc3419012801351547d6800d01ae036c07881130222043c88690f30152021401e816d002e41dc81585c51f5a012c0d4815d0e6245b42a0910b0936002440584c08013200c39d848500123d52025c1ef269e012c96e9102807b003404280a9021e41dc088811328aa3fd401e90551f5a3fd49ae873f0f0a44342e292e503e6443c979916d2206116466140a9a2120034089910d093a043c83b811121e603c4a2a80850b8a113456b80a902da40ac28d843103de086c0d640a9a0ee3eb47fa803d26ba290c3a1403da1e63eb400bc2d505ba50c4920909e801b022c461805522063fd4006910f002e44241f084fd088e07443c7902b02e241da00bc00d221e022c02a80211186515400b91031fea13f47d6803d02e240acb68875d100647747c690570402069c8b6854122160f8c2518484807b3fd47d6907703e616fc930401781160094054917c801b022c012800d25e24422006c54728aa230c0458021004a015400b800d1fea440c84f84fd088e46a456b8bdf04da183c67740179fea440c7d681a920aa06bc0b8820720ae40ac0d394df0a82442c9789109088e146c7e1400d8116009407b800d22fa4422006c08b1186440c01e802128aa3eb41f08017221a003483b80f50242415c10681a729be150488584a117ae1212090d4551f5a022c461910300aa3fd400b910d001a41dc09084fd1de103de25a84ab2212005c88640a98116015446194550152077c11a91a90dd233e2054c1a901da022c02a8ff51186440c2a3909f007a007ca2a8fad096e442400b910d012a443c0e7873d1dde02a407b907705aa43cc1198348839f483c76140179186440c04580551fea51547d68445002d06f66f78b1d051632220dbcd71188a07042c4818f98f202cc58740bda21e) (ReplayFast.packedGroup 6 0x37446d685251bfd06ee36086bd12d906d609486f926320baa0d7c1af02221afc35e812904fa2b240d584391cd238541558af4835f12dc94d86a50df603bc8f1831d070106b608a824483571afc35e8b00834b11747584123873a0d343ec41078d72162c0dd407380e64ab40d2407399e22f7403981ab15ae06d40838cee80e706940d781ab02462fec56b80730be618c468e87d6824706d468581a5012206b4091941b04ae554a0d6c1ad038632720d6cad7035a048c3088c9d034a0244aa98391068607840428d76835b2b5c5ee8ce9034a0244677807304da06b461c41c395ae06940488cef0c62184413181c318720a2ca5e91b519d2071c11190e2838f069435e858f0b2a2fd47648be283870e3409141bb89b63bfa091c1a5012206ac0398cef15ae089c59d81ab19de01cc56b863112ca1f5a046c39d069a1b342ed86b727e646d44488893113209c413385f70f82219c3e7884f0fce1854a0c8123273a0efc1f4851f03de02320dbc6b7018b20fc06241b5812206920d5c1ab0ad6069435e938516d906ae0d5856b034a024467785db15ae18c40db865125ae2f3c1c78a330c4e06d450741b795ae06940488cef298621243d887e70ad6194496b838f18620bb450e41ab95ae06940d581af812233ba0d5c56b0dea06940f8879d0ca22f3a0d2ccf5034a06ac6378cee835700640d58cef036e06bc2b5938b24ba06ba0dbc1a5035e0bac92e41af835e33d40d2823900e630e436584f2835f06ac67781a5001106ae67a8c6f034b06ac67a81a50d82241c67341ab99ea30e4015826317ba5d3456b866126d5052e2bb814a834b33bc1519639048506661a991be832714d40e8416d8f722dd20b3c5e50bc61e2c0c341458486249a064c0c9003504ee2ed85e11c0904d61d886f103e104ce36c812189f6059a08dc6ef1af5032606480a30235047637796e282370034064c9690de5031e1d68ef528fe00f490c40bb965a1a6a048d62f255a01f40068091003203d40dc955716f621dc9a14091ac5e006403e8091001a4ab405d80c92b8a031a064c09100fa47a40068dab0269031e7d492468177024403e91e9001a36acb0e86e503724eb435586a72aae4da40b2860901f2479c9d691cb2e020bd405d8380815f437423490d8812301f400692ad0d0a12b400c935f012202bc175959110ee55543a3838901771bf49d686e526d21aa482240af80fa1a14256800d255a024408e801925ee52ac990914726d2453472d81b9126a40f4b1786e5030237f400e836528e50246064874a80fb02bc35f938500fa00242bd8090815f17a4004407d80120106bad816c806f19bc48b92068013004c004803700821abc0574041871a006405e40378012004c1c6965300324bb42d680412eda3d8c010803706aa39e48fb88f1290a06340ff404180320e3400980090082031c03e80e10175031ea5c80bd897223ba05dc0090032004c976954b00fa03ac7c2407d80324bb4aa5924680830e3400c84b50b6a23bc06e86ab0d5e0d547b186092706133a004c01301460064020860b0c1201f405780bb27061aac36d92a506de000400d838d2c6a098caaa866b110e002405e822505523dd48a690ef21da41c42278d20817b2b145578ad5236a2cd2004d10f001219541128eb31fa502ee020807d0c16004c1c68019017602f4b528cf9028a464c1c040bd871a059430581451aad02ee051801319fa5642057d65305360594304838d2ca647f419083811aae0fac692407d8082182420781650c165554009838d2ca6028c03e80af0b1a167419183b6815f01f40208019271a02ea03ec04100fa182c1c68609081e05940518013004e47d47b18199070e0bdc16181930cd6046a03ec0410c12103c0b2860b00260e34051807d004e3d8c8fa8199028a0e1a03ec0410c12103c0b28013071a028c03e8cfd1bfa4d9c0c683b701ba47d43a3407d8c12103c9c681650c160e3435f907b222e16347b191f5018e04ec36f86b28083004c35785e70082469c0a286a7008201f435f85e70d5a1abc8d382c3015e097405e9467071a58d47b181a5025a04cc00980a3003210d4063865506de2ff453f881d1fe502be00986af0bce010403e86a70bd61afc35691a70586097405e86e5015d02f6051801a815f028c00c80af04f2183c20c8cf8815f35c421e8d810caa0dbc05793b304e501f6357804128ce0e34b1a86a703323d8c37296508083004c0518cfd0bce004c1c686af0e8d004e1c696530146006435f8671270a006c02080130d5e1a9c2f585e72c6a0c9c33780bd0e220ed41d9807d23a21a14621810d06120c144dd837d02425c9ca498a5106de3eac0db8000824300647f78584817b0e3400c81208027028c00d8041017a0ed40b286090d7e19c41c696530e1619bc00986832efa481c03e810d060a0de43598b572671004e051801b008202f433783b50d0a4744a498012817b182430586710146006433481ab0e2219bc96680bc83570e3483d81650c12182c00c91850342445c1c2840f05de43da0d0c095041a3e12020c6690ce2594c8fd838d2e3a028c00c801b008105ae5e5828b155d0486a4285ae823f0e348ac93471f022e4208ed75b023d02ee35f85852709028e05d81c70d7e0e4409083430b6225a405d9651107a0bdc37f84ad132a00640d580a328360b540e1858512ee)) (q (ReplayFast.packedGroup 6 0x308a00ac01b0486007c0228049002a579402d832d0dc219844d492b71bdd00561ce86cb0029016e36580688093090c3308a74803f0e7400f87d10c6601cc1ce86cb29120cb495b401f8d96090c0228635003e27da022c39d0fa1007e1ce863504be50e400ad1370fb9003e007805b002a007c37d817b02ea1be44328e591a5a3aea007c015003e012435f800f0d3e016c0be86f90ba22f6402286a10d7a1b040e084710c5635c406686311fa5016e00a801f02f605f403a800e80930124114805b027e003c00f80150df205f40ba8937244a246a02dc00f002a11c40e04049808a007c00a805b0df21afc37d86bd02f638fc7218865055e2ca42fc8e471e6e02f2007c01500b61bec0248a0d001d0126ba18014801f0054a2a8015003e05ec0248073008a1be437d86bd0d8207a403f800f0102397c71781b11b6a08a2040c0450d7e1af4564400f80b638fc72182dd001d01fe03986bd0d822e4c2938b9e8093007c0be8014808b007c00a817d008a012409f807f00eb0054044801f02ea016c37d86bd1ed222ac03a407f809201cc29782288093007c00a86f90df60124039817b0a6a219435f86c1047218e431986611b3d012600f8049008a005402d86fb0d7a05d4044807f0c9244c41ec8f6880ff007c02486f90df62192022c04501021b040e286bf0d7a459c066807f1191020604080150df21bec09f81e928aa01140e080150d7e1b04238829501050206022808081073aec75b85150451020636086bf0486489a03fd527062d01260bd8014808b1be42e8401f838e1afc35e86c1038213340398ea708363a740e685fd1321005600a86a50df60e0c09b8171038213344ce84d10956084c9038288802b04dc00a855d096208349398663242d005600a809902e204dc02d868509a20c9404a40158df61a9400a86a10d3e007c31581370cb201241c040378c26042a00fc17103821334268813709561be435283290356007c04d8259053e02543308628803f1be409b81c1095605c426684d103561a9437d8380802b016c00a8137096a05c437c86bd0d821a1471292b709a200dc0d58e111c3a10e470b811906c63f1200ac137096a05c4221805b0df205cc0e084d1099a11b40d580151d523a5c72a973f01fa06943248f2901063a2c39a83290f7620644448e64802b016c00f8e99002a0ac41558e6d2e5e3a0200ac173038205c402d801f1ca21be409b84b509a213340d58e95008a110c040872d240647cc21c8e81269a0054147401f808a1be409b84b502e2070426884cd0356110c07e81a5003e01fa0d5c70f06560b220d2c2b303a1007e39a8173038210e43dd804502e213342688137003e3a347448649062222240dd901b1cc20ee416a81aa803f01140b8844300b61afc1e882d5034a00c400f82831fed06963dd80fd061e0cec1dc82d502e213342688137034a22247948e4d0357081c7a7859f05d5069635e836f1d3505ce02d8685006f04dc10881710df21a8c26884cd006e093a0b8c173034a05c20b9c171035607020b8c0731372387c22f8e24826f1afc3608173038601cc0b881c300e605cc09b96fd0381074615382ad1d1a5cbc73f41c3838607020e3c6c10d7a04820ddc0fd154505ce0e086f90d7a1b0471181731c22145c1148e0f038633e40dd85d083871af436084cd024105ce70d8e2303821be435e86c102e605bc70985d11c1e16fc1148d370a2a13f467c8e2108da387a0e0c05b0d0906ee0bc8e1a836b045c8f241ab895201cc96e813682534f2c9ca81808233016c15582a91c31038eaee8ac480b70464071805b00e61afc35e89a90252198411c8a968233016c08c81ab1cc6389208cc1ab00b61a8434f81192c92389401291568233016c9f48eb70d0604620d5c68300b601e403986bf0d82106c63141a580e61afc360817188363cc2071c6bf05aa09f4071413788d6118475840e381c60b54341805b00e604dc75c8e3b28aa5d3c71289b3034904de02d80730d7e1af40b88239159238bc73d94551af9038e34182d501c604dc18c805b00e61be435f86c11cfe06ac75c82e3038a0354753909327fa175c2b9413780b61afc350869f0d7a26a433096671e6a1e9208cc0730d7e1b0475c844513a5038e02d86bf0d82106c08c805b0d4206d409b916d0cb2016c35f86bd0d8200b407141b580b606be2238072826f39dc16d8e92823339d416d8e9080b722ac02d40cda44e440205ec6bf0d7a1b0409b8fd3123609b49138dc680b7016c08c81af00b61afc350869f0d7a02f4066812904fa2b2473b89a30c5606d2066c1af038102f60d781c1038606bc02d86bf0d421a7c35286bd025209f45648e77017a03ac0da862b1e6a03320dac6bd1ae258dc71a40bd835e070c37c93190d7a1afc0da81bb205e481c05e8b231be619ac3188d70838704a498f41c1825206aa0d7c8d70d821afc15192268233044408c847c80b706bc18f805b253612dc77b887b0cc228e202dc6f9263206bc37c86bf0d7a1a8c0e18129146e40bc13e8ac90456397c4d186611cd21a0cb7a81c10cc639ec02d85c11cf9070e35f81290de506be01686f90d3e1a9437d81af068e4c640da81bb038e02f490383ad290a1c4205ec6bf025209f435e8ac91c1a1b040e180bd1b8e304c6c28ddb173d071e35e8d62817b1a9437d858f017a39f20e1c6bd0d82) (q (ReplayFast.packedGroup 6 0x16cc0de86830b26045430e401b803600541c7802d0596011419e83431bb201ec35790e5050a51a48a9803e808b0b2c49780a500f6091a00ac04500fa00b40228015283601d200ac053002a0114639814518ca0e3429688ed191101160e780b90dc20dbc01685e9003601b4304812b26d20cd402289dc817300b4bad801b199e28dcaab91f90371029e9b486a70bda029c5a286fd170901fe6128072805702e4064807f019a16e405c82eb047200ac18d8b33153227fc32e8d0d0d962b1a05cc02b0cc62bda03fc1c700fe17a405c930e8057071c01581c9017200220e4c1c700564dd4004407f8012071a015c0cd0a66071c015937d00fe071c37089ef03222b9a03fc0cd00fe03340e488ff038e2d3c2998ae68393071c0668575138e14dc6cb853300e6104c57340cd819a071e0298aee819b00645764053819a014a0e1c561002d023e4af801680a7090c14b808f00a60a8a047c38f00bd016e047805a838301cc21e86831a0102be03981bf0382115c05786830ec5070603984531e2902be0398457015e06fe20896468377149c03941b789be3c2460f8891031620ac42d8c20836306c484681be83670eb4bb341b18dea0b84a9487770ef6468c3f2835f03920f120d5cb4d15622f345ed879d18550626a4989ff02821364588404783121fda007c00f008d069e00784ee834b003c1fb4193801e46720c3c00f1b190616007921282e7003c2704171801e46020b6c00f2c55059600796d882c3003cb1c415b801e4a5a09bc00f265d03e6007944a81ef003c8a8405f801e1bfa00ecc1b2d2a03ca00dc05f00e600640c9805f0dc2056c001965100324d7c00e85e70cc252c4a20816500364df49b49061248209440b093830c4619b4335965d01f2035c9768eb3034e466c07b40f980e613547ff401d80be056c001802b003a006c79080f92d4a10f400c90f701ee0f2c09b401d801e000c2f4932102ca49044ee857b2896555c0dc80191bfa00720adc07d00bd04de02f8073026e020a02fc05f00e6056c0b680cd801e03320b6c63902da14d40e28bc118da40cc5a9416d8c721b2c37188710a6a05b45f740cd819a090a0aacfe1030d017e0ad824302aa017a066d2130545017e0ad82a30486033400d8d89181e58c41c7940f0d5a107c02f865905a23c620adc0cd0f8631540cd8014829b248c8ba40cd8de6053415c807302b605c403682630a6e3224066974c82e301cc0ad82650325056e007815b0b0246020adc15b029a0ae411c820282b7003c1c886ff00a6098c9dd814d05721b84039853518ca21e4ba6414d85722fda09bc02b0a8e044c13a40cd8dc201cc31f86330472198458f80bb803226a2041ca4508a611ac7964045801e17a40b294ab2396555c9b488bf02b6122c99085e902ca107433181b9008a37f49ec40458cce4c84bad97370d0a4cc42398184802f005c0668cae802f020c02281cb0176005c0398d510a6234d205dc083238e011200bc0bb010658bc09b80cd17aa033461a8443002e1bac04180450dca4ab456686a919a6362463083b0826f0334041962f19a1046616591a702170cac6ec40cd97e6042c6288083019a524c6ad8a8f2369042e08c856b0215046606680832926356c62880c502321bac4bf808c8233020c9568d54818b1bac35d80c48217020c9d8804481fb0d341ce8726819b354c05dc0910107003c04180bb008a356400d80cd05aa016cb1c80fc819b003c05d8d59008a033490980fd019a3564041801b0682011207ec9d11ba5033605d8d590106006c022805b174902ee0078d59008a58e415140839ab20ae40418d531ab200ac02280a3239617a4596822c8107354c0519063008901d60078257230101a61a0800880b717a405d4049873a1efc3e091350fbe493ca6e404580ea006403480cd1bc22c5460b86bb00924ab41a68ddd05161b5402d8d5b002e18dc0228663085658946ef85e10c32213442988670e52441202dc075003201a40668de100924ab46ee86d5162a0a2c60b834d0d7629ac02d808301fa0e7410f857f0ffe06cc54940cd97e6016c0418069019a2c64a498abb1ab60e6c45981b6819b020c03480cd021635c40f88c84821703341368069190a020c08590430cd2356a085c0692279033635b805b0106524c9568d5b0dd603346408a6d22e20312066d4931ab61bac04181f10c6229343eb4083819a281c066809100d201d45d4865f010503360348d59001e01d402d93850afe1bc404880cd15d64ab407e8c5112fe35540468bf281fb305c5358c7f1b1637740a3828b043d0336a498d5a817b100c039406980ea0064034408380323782040c00f270901d603a808129262f146ad805b17ea285467d8c0c810301d404080911aa5020604087bf226a01d4a498d5b00b65504628408198a201d4a498d5b00b6462c4fa8b13160e28d202dc05b195d01d66a88d5900d201d4386812b00ff14dc039407580b6006a034c05b002a090c63f405b80b62fcc034824318fe1a2c11c86612665016e02d8069ac5e356202dcbf300da098c00c805b18a25d3411c814d0cc201cc31985371ba9016e00780190b0a512a024c09118fd01160488db0803f09acaf84015848632cc0e2801f002a090c03682630c2230a468c974c803f090c00a8d6d003e006c00a867304861edc701401f8d1600541218c290cd2) (ReplayFast.packedGroup 6 0x467c9bc82f10c1609dc14b808d81c6029201ec683292600f2043c3b501d23c3c10694ce807b004c0328663076a03a404386fd1e1e083401e94ce810f4e3c2388473076a035c07480dd1cba124c01e80830e2202541c4808707f9020e3548507026500f601e80e926f20dbc04140138ce219a4032808d256a01cc33180970026020434190f7021a5dec92582bb04c6524c14c803f002a18bc4204097a9260194175808d256a01cc3348299007e003412180150c5e0a5ca74408d80ca026404d809701a6192433181b3011a0bac1229493007e073c1208235046608e411b86ed0cba0d342ba91b3043241247c8408d8cc6004c1c6942480f7192414c803f002a073c12082390bc202a2033c06702d60002033c26901660512032c14f002e524c10884df00ca089410d8019002a198c01f85dd0dde2eec1144065a926006400a8663007e17740a780170dde061410d81eb04224f0c11680650451015e10d826f044901061cb8051017e010402b803f0dda002400a86b70cb60204b93856b01ed015e05f80410cc601446fe80f500ae066c963878880af0104331805119fa03bc1c6818d0c4a3764357837b0cb2257c03e88608083014402080570cc2030414c80150cc6019c378820303fe072c10d808d0451019e02080570182005405f839700a2019c37580cb0546056a033c0bf00a203bc020838d06020cb4a828573072e045a02bc05700a20e34077804106020cf405f80671bb203d4358837b2aaa15a2033c057007e002400a85dd0dda0114028838d01de0104180833d017e0e5c6ec82912a0a15cc1a5810f038a0884470815a80af0e34077804106020d1418380fe808303bc05f8067072e014402083b50266198c01f8009008a1bb40b8838d00a206b460e8169034e0a041b7806100ae05fa020c0bf072e02c4020805104c6032c3308299071a00542ed8201039608b410d86cd020601ec00b810706960462081c20305260da40f540cb8dd61a54147815b039a1c9c03d80ca816301441cb80bf00120974022817101de0e3460e80b106f6040a08bd143040502c60288397017e002412e804502e203bc0339187022e02c457d41ad86aa18120b8d5050ae603da08bc00906a60a02087c01704f2097c1108efe8207005c004804504ba02fc2b980ef071a0e1c0c5827904be152c92a821a81ff0ed490340ef859600fc00480150cb6553c05f805101de090c01f86ed072e03de101829324b103be165803f001200542ee865b2a9e0aec05f819b0ae63e2205fc0bf01de05841c683232a5a193c34240ef817e006400a8051076a2a2c15d82cb007e193442b8895040608a4aa081ca817f019c02880bf041e084c1b785d5099a4c2205fc0bf071a05841918051076d02fe00c838d076a19bca1291d080cf0e5c028820500ce0e346d5808101de03dc040856b065a085c02881ad00d202fc3318259008a3a8410140ef867a0d14120866f01dd019e028836f00ce1a12041d04b0229019e102805100ce045c1228395284224d2033c6850106043c26684cb036a151c18180672575020e34284cd099601cc49a95a9010503de07b80fe80a30e44028818528360d0c2d8952d0996134c19280ef045e040a051c39111da01461a18685045601441c88343014605c41d58085047a043408b8e6f04aa52fc9b28f32847b0d0c02890f68457494c028823d068643da0ecc6310229031e0a381ea80a3014401f839100be506c051825680a30d0c323822b0d0a0e44a0d83430992134443e925300a228fc16180c70e9501461c8805f00a2076490c96a68457333c336941b0b62132407783430456040a152c03f0012553c00a865b03361bb4121883f1122072c1008f0904210a8e13681de853f08640d84015802a35aa071c01501c504ee00a813a82d700540b5418f802a063a017c015005d088600a8220852700541494177802a05da021c0150085032e00a80ca853300546b84297802a2b2214ac01522790a4600a956c851f00546f64285802a2aa2141c0150c0509e600a865484ef00547d14275802a3faa139c0151f4d099600a82fc84bf00545d1425d802a382a12cc0152cd5093e00a965484970054b0c4247802a585a121c0152bd5090600a8928847300544a04237802a22da11ac01513ad08ce00a8956845b005469f4229802a316a112c0151705086e00a8bfc842300546a64203802a32e2100c0151ac507fe00a899283e300544fe41eb802a29420f4c01514e1078600a8a0a83bf005459a41d7802a2ec20e8c01516d5073e00a890a839b005467241cb802a35e20e4c0151ba1071e00a8dfe838b005464d41b9802a36b20adc015185d051600a8b5e825700545404115802a2bd2085c015173d033600a8b0e819300545a540b9802a286a052c015155d01d600a8b0280db005452e40538c5e01ca022c015185900fe00a8d74805b4ea400b402b89ca005a00dc0fd0b7e59d200ac1c5005a006c00a83412eb6016a00dc01b03ae00ac370803f0de609f41b78045053e412a022c01b007e1bcc370801506de09f40eb802b008a1ac43558165209501161c7810b070100fe00d86f3005a0054013801b23d236ac01f82cf2b8a3bdc61e89a30dc2014c015836f17c238a201fc01b23d236acae2802d134600541c7815b03ae00ac02986e107020e1413e836f0d5e0674000865903b6)))) (q (q (ReplayFast.packedGroup 6 0x92c0e385890391044e2b6820081e3086c11281cb0dd603c203bc7df00ed0446221842c80e71114039410f889e01ca086c44b00e5041e22880728207115403940ff88ba01ca07bc46900e503d622b807281df18dc03940e98c7a01ca073c45b00e5038e224807281b3118c03940cf885601ca065c52b00e5030e2a085b6802f159400b40c18ace005a05fc48b002d02d60d180168167123400b40b18aae005a050c19d002d026e2758016812f15f400b40958af6005a046c579002d021e2bf814c810b038451b40838daa46c203dc091032101e6375811d10a901de91a80a480cb086c10081eb0046080c1498043036101860508114808b48d408a40438dd600c600081ca8047086c114834d00460a5413a82430ad64e9409f835b01f20124101402384860a540a781ca803f212c1af400fa55a45340078d490dca1ba4354817b0a162bc40118573003d008e0488043255a58bc007800102261b94374817b229a1aa42858af1099a151c5bf803119ba324403b8e02801f4ab4b1b868302261664021914d01221b9437486a902f6142c007806108860114011854721fa447480190dd215a13f48dc4061ac5e32b4374817b229a1b94354850b0d86010c048800100e61334073806116ee01946e4879d18f501963758077044e31ca030cb8d162201e452b888c80471ba40bd8443008a151c030806505162a3457c8b0b00462a92032c44721ad01860798c5f1fc613f485440458c6e18bc585400f82261ba40ba92ad2c6e0004022800f085601cc26680612eda44c403286130a36405a032c51b2061018604386130a2a146c81b400f808a1ba40ba962f255a16640079115206a4ac409c400f822602448a692ad0b3258bcb1b86e902ea05ec37286a90a16011403084ad00860004324806517565644067859f041601ec266800f058a01cc7bd862f13ed01ee13e807b0a2e404480485bf1edd01ee800907d2236416c27e804f0185019637286a90a1644c488885fb1ff10186341800100c20194324808322622f0c15490ce80cb445481a80f502710116048914d255a1664b1b86e902f61b94354850b008a01841cb81750d06010c0008065010a184c03d80878a2a5252042c515072e146c03d903680cb1aa4073850b0d8601940428eb5200640d427e85171a2634ec6a04085872e01ec041ca010552164486d4065a23a435415490f880c31334039842b115e18dc5e9911c808b044c374817b229a1b94354850b2c5e4ab42cc80430122000403284cd058a01cc2a38791085601848538045127d0196000839702261ba40bd914d0dca1aa428586a70d5612b4956804301ce01ec000839702ea024404196350706017c3a380650b0a068c2cf408394ae00041cb86fd02fa020c0ed874b2aaa0e242b0818b002e307c57b4083971a000443b821503160ddc0d18659002e0e6c24084df2282153a03dc6ab0d5212b49a185ad11de21dc10686fd11bd01e66568b11073a2ae2032c099032a33041754061960a2b1c0c48ab0808b0e7455a403180e618f4523826b2151007eb178043229a024403c80010dca1ba4354817b0a162d0c018801f1f3235cc37586f70f9204c42928bf5175a5684645401f80020114030858f003e1494655401f8dd6007c5ad8b49154e59d200fc01f2b921e62030c1ab1772060c670404597ea2eb40c18cd8806302440008cdd1922380c1ce8030808758bc040838d0122010c34180848087044c95686e50d560e3400084c90e8e1aac00081dd032d00f68bb819e8073086c0488bf6806f080c0488cb2806332445d98cdd01b2308a011c40303f1002623a8d0100e500060008009071a19a40ae85b10cc6524c05a4001801219a4000801300120004334800388fa12dc51c40018cd2198c00086d900ca04cc001807b00125134342866f1dee008c1c591e88047000438580230012198c032813300061b6413b8015007e1aac33482d3070200e415d864d10ba211401883ff052e0a0a018c4750381008e032800102661aac354866305d619a42a18083276a142c37e8deb00722f9a006c1d90029000633880090cde1a14018961d23d23bdc032866305d619a400086b102ca00c40069493004500c600486850ce2198c1d68e672cbe0d1cbb581a0804753e413e803f052e0dbc12186ed134e0232000c669034a198c011945320ce003413e86690536524c14b836f2136427c01b8000804700c433880090cc619a4032829d001a008cb2f866f0e220e5c1da86851dee00f413e86e7134e553c13b8042807b1b941b740238e1e019433182eb007a00e4011838102e6445a01ec0090d0a0034338838b069247a40888031102200e401a8669034a05a4219945b2926559a009c70700e5002600486692c6d0026334806500260ed401e8663071a00240228bc7030e066c0ca834b16860e1415d9493007e005c3778299002a04ec0ea82912a0e1932022c03d00261a0c040838d076a198c2b5800901ae19a456d82bb00c253dc02240618cd21c243728045853200fcaa7813b008a3e2201ed493001a19a40098683076a00f404386fd00ca198c1758e5d048e026c06b80dd01d202541038299007e1bb400a8277052e025c9bc81fb04fe2f9c17a806129d23e0c0f5409b8cc600fc37680650e2204cc0018277052e09f404bc2f10119021e331803f0dda03a402f80870ad6) (q (ReplayFast.packedGroup 6 0x75c2c38d1e800b000401f80a3000a00d401380230cc209740214035807e028c0028661049d0016028805b007e00149be806900f600d44314005822a00fc02d84352c6e001421e829900da019c0c780cf213501b601f805b086a0064b1b800100d2001421e817b02de01b404a807480db045c5b8806c80eb04dc4b7821080db0a64b1b82110452033c10e40438086086a034c06926fa01b2034c05b000200fc03480190826045420c935f0c1652ac2f68f210536022c87b8ba1134d01b602d803f00d2104cb28936920c200d61c580f9006a0252034c03f26be183c304932126fa054c0534061805602ba02dc0150532076402d803f014609ca02dc03f01460a5c14c80150bb62e5c02d80231945010e1128061045100fe090822d00da086c00c8119008601a401f40438162006400a8043010e0d7c3e288470126198414c40698002006408c8043010e0d7c3df80150bba072c1088069069a08a2036c0a50086014400081df0dd602c47e98019010e0a5c05d8019002d01a637586b909b21b3c39240438436009c03e820300d215cc0219505000202c40bb8077037234dc03686eb2ea201d203bc14b2a1a07a2034c22d0436006400a8043000202c403480170dd6008c0218001016204a4137800b02ed01a60a580170255010e101802707fe541400080b1004601f41168043016e01dc0558069013e306c14f826903e1027e29280be80d3000404f86eb00d102ae292810a80d3008c034950c80ef00040ad80b901921bacba8821900ed010e03e821b00320a5c01180ab0162010c60d40bf8dd6072205bcbf50002071c37581e903ae02c46ed9097002a098c30740758fbe086491a807481670a2c38240b1815a09cc00c8120815b014403ec001001501a60a3829e808335242ca935a805f0234040400b80fa0054020803f0cb609740058023043602b401785dd0cb61adc37b8815017e1f24a778068815b01041c688ed054900be011802f04ca031404f4041808201f4005838d059625741c28665016202b405b80b4815b1994bb4859f23a202b485840b18cca0b2c1c683010c4a0d1402f80b123ee009446540ad8596469c1aa838d070a257406b80ad2e0602cc8fa40bfad2a0712055c0c70459027e05581b880b71bbc04a80f8806b00d41a9919504a63734b81402d927e3dbc06a80f301a2340a00ec09f10fe007489a8ab1153a550454d402780160004013802d002f058402d8015017e086c00582eb0002066c110801704be08a4377865f069a1984a14829880b7016c2b9409d813a030202dc00b05d6044c0e9805a817f002c112409ba90a030a02dc38f014200ac0ac8583071e028404d819924d649c2016c05b02d9005e0508016804f242401340178002025c016809d01a6037406f80e1004e005c0c9891e805b0584000800b05d6041401680bf0972005a082c38f2db60cac1c2402d812e002c175809b071e066411881e51d3e47d401d8387005a4bb455e409b813602cc060400b80020614005406990b208a2005c069002a041401f85dd0016025c05086b7071e0a1402083832e4e1ac42b980c109024e6a082c00b01420e3c0a6400b871e002c082814d859601041c241058226072c0348015050a014410d8203018a08a2005c18b039601a400a82010b16002c142819b020a08b2005c58b008219844ae82990902002ca9e854c802f028404b80168177008c60d40ab82b6051c0954087ac5e021c11680ab2c5e051c10d40ab815658bc0f540b78d22232a055c13f2d06271405d8677281602dc0559130816f0e4c09f9683030a08ec2c081e3138a02dc06d820d00021e8205dc33f047616041c981e322262792043c13f000224049829405010e082200dd62f2381003600d92ad001902be04a81c280370ffc006801b015e1054206846d022a13442668015229a00040cd8119017609cc09c86eb039504e6011821b02531adc0fa40bb814602ea08cc01504da086a05dc64906de02ec01d8281134e47ec8ac83c281770dbc6928001006a02ec08c94f32cfd0466324823f0712198413e8f35134d02ee01a903d02c64a42057c01b002a03a408a401b822a006400689d516fa52c48a6801b298e1a0c7a9401b801a275400c938f296210648a6800100a209ec9b48251015e0aa415581bf268605a43418f27217a0842006c01b053200340778114801b006c14c84130019006e05d81390036046409481450b1e053467d8d2913de18c40fb8a18829b58bc65a86312c5e2b2a0a2caed0c62357a094c01b00022bdc3188d728233006c6a4863115d1006e0a286e50d861aacb1784c908e63be40488139017634a408c801b195a35246dc8b0b182229941ce828b069a372a08cceab00022cac66f8e03185237d453c828b069a08640ab87ff176e0e5c040818d28ce1414094401b8002006c66b8bf5163a06f40fb821f20d204fc08c401b806e163c67d948b13ee285c157801a828b04e405d813b827605140298b1f019635220a2c091163a032c585413b8122000407780e91a92380c6f7858f2c5e337467d93b914ea5c9c5d9413998ae024462a8631156904ce0158119812a142205dc4cd01761ba4b17896702f2347c08c8019026304c402980ef157d04c656080e9192104662c394930032046402980ef15dd046608c8cdd1846380c08ec1f7164d04660748af0822f) (ReplayFast.packedGroup 6 0x1034284812d013200ec03e8007025e0004353819b2e0621dc1688658800f00c404a800b000e023c03080b52dea004c23d840d08fa23a4a884013800e018404a809f0062141c00a95fa800f001c00c8b870025001e01880950016024406096f500024bb4144800708f640fc206965d0cae0bd2003d6f509aa001c043965c812302d400085b4810b024404291e3071100fe01f96c680b709b48da4049955a016c54a865f04de568406280fd2cea15ac2dd8049163d02960118c908147008c62b40a18976567a015c04509be136403b81330056008428885132069026e04d8003013f00c4284402182de008204ec17b0041026e0bc8020812f176c1ce834d0da209c413782670d76098c4f38097291653741b390411dfe3f44448828d03de04043e09419024e5c6204bc89b0bb60e74368809b077a0efc04b81f30202196c8ec80c51d1e128c2dd830d0351026e1a686d10d761bac3ef87e110ce1f3c9ce851d13e5025e5bc89fa80eb01d48da8a10801f28444f7826d1495001e003800e812702f46b64005812e0012017c38d013600ba012c0030a1100460138a5a801f0094008800e804b3cec88f80f52231005e00b8024805b005c0164037802e00da00ec0170039024600b8daa811b005c0cb4005a7620012045c9670009022654f8004810f088c0024085802e571203fc017256101f6372800480f71b6c0024079802e2b4203bc017195501d600b8a2c80e7005c5654071802e2f42036c017196901ae00b89ea80d3005c5184067802e335a032c017186d018e00b8ace80b7005c5694059802e2d9a02bc01719bd01560138a5880a3009c4f8404f804e2882022c0171959010e0008af6803303ac06d80ed09560062015c005012a00ac283840d255a07f4b7a806080833c3408190ac807f062c91b80a0806b000c8e68ea480633be400240279a6600d401e8d370ae6005c0028cab19f6086455b86eb0122319437280310d561b6c5a983c118ce18c4013403d8002302c6368b05000a00f44268091255a34e44a68da6807b00f40024035800a524c01a8b05000a005ca49803518da34cc6558c0b01224ab469c8da7026a1e7426f802f172900f63e0918b012234e201acbef1a66313401a8033002e32ac0fb8595011a161c1a6839d0ba2085ca1c83130fb900d66268d3315ce005c65581f7231616540468048806700140488afc806357248e4402798d22c6c5e0401b817a039200cd20900c1005eb178004802303640718f40800f001c07b80e7021e3ce2003c0071e7e01cc7a2400fa24604347a54009800a024409d8130800f03fc083911c80070014a4986e50d561aa437485830dfa58bc0038003001e05f4a268685002209346ec4003800a002437286a9000e006c37e8091284a005c374857f0d56160c0018eab099213443d98019110e004200cc005292658bc08f4009800a1b943548007002e006c04886e90db6160c2bf962f27d24b640048281003247040084007800a1b9436d86ab292602542c1857f0dfa58bc01393e9000e00249db801927965c0c8e0825a804f0014048827d012a160cb17857f292600b45318b71004a000c013847b001a04bc8598f97215a3c3485785150211009e002962f004a000c37286db2926025437796fd171204fc002809104fa58dc2b5868305e2295c00e4003800a1b9436d8002804b00140078089289a5272004c005001e23540044023a55a0012008c01b002e004475597550d09004600286fd0612024400d85050afe004482688d1030200649c781688023001437e8309065a005c00d92ad199a0c1c04a857f000214142b583ff2c5e103401884c9010a33f45f38011058e00ea008c00508fa05d437286ab057600045b880910dde04f40c5802300222fd40388d5d1b6e1f5c5904023800a00045b88091255a008c5d59079028a36e2011c00501224ab4000962f17c200cc002962f00024ab40488be10d6e008c013802515ed00ce35b86311a9201046b784df023500c637e8309002e3334183801b0a0a47441638a2a8037141c285946d002e006c00a871f0dfa1a0c3d94025800a58bc01289ee804f196c5794025959600cc03c8ac280472ab45608b2f15a62c9c6b780c480431ba4002401b800a142c37486e50db6006c0bd847e803705ec0094017800a009400b92ad082a142c02a92bc802f006c2858055002d006e002903f0b0615fc010850500b2008c00d938f1e65008e02c8019800a1b9436d8012802f00140128063255a01fa00ac091000b02b4002400b81320272002c211001600640138225000a00fc1008065027e0f1c065400b802e02b41128043002a1adc011800b006208442ca805109be046c375887f103e1b3c0228523024a46bc2a48035073e0e7410d806b0d6e1bdc3e4826f2b2e04a41ac804f07c60d3c01e815e806b02b401a400b800a0004005827280870004002800b007e00ac6c48225006200543758023008600fa022c017008901460028202808b02b411280310dd609cc00a804500ae04e2022c031000a00040118015007e011410b82932386038c078404584e61bac00a86b7000a1bdc3f38045040500d600081cb006a001410186eb004609cc00a86b72b2603343758023002a1adc01f952f008702540158c19043500d63758273000a008c00a86b7007e074408581e124b21b3c81c82170e56))) (q (ReplayFast.packedGroup 5 0x4c0068021004a0144021801500021bac4fb8577028e295c00e402580060084009800d002a01540128a09028e005402c8001176e2e6c0918b58804b004c00a800d004a31541998269002a0004aea8d6c804b000c0128021001a004c00a805500ca01a402284d90a4a050403383ff002e5bb2012c0030042004c00a8055001a03bc01286cd00560ccc032806905165904b9587c50d2e21440a081af0c3500ae07780150026003401585ef00c900ae006801301de00941348015236a3152012c001002a015c40b8c92804300840218013001a00540008bb700ae0354649959f05160ad43df80ef235e1f2c03e88a9010637243558df5072e00fa010c013004200545774021802a00840098c548043004c006834d05164ffc01b401f869a0e74059401b800600cc009c003003601dc00f80210c62004c62640218006006c573401f8036000c01e401b801a00840a3801b143e000400d8c5d0006003400f826d0c62006c0b0857318a60174a7491d718b200140db8c4e8043003400f801b000209b40f680250c6209b4a5685db0de2197c32d898500120d7c20084050f7e1f240108c7b09b21a741a58c9916c2199c04640219122213436687030c2a00ac28a802080571aec1a884dd0e490096136804a8043224442687030c2a185c252806f050e011c088401f956a006e006801b003e010a00dc00d0036007e318826d026a253401084f7003d006e00d85db001a0094015802d09b201148da8b3d0bee13d4062402d8dd61b541a686bb0282219c00c806b112201144548f0900c500ae2fc91b500e500962ed802b01520092015c01900e500962f984db09b200ac54680252369006e2ed85f3001a014c05e81f90376006c0108045151a00648da84db004b2cf40028147012d00860f3884d1299006e05e80530bb6000457b826d0141006642c8d92801b2a84006803880270a2c1ce95410e0a224c34c87d4801b00045ff807100462efcaa08893109e25345fc400b8006009c52f400981d2006a003c24902a9000e0118003013615fc9128003002a022c01893bd000e4b649b240078006001c045809d0042026c8de8031277a0034b7e857f0ba258dc03f82f101f6040c7758b810a362ae2003c09b0d0646f2001c0310006027401240038016001c00a8001033600d40018081001200b413e8040801700c40018507081a002c5f3847c8017132404d80030062142403e80210a0e001c097800116e21a9c00584d10026085400c865906e2017a00cc00b09a2004c00088768027000c04080310a0e103403e86a70d56142481f8001011202140a8827d2c6e3fdc130803a8017000c018903f0a0e) (q (ReplayFast.packedGroup 4 0x4c00c800b00fa01ec578400b801a002c02d80a28017002c00a801e801700640118013002a35242c7811d0019001601180050026002c58f80131a92149400e400b801a006400580131a92001c2c7852503ee0092003c015000d002e0098009800235ca003cdef00b6322a002c003004613345c3802880070054011800d0032004c00180210002003c00e805b0049000e00080131ae6003400c801300062c9c00f834d0d1a46d415093fe8007000c0068019017a001402d801318ad0016375800d00262b04475834d167a1b443469541236a4ffc024814902860c3c4488005000e15bc26d85df06ad000e00680190026006c000800b0046000c013814700120042013c013001a27e4513805b14f9000e00187da804b000c63340218006367a00ec00315fd003e0018da68017000c013800b001e013a00dc00300aa0064006801b0002007cb5f801d0f7e2c5c049401f8026029200ec013001a050426c80231a91006e512801b001f003c03a40118006004c008800d15ee27e4560814716790066009802300d9004e00c8013006d006600a80188037000453c4019801a0064009801b003e315200dc013000235b200cc01d0026003400d8043002a2afc00a88e500f20b54aa091b511221f04b5f941913ee01340a1800502ce136c00c401d8006) (ReplayFast.packedGroup 1 0x32008c00980050006001c03e86ab0002133401484b9005e005a003c009001a00046b98007163d002601180130012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37644 : (runProg 6 (evenMask 217) (s37644,get4 s37644 0) p37644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h64 h76 h84 h90 h91 h93 h102 h107 h116 h118 h119 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u108 := (R u44 Z2242 44)
  have u55 := (R u119 Z2825 119)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,Z7155,(R u1 Z3 1)⟩,⟨(R u71 Z733 71),(R Z4921 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1720,(R (R Z5373 u90 90) u107 107),Z1720,Z1720⟩,⟨Z2584,Z5855,Z2584,Z2584⟩⟩,⟨⟨(R Z165 u12 12),Z3874,(R Z7481 u116 116),(R Z165 u12 12)⟩,⟨(R (R Z914 u84 84) u90 90),Z5056,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,(R Z5483 u91 91),Z1871,Z1871⟩,⟨(R u119 Z2877 119),Z6406,(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4218 u107 107),(R Z7738 u28 28),(R u7 Z342 7)⟩,⟨(R Z1124 u118 118),(R Z5153 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2161,Z5668,Z2161,Z2161⟩,⟨Z3211,Z6795,Z3211,Z3211⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z4523 u38 38) u102 102),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5264 u38 38) u102 102),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u126 Z2390 126),(R Z5756 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3470,Z6932,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3725,Z7241,(R u65 Z21 65)⟩,⟨(R Z783 u12 12),(R Z4956 u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1762,(R Z5401 u90 90),Z1762,Z1762⟩,⟨Z2655,Z6002,Z2655,Z2655⟩⟩,⟨⟨Z268,(R Z4063 u91 91),Z7531,Z268⟩,⟨Z971,(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),Z971,Z971⟩,⟨(R u7 Z1990 7),(R Z5589 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),(R Z6546 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4291 u90 90),(R Z7821 u116 116),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z5174 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,Z5691,Z2207,Z2207⟩,⟨Z3325,(R Z6829 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z638,Z4562,Z638,Z638⟩,⟨Z1571,(R Z5284 u107 107),Z1571,Z1571⟩,⟨Z2429,Z5775,Z2429,Z2429⟩,⟨Z3519,Z6976,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3775,Z7298,(R u1 Z37 1)⟩,⟨(R u76 Z803 76),Z5000,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1817 u107 107),(R Z5447 u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2689 u56 56),Z6115,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4127 u84 84) u90 90),(R Z7588 u28 28),(R u7 Z305 7)⟩,⟨(R Z1049 u29 29),(R (R Z5097 u84 84) u91 91),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5610,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6716,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z446,(R Z4364 u91 91),Z446,Z446⟩,⟨Z1222,(R (R Z5199 u90 90) u107 107),Z1222,Z1222⟩,⟨Z2295,(R (R Z5716 u38 38) u102 102),Z2295,Z2295⟩,⟨Z3378,Z6864,Z3378,Z3378⟩⟩,⟨⟨Z679,Z4624,Z679,Z679⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5317 u90 90) u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2463,(R Z5801 u107 107),Z2463,Z2463⟩,⟨Z3564,Z7046,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,Z7402,(R u65 Z69 65)⟩,⟨Z859,(R Z5021 u107 107),Z859,Z859⟩,⟨(R u44 Z1833 44),(R Z5465 u91 91),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 (R u119 Z2852 119) 120),Z6298,(R u120 (R u119 Z2852 119) 120),(R u120 (R u119 Z2852 119) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4162 u84 84),(R Z7625 u116 116),(R u71 Z326 71)⟩,⟨Z1092,(R Z5133 u84 84),Z1092,Z1092⟩,⟨(R u57 Z2097 57),Z5646,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,Z6750,Z3071,Z3071⟩⟩,⟨⟨(R Z515 u12 12),Z4484,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1352,(R Z5221 u91 91),Z1352,Z1352⟩,⟨(R Z2342 u125 125),(R (R Z5734 u38 38) u102 102),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3427,Z6893,Z3427,Z3427⟩⟩,⟨⟨Z700,Z4691,Z700,Z700⟩,⟨(R u1 Z1663 1),(R (R Z5354 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z5826,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,Z7088,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3689,Z7195,(R u1 Z7 1)⟩,⟨(R u71 Z742 71),Z4931,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u38 38),(R Z5380 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2607 u116 116) u118 118),Z5864,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z185 76),Z3878,Z7494,(R u76 Z185 76)⟩,⟨Z924,(R (R (R Z5062 u38 38) u84 84) u102 102),Z924,Z924⟩,⟨Z1897,(R Z5488 u91 91),Z1897,Z1897⟩,⟨(R u57 Z2938 57),Z6414,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4236,(R (R Z7752 u28 28) u116 116),(R u71 Z362 71)⟩,⟨(R Z1128 u118 118),(R (R Z5158 u84 84) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2185 u108 108),(R Z5673 u107 107),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u119 Z3254 119),Z6801,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z4528 u38 38) u102 102),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5269,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2402,Z5761,Z2402,Z2402⟩,⟨Z3489,Z6937,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7254 u28 28),(R u65 Z25 65)⟩,⟨Z788,(R Z4964 u91 91),Z788,Z788⟩,⟨Z1768,(R Z5407 u90 90),Z1768,Z1768⟩,⟨Z2659,Z6030,Z2659,Z2659⟩⟩,⟨⟨(R Z272 u38 38),Z4084,(R Z7544 u116 116),(R Z272 u38 38)⟩,⟨Z977,(R (R Z5081 u84 84) u90 90),Z977,Z977⟩,⟨(R u71 Z2010 71),Z5596,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),Z6570,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4308 u90 90),(R Z7840 u116 116),(R u1 Z404 1)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5181 u84 84),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u44 Z2245 44),Z5697,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3339,(R Z6837 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z652,Z4582,Z652,Z652⟩,⟨(R u93 Z1581 93),Z5290,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2437,Z5784,Z2437,Z2437⟩,⟨Z3528,(R Z6996 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R Z7305 u116 116),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),(R (R Z5005 u38 38) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,(R Z5452 u91 91),Z1821,Z1821⟩,⟨Z2729,Z6150,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z310 7),(R Z4140 u84 84),(R Z7592 u28 28),(R u7 Z310 7)⟩,⟨Z1056,(R Z5115 u84 84),Z1056,Z1056⟩,⟨(R u120 Z2062 120),(R Z5617 u107 107),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3021 57),Z6724,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z460,(R (R Z4427 u38 38) u102 102),Z460,Z460⟩,⟨(R Z1229 u84 84),(R Z5203 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2316,(R (R (R Z5720 u38 38) u102 102) u107 107),Z2316,Z2316⟩,⟨Z3385,Z6875,Z3385,Z3385⟩⟩,⟨⟨Z684,Z4646,Z684,Z684⟩,⟨Z1635,(R (R Z5321 u90 90) u91 91),Z1635,Z1635⟩,⟨Z2484,(R Z5806 u107 107),Z2484,Z2484⟩,⟨Z3570,Z7059,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,Z7412,(R u7 (R u1 Z89 1) 7)⟩,⟨Z875,(R Z5027 u107 107),Z875,Z875⟩,⟨Z1837,(R Z5469 u91 91),Z1837,Z1837⟩,⟨(R u120 (R u119 Z2856 119) 120),Z6350,(R u120 (R u119 Z2856 119) 120),(R u120 (R u119 Z2856 119) 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4168 u84 84),(R Z7676 u116 116),(R u71 Z330 71)⟩,⟨(R Z1100 u30 30),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2119 121),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z6761,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4496,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1364 u28 28),Z5242,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2347 u125 125),(R (R Z5739 u38 38) u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,Z6898,Z3443,Z3443⟩⟩,⟨⟨Z704,(R (R Z4905 u84 84) u90 90),Z704,Z704⟩,⟨(R u1 Z1674 1),(R Z5358 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2538 121),Z5833,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3620,Z7098,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3694,Z7208,(R u1 Z13 1)⟩,⟨(R u71 Z749 71),(R (R (R Z4941 u38 38) u90 90) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1746,(R (R Z5384 u90 90) u107 107),Z1746,Z1746⟩,⟨Z2613,Z5962,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3882,(R Z7510 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z940,(R Z5066 u84 84),Z940,Z940⟩,⟨(R Z1920 u102 102),(R Z5494 u91 91),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z2942 57),Z6462,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4271 u38 38) u90 90) u102 102),Z7769,(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R (R Z5164 u84 84) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2191 44),(R Z5678 u107 107),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6808 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4540 u38 38) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 Z1541 126),Z5273,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2408,Z5766,Z2408,Z2408⟩,⟨Z3501,(R Z6944 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R Z7263 u116 116),(R u65 Z29 65)⟩,⟨(R u76 Z795 76),Z4985,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1789,(R Z5431 u91 91),Z1789,Z1789⟩,⟨Z2670,(R Z6062 u28 28),Z2670,Z2670⟩⟩,⟨⟨Z290,Z4091,(R Z7559 u116 116),Z290⟩,⟨Z986,(R (R Z5087 u84 84) u90 90),Z986,Z986⟩,⟨(R u71 Z2018 71),(R (R Z5601 u38 38) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R Z6622 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4327 u38 38) u91 91) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1187,(R Z5188 u84 84),Z1187,Z1187⟩,⟨(R u44 Z2253 44),Z5707,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3353,(R Z6845 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z663,(R Z4594 u107 107),Z663,Z663⟩,⟨Z1589,Z5296,Z1589,Z1589⟩,⟨(R Z2450 u107 107),(R Z5790 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3534,Z7003,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,Z7337,(R u1 Z45 1)⟩,⟨(R u65 Z840 65),(R (R Z5010 u38 38) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,(R (R (R Z5456 u38 38) u91 91) u102 102),Z1825,Z1825⟩,⟨(R Z2745 u55 55),Z6190,(R Z2745 u55 55),(R Z2745 u55 55)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4148 u38 38) u84 84) u102 102),Z7602,(R u7 Z317 7)⟩,⟨(R u93 Z1067 93),(R Z5121 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u120 Z2075 120),Z5626,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3031 57),Z6733,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4443,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1245 57),(R (R (R Z5211 u38 38) u91 91) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2321,(R (R Z5725 u38 38) u102 102),Z2321,Z2321⟩,⟨Z3412,Z6885,Z3412,Z3412⟩⟩,⟨⟨Z689,Z4658,Z689,Z689⟩,⟨Z1646,(R (R (R Z5341 u38 38) u90 90) u102 102),Z1646,Z1646⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z5816 u107 107),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3579,Z7069,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3859,(R Z7434 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,Z5040,Z884,Z884⟩,⟨Z1851,(R (R Z5474 u91 91) u107 107),Z1851,Z1851⟩,⟨(R u120 (R u119 Z2860 119) 120),(R Z6363 u28 28),(R u120 (R u119 Z2860 119) 120),(R u120 (R u119 Z2860 119) 120)⟩⟩,⟨⟨Z334,(R Z4176 u84 84),(R Z7694 u28 28),Z334⟩,⟨Z1104,(R (R (R Z5143 u38 38) u84 84) u102 102),Z1104,Z1104⟩,⟨Z2136,(R (R Z5658 u38 38) u102 102),Z2136,Z2136⟩,⟨(R u62 Z3181 62),(R Z6777 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z577 76),Z4510,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u93 Z1475 93),(R Z5249 u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u62 Z2358 62),(R (R Z5745 u38 38) u102 102),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3449,Z6919,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z713 7),(R Z4911 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z5839,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3637,(R Z7126 u116 116),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,Z7220,(R u1 Z17 1)⟩,⟨Z774,(R Z4947 u90 90),Z774,Z774⟩,⟨Z1758,(R Z5395 u90 90),Z1758,Z1758⟩,⟨Z2637,Z5986,Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3886,(R Z7522 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z966 u84 84),(R Z5072 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R Z5505 u91 91),Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z6526 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4279 u90 90) u107 107),Z7798,(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R Z5170 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2197 44),Z5686,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3321,Z6815,Z3321,Z3321⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4548 u38 38) u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1558,(R Z5278 u107 107),Z1558,Z1558⟩,⟨Z2418,Z5770,Z2418,Z2418⟩,⟨Z3509,Z6960,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,Z7293,(R u65 Z33 65)⟩,⟨Z799,Z4992,Z799,Z799⟩,⟨(R Z1813 u107 107),(R (R (R Z5443 u38 38) u91 91) u102 102),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2680,Z6090,Z2680,Z2680⟩⟩,⟨⟨(R Z297 u102 102),Z4119,Z7579,(R Z297 u102 102)⟩,⟨(R Z996 u28 28),(R (R (R Z5093 u84 84) u91 91) u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R (R Z5606 u38 38) u102 102),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6682 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4339 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1206 u56 56),(R Z5195 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z5711 u38 38) u102 102),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3372,Z6856,Z3372,Z3372⟩⟩,⟨⟨(R Z675 u30 30),(R Z4608 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1606,Z5306,Z1606,Z1606⟩,⟨Z2454,(R Z5796 u107 107),Z2454,Z2454⟩,⟨Z3548,(R Z7029 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,Z7364,(R u65 Z65 65)⟩,⟨(R u65 Z849 65),Z5015,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z1829 44),(R (R (R Z5460 u38 38) u91 91) u102 102),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6226 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4155 u84 84) u107 107),Z7613,(R u71 Z321 71)⟩,⟨Z1079,(R Z5128 u84 84),Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z5633,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3045 121),Z6741,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z484,Z4466,Z484,Z484⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5216 u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2332,(R (R Z5730 u38 38) u102 102),Z2332,Z2332⟩,⟨Z3420,Z6889,Z3420,Z3420⟩⟩,⟨⟨Z693,Z4670,Z693,Z693⟩,⟨(R Z1656 u128 128),(R Z5350 u90 90),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2507,Z5821,Z2507,Z2507⟩,⟨Z3611,Z7076,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z141,Z3864,Z7456,Z141⟩,⟨Z909,Z5046,Z909,Z909⟩,⟨(R Z1867 u116 116),(R (R Z5479 u91 91) u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u119 Z2865 119),Z6378,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4191 u90 90),Z7705,(R u7 Z338 7)⟩,⟨Z1110,(R (R Z5148 u84 84) u107 107),Z1110,Z1110⟩,⟨(R u44 Z2147 44),(R Z5663 u107 107),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u126 Z3205 126),Z6786,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u93 Z1484 93),(R (R Z5260 u38 38) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2377 126),(R (R Z5752 u38 38) u102 102),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3455,Z6924,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z720 7),(R Z4916 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5368 u38 38) u90 90) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z5846,Z2576,Z2576⟩,⟨Z3645,Z7138,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R Z7156 u116 116),(R u1 Z4 1)⟩,⟨(R u71 Z736 71),(R (R Z4926 u38 38) u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,(R Z5375 u90 90),Z1726,Z1726⟩,⟨Z2585,Z5856,Z2585,Z2585⟩⟩,⟨⟨(R Z166 u12 12),Z3875,(R Z7486 u116 116),(R Z166 u12 12)⟩,⟨(R Z915 u90 90),(R (R Z5057 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1885,(R Z5484 u91 91),Z1885,Z1885⟩,⟨(R u120 (R u119 Z2914 119) 120),(R Z6409 u28 28),(R u120 (R u119 Z2914 119) 120),(R u120 (R u119 Z2914 119) 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4227,(R (R Z7746 u28 28) u116 116),(R u7 Z343 7)⟩,⟨(R Z1125 u118 118),(R Z5155 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2171,Z5670,Z2171,Z2171⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z6796 u28 28),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R Z4524 u38 38) u102 102),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5266 u38 38) u102 102),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u126 Z2393 126),(R Z5757 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3471,Z6933,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3727,Z7245,(R u65 Z22 65)⟩,⟨(R Z784 u12 12),(R (R Z4957 u91 91) u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1763 u102 102),(R Z5403 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u119 Z2656 119),Z6018,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R Z269 u38 38),Z4071,Z7532,(R Z269 u38 38)⟩,⟨Z973,(R (R Z5078 u84 84) u90 90),Z973,Z973⟩,⟨(R u7 Z1992 7),Z5591,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),(R Z6550 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4292 u90 90),(R Z7825 u116 116),(R u1 Z396 1)⟩,⟨(R u71 Z1169 71),(R Z5176 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2215,Z5692,Z2215,Z2215⟩,⟨Z3326,Z6830,Z3326,Z3326⟩⟩,⟨⟨(R u93 Z641 93),Z4568,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1574 u29 29),Z5285,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2430,Z5777,Z2430,Z2430⟩,⟨Z3521,(R Z6980 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,Z7299,(R u1 Z38 1)⟩,⟨Z804,(R (R Z5002 u38 38) u102 102),Z804,Z804⟩,⟨Z1818,(R Z5448 u91 91),Z1818,Z1818⟩,⟨(R Z2691 u56 56),Z6126,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4128 u84 84) u90 90),(R Z7589 u28 28),(R u7 Z306 7)⟩,⟨(R u93 Z1051 93),(R (R Z5098 u84 84) u91 91),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2055 u56 56),Z5611,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3018,Z6718,Z3018,Z3018⟩⟩,⟨⟨Z450,(R Z4366 u91 91),Z450,Z450⟩,⟨(R u120 Z1223 120),(R Z5200 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2304,(R (R (R Z5717 u38 38) u102 102) u107 107),Z2304,Z2304⟩,⟨Z3380,Z6866,Z3380,Z3380⟩⟩,⟨⟨Z680,Z4628,Z680,Z680⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5318 u90 90) u91 91) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u44 Z2467 44),(R Z5802 u107 107),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3566,Z7054,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,Z7403,(R u65 Z70 65)⟩,⟨Z864,(R Z5022 u107 107),Z864,Z864⟩,⟨Z1834,(R Z5466 u91 91),Z1834,Z1834⟩,⟨(R u120 (R u119 Z2853 119) 120),(R Z6310 u28 28),(R u120 (R u119 Z2853 119) 120),(R u120 (R u119 Z2853 119) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4163 u84 84),(R Z7630 u116 116),(R u71 Z327 71)⟩,⟨Z1095,(R Z5136 u84 84),Z1095,Z1095⟩,⟨Z2105,Z5648,Z2105,Z2105⟩,⟨(R (R Z3093 u28 28) u64 64),Z6751,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4490,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1358,(R (R Z5236 u38 38) u102 102),Z1358,Z1358⟩,⟨(R Z2344 u125 125),(R (R Z5736 u38 38) u102 102),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3428,Z6894,Z3428,Z3428⟩⟩,⟨⟨Z701,Z4720,Z701,Z701⟩,⟨(R u1 Z1666 1),(R Z5355 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),Z5827,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3617,(R Z7093 u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,Z7202,(R u1 Z9 1)⟩,⟨(R u71 Z745 71),Z4935,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1736,(R Z5381 u90 90),Z1736,Z1736⟩,⟨(R (R Z2608 u116 116) u118 118),Z5871,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R Z190 u84 84),Z3879,Z7496,(R Z190 u84 84)⟩,⟨Z926,(R Z5063 u84 84),Z926,Z926⟩,⟨Z1911,(R Z5489 u91 91),Z1911,Z1911⟩,⟨(R u57 Z2939 57),Z6418,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4248,(R (R Z7757 u28 28) u116 116),(R u71 Z363 71)⟩,⟨Z1129,(R (R Z5159 u84 84) u107 107),Z1129,Z1129⟩,⟨(R Z2186 u108 108),(R Z5674 u107 107),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u119 Z3255 119),Z6803,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z599,(R (R Z4531 u38 38) u102 102),Z599,Z599⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5270,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2404,Z5762,Z2404,Z2404⟩,⟨Z3495,Z6938,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,(R (R Z7255 u28 28) u116 116),(R u65 Z26 65)⟩,⟨(R u76 Z790 76),Z4979,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1773,(R Z5411 u90 90),Z1773,Z1773⟩,⟨(R Z2663 u116 116),Z6038,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z284,(R Z4086 u107 107),Z7547,Z284⟩,⟨Z980,(R (R Z5082 u84 84) u90 90),Z980,Z980⟩,⟨(R u71 Z2012 71),(R (R Z5598 u38 38) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),(R Z6594 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4311 u90 90),(R Z7846 u116 116),(R u65 Z415 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5182 u84 84),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u44 Z2247 44),Z5700,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3341,(R Z6839 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z653,Z4587,Z653,Z653⟩,⟨(R u93 Z1582 93),Z5292,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2443,Z5785,Z2443,Z2443⟩,⟨Z3530,(R Z6998 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,Z7309,(R u1 Z42 1)⟩,⟨(R u1 Z817 1),(R (R Z5006 u38 38) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,(R Z5453 u91 91),Z1822,Z1822⟩,⟨(R Z2740 u55 55),(R Z6162 u116 116),(R Z2740 u55 55),(R Z2740 u55 55)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4142 u84 84),(R Z7594 u28 28),(R u7 Z314 7)⟩,⟨(R u93 Z1058 93),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u120 Z2064 120),(R Z5618 u107 107),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3022 57),(R Z6729 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4428 u38 38) u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1235,(R Z5206 u90 90),Z1235,Z1235⟩,⟨Z2318,(R (R (R Z5721 u38 38) u102 102) u107 107),Z2318,Z2318⟩,⟨Z3386,(R Z6876 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z685,Z4647,Z685,Z685⟩,⟨Z1637,(R (R Z5325 u90 90) u91 91),Z1637,Z1637⟩,⟨Z2489,(R Z5809 u107 107),Z2489,Z2489⟩,⟨Z3572,Z7061,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3841,(R Z7413 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z877,Z5030,Z877,Z877⟩,⟨(R u44 Z1838 44),(R Z5471 u91 91),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 (R u119 Z2857 119) 120),Z6354,(R u120 (R u119 Z2857 119) 120),(R u120 (R u119 Z2857 119) 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4169 u84 84),(R Z7685 u116 116),(R u71 Z331 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5140 u38 38) u84 84) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),(R (R Z5655 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6762 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z573 76),Z4498,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1365 u28 28),Z5245,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2348,(R (R Z5741 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3445,(R Z6899 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z705,(R Z4908 u84 84),Z705,Z705⟩,⟨(R u65 Z1689 65),(R Z5361 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z5834,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,Z7100,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,Z7216,(R u1 Z14 1)⟩,⟨(R u71 Z751 71),(R (R Z4943 u90 90) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1752,(R (R Z5388 u90 90) u107 107),Z1752,Z1752⟩,⟨Z2623,Z5970,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3883,(R Z7512 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z942,(R Z5067 u84 84),Z942,Z942⟩,⟨(R Z1921 u102 102),(R Z5498 u91 91),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2943 57),Z6466,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4272 u38 38) u90 90) u102 102),Z7779,(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R Z5165 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2193 44),(R Z5679 u107 107),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3317,Z6809,Z3317,Z3317⟩⟩,⟨⟨Z626,(R (R Z4545 u38 38) u102 102),Z626,Z626⟩,⟨(R u126 Z1542 126),Z5275,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2412,Z5767,Z2412,Z2412⟩,⟨Z3503,Z6948,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3750,Z7275,(R u65 Z30 65)⟩,⟨(R u76 Z796 76),Z4986,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1790,(R (R (R Z5432 u38 38) u91 91) u102 102),Z1790,Z1790⟩,⟨Z2674,Z6070,Z2674,Z2674⟩⟩,⟨⟨Z294,Z4092,(R Z7564 u116 116),Z294⟩,⟨Z989,(R (R Z5090 u84 84) u91 91),Z989,Z989⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R Z5602 u38 38) u102 102),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6634,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4331 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1193,(R Z5189 u84 84),Z1193,Z1193⟩,⟨(R u44 Z2254 44),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3355,(R (R Z6846 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z665,(R Z4598 u107 107),Z665,Z665⟩,⟨(R u93 Z1594 93),Z5298,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2451,(R Z5792 u107 107),Z2451,Z2451⟩,⟨Z3545,Z7022,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,Z7347,(R u65 Z62 65)⟩,⟨(R u65 Z843 65),(R (R Z5011 u38 38) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 Z1826 44),(R (R (R Z5457 u38 38) u91 91) u102 102),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u119 Z2757 119),(R Z6194 u28 28),(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4151 u84 84),(R Z7603 u116 116),(R u71 Z318 71)⟩,⟨Z1072,(R Z5122 u84 84),Z1072,Z1072⟩,⟨(R u120 Z2076 120),Z5627,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3032 57),Z6735,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z473,Z4452,Z473,Z473⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5212 u91 91),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2323,(R (R Z5726 u38 38) u102 102),Z2323,Z2323⟩,⟨Z3413,Z6886,Z3413,Z3413⟩⟩,⟨⟨Z690,Z4660,Z690,Z690⟩,⟨Z1649,(R (R Z5343 u90 90) u107 107),Z1649,Z1649⟩,⟨(R Z2504 u128 128),Z5817,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3606,Z7070,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,(R Z7442 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z885,Z5041,Z885,Z885⟩,⟨Z1857,(R (R Z5475 u91 91) u107 107),Z1857,Z1857⟩,⟨(R u119 Z2862 119),Z6366,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4182 u84 84),(R (R Z7695 u28 28) u116 116),(R u7 Z335 7)⟩,⟨Z1105,(R (R (R Z5144 u38 38) u84 84) u102 102),Z1105,Z1105⟩,⟨(R u44 Z2140 44),(R (R Z5659 u38 38) u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u62 Z3182 62),Z6779,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z578 76),Z4511,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u93 Z1476 93),Z5251,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u62 Z2360 62),(R (R Z5746 u38 38) u102 102),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3451,Z6920,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4912 u84 84) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5365 u38 38) u90 90) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z5841,Z2560,Z2560⟩,⟨Z3641,(R Z7134 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,Z7224,(R u1 Z18 1)⟩,⟨(R Z779 u12 12),(R Z4950 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1759 u102 102),(R Z5397 u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2638 u55 55),(R Z5990 u28 28),(R Z2638 u55 55),(R Z2638 u55 55)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4049 u84 84),(R Z7524 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5073 u84 84) u90 90) u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1981 7),(R Z5508 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z6534 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z386,(R (R Z4280 u90 90) u107 107),Z7800,Z386⟩,⟨(R u71 Z1161 71),(R Z5171 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2198 44),Z5687,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3322,(R Z6816 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z632,(R (R Z4551 u38 38) u102 102),Z632,Z632⟩,⟨Z1559,(R Z5279 u107 107),Z1559,Z1559⟩,⟨Z2423,Z5772,Z2423,Z2423⟩,⟨Z3512,(R Z6961 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,Z7294,(R u65 Z34 65)⟩,⟨Z800,(R Z4993 u107 107),Z800,Z800⟩,⟨Z1814,(R Z5444 u91 91),Z1814,Z1814⟩,⟨Z2681,(R Z6094 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R Z298 u102 102),(R Z4123 u84 84),Z7581,(R Z298 u102 102)⟩,⟨Z1023,(R (R Z5094 u84 84) u91 91),Z1023,Z1023⟩,⟨Z2030,(R (R Z5607 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6702 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4343 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1207 u56 56),(R Z5196 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z5712 u38 38) u102 102),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3373,Z6858,Z3373,Z3373⟩⟩,⟨⟨(R Z676 u30 30),(R Z4614 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1614,Z5308,Z1614,Z1614⟩,⟨Z2458,(R Z5797 u107 107),Z2458,Z2458⟩,⟨Z3550,Z7037,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,Z7380,(R u65 Z66 65)⟩,⟨(R u65 Z851 65),Z5016,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1830,(R (R (R Z5462 u38 38) u91 91) u102 102),Z1830,Z1830⟩,⟨(R u62 Z2777 62),Z6238,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4156 u84 84) u107 107),Z7615,(R u71 Z322 71)⟩,⟨Z1082,(R (R Z5129 u84 84) u107 107),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z5636,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z6743,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4467,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5217 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2334,(R (R Z5731 u38 38) u102 102),Z2334,Z2334⟩,⟨Z3422,Z6890,Z3422,Z3422⟩⟩,⟨⟨Z695,Z4671,Z695,Z695⟩,⟨(R Z1657 u128 128),(R Z5351 u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2509 57),Z5822,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z7084,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3866,Z7458,(R Z162 u12 12)⟩,⟨(R (R Z911 u84 84) u90 90),Z5049,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5480 u91 91) u107 107),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u119 Z2866 119),Z6382,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4195 u91 91),Z7715,(R u7 Z339 7)⟩,⟨Z1113,(R Z5150 u84 84),Z1113,Z1113⟩,⟨(R u44 Z2149 44),Z5665,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u126 Z3206 126),Z6788,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u93 Z1485 93),(R (R Z5261 u38 38) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2380 126),(R Z5753 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,Z6925,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),(R Z4917 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5369 u38 38) u90 90) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2579,Z5848,Z2579,Z2579⟩,⟨Z3647,(R Z7143 u116 116),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R Z7161 u116 116),(R u1 Z5 1)⟩,⟨(R u71 Z739 71),Z4927,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1732,(R Z5376 u90 90),Z1732,Z1732⟩,⟨Z2586,Z5858,Z2586,Z2586⟩⟩,⟨⟨(R u76 Z178 76),Z3876,Z7490,(R u76 Z178 76)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5058 u84 84) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1893 u38 38),(R Z5486 u91 91),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z6410 u28 28),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4231,(R Z7749 u28 28),(R u7 Z344 7)⟩,⟨(R Z1126 u118 118),(R Z5156 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2180,Z5671,Z2180,Z2180⟩,⟨(R (R Z3233 u55 55) u64 64),Z6798,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z4526 u38 38) u102 102),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5267 u38 38) u102 102),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2396 u102 102),(R Z5759 u107 107),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3472,Z6934,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3729,(R Z7250 u28 28),(R u65 Z23 65)⟩,⟨(R u76 Z785 76),(R Z4960 u91 91),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1764 u102 102),(R Z5404 u90 90),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u119 Z2657 119),(R Z6022 u116 116),(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4079 u38 38) u102 102),Z7536,(R Z270 u38 38)⟩,⟨Z974,(R (R (R Z5079 u84 84) u90 90) u107 107),Z974,Z974⟩,⟨(R u7 Z1995 7),Z5592,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),(R Z6558 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4296 u90 90),(R Z7830 u116 116),(R u1 Z398 1)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5177 u84 84),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u44 Z2243 44),Z5693,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3327,Z6832,Z3327,Z3327⟩⟩,⟨⟨(R u93 Z644 93),Z4572,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1577 u29 29),Z5286,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2431,Z5778,Z2431,Z2431⟩,⟨Z3524,Z6986,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,Z7300,(R u1 Z39 1)⟩,⟨Z808,(R (R (R Z5003 u38 38) u102 102) u107 107),Z808,Z808⟩,⟨Z1819,(R Z5449 u91 91),Z1819,Z1819⟩,⟨(R Z2692 u56 56),(R Z6130 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4130 u84 84) u91 91),(R Z7590 u28 28),(R u7 Z308 7)⟩,⟨Z1053,(R (R Z5100 u84 84) u91 91),Z1053,Z1053⟩,⟨(R (R Z2056 u38 38) u56 56),Z5613,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z3019 57),Z6720,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z457,(R Z4367 u91 91),Z457,Z457⟩,⟨(R u120 Z1224 120),(R Z5201 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2310,(R (R (R Z5718 u38 38) u102 102) u107 107),Z2310,Z2310⟩,⟨Z3382,(R Z6867 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z682,Z4632,Z682,Z682⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5319 u90 90) u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2472 44),(R Z5803 u107 107),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3568,Z7055,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,Z7404,(R u65 Z71 65)⟩,⟨Z866,(R Z5023 u107 107),Z866,Z866⟩,⟨(R u44 Z1835 44),(R Z5467 u91 91),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 (R u119 Z2854 119) 120),Z6318,(R u120 (R u119 Z2854 119) 120),(R u120 (R u119 Z2854 119) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4165 u84 84),(R Z7641 u116 116),(R u71 Z328 71)⟩,⟨(R Z1097 u30 30),(R Z5137 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2115 121),Z5652,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6753,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z519,Z4492,Z519,Z519⟩,⟨Z1359,(R Z5238 u107 107),Z1359,Z1359⟩,⟨(R Z2345 u125 125),(R (R Z5737 u38 38) u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3430,Z6895,Z3430,Z3430⟩⟩,⟨⟨Z702,Z4730,Z702,Z702⟩,⟨(R u1 Z1668 1),(R Z5356 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2522 57),Z5830,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3618,Z7096,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,Z7204,(R u1 Z11 1)⟩,⟨(R u71 Z746 71),(R Z4939 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,(R (R Z5382 u90 90) u107 107),Z1740,Z1740⟩,⟨(R Z2611 u118 118),Z5899,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z194,Z3880,Z7498,Z194⟩,⟨Z935,(R (R Z5064 u84 84) u107 107),Z935,Z935⟩,⟨Z1914,(R Z5490 u91 91),Z1914,Z1914⟩,⟨(R u57 Z2940 57),(R Z6442 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4255 u90 90) u91 91),(R (R Z7761 u28 28) u116 116),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),(R (R Z5160 u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,(R Z5675 u107 107),Z2187,Z2187⟩,⟨Z3256,(R Z6804 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4532 u38 38) u102 102),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5271,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2406,Z5763,Z2406,Z2406⟩,⟨Z3498,Z6939,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,Z7258,(R u65 Z27 65)⟩,⟨(R u76 Z791 76),(R (R Z4980 u38 38) u102 102),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1787,(R Z5413 u90 90),Z1787,Z1787⟩,⟨Z2668,Z6042,Z2668,Z2668⟩⟩,⟨⟨Z285,(R Z4087 u107 107),(R Z7550 u116 116),Z285⟩,⟨Z982,(R (R Z5083 u84 84) u90 90),Z982,Z982⟩,⟨(R u119 (R u71 Z2013 71) 119),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u121 Z2961 121),Z6602,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4322 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z5185 u84 84),Z1182,Z1182⟩,⟨(R u44 Z2248 44),Z5701,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3351,(R Z6841 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z654,(R Z4590 u107 107),Z654,Z654⟩,⟨(R u93 Z1583 93),Z5293,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2448 u107 107),Z5788,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3531,(R (R Z6999 u28 28) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3786,Z7311,(R u1 Z43 1)⟩,⟨(R u1 Z823 1),(R (R Z5007 u38 38) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 Z1823 44),(R (R (R Z5454 u38 38) u91 91) u102 102),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2741 u55 55),Z6174,(R Z2741 u55 55),(R Z2741 u55 55)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4146 u38 38) u84 84) u102 102),(R (R Z7595 u28 28) u116 116),(R u7 Z315 7)⟩,⟨(R u93 Z1060 93),(R Z5119 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u120 Z2073 120),(R Z5620 u107 107),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3029 57),Z6731,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4434 u107 107),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5207 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2319,(R (R (R Z5723 u38 38) u102 102) u107 107),Z2319,Z2319⟩,⟨Z3388,(R Z6881 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z686,Z4652,Z686,Z686⟩,⟨Z1638,(R (R Z5326 u90 90) u91 91),Z1638,Z1638⟩,⟨Z2495,(R Z5812 u107 107),Z2495,Z2495⟩,⟨Z3574,Z7062,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,Z7418,(R u7 (R u1 Z100 1) 7)⟩,⟨Z879,Z5031,Z879,Z879⟩,⟨Z1845,(R Z5472 u91 91),Z1845,Z1845⟩,⟨(R u120 (R u119 Z2858 119) 120),Z6358,(R u120 (R u119 Z2858 119) 120),(R u120 (R u119 Z2858 119) 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4170 u84 84),(R Z7690 u28 28),(R u71 Z332 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5141 u38 38) u84 84) u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2128 121),(R (R Z5656 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6764,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z574 76),Z4500,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1439 76),(R (R Z5247 u38 38) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2351 62),(R (R Z5742 u38 38) u102 102),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3446,Z6910,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),(R Z4909 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z5362 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z5837,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z7105 u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3703,(R Z7217 u28 28),(R u1 Z15 1)⟩,⟨Z754,(R Z4944 u90 90),Z754,Z754⟩,⟨Z1753,(R (R Z5389 u90 90) u107 107),Z1753,Z1753⟩,⟨(R Z2634 u55 55),Z5974,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3884,Z7515,(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,(R Z5068 u84 84),Z943,Z943⟩,⟨(R Z1922 u102 102),(R Z5501 u91 91),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z2944 57),Z6498,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4275 u90 90),(R Z7780 u116 116),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z5166 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2194 44),Z5680,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3318,Z6811,Z3318,Z3318⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4546 u38 38) u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u126 Z1546 126),Z5276,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2413,Z5768,Z2413,Z2413⟩,⟨Z3505,Z6950,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3752,(R Z7276 u116 116),(R u65 Z31 65)⟩,⟨(R u76 Z797 76),Z4989,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1794,(R Z5435 u91 91),Z1794,Z1794⟩,⟨Z2675,Z6078,Z2675,Z2675⟩⟩,⟨⟨(R Z295 u102 102),Z4100,(R Z7568 u28 28),(R Z295 u102 102)⟩,⟨(R Z992 u28 28),(R (R (R (R Z5091 u38 38) u84 84) u91 91) u102 102),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2021 71),(R (R Z5603 u38 38) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6645 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4332 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1203,(R Z5192 u84 84),Z1203,Z1203⟩,⟨(R u44 Z2256 44),(R (R Z5709 u38 38) u102 102),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3357,Z6849,Z3357,Z3357⟩⟩,⟨⟨Z667,(R Z4600 u107 107),Z667,Z667⟩,⟨(R u93 Z1595 93),Z5301,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2452 u107 107),(R Z5794 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3546,Z7024,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R Z7359 u28 28),(R u65 Z63 65)⟩,⟨(R u65 Z845 65),(R Z5012 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u44 Z1827 44),(R (R (R Z5458 u38 38) u91 91) u102 102),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u119 Z2758 119),Z6202,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4152 u84 84),Z7605,(R u71 Z319 71)⟩,⟨Z1076,(R Z5125 u84 84),Z1076,Z1076⟩,⟨(R Z2078 u102 102),Z5628,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3033 57),Z6737,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4462,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5213 u91 91) u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2326,(R (R Z5727 u38 38) u102 102),Z2326,Z2326⟩,⟨Z3415,Z6887,Z3415,Z3415⟩⟩,⟨⟨Z691,Z4666,Z691,Z691⟩,⟨(R Z1654 u128 128),(R Z5344 u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5818,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3609,Z7073,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,(R Z7450 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z887,Z5042,Z887,Z887⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z5476 u91 91) u107 107),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u119 Z2863 119),Z6370,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4186 u84 84),Z7698,(R u7 Z336 7)⟩,⟨Z1107,(R (R (R Z5146 u38 38) u84 84) u102 102),Z1107,Z1107⟩,⟨Z2143,(R (R Z5661 u38 38) u102 102),Z2143,Z2143⟩,⟨(R u62 Z3191 62),Z6780,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4515 u38 38) u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1479 93),(R (R Z5258 u38 38) u102 102),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u62 Z2364 62),(R (R Z5748 u38 38) u102 102),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3452,(R Z6922 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z716 7),(R Z4913 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5366 u38 38) u90 90) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2572,Z5842,Z2572,Z2572⟩,⟨Z3642,(R (R Z7135 u28 28) u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R Z7225 u116 116),(R u65 Z19 65)⟩,⟨(R Z780 u12 12),(R Z4954 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1760 u102 102),(R Z5398 u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u119 Z2651 119),Z5994,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4052 u84 84),(R Z7528 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5075 u84 84) u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1984 7),(R (R Z5587 u38 38) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2948 57),(R Z6538 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z387,(R Z4283 u90 90),(R Z7801 u116 116),Z387⟩,⟨(R u71 Z1163 71),(R Z5172 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2202,Z5688,Z2202,Z2202⟩,⟨Z3323,Z6822,Z3323,Z3323⟩⟩,⟨⟨(R u93 Z635 93),(R Z4554 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1560,(R Z5281 u107 107),Z1560,Z1560⟩,⟨Z2426,Z5773,Z2426,Z2426⟩,⟨Z3515,(R Z6969 u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z35,Z3757,Z7295,Z35⟩,⟨(R u76 Z801 76),Z4995,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1815 u107 107),(R (R Z5445 u91 91) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2682,Z6110,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z302 7),(R Z4124 u84 84),Z7585,(R u7 Z302 7)⟩,⟨(R Z1044 u29 29),(R (R Z5095 u84 84) u91 91),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2052 u38 38),(R Z5608 u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6713,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z436,(R Z4347 u91 91),Z436,Z436⟩,⟨(R u120 Z1212 120),(R (R (R Z5197 u38 38) u90 90) u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z5713 u38 38) u102 102),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3375,Z6860,Z3375,Z3375⟩⟩,⟨⟨(R Z677 u30 30),(R Z4618 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5315 u90 90) u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2459 44),(R Z5798 u107 107),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3551,Z7038,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,(R Z7390 u116 116),(R u65 Z67 65)⟩,⟨(R u65 Z853 65),Z5019,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,(R (R (R Z5463 u38 38) u91 91) u102 102),Z1831,Z1831⟩,⟨(R u62 Z2781 62),(R Z6254 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4159 u84 84),(R Z7616 u116 116),(R u71 Z324 71)⟩,⟨Z1088,(R Z5131 u84 84),Z1088,Z1088⟩,⟨(R u57 Z2093 57),Z5638,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3055 121),Z6745,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z493,(R (R Z4470 u38 38) u102 102),Z493,Z493⟩,⟨(R Z1312 u28 28),(R Z5218 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2336,(R (R Z5732 u38 38) u102 102),Z2336,Z2336⟩,⟨Z3424,(R Z6891 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z696,Z4676,Z696,Z696⟩,⟨(R Z1658 u128 128),(R (R (R Z5352 u38 38) u90 90) u102 102),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2512 57),Z5823,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,(R Z7085 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3868,Z7471,(R Z163 u12 12)⟩,⟨(R (R Z912 u84 84) u90 90),Z5050,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5481 u91 91),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u119 Z2868 119),Z6390,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4211 u38 38) u102 102),(R Z7716 u116 116),(R u7 Z340 7)⟩,⟨Z1114,(R Z5151 u84 84),Z1114,Z1114⟩,⟨(R u44 Z2151 44),Z5666,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3209 126),(R Z6791 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z4520 u38 38) u102 102) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u93 Z1487 93),(R (R Z5262 u38 38) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2384 126),(R Z5754 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,Z6926,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),(R Z4919 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R (R (R Z5371 u38 38) u90 90) u102 102),Z1706,Z1706⟩,⟨Z2581,Z5849,Z2581,Z2581⟩,⟨Z3649,Z7145,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R Z7165 u116 116),(R u1 Z6 1)⟩,⟨(R u71 Z740 71),Z4930,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1734 u38 38),(R Z5377 u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2596,Z5859,Z2596,Z2596⟩⟩,⟨⟨(R u76 Z182 76),Z3877,(R Z7491 u28 28),(R u76 Z182 76)⟩,⟨Z921,(R Z5060 u84 84),Z921,Z921⟩,⟨(R Z1894 u38 38),(R Z5487 u91 91),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2937 57),(R Z6411 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4232,(R Z7751 u28 28),(R u71 Z361 71)⟩,⟨(R Z1127 u118 118),(R (R Z5157 u84 84) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2183 u108 108),(R Z5672 u107 107),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3234 u64 64),Z6799,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z4527 u38 38) u102 102),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5268 u107 107),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2401,(R Z5760 u107 107),Z2401,Z2401⟩,⟨Z3475,(R Z6936 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3732,(R Z7251 u28 28),(R u65 Z24 65)⟩,⟨Z787,(R Z4961 u91 91),Z787,Z787⟩,⟨Z1765,(R Z5406 u90 90),Z1765,Z1765⟩,⟨(R u119 Z2658 119),Z6029,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4080 u38 38) u102 102),Z7539,(R Z271 u38 38)⟩,⟨Z976,(R (R Z5080 u84 84) u90 90),Z976,Z976⟩,⟨(R u71 Z2007 71),Z5593,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4306 u90 90),(R Z7835 u116 116),(R u1 Z402 1)⟩,⟨(R u71 Z1172 71),(R Z5178 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2244 44),Z5696,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3333,Z6836,Z3333,Z3333⟩⟩,⟨⟨Z647,Z4576,Z647,Z647⟩,⟨(R Z1579 u29 29),Z5288,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2435,Z5782,Z2435,Z2435⟩,⟨Z3527,(R Z6990 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,Z7301,(R u1 Z40 1)⟩,⟨Z811,(R (R Z5004 u38 38) u102 102),Z811,Z811⟩,⟨(R u44 Z1820 44),(R Z5450 u91 91),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2719,Z6138,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4131 u84 84) u91 91),(R Z7591 u28 28),(R u7 Z309 7)⟩,⟨(R u93 Z1054 93),(R (R Z5101 u84 84) u91 91),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2061,Z5615,Z2061,Z2061⟩,⟨(R u57 Z3020 57),Z6723,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z459,(R (R Z4426 u38 38) u102 102),Z459,Z459⟩,⟨(R u120 Z1228 120),(R Z5202 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2313,(R (R (R Z5719 u38 38) u102 102) u107 107),Z2313,Z2313⟩,⟨Z3384,(R Z6872 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z683,Z4636,Z683,Z683⟩,⟨Z1633,(R (R Z5320 u90 90) u91 91),Z1633,Z1633⟩,⟨Z2482,(R Z5805 u107 107),Z2482,Z2482⟩,⟨Z3569,Z7056,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3835,(R Z7409 u116 116),Z88⟩,⟨Z873,(R Z5025 u107 107),Z873,Z873⟩,⟨(R u44 Z1836 44),(R Z5468 u91 91),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 (R u119 Z2855 119) 120),Z6330,(R u120 (R u119 Z2855 119) 120),(R u120 (R u119 Z2855 119) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4167 u84 84),(R (R Z7650 u28 28) u116 116),(R u71 Z329 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z5138 u38 38) u84 84) u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2117 121),(R (R Z5653 u38 38) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6757,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z520 76),Z4494,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1363 u28 28),Z5241,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2346 u125 125),(R (R Z5738 u38 38) u102 102),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3441,Z6896,Z3441,Z3441⟩⟩,⟨⟨Z703,(R Z4904 u84 84),Z703,Z703⟩,⟨(R u1 Z1672 1),(R Z5357 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z5831,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,(R Z7097 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3692,Z7206,(R u1 Z12 1)⟩,⟨(R u71 Z748 71),(R Z4940 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,(R (R Z5383 u90 90) u107 107),Z1741,Z1741⟩,⟨(R (R Z2612 u116 116) u118 118),Z5958,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R Z7499 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z938,(R Z5065 u84 84),Z938,Z938⟩,⟨(R Z1919 u102 102),(R Z5492 u91 91),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2941 57),(R Z6454 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4266 u90 90),(R (R Z7766 u28 28) u116 116),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2188 u108 108),(R Z5676 u107 107),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u119 Z3257 119),Z6807,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z621,(R (R Z4535 u38 38) u102 102),Z621,Z621⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5272,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2407,Z5764,Z2407,Z2407⟩,⟨Z3500,Z6940,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,Z7262,(R u65 Z28 65)⟩,⟨Z794,(R Z4982 u107 107),Z794,Z794⟩,⟨Z1788,(R Z5417 u90 90),Z1788,Z1788⟩,⟨Z2669,Z6046,Z2669,Z2669⟩⟩,⟨⟨Z287,(R Z4088 u107 107),(R Z7555 u116 116),Z287⟩,⟨Z983,(R (R Z5086 u84 84) u90 90),Z983,Z983⟩,⟨(R u71 Z2016 71),(R (R Z5600 u38 38) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),Z6610,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4326 u38 38) u91 91) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1183,(R Z5186 u84 84),Z1183,Z1183⟩,⟨(R u44 Z2250 44),Z5703,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3352,(R Z6843 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z657,(R Z4592 u107 107),Z657,Z657⟩,⟨Z1588,Z5294,Z1588,Z1588⟩,⟨(R Z2449 u107 107),(R Z5789 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3533,Z7002,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3787,(R Z7322 u28 28),(R u1 Z44 1)⟩,⟨(R u1 Z825 1),(R (R Z5008 u38 38) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1824,(R (R (R (R Z5455 u38 38) u91 91) u102 102) u107 107),Z1824,Z1824⟩,⟨Z2744,Z6178,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4147 u38 38) u84 84) u102 102),Z7598,(R u7 Z316 7)⟩,⟨(R u93 Z1064 93),(R Z5120 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2074,(R Z5623 u107 107),Z2074,Z2074⟩,⟨(R u57 Z3030 57),Z6732,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4439,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1244 57),(R Z5210 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2320,(R (R (R Z5724 u38 38) u102 102) u107 107),Z2320,Z2320⟩,⟨Z3390,Z6884,Z3390,Z3390⟩⟩,⟨⟨Z687,Z4656,Z687,Z687⟩,⟨Z1643,(R Z5340 u90 90),Z1643,Z1643⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z5813 u107 107),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3575,Z7068,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,(R Z7421 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z5034,Z882,Z882⟩,⟨Z1848,(R (R Z5473 u91 91) u107 107),Z1848,Z1848⟩,⟨(R u120 (R u119 Z2859 119) 120),(R Z6362 u28 28),(R u120 (R u119 Z2859 119) 120),(R u120 (R u119 Z2859 119) 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4172 u84 84),(R Z7692 u28 28),(R u71 Z333 71)⟩,⟨Z1103,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1103,Z1103⟩,⟨(R Z2131 u107 107),(R (R Z5657 u38 38) u102 102),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6772,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z575 76),Z4506,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5248,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2354 62),(R (R Z5743 u38 38) u102 102),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3447,Z6918,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R (R (R Z5363 u38 38) u90 90) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z5838,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3635,Z7121,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,Z7218,(R u1 Z16 1)⟩,⟨Z758,(R Z4946 u90 90),Z758,Z758⟩,⟨Z1754,(R Z5391 u90 90),Z1754,Z1754⟩,⟨(R Z2635 u55 55),Z5978,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3885,(R Z7520 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5071 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1923,(R Z5504 u91 91),Z1923,Z1923⟩,⟨(R u57 Z2945 57),Z6502,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4278 u90 90) u107 107),Z7788,(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),(R Z5168 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2196 44),Z5683,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3319,Z6813,Z3319,Z3319⟩⟩,⟨⟨Z629,(R (R Z4547 u38 38) u102 102),Z629,Z629⟩,⟨Z1553,(R Z5277 u107 107),Z1553,Z1553⟩,⟨Z2415,Z5769,Z2415,Z2415⟩,⟨Z3506,(R Z6957 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3753,(R Z7290 u116 116),(R u65 Z32 65)⟩,⟨Z798,(R (R Z4991 u38 38) u102 102),Z798,Z798⟩,⟨Z1797,(R Z5437 u91 91),Z1797,Z1797⟩,⟨Z2676,Z6082,Z2676,Z2676⟩⟩,⟨⟨(R Z296 u102 102),Z4116,(R Z7578 u28 28),(R Z296 u102 102)⟩,⟨(R Z994 u28 28),(R (R Z5092 u84 84) u91 91),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R (R Z5604 u38 38) u102 102),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6646 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4334 u91 91) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1205 u56 56),(R (R Z5193 u90 90) u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u44 Z2259 44),(R (R Z5710 u38 38) u102 102),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3359,(R Z6854 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z673 u30 30),(R Z4602 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1604 u91 91),Z5302,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2453 u107 107),(R Z5795 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3547,(R Z7025 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R (R Z7360 u28 28) u116 116),(R u65 Z64 65)⟩,⟨(R u65 Z847 65),Z5014,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,(R (R (R Z5459 u38 38) u91 91) u102 102),Z1828,Z1828⟩,⟨(R u119 Z2761 119),Z6214,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4154 u84 84) u107 107),(R Z7610 u116 116),(R u71 Z320 71)⟩,⟨Z1077,(R (R (R Z5127 u38 38) u84 84) u102 102),Z1077,Z1077⟩,⟨Z2083,Z5632,Z2083,Z2083⟩,⟨(R u57 Z3034 57),Z6740,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4464,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1296,(R Z5215 u91 91),Z1296,Z1296⟩,⟨Z2330,(R (R Z5728 u38 38) u102 102),Z2330,Z2330⟩,⟨Z3417,Z6888,Z3417,Z3417⟩⟩,⟨⟨Z692,Z4668,Z692,Z692⟩,⟨(R Z1655 u128 128),(R Z5346 u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2506 u108 108) u128 128),Z5819,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3610,Z7075,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,(R (R Z7451 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,Z5045,Z897,Z897⟩,⟨(R Z1866 u108 108),(R (R Z5477 u91 91) u107 107),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u119 Z2864 119),Z6374,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4187 u84 84),(R Z7703 u116 116),(R u7 Z337 7)⟩,⟨Z1108,(R (R (R Z5147 u38 38) u84 84) u102 102),Z1108,Z1108⟩,⟨Z2145,(R (R Z5662 u38 38) u102 102),Z2145,Z2145⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6782,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4516 u38 38) u102 102),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u93 Z1481 93),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u62 Z2367 62),(R (R Z5749 u38 38) u102 102),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3454,Z6923,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),(R Z4915 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5367 u38 38) u90 90) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2573,Z5845,Z2573,Z2573⟩,⟨Z3644,Z7137,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,Z7239,(R u65 Z20 65)⟩,⟨Z782,(R (R (R Z4955 u38 38) u91 91) u102 102),Z782,Z782⟩,⟨(R Z1761 u102 102),(R Z5399 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u119 Z2652 119),Z5998,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨Z247,(R Z4059 u90 90),(R (R Z7529 u28 28) u116 116),Z247⟩,⟨(R Z969 u91 91),(R (R Z5076 u84 84) u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1986 7),Z5588,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z6542 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4284 u90 90),(R Z7810 u116 116),(R u1 Z389 1)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5173 u84 84),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2204,Z5689,Z2204,Z2204⟩,⟨Z3324,(R Z6827 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u93 Z637 93),Z4560,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1563,(R Z5283 u107 107),Z1563,Z1563⟩,⟨Z2427,Z5774,Z2427,Z2427⟩,⟨Z3517,Z6975,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R Z7297 u28 28),(R u1 Z36 1)⟩,⟨(R u76 Z802 76),Z4996,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1816 u107 107),(R Z5446 u91 91),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2686,Z6114,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4126 u84 84) u90 90),(R Z7586 u116 116),(R u7 Z304 7)⟩,⟨Z1046,(R (R Z5096 u84 84) u91 91),Z1046,Z1046⟩,⟨(R (R Z2053 u38 38) u56 56),Z5609,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6715,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z440,(R Z4352 u91 91),Z440,Z440⟩,⟨(R u120 Z1217 120),(R Z5198 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z5715 u38 38) u102 102),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3376,(R Z6861 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z678 u30 30),(R Z4619 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R (R Z5316 u38 38) u90 90) u91 91) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2461 44),(R Z5800 u107 107),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3563,Z7039,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,Z7398,(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z5020,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 Z1832 44),(R (R Z5464 u91 91) u107 107),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u62 Z2790 62),Z6294,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4160 u84 84),(R Z7621 u116 116),(R u71 Z325 71)⟩,⟨Z1089,(R Z5132 u84 84),Z1089,Z1089⟩,⟨(R u57 Z2095 57),Z5642,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z6746 u116 116),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4478 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5220 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2339,(R (R Z5733 u38 38) u102 102),Z2339,Z2339⟩,⟨Z3425,Z6892,Z3425,Z3425⟩⟩,⟨⟨Z699,Z4680,Z699,Z699⟩,⟨Z1659,(R Z5353 u90 90),Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z5824,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3615,Z7086,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z164,Z3873,(R Z7472 u116 116),Z164⟩,⟨(R Z913 u84 84),Z5052,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5482 u91 91),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u119 Z2869 119),(R Z6394 u116 116),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4212 u38 38) u102 102),(R Z7730 u116 116),(R u7 Z341 7)⟩,⟨Z1116,(R Z5152 u84 84),Z1116,Z1116⟩,⟨Z2154,Z5667,Z2154,Z2154⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6793,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4521 u38 38) u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1490 93),(R (R Z5263 u38 38) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2386 126),(R Z5755 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,(R Z6930 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),(R Z4920 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R (R (R Z5372 u38 38) u90 90) u102 102),Z1712,Z1712⟩,⟨Z2582,Z5852,Z2582,Z2582⟩,⟨Z3651,Z7153,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37644 ok37644)
