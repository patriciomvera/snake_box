import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s22765 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 918820090991296540) (lf 548869) (lf 548869)) (node (lf 1387172460461588500) (lf 954868681233039424) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832803997) (lf 765688905285763084) (lf 14832803997) (lf 14832803997)) (lf 3408183)) (node (node (lf 1695889) (lf 864791188308672552) (lf 1695889) (lf 1695889)) (node (lf 1614019) (lf 1117019159479009382) (lf 1614019) (lf 1614019)) (node (lf 7047258185) (lf 101165404782618) (lf 7047258185) (lf 7047258185)) (lf 3187075)) (node (node (lf 270363) (lf 918828888695078956) (lf 270363) (lf 270363)) (node (lf 120410416455883) (lf 1130514567479771162) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007667) (lf 7674728331454972461094) (lf 1007667) (lf 1007667)) (lf 10469802012)) (node (node (lf 57727649128457) (lf 864791190724673590) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698569923) (lf 666607513789169672) (lf 14698569923) (lf 14698569923)) (lf 2056381) (lf 136352327729216))) (node (node (node (lf 1409359877) (lf 8265042150715703230492) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651925158) (lf 1116998269160849472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457250336) (lf 693635708623208468) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490121)) (node (node (lf 10403094675) (lf 1035933474257109032) (lf 10403094675) (lf 10403094675)) (node (lf 117111747322053) (lf 1130500272620437512) (lf 117111747322053) (lf 117111747322053)) (node (lf 61030211084331) (lf 792724797103849504) (lf 61030211084331) (lf 61030211084331)) (lf 10470121500)) (node (node (lf 2885984291) (lf 123151745237044) (lf 2885984291) (lf 2885984291)) (node (lf 114912724082885) (lf 1103473179177041956) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056371) (lf 7674728336952530599984) (lf 2056371) (lf 2056371)) (lf 15435874344)) (node (node (lf 97318390292621) (lf 100064014663734) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 6493992579054663139336) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544365527102) (lf 14227947604))) (node (node (node (lf 13221666949) (lf 1008892085149630492) (lf 13221666949) (lf 13221666949)) (node (lf 12953559213) (lf 112158642569292) (lf 12953559213) (lf 12953559213)) (node (lf 59930430972003) (lf 828752501322055700) (lf 59930430972003) (lf 59930430972003)) (lf 3318163)) (node (node (lf 116558702747794) (lf 1008922871206674472) (lf 116558702747794) (lf 116558702747794)) (node (lf 1646665) (lf 1103509461450686476) (lf 1646665) (lf 1646665)) (node (lf 15906480301) (lf 972888576092618784) (lf 15906480301) (lf 15906480301)) (lf 119856096297018)) (node (node (lf 55528894341157) (lf 112156897542196) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966989007) (lf 1103509463463952426) (lf 14966989007) (lf 14966989007)) (node (lf 8523800679) (lf 999910180299456586) (lf 8523800679) (lf 8523800679)) (lf 15033172020)) (node (node (lf 16040468655) (lf 109959619084346) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 7969786148149640167432) (lf 66526963769417) (lf 66526963769417)) (lf 3293449) (lf 16643981412))) (node (node (node (lf 1206988891270258692) (lf 981879282806915112) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 175926223028256) (lf 119853881786458) (lf 175926223028256) (lf 175926223028256)) (node (lf 15638257831) (lf 7969786154746709934100) (lf 15638257831) (lf 15638257831)) (lf 3457387)) (node (node (lf 1286173) (lf 126450951569448) (lf 1286173) (lf 1286173)) (node (lf 13490495625) (lf 137998775877654) (lf 13490495625) (lf 13490495625)) (node (lf 7449747505) (lf 936849888569327652) (lf 7449747505) (lf 7449747505)) (lf 9329164388)) (node (node (lf 127005875298467) (lf 8456536116) (lf 127005875298467) (lf 127005875298467)) (node (lf 123709085524113) (lf 1103496271069052996) (lf 123709085524113) (lf 123709085524113)) (node (lf 136904835801273) (lf 8560262135479863541828) (lf 136904835801273) (lf 136904835801273)) (lf 13690830906)) (node (node (lf 105564995961004) (lf 7114358842) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765696389844702937114) (lf 8560262102494514708488) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3457321) (lf 774704904525938716)))) (node (node (node (node (lf 1204357) (lf 85769020981276) (lf 1204357) (lf 1204357)) (node (lf 11437512784544503578646) (lf 8486484164185122619456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701915) (lf 972854491231813644) (lf 69825498701915) (lf 69825498701915)) (lf 3391803)) (node (node (lf 113261375783050) (lf 116553870164008) (lf 113261375783050) (lf 113261375783050)) (node (lf 1663171) (lf 137999045009434) (lf 1663171) (lf 1663171)) (node (lf 57731139051561) (lf 1044919782924877850) (lf 57731139051561) (lf 57731139051561)) (lf 3416479)) (node (node (lf 221207) (lf 94566456524844) (lf 221207) (lf 221207)) (node (lf 981897982089117834) (lf 1130534358689366042) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111830139851395718072385586) (lf 8560289140584953397286) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 10470015004)) (node (node (lf 1342104577746755618) (lf 900819989488533558) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 48933972254741) (lf 828743704423596040) (lf 48933972254741) (lf 48933972254741)) (lf 2105533) (lf 123158724870216))) (node (node (node (lf 2483134469) (lf 8265060165114212745244) (lf 2483134469) (lf 2483134469)) (node (lf 9076653868811560468630) (lf 9150593976835685220424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564942040) (lf 7674539170375017906196) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375445)) (node (node (lf 12013723795) (lf 918844280247222312) (lf 12013723795) (lf 12013723795)) (node (lf 954875284611965122) (lf 1103496267042521096) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 109412288176133265261609034) (lf 972870983906312224) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 12214951990)) (node (node (lf 12013838499) (lf 8456192052) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323589) (lf 1103496268921569316) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224480056518695862450) (lf 882809992917844030) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 11543150636)) (node (node (lf 103915728511117) (lf 918839882200645690) (lf 103915728511117) (lf 103915728511117)) (node (lf 14967054487) (lf 8560027915313891016712) (lf 14967054487) (lf 14967054487)) (lf 141303889002688) (lf 14630551642))) (node (node (node (lf 145140366778372) (lf 1008892086894460956) (lf 145140366778372) (lf 145140366778372)) (node (lf 35738356244535) (lf 981901275455766612) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076773038304280612) (lf 7969732111551181389844) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3539297)) (node (node (lf 1237015) (lf 116556688949288) (lf 1237015) (lf 1237015)) (node (lf 57730333745221) (lf 137998641659924) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523735147) (lf 1044957166320730144) (lf 8523735147) (lf 8523735147)) (lf 9329164346)) (node (node (lf 11544076450) (lf 1117009263874179124) (lf 11544076450) (lf 11544076450)) (node (lf 1827023) (lf 1103500667773452336) (lf 1827023) (lf 1827023)) (node (lf 16712130743) (lf 1044949475108126800) (lf 16712130743) (lf 16712130743)) (lf 16643981364)) (node (node (lf 12819226791) (lf 112158642372666) (lf 12819226791) (lf 12819226791)) (node (lf 16711885013) (lf 882806691161735176) (lf 16711885013) (lf 16711885013)) (lf 3244301) (lf 16644030584))) (node (node (node (lf 95118293082253) (lf 94565113888808) (lf 95118293082253) (lf 95118293082253)) (node (lf 106115691421873) (lf 123152416669792) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870068535266394278) (lf 936849887495585812) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457393)) (node (node (lf 18143888187405) (lf 8456585256) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564270217) (lf 1130507970141470742) (lf 14564270217) (lf 14564270217)) (node (lf 1657385143260479568) (lf 7674728330355460833316) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 136348770959466)) (node (node (lf 126456052375714) (lf 136347495776308) (lf 126456052375714) (lf 126456052375714)) (node (lf 1008921229322190992) (lf 1103509465611436106) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9187586568371679461560) (lf 8781695128555888640080) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 819258)) (node (node (lf 1466419) (lf 8456585274) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 6051198665889813790732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309867) (lf 918820090991247388)))) (node (node (node (node (lf 1335435) (lf 7527136358968959959068) (lf 1335435) (lf 1335435)) (node (lf 105015777091735) (lf 8486511185782886891584) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967070927) (lf 855785093665898508) (lf 14967070927) (lf 14967070927)) (lf 3350935)) (node (node (lf 11879456905) (lf 7114014760) (lf 11879456905) (lf 11879456905)) (node (lf 1613893) (lf 1130485978969063432) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 1044936278955327514) (lf 66527500509225) (lf 66527500509225)) (lf 3539325)) (node (node (lf 778263) (lf 864791188308672564) (lf 778263) (lf 778263)) (node (lf 59928551710789) (lf 138002265882656) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007251) (lf 1044936280029069354) (lf 2007251) (lf 2007251)) (lf 475176)) (node (node (lf 94569476931722) (lf 8043735279319965663286) (lf 94569476931722) (lf 94569476931722)) (node (lf 12544308436063486509076) (lf 828744803935240200) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1941725) (lf 116561923440716))) (node (node (node (lf 9463472261) (lf 8265096193911231774748) (lf 9463472261) (lf 9463472261)) (node (lf 136352328261814) (lf 1117002666804592712) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 855765297221861396) (lf 1859683) (lf 1859683)) (lf 3490133)) (node (node (lf 1220629) (lf 1117002666804314152) (lf 1220629) (lf 1220629)) (node (lf 954875284410613892) (lf 1103512759717183496) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 893035) (lf 107764488110112) (lf 893035) (lf 893035)) (lf 1138788)) (node (node (lf 15235080355) (lf 1008911876090232884) (lf 15235080355) (lf 15235080355)) (node (lf 8707854109071898132676) (lf 1103478676869480486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958549) (lf 1071961177267748926) (lf 958549) (lf 958549)) (lf 136350985551916)) (node (node (lf 8707709976289488486564) (lf 105559827677242) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728663) (lf 7231871349203642138632) (lf 1728663) (lf 1728663)) (lf 3416479) (lf 14630764634))) (node (node (node (lf 109960827576452) (lf 1035913683316555804) (lf 109960827576452) (lf 109960827576452)) (node (lf 8523341883) (lf 1008922873220038740) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 7231871355800711905300) (lf 1892455) (lf 1892455)) (lf 3457381)) (node (node (lf 50029725442067) (lf 123152013983784) (lf 50029725442067) (lf 50029725442067)) (node (lf 48933703852041) (lf 101165002874900) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040902830) (lf 8191102056431446442020) (lf 16040902830) (lf 16040902830)) (lf 116557561544788)) (node (node (lf 11544076420) (lf 119855223881780) (lf 11544076420) (lf 11544076420)) (node (lf 53331750395977) (lf 104465953677374) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 1071975470918910040) (lf 2039929) (lf 2039929)) (lf 116560447045686)) (node (node (lf 1450033) (lf 1117009263874179130) (lf 1450033) (lf 1450033)) (node (lf 123709622493385) (lf 1044936277747367944) (lf 123709622493385) (lf 123709622493385)) (lf 3490077) (lf 900805692213231644))) (node (node (node (lf 112710479093893) (lf 105557411659816) (lf 112710479093893) (lf 112710479093893)) (node (lf 106115557171377) (lf 1117015860944126048) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273498697) (lf 8781623037976501747732) (lf 57731273498697) (lf 57731273498697)) (lf 3252619)) (node (node (lf 1279039888305586188) (lf 94566456131628) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 128106595131529) (lf 1130534358420930582) (lf 128106595131529) (lf 128106595131529)) (node (lf 974965) (lf 8781695104366632828964) (lf 974965) (lf 974965)) (lf 100066027552796)) (node (node (lf 22542605918217) (lf 954863182198292534) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107603027) (lf 1044949471014486096) (lf 6107603027) (lf 6107603027)) (lf 1007707) (lf 1032250)) (node (node (lf 3959873587) (lf 900825485301841984) (lf 3959873587) (lf 3959873587)) (node (lf 15101305051) (lf 7010429357724455305228) (lf 15101305051) (lf 15101305051)) (lf 3309873) (lf 1035913683047710748)))) (node (node (node (node (lf 1597603) (lf 864776897073512476) (lf 1597603) (lf 1597603)) (node (lf 100617327796375) (lf 1116998268758032448) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332689952801) (lf 972878683977744396) (lf 53332689952801) (lf 53332689952801)) (lf 3506497)) (node (node (lf 1204243) (lf 954868679756480552) (lf 1204243) (lf 1204243)) (node (lf 55531042054213) (lf 1130493675550572552) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638249672) (lf 792723697592205344) (lf 15638249672) (lf 15638249672)) (lf 3441023)) (node (node (lf 6510092321) (lf 100064014286900) (lf 6510092321) (lf 6510092321)) (node (lf 59928551661581) (lf 138003608223776) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023635) (lf 999900284157935664) (lf 2023635) (lf 2023635)) (lf 14227767336)) (node (node (lf 26941055131661) (lf 9150566945342316298294) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 101164196823048) (lf 121510330671253) (lf 121510330671253)) (lf 69826438225983) (lf 119860995244116))) (node (node (node (lf 10000375941) (lf 8265123215508996046876) (lf 10000375941) (lf 10000375941)) (node (lf 34638576050203) (lf 8486511192379956658252) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 999880487445200916) (lf 7181492323) (lf 7181492323)) (lf 3391835)) (node (node (lf 117108525670547) (lf 112156897542184) (lf 117108525670547) (lf 117108525670547)) (node (lf 1892553) (lf 1103472078054785036) (lf 1892553) (lf 1892553)) (node (lf 893005) (lf 122058139484192) (lf 893005) (lf 893005)) (lf 9328951336)) (node (node (lf 1351717) (lf 105561572507700) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 1103509463195516966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 999906881764573252) (lf 2023543) (lf 2023543)) (lf 13422362676)) (node (node (lf 8707709976289488437388) (lf 954873077803057210) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1777753) (lf 8560036922513145774088) (lf 1777753) (lf 1777753)) (lf 3383707) (lf 136354475212896))) (node (node (node (lf 1269899) (lf 85770363551772) (lf 1269899) (lf 1269899)) (node (lf 12819284142) (lf 1035944470984310868) (lf 12819284142) (lf 12819284142)) (node (lf 128108608643239) (lf 7969759133148945661972) (lf 128108608643239) (lf 128108608643239)) (lf 3424615)) (node (node (lf 85772310036618) (lf 126450683117608) (lf 85772310036618) (lf 85772310036618)) (node (lf 99135754527527676485861384) (lf 1103509461987557396) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449976913) (lf 7969786163542802956324) (lf 7449976913) (lf 7449976913)) (lf 123154631262304)) (node (node (lf 1324087979945549858) (lf 1117015860944044084) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 123709085573325) (lf 138003608961118) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988130267224) (lf 7674728344649111994430) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 136351656640566)) (node (node (lf 4362477609) (lf 123152013983802) (lf 4362477609) (lf 4362477609)) (node (lf 1794139) (lf 7969876220142187741192) (lf 1794139) (lf 1794139)) (lf 3211559) (lf 85769020833820))) (node (node (node (lf 7526974222789667537028) (lf 126450682724392) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1153027620231151792) (lf 1117019159478976612) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274537) (lf 828753600967917590) (lf 7047274537) (lf 7047274537)) (lf 3449251)) (node (node (lf 990895282651873428) (lf 864785693166534700) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8560262142083443753096) (lf 1130496975293464602) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 974931) (lf 936849888703545382) (lf 974931) (lf 974931)) (lf 112160655638556)) (node (node (lf 57727112241161) (lf 1116992771199549494) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295916691) (lf 1103512765085892696) (lf 14295916691) (lf 14295916691)) (lf 208915397509228) (lf 123158187999296)) (node (node (lf 1387172460461703204) (lf 8043735284817523802176) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101305045) (lf 828747003226963980) (lf 15101305045) (lf 15101305045)) (lf 3473717) (lf 8043600157037493141532))))) (node (node (node (node (node (lf 548899) (lf 954848888547131420) (lf 548899) (lf 548899)) (node (lf 1499191) (lf 9150539929242110165056) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 101164465258508) (lf 14832738461) (lf 14832738461)) (lf 3424567)) (node (node (lf 1433739) (lf 100064014286888) (lf 1433739) (lf 1433739)) (node (lf 13624713411) (lf 126452293779558) (lf 13624713411) (lf 13624713411)) (node (lf 7047258153) (lf 855768595756744730) (lf 7047258153) (lf 7047258153)) (lf 3219847)) (node (node (lf 270359) (lf 981879283881033772) (lf 270359) (lf 270359)) (node (lf 120410282221763) (lf 1130517866014703642) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 7969876236634862157862) (lf 811091) (lf 811091)) (lf 126454307012636)) (node (node (lf 10920940892388331913224) (lf 8486367065097252634678) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14698569875) (lf 6051198663690790535176) (lf 14698569875) (lf 14698569875)) (lf 2105589) (lf 12885934144))) (node (node (node (lf 2483101701) (lf 900805694092541980) (lf 2483101701) (lf 2483101701)) (node (lf 9076653869361651925142) (lf 9150503904843137646664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401054597152) (lf 6272586620770541846548) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162443)) (node (node (lf 12013707411) (lf 105560230330408) (lf 12013707411) (lf 12013707411)) (node (lf 112713432342661) (lf 138001058430984) (lf 112713432342661) (lf 112713432342661)) (node (lf 59930564976683) (lf 101166210138144) (lf 59930564976683) (lf 59930564976683)) (lf 1138728)) (node (node (lf 2886000675) (lf 6711361588) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 1103478676735262756) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 7969876242132420296752) (lf 1859795) (lf 1859795)) (lf 868392)) (node (node (lf 95119232770189) (lf 1035927978309894198) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834291348) (lf 828752500516749320) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17249018081) (lf 136353669906516))) (node (node (node (lf 13221798021) (lf 8486511165991677591580) (lf 13221798021) (lf 13221798021)) (node (lf 12953559197) (lf 1035940071595622476) (lf 12953559197) (lf 12953559197)) (node (lf 57731139018789) (lf 7010501419716539875348) (lf 57731139018789) (lf 57731139018789)) (lf 3408225)) (node (node (lf 116558232961156) (lf 116554944118824) (lf 116558232961156) (lf 116558232961156)) (node (lf 48933703852101) (lf 1103512759985618956) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906472108) (lf 1044949469739221024) (lf 15906472108) (lf 15906472108)) (lf 9328951354)) (node (node (lf 88253503491431971867082756) (lf 112158642372660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040730831) (lf 101166881923120) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 1044946176573243466) (lf 8523800631) (lf 8523800631)) (lf 819252)) (node (node (lf 11745452199) (lf 1008918473160097850) (lf 11745452199) (lf 11745452199)) (node (lf 1549304248486494280) (lf 8191147077034557440008) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3326217) (lf 1032292))) (node (node (node (lf 1207006483456303108) (lf 1008900880973791272) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1441187619047604256) (lf 119855223963738) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007335) (lf 855785094202769428) (lf 15504007335) (lf 15504007335)) (lf 3375473)) (node (node (lf 18143888236565) (lf 1117019159478976552) (lf 18143888236565) (lf 18143888236565)) (node (lf 14564335817) (lf 1130494776001740822) (lf 14564335817) (lf 14564335817)) (node (lf 7315726385) (lf 972878685588357156) (lf 7315726385) (lf 7315726385)) (lf 126453166194790)) (node (node (lf 127005875364007) (lf 126450951569460) (lf 127005875364007) (lf 127005875364007)) (node (lf 1008921229322191048) (lf 1103500669115629636) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9445854497302812360920) (lf 8560226109981379395658) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 14227767354)) (node (node (lf 97318457409680) (lf 136347495727162) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765696388194831515674) (lf 8560289124092278980616) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3522857) (lf 774704906270769180)))) (node (node (node (node (lf 1335429) (lf 1116978477548388380) (lf 1335429) (lf 1335429)) (node (lf 101717107957927) (lf 9150566950839874437184) (lf 101717107957927) (lf 101717107957927)) (node (lf 8523604059) (lf 828752500785184780) (lf 8523604059) (lf 8523604059)) (lf 3440955)) (node (node (lf 9731940489) (lf 123151745237032) (lf 9731940489) (lf 9731940489)) (node (lf 1728707) (lf 134705744666728) (lf 1728707) (lf 1728707)) (node (lf 8121032777) (lf 7969741122048971030554) (lf 8121032777) (lf 8121032777)) (lf 3441021)) (node (node (lf 516123) (lf 1035922479409578028) (lf 516123) (lf 516123)) (node (lf 1679437) (lf 137999849668640) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 828759099868315690) (lf 2023669) (lf 2023669)) (lf 11543085096)) (node (node (lf 1342130966025822242) (lf 8265060179407863906358) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 12544308436063486623812) (lf 7010429355525432049672) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2007277) (lf 13422592072))) (node (node (node (lf 4630618117) (lf 9150503880653881835548) (lf 4630618117) (lf 4630618117)) (node (lf 136902151184567) (lf 1117002666804543560) (lf 136902151184567) (lf 136902151184567)) (node (lf 1153045214564942032) (lf 7969687075554907602964) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391829)) (node (node (lf 12013756563) (lf 954873077803057192) (lf 12013756563) (lf 12013756563)) (node (lf 7822338331541218279556) (lf 1130525561388253192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 109412288176133265261609002) (lf 101166881308704) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 1138746)) (node (node (lf 15235063971) (lf 900825483422728244) (lf 15235063971) (lf 15235063971)) (node (lf 114912724033677) (lf 1103500666968145956) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007157) (lf 936853188446388286) (lf 2007157) (lf 2007157)) (lf 105564659515436)) (node (node (lf 130304007577741) (lf 954868679756480570) (lf 130304007577741) (lf 130304007577741)) (node (lf 2023641) (lf 8781388844198808289288) (lf 2023641) (lf 2023641)) (lf 3195139) (lf 126458467762266))) (node (node (node (lf 1188989886728839172) (lf 85769021325340) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 69823350956091) (lf 1008922871475208276) (lf 69823350956091) (lf 69823350956091)) (node (lf 107598678058756990325784612) (lf 8560027921910960783380) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3375461)) (node (node (lf 12282159251) (lf 119853479051304) (lf 12282159251) (lf 12282159251)) (node (lf 48933166948361) (lf 1103472078591655956) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523735143) (lf 6494001601647080685604) (lf 8523735143) (lf 8523735143)) (lf 105562445217856)) (node (node (lf 94569074278532) (lf 116556688949300) (lf 94569074278532) (lf 94569074278532)) (node (lf 1958095) (lf 1103509463866605616) (lf 1958095) (lf 1958095)) (node (lf 2023655) (lf 1071971072872398928) (lf 2023655) (lf 2023655)) (lf 1032244)) (node (node (lf 16040452263) (lf 1008922871206674490) (lf 16040452263) (lf 16040452263)) (node (lf 15101272265) (lf 936849886690279432) (lf 15101272265) (lf 15101272265)) (lf 3293453) (lf 85765396955164))) (node (node (node (lf 112710479126669) (lf 1116987273641295912) (lf 112710479126669) (lf 112710479126669)) (node (lf 106115691389105) (lf 1117015860944076896) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 7969849205141493235732) (lf 1908841) (lf 1908841)) (lf 3482023)) (node (node (lf 1279039888305635348) (lf 136347898544168) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15638012041) (lf 1130514567211335702) (lf 15638012041) (lf 15638012041)) (node (lf 1657385143260479536) (lf 7969930278730879074340) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 10469310492)) (node (node (lf 126456052433063) (lf 8456585268) (lf 126456052433063) (lf 126456052433063)) (node (lf 1008921229322158224) (lf 1103500669920936016) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056315) (lf 8560289168072744091736) (lf 2056315) (lf 2056315)) (lf 15435874362)) (node (node (lf 3691421747) (lf 136347898544186) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029675162) (lf 6272559594774731063308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178801) (lf 954848888547082268)))) (node (node (node (node (lf 1597579) (lf 7822284264148849655836) (lf 1597579) (lf 1597579)) (node (lf 101717107859607) (lf 9150593972437638709312) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160269373646) (lf 882806691430170636) (lf 123160269373646) (lf 123160269373646)) (lf 3375425)) (node (node (lf 14026940553) (lf 8456192040) (lf 14026940553) (lf 14026940553)) (node (lf 55530505150531) (lf 1130488177992351752) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904835915977) (lf 7969849208440028119066) (lf 136904835915977) (lf 136904835915977)) (lf 3359103)) (node (node (lf 778303) (lf 981884780365135924) (lf 778303) (lf 778303)) (node (lf 42336231399437) (lf 134704133701664) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 855785096081817648) (lf 2007219) (lf 2007219)) (lf 12885426216)) (node (node (lf 95668988559498) (lf 8265096208204882935862) (lf 95668988559498) (lf 95668988559498)) (node (lf 121510599237829) (lf 738665108095631368) (lf 121510599237829) (lf 121510599237829)) (lf 1941693) (lf 123158993305676))) (node (node (node (lf 10000343173) (lf 954848889621086236) (lf 10000343173) (lf 10000343173)) (node (lf 16644513974) (lf 1117002667207360584) (lf 16644513974) (lf 16644513974)) (node (lf 6913040483) (lf 909808493555613716) (lf 6913040483) (lf 6913040483)) (lf 3539285)) (node (node (lf 29139004465171) (lf 109959619084328) (lf 29139004465171) (lf 29139004465171)) (node (lf 954875284611965060) (lf 1130484879725854732) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315742821) (lf 111063023042592) (lf 7315742821) (lf 7315742821)) (lf 1138814)) (node (node (lf 12013887651) (lf 105559827677236) (lf 12013887651) (lf 12013887651)) (node (lf 8117504253868195217548) (lf 138001058676774) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958517) (lf 909834889216999492) (lf 958517) (lf 958517)) (lf 12214255668)) (node (node (lf 8707655931444491223180) (lf 1035933474257109050) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2023647) (lf 7674593206973476683784) (lf 2023647) (lf 2023647)) (lf 3449251) (lf 15033204832))) (node (node (node (lf 13422895236) (lf 9150620974244193681436) (lf 13422895236) (lf 13422895236)) (node (lf 106115691372719) (lf 116555346903124) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400242012188368994) (lf 7674593213570546450452) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3539301)) (node (node (lf 50031738724379) (lf 123152416636968) (lf 50031738724379) (lf 50031738724379)) (node (lf 57729796874249) (lf 1103489670777962516) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407076245678) (lf 8560036937906308562980) (lf 131407076245678) (lf 131407076245678)) (lf 119856096378970)) (node (node (lf 1368103) (lf 123152013983796) (lf 1368103) (lf 1368103)) (node (lf 5436448841) (lf 138001461477438) (lf 5436448841) (lf 5436448841)) (node (lf 13872496543863466164312) (lf 1044957171689521246) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 123157516910646)) (node (node (lf 35737416605737) (lf 116556688949306) (lf 35737416605737) (lf 35737416605737)) (node (lf 136903762026697) (lf 1071957875511640072) (lf 136903762026697) (lf 136903762026697)) (lf 3522845) (lf 954848888546983964))) (node (node (node (lf 112711552835717) (lf 116553870114856) (lf 112711552835717) (lf 112711552835717)) (node (lf 141300197695665) (lf 123153758896224) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273498665) (lf 7969687076654419230742) (lf 57731273498665) (lf 57731273498665)) (lf 3375481)) (node (node (lf 86322065875085) (lf 819749696892747820) (lf 86322065875085) (lf 86322065875085)) (node (lf 119311039013001) (lf 137999044313114) (lf 119311039013001) (lf 119311039013001)) (node (lf 958515) (lf 828759099599880230) (lf 958515) (lf 958515)) (lf 10469457948)) (node (node (lf 57727112241189) (lf 1008906378532044854) (lf 57727112241189) (lf 57727112241189)) (node (lf 1745107) (lf 1103512764549021776) (lf 1745107) (lf 1745107)) (lf 1007675) (lf 109964048269376)) (node (node (lf 12282388643) (lf 9150485886046581620800) (lf 12282388643) (lf 12282388643)) (node (lf 14832853205) (lf 7969660049559096819724) (lf 14832853205) (lf 14832853205)) (lf 3375413) (lf 1116978477548339228)))) (node (node (node (node (lf 873787397950750852) (lf 8486367050803601473564) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 105015642742935) (lf 105561572802624) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287299617) (lf 1044936278015803404) (lf 53332287299617) (lf 53332287299617)) (lf 3522881)) (node (node (lf 1543675923) (lf 981890277923356712) (lf 1543675923) (lf 1543675923)) (node (lf 55531042086981) (lf 1103473177297993736) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355080093896) (lf 101166075904032) (lf 136355080093896) (lf 136355080093896)) (lf 3473791)) (node (node (lf 53330676293661) (lf 105557411708980) (lf 53330676293661) (lf 53330676293661)) (node (lf 12249124497688531386436) (lf 134705744511008) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023603) (lf 1044936280431722544) (lf 2023603) (lf 2023603)) (lf 14630469672)) (node (node (lf 24741897609229) (lf 981884782781349942) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406084) (lf 972852292208558088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14093884496544902529118) (lf 123159530176596))) (node (node (node (lf 11074117765) (lf 981870487788011548) (lf 11074117765) (lf 11074117765)) (node (lf 11585104751532957909034) (lf 9150593979034708475980) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504007363) (lf 1044916484389994516) (lf 15504007363) (lf 15504007363)) (lf 3440987)) (node (node (lf 117108525670533) (lf 1117004865827602472) (lf 117108525670533) (lf 117108525670533)) (node (lf 1892547) (lf 1103473177566429196) (lf 1892547) (lf 1892547)) (node (lf 892973) (lf 127555697704992) (lf 892973) (lf 892973)) (lf 136348770959400)) (node (node (lf 29140078370853) (lf 109957874253876) (lf 29140078370853) (lf 29140078370853)) (node (lf 8707854109071898083468) (lf 1103512761730449446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523817079) (lf 1044942878038360132) (lf 8523817079) (lf 8523817079)) (lf 13690830900)) (node (node (lf 11879702699) (lf 981894675969933370) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 828759097586614280) (lf 53332287332425) (lf 53332287332425)) (lf 3178761) (lf 15033417824))) (node (node (node (lf 1400971) (lf 1116978477951549468) (lf 1400971) (lf 1400971)) (node (lf 1581121) (lf 116556689129556) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 828759098391920660) (lf 16040927463) (lf 16040927463)) (lf 3457383)) (node (node (lf 119857237680266) (lf 7114358824) (lf 119857237680266) (lf 119857237680266)) (node (lf 14027399365) (lf 1130531059751780372) (lf 14027399365) (lf 14027399365)) (node (lf 7449976881) (lf 8560081973902582349860) (lf 7449976881) (lf 7449976881)) (lf 1035951068926492768)) (node (node (lf 1324114368224616482) (lf 123153758814260) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 123709085573321) (lf 134705745166440) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956185305) (lf 7969930293024530235454) (lf 141303956185305) (lf 141303956185305)) (lf 12214845494)) (node (node (lf 1369129474381414440) (lf 1035951066443415610) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 52232909840411) (lf 8560172030501967134728) (lf 52232909840411) (lf 52232909840411)) (lf 3227943) (lf 1116978477548240924))) (node (node (node (lf 7527046280383705464964) (lf 136347495333928) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1153027620231119024) (lf 126452293746788) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66527500754985) (lf 855785094336987158) (lf 66527500754985) (lf 66527500754985)) (lf 3473785)) (node (node (lf 990895282651873420) (lf 864785693569187884) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1663051) (lf 1130500273828397082) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 972878685722574886) (lf 974899) (lf 974899)) (lf 116558702215196)) (node (node (lf 26940786647049) (lf 100064014319670) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794259) (lf 1103509466953613406) (lf 1794259) (lf 1794259)) (lf 2105595) (lf 12885721152)) (node (node (lf 1387172460461703188) (lf 8265096213702441074752) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305037) (lf 7010456379322219577356) (lf 15101305037) (lf 15101305037)) (lf 3506485) (lf 8264961085922410414108))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1008892084880883740) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 34638307581975) (lf 954868682575216704) (lf 34638307581975) (lf 34638307581975)) (node (lf 8265136760400524181660) (lf 855760899175350284) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3522871)) (node (node (lf 1695883) (lf 105557411708968) (lf 1695883) (lf 1695883)) (node (lf 14161584323) (lf 1117019159881777254) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 936833390257373210) (lf 66527500738633) (lf 66527500738633)) (lf 3375485)) (node (node (lf 516129) (lf 1008900881242652716) (lf 516129) (lf 516129)) (node (lf 8043708269824413548682) (lf 1130525562596212762) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811059) (lf 7969930279830390702118) (lf 811059) (lf 811059)) (lf 10469851164)) (node (node (lf 1400875) (lf 9150449851752004452406) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 6124985639985762959368) (lf 1744981) (lf 1744981)) (lf 2105581) (lf 112163608428616))) (node (node (node (lf 4630585349) (lf 9150485866255372320796) (lf 4630585349) (lf 4630585349)) (node (lf 9076626847213796245654) (lf 9150566955237920948296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9445746397716005191888) (lf 828747003763834900) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3457357)) (node (node (lf 14161191059) (lf 1116998268757737512) (lf 14161191059) (lf 14161191059)) (node (lf 117111478853765) (lf 1103489669972656136) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030076801067) (lf 972868784883023904) (lf 61030076801067) (lf 61030076801067)) (lf 11543863340)) (node (node (lf 11208532131) (lf 126450682773556) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 138001058660388) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 7969930285327948841008) (lf 1859763) (lf 1859763)) (lf 16643981352)) (node (node (lf 103915460059277) (lf 1116992771602710582) (lf 103915460059277) (lf 103915460059277)) (node (lf 1777875) (lf 7674584199774221926408) (lf 1777875) (lf 1777875)) (lf 17249018049) (lf 14228111444))) (node (node (node (lf 1122313) (lf 1008892085552283676) (lf 1122313) (lf 1122313)) (node (lf 12684992669) (lf 1035940072937799756) (lf 12684992669) (lf 12684992669)) (node (lf 59930162274341) (lf 7231862348601457147924) (lf 59930162274341) (lf 59930162274341)) (lf 3490145)) (node (node (lf 954848892909928580) (lf 116555346772008) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 57729796874309) (lf 1130488178797658132) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 1044953867785797664) (lf 1957999) (lf 1957999)) (lf 9329000506)) (node (node (lf 88255274378863047984037892) (lf 1008922871206674484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695947) (lf 1103489672657010736) (lf 1695947) (lf 1695947)) (node (lf 16712130791) (lf 972891881070067792) (lf 16712130791) (lf 16712130791)) (lf 15435874356)) (node (node (lf 12819226795) (lf 112156897542202) (lf 12819226795) (lf 12819226795)) (node (lf 15101272277) (lf 8560081958509419560968) (lf 15101272277) (lf 15101272277)) (lf 3178765) (lf 16643981418))) (node (node (node (lf 1207006484530044932) (lf 94564711235624) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 175926222913568) (lf 119855224012890) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040911015) (lf 882806691967041556) (lf 16040911015) (lf 16040911015)) (lf 3408241)) (node (node (lf 18143888236557) (lf 126452293746728) (lf 18143888236557) (lf 18143888236557)) (node (lf 15638077641) (lf 1130496975025029142) (lf 15638077641) (lf 15638077641)) (node (lf 7315529777) (lf 1044936279626416164) (lf 7315529777) (lf 7315529777)) (lf 1117019160754192486)) (node (node (lf 100067236438178) (lf 1117019159478976564) (lf 100067236438178) (lf 100067236438178)) (node (lf 8265082710607389065360) (lf 1103509465208782916) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9445854497302812360888) (lf 8560262142076933308496) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 14630469690)) (node (node (lf 105564995960976) (lf 8456536122) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610379350171) (lf 5534689831825006821388) (lf 122610379350171) (lf 122610379350171)) (lf 3195179) (lf 819740897712701468)))) (node (node (node (node (lf 1597573) (lf 85770363158556) (lf 1597573) (lf 1597573)) (node (lf 101717107957911) (lf 981890280339488832) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321435) (lf 828755799320117260) (lf 15101321435) (lf 15101321435)) (lf 3506491)) (node (node (lf 11879456909) (lf 6711361576) (lf 11879456909) (lf 11879456909)) (node (lf 1859779) (lf 666607519896076296) (lf 1859779) (lf 1859779)) (node (lf 8121032745) (lf 828759098794573850) (lf 8121032745) (lf 8121032745)) (lf 3473789)) (node (node (lf 778267) (lf 1035922480751755308) (lf 778267) (lf 778267)) (node (lf 44535388921925) (lf 138000118136864) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056437) (lf 972878685991010346) (lf 2056437) (lf 2056437)) (lf 426024)) (node (node (lf 783720904639398026) (lf 918834386253217846) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544308436063486623764) (lf 7674512142180183867400) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2007261) (lf 136352864600136))) (node (node (node (lf 2483200005) (lf 918820094346887196) (lf 2483200005) (lf 2483200005)) (node (lf 12886417590) (lf 109959619313736) (lf 12886417590) (lf 12886417590)) (node (lf 1153045214564909264) (lf 765693303332274196) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3424597)) (node (node (lf 14161240211) (lf 109957874253864) (lf 14161240211) (lf 14161240211)) (node (lf 918844288368394372) (lf 1103509461182251016) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 109412288167125515646877738) (lf 972874282441244704) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 12886040640)) (node (node (lf 11476983971) (lf 918839882200645684) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323533) (lf 1103509463061299236) (lf 130306155323533) (lf 130306155323533)) (node (lf 991349) (lf 972881985465417790) (lf 991349) (lf 991349)) (lf 116559775957036)) (node (node (lf 103915460010125) (lf 981890277923356730) (lf 103915460010125) (lf 103915460010125)) (node (lf 1777815) (lf 6494001586253917896712) (lf 1777815) (lf 1777815)) (lf 3293443) (lf 14630600794))) (node (node (node (lf 9664798852) (lf 1116978477548732444) (lf 9664798852) (lf 9664798852)) (node (lf 69823350956087) (lf 8486511196778003169364) (lf 69823350956087) (lf 69823350956087)) (node (lf 107598678076771388835266596) (lf 6494001592850987663380) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391845)) (node (node (lf 12215050386) (lf 1117012562409111592) (lf 12215050386) (lf 12215050386)) (node (lf 57729259970569) (lf 1103478675661520916) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324327) (lf 828753601907441700) (lf 69826438324327) (lf 69826438324327)) (lf 112159514984524)) (node (node (lf 11074289796) (lf 119853881704500) (lf 11074289796) (lf 11074289796)) (node (lf 16040845519) (lf 1103512762401538096) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 999917876880851032) (lf 16577781943) (lf 16577781943)) (lf 12214288438)) (node (node (lf 16040583343) (lf 116554944118842) (lf 16040583343) (lf 16040583343)) (node (lf 16711950553) (lf 972878683709308936) (lf 16711950553) (lf 16711950553)) (lf 3227925) (lf 85765799608348))) (node (node (node (lf 112711552868493) (lf 94566456066088) (lf 112711552868493) (lf 112711552868493)) (node (lf 141300197744825) (lf 123153758847072) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274597) (lf 7969903248337021779988) (lf 7047274597) (lf 7047274597)) (lf 3539313)) (node (node (lf 1279039888305635340) (lf 1008900880973856812) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 114912455598217) (lf 1130525562327777302) (lf 114912455598217) (lf 114912455598217)) (node (lf 1657385142991847472) (lf 8560226089090658467876) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 94568469331996)) (node (node (lf 1035927981531652258) (lf 136347898544180) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1008921229187940496) (lf 1103503968455868496) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1040507) (lf 868410)) (node (node (lf 3959857203) (lf 7822320312737077985344) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029609626) (lf 6493920523659648335884) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211569) (lf 981870486713958428)))) (node (node (node (node (lf 1335443) (lf 8043645193033766928412) (lf 1335443) (lf 1335443)) (node (lf 135802102669479) (lf 1008911878103760960) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690018385) (lf 909828289194442764) (lf 53332690018385) (lf 53332690018385)) (lf 3408193)) (node (node (lf 14027202705) (lf 900825483422728232) (lf 14027202705) (lf 14027202705)) (node (lf 46734412161093) (lf 137997836353544) (lf 46734412161093) (lf 46734412161093)) (node (lf 136355080093896) (lf 8560226083593100328986) (lf 136355080093896) (lf 136355080093896)) (lf 3383707)) (node (node (lf 4362346525) (lf 1008906378532012084) (lf 4362346525) (lf 4362346525)) (node (lf 59928820162629) (lf 134704670638112) (lf 59928820162629) (lf 59928820162629)) (node (lf 2056439) (lf 936849889374634032) (lf 2056439) (lf 2056439)) (lf 13422362664)) (node (node (lf 1417261) (lf 9150539923744552026166) (lf 1417261) (lf 1417261)) (node (lf 121510599237781) (lf 747672307484590088) (lf 121510599237781) (lf 121510599237781)) (lf 1810621) (lf 13691027532))) (node (node (node (lf 11074084997) (lf 9150539909450900865052) (lf 11074084997) (lf 11074084997)) (node (lf 136352328261814) (lf 954875279644983372) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181475939) (lf 936830091722489876) (lf 7181475939) (lf 7181475939)) (lf 3342681)) (node (node (lf 46732801187861) (lf 954875276826345512) (lf 46732801187861) (lf 46732801187861)) (node (lf 1646787) (lf 1130488178260787212) (lf 1646787) (lf 1646787)) (node (lf 7315742797) (lf 114361557975072) (lf 7315742797) (lf 7315742797)) (lf 981870490002604060)) (node (node (lf 15235113123) (lf 1035933474257109044) (lf 15235113123) (lf 15235113123)) (node (lf 8707800064226900869260) (lf 1103489671985922086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2040053) (lf 936856486981271620) (lf 2040053) (lf 2040053)) (lf 475188)) (node (node (lf 8707709976289488486540) (lf 1116998268757737530) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1826967) (lf 7969741112153366380552) (lf 1826967) (lf 1826967)) (lf 3482023) (lf 126458870415456))) (node (node (node (lf 13422952585) (lf 1035913684658733084) (lf 13422952585) (lf 13422952585)) (node (lf 12886466742) (lf 116556689080404) (lf 12886466742) (lf 12886466742)) (node (lf 108203214782563847118798886) (lf 7969741118750436147220) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359079)) (node (node (lf 6107389979) (lf 1117015860944044072) (lf 6107389979) (lf 6107389979)) (node (lf 57730333745161) (lf 1103496267847827476) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040706222) (lf 828755800930730020) (lf 16040706222) (lf 16040706222)) (lf 1035947770391609434)) (node (node (lf 56627600613411) (lf 1035951066443415604) (lf 56627600613411) (lf 56627600613411)) (node (lf 6510223437) (lf 138002669437008) (lf 6510223437) (lf 6510223437)) (node (lf 1693419988264583272) (lf 1071978769453793374) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 12214632502)) (node (node (lf 3288703017) (lf 1008926169741606970) (lf 3288703017) (lf 3288703017)) (node (lf 136904298930377) (lf 7674701293364533772296) (lf 136904298930377) (lf 136904298930377)) (lf 3195173) (lf 1008892084880736284))) (node (node (node (lf 112711552966797) (lf 123151745187880) (lf 112711552966797) (lf 112711552966797)) (node (lf 869299194305118384) (lf 1117015861346893920) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121032807) (lf 972859988789952534) (lf 8121032807) (lf 8121032807)) (lf 3408249)) (node (node (lf 846763051944411276) (lf 94564711350316) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 128107132035209) (lf 1130493676758532122) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007735) (lf 8191147093527231856678) (lf 1007735) (lf 1007735)) (lf 105563585773596)) (node (node (lf 26940786663433) (lf 100062269489206) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698586323) (lf 1103503968992739416) (lf 14698586323) (lf 14698586323)) (lf 2056411) (lf 116561118134336)) (node (node (lf 12282388627) (lf 918839883811356736) (lf 12282388627) (lf 12282388627)) (node (lf 14832853197) (lf 8191020978444014092300) (lf 14832853197) (lf 14832853197)) (lf 3391797) (lf 85770363109404)))) (node (node (node (node (lf 1089541) (lf 9150449837458353291292) (lf 1089541) (lf 1089541)) (node (lf 135801968320663) (lf 1035933475868033088) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457315920) (lf 7674728317161321299980) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3547567)) (node (node (lf 1812111379) (lf 1008911876090232872) (lf 1812111379) (lf 1812111379)) (node (lf 117111478853827) (lf 1130496974085505032) (lf 117111478853827) (lf 117111478853827)) (node (lf 136355080093896) (lf 972867685371379744) (lf 136355080093896) (lf 136355080093896)) (lf 3506559)) (node (node (lf 1335331) (lf 109955995090996) (lf 1335331) (lf 1335331)) (node (lf 12249124497688531386380) (lf 127551604064288) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056419) (lf 1071957878195994672) (lf 2056419) (lf 2056419)) (lf 15033172008)) (node (node (lf 26941055082509) (lf 1008906380545622070) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406036) (lf 1044909887320227848) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14093884496544902529086) (lf 14227898452))) (node (node (node (lf 13221601413) (lf 9150566931048665137180) (lf 13221601413) (lf 13221601413)) (node (lf 11585104751532957909018) (lf 112157300392012) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504007331) (lf 6125057704176870785044) (lf 15504007331) (lf 15504007331)) (lf 3473755)) (node (node (lf 85771907383428) (lf 112158642372648) (lf 85771907383428) (lf 85771907383428)) (node (lf 1892559) (lf 1103478675124649996) (lf 1892559) (lf 1892559)) (node (lf 7315693645) (lf 972881979022753824) (lf 7315693645) (lf 7315693645)) (lf 94567328940076)) (node (node (lf 55528357437477) (lf 1117002666804314164) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027448523) (lf 1103478677137915946) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 1071964475802632260) (lf 8121147495) (lf 8121147495)) (lf 14227767348)) (node (node (lf 11879702695) (lf 1008916274136809530) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 7231916385199915925512) (lf 66526963769429) (lf 66526963769429)) (lf 3211529) (lf 15435874404))) (node (node (node (lf 1663115) (lf 94561892663336) (lf 1663115) (lf 1663115)) (node (lf 35738356162593) (lf 1117009264277127252) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777063) (lf 7231916391796985692180) (lf 131407277777063) (lf 131407277777063)) (lf 3359083)) (node (node (lf 981870491076804746) (lf 136347495727144) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14564270277) (lf 1103512760522489876) (lf 14564270277) (lf 14564270277)) (node (lf 7449944145) (lf 8781442902787499622436) (lf 7449944145) (lf 7449944145)) (lf 9329000548)) (node (node (lf 1324114369164148775) (lf 7114358836) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 123709085556937) (lf 138004280049768) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956185273) (lf 7969930296323065118788) (lf 141303956185273) (lf 141303956185273)) (lf 12885426234)) (node (node (lf 106114751783085) (lf 1117015860944044090) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765696389844703002698) (lf 7969930263337716285448) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3309863) (lf 85770363011100))) (node (node (node (lf 1187979) (lf 8456142888) (lf 1187979) (lf 1187979)) (node (lf 1153027620096901296) (lf 136347495776356) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 57731273269289) (lf 8560226081394077073430) (lf 57731273269289) (lf 57731273269289)) (lf 3506553)) (node (node (lf 8117414155484147122316) (lf 9150449846254446313516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 58829979623499) (lf 138001058578458) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007715) (lf 999900283486847014) (lf 1007715) (lf 1007715)) (lf 119857237147676)) (node (node (lf 57727649128485) (lf 7822284278442500816950) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728707) (lf 1130534363252768862) (lf 1728707) (lf 1728707)) (lf 2056429) (lf 126456722931776)) (node (node (lf 11363716796102272647188) (lf 954868680830386240) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101304989) (lf 7674539165976971395084) (lf 15101304989) (lf 15101304989)) (lf 3522869) (lf 9150404801462079504412))))) (node (node (node (node (node (lf 1138821) (lf 85768618328092) (lf 1138821) (lf 1138821)) (node (lf 11437512784544503578662) (lf 981890278594658368) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 936825693675978764) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 1695919) (lf 109955995090984) (lf 1695919) (lf 1695919)) (node (lf 15235326147) (lf 136347898544234) (lf 15235326147) (lf 15235326147)) (node (lf 66527500738601) (lf 972862187813208090) (lf 66527500738601) (lf 66527500738601)) (lf 3391869)) (node (node (lf 778273) (lf 94565114347564) (lf 778273) (lf 778273)) (node (lf 927853687049044106) (lf 1103509462390210586) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 8560226090190170095654) (lf 679987) (lf 679987)) (lf 136349911810076)) (node (node (lf 58827831877675) (lf 864791192469504054) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972369429) (lf 6493920521460625080328) (lf 48933972369429) (lf 48933972369429)) (lf 2105565) (lf 116561655005256))) (node (node (node (lf 1409392645) (lf 900805695837372444) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651826838) (lf 981894678385999944) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1013431976714764496) (lf 7010456383720266088468) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490125)) (node (node (lf 10403111059) (lf 105561572507688) (lf 10403111059) (lf 10403111059)) (node (lf 117111747289221) (lf 1130514566271811592) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076604459) (lf 1044926379994693664) (lf 61030076604459) (lf 61030076604459)) (lf 1138740)) (node (node (lf 11476967587) (lf 136347495383092) (lf 11476967587) (lf 11476967587)) (node (lf 121510062301381) (lf 1103489671851704356) (lf 121510062301381) (lf 121510062301381)) (node (lf 1728691) (lf 8560226095687728234544) (lf 1728691) (lf 1728691)) (lf 1032232)) (node (node (lf 97318390243469) (lf 900825483422728250) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827033) (lf 8191093033839028895752) (lf 1827033) (lf 1827033)) (lf 17248821441) (lf 123159932829786))) (node (node (node (lf 145138219294724) (lf 9150593952646429409308) (lf 145138219294724) (lf 145138219294724)) (node (lf 1564735) (lf 981901273710936148) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 7674584206371291693076) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3514795)) (node (node (lf 116558702747780) (lf 1117009263874179112) (lf 116558702747780) (lf 116558702747780)) (node (lf 44535120437257) (lf 81372115107860) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960551) (lf 1071975465952673824) (lf 7449960551) (lf 7449960551)) (lf 136348770959418)) (node (node (lf 94569074278532) (lf 1035944469373550644) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972619) (lf 1103496269726875696) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 999913478834339920) (lf 2040055) (lf 2040055)) (lf 868404)) (node (node (lf 16040452267) (lf 1117004865827602490) (lf 16040452267) (lf 16040452267)) (node (lf 14564368585) (lf 855785093397463048) (lf 14564368585) (lf 14564368585)) (lf 3195149) (lf 1032298))) (node (node (node (lf 86321394720901) (lf 1035922479140667432) (lf 86321394720901) (lf 86321394720901)) (node (lf 106115691421881) (lf 1117012562812010586) (lf 106115691421881) (lf 106115691421881)) (node (lf 16577781927) (lf 909828289731313684) (lf 16577781927) (lf 16577781927)) (lf 3441009)) (node (node (lf 15944730714125) (lf 136347495776296) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027399305) (lf 1130500273559961622) (lf 14027399305) (lf 14027399305)) (node (lf 7047094321) (lf 1071957877390688292) (lf 7047094321) (lf 7047094321)) (lf 126453166358630)) (node (node (lf 126455515504802) (lf 126452293746740) (lf 126455515504802) (lf 126455515504802)) (node (lf 941365585509941392) (lf 1103512763743715396) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445854497302812229816) (lf 8560289163674697580624) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 15033172026)) (node (node (lf 105564995944592) (lf 126450951569466) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610245001371) (lf 666609712812425228) (lf 122610245001371) (lf 122610245001371)) (lf 3244331) (lf 85765799706652)))) (node (node (node (node (lf 1204363) (lf 7379562406379015110684) (lf 1204363) (lf 1204363)) (node (lf 105015777091751) (lf 1008911876358930496) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321423) (lf 828759097855049740) (lf 15101321423) (lf 15101321423)) (lf 3522875)) (node (node (lf 14026940557) (lf 126450682773544) (lf 14026940557) (lf 14026940557)) (node (lf 15235375299) (lf 1130484879457419272) (lf 15235375299) (lf 15235375299)) (node (lf 7047028777) (lf 936849887898239002) (lf 7047028777) (lf 7047028777)) (lf 3506557)) (node (node (lf 516119) (lf 100059450884148) (lf 516119) (lf 516119)) (node (lf 44535388921869) (lf 138001460477984) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 999900283755282474) (lf 2007267) (lf 2007267)) (lf 12214255656)) (node (node (lf 95669055742090) (lf 9150503894947532996662) (lf 95669055742090) (lf 95669055742090)) (node (lf 12544308434414017740820) (lf 8781316786604770230280) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2007229) (lf 13422805064))) (node (node (node (lf 4630814725) (lf 8043735265026314502172) (lf 4630814725) (lf 4630814725)) (node (lf 136352328261814) (lf 9150620998433449492552) (lf 136352328261814) (lf 136352328261814)) (node (lf 1153045214430691536) (lf 101165002129428) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3473749)) (node (node (lf 7748434236364146507923) (lf 1035937872303685672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 954873085387358340) (lf 1130531058946473992) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941613) (lf 104465953177632) (lf 1941613) (lf 1941613)) (lf 14228217940)) (node (node (lf 12013854883) (lf 954868679756480564) (lf 12013854883) (lf 12013854883)) (node (lf 130305886822541) (lf 1103512761596231716) (lf 130305886822541) (lf 130305886822541)) (node (lf 958565) (lf 999903583229689918) (lf 958565) (lf 958565)) (lf 11543543852)) (node (node (lf 6936768500368374268044) (lf 1008911876090232890) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1827027) (lf 828753600028393480) (lf 1827027) (lf 1827027)) (lf 3318163) (lf 136354072559706))) (node (node (node (lf 109960827576452) (lf 85770363502620) (lf 109960827576452) (lf 109960827576452)) (node (lf 69823216705591) (lf 9150593983432754987092) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304034852) (lf 7010510426915794632724) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424613)) (node (node (lf 1269787) (lf 119855223881768) (lf 1269787) (lf 1269787)) (node (lf 57730333810761) (lf 134702523645972) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040902862) (lf 7674593222366639472676) (lf 16040902862) (lf 16040902862)) (lf 1035940073810214988)) (node (node (lf 94569074278532) (lf 1117012562409111604) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712209) (lf 104465953628222) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 1044953873154637912) (lf 2023607) (lf 2023607)) (lf 105565330604086)) (node (node (lf 8781505959783715651750) (lf 1035944469373550650) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711885001) (lf 999900281473581064) (lf 16711885001) (lf 16711885001)) (lf 3440925) (lf 864776894657396764))) (node (node (node (lf 95118293049477) (lf 3892740136) (lf 95118293049477) (lf 95118293049477)) (node (lf 141300197744817) (lf 1035951066711900256) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500755045) (lf 7969930269934786052116) (lf 66527500755045) (lf 66527500755045)) (lf 3359091)) (node (node (lf 1279038238836817932) (lf 1035922479140732972) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 119310502109321) (lf 1103509462121775126) (lf 119310502109321) (lf 119310502109321)) (node (lf 1657384043480219696) (lf 8560289139485441769508) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 10469408796)) (node (node (lf 26940786663461) (lf 864791188308705334) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 1103509466014089296) (lf 1728595) (lf 1728595)) (lf 1007723) (lf 16643981370)) (node (node (lf 3557187603) (lf 8265042170506912530496) (lf 3557187603) (lf 3557187603)) (node (lf 9224362949183415074970) (lf 828743704692031500) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244337) (lf 85768618278940)))) (node (node (node (node (lf 1597587) (lf 8265006121918684200988) (lf 1597587) (lf 1597587)) (node (lf 105015642841255) (lf 105560230625344) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690018337) (lf 936849886958714892) (lf 53332690018337) (lf 53332690018337)) (lf 3440961)) (node (node (lf 936845489248239752) (lf 918839882200645672) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 55530505183301) (lf 1103472077786349576) (lf 55530505183301) (lf 55530505183301)) (node (lf 16644907238) (lf 747687700647411744) (lf 16644907238) (lf 16644907238)) (lf 3408255)) (node (node (lf 6509830173) (lf 1116992771199516724) (lf 6509830173) (lf 6509830173)) (node (lf 44535388872717) (lf 134705073340448) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 972878686393663536) (lf 2023651) (lf 2023651)) (lf 13690830888)) (node (node (lf 26941055131685) (lf 954863185017077814) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307415701) (lf 792708304429383688) (lf 119311307415701) (lf 119311307415701)) (lf 9445858999802391134396) (lf 13691240524))) (node (node (node (lf 13221568645) (lf 954848891365916700) (lf 13221568645) (lf 13221568645)) (node (lf 16644571321) (lf 1008918473428697164) (lf 16644571321) (lf 16644571321)) (node (lf 6778806339) (lf 972858889278324756) (lf 6778806339) (lf 6778806339)) (lf 3359067)) (node (node (lf 10182981046450943836164) (lf 1008918473160097832) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1695945) (lf 137998104789004) (lf 1695945) (lf 1695945)) (node (lf 893029) (lf 118759604551712) (lf 893029) (lf 893029)) (lf 9328558120)) (node (node (lf 8338730055520019054755) (lf 1116998268757737524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898132620) (lf 1103496269055787046) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007253) (lf 972885284000301124) (lf 2007253) (lf 2007253)) (lf 12885426228)) (node (node (lf 8707709974640019669132) (lf 105561572507706) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1108007568621060246) (lf 8191102041038283653128) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3547567) (lf 15033253984))) (node (node (node (lf 1155211) (lf 1116978477548781596) (lf 1155211) (lf 1155211)) (node (lf 12886466734) (lf 1035944469642133588) (lf 12886466734) (lf 12886466734)) (node (lf 15638257891) (lf 828755799856988180) (lf 15638257891) (lf 15638257891)) (lf 3408231)) (node (node (lf 120407060603027) (lf 123153758814248) (lf 120407060603027) (lf 120407060603027)) (node (lf 12101532530700077006856) (lf 1103500665894404116) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 131407076245678) (lf 828759099465662500) (lf 131407076245678) (lf 131407076245678)) (lf 119856096428122)) (node (node (lf 56628540153895) (lf 123152416636980) (lf 56628540153895) (lf 56628540153895)) (node (lf 6510223433) (lf 118759604838488) (lf 6510223433) (lf 6510223433)) (node (lf 1693419988264583256) (lf 1071984267011932264) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 12214681654)) (node (node (lf 4362477613) (lf 119855223881786) (lf 4362477613) (lf 4362477613)) (node (lf 1117015867454554312) (lf 7674728314962298044424) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3162407) (lf 85768618180636))) (node (node (node (lf 6346382602072256233604) (lf 6711312424) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1153027620231151800) (lf 126450951569508) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274569) (lf 8560027923010472411158) (lf 7047274569) (lf 7047274569)) (lf 3424633)) (node (node (lf 990878240020267148) (lf 94565114003500) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128107668906121) (lf 1130494776270176282) (lf 128107668906121) (lf 128107668906121)) (node (lf 974947) (lf 8560081975002093977638) (lf 974947) (lf 974947)) (lf 109961632350236)) (node (node (lf 57727649128487) (lf 1035927976698921014) (lf 57727649128487) (lf 57727649128487)) (node (lf 14295916739) (lf 1103509466550960216) (lf 14295916739) (lf 14295916739)) (lf 1007725) (lf 119859653066816)) (node (node (lf 100067571941522) (lf 918839884214009920) (lf 100067571941522) (lf 100067571941522)) (node (lf 14832853149) (lf 6272586616372495335436) (lf 14832853149) (lf 14832853149)) (lf 3424565) (lf 819740897981153308)))) (node (node (node (node (lf 872488965) (lf 864776898818342940) (lf 872488965) (lf 872488965)) (node (lf 7010591510958326464662) (lf 1116998268758081600) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457315872) (lf 8560226075896518934540) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408201)) (node (node (lf 10134659219) (lf 105559827677224) (lf 10134659219) (lf 10134659219)) (node (lf 117111747289283) (lf 1103478674856214536) (lf 117111747289283) (lf 117111747289283)) (node (lf 16644907208) (lf 1044925280483049504) (lf 16644907208) (lf 16644907208)) (lf 3539327)) (node (node (lf 2617548835) (lf 116553870164020) (lf 2617548835) (lf 2617548835)) (node (lf 12249124497688531337228) (lf 138004682096672) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056403) (lf 8560145030894435418160) (lf 2056403) (lf 2056403)) (lf 819240)) (node (node (lf 97318390292645) (lf 1035927976699265078) (lf 97318390292645) (lf 97318390292645)) (node (lf 9002984002601856041108) (lf 6125057697579801018376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14093884496544902398014) (lf 126458065109076))) (node (node (node (lf 11074183301) (lf 981870489130188828) (lf 11074183301) (lf 11074183301)) (node (lf 11585104749883086422042) (lf 1117004865827799116) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 126459072495778) (lf 6493992585651732906004) (lf 126459072495778) (lf 126459072495778)) (lf 3490139)) (node (node (lf 954848892909928580) (lf 981901273039798312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 126457663258818) (lf 1103496267310956556) (lf 126457663258818) (lf 126457663258818)) (node (lf 7315693613) (lf 972885277557686304) (lf 7315693613) (lf 7315693613)) (lf 9328951348)) (node (node (lf 55528894308389) (lf 109959619084340) (lf 55528894308389) (lf 55528894308389)) (node (lf 1712335) (lf 1130525563669954602) (lf 1712335) (lf 1712335)) (node (lf 8121147447) (lf 936859785516154954) (lf 8121147447) (lf 8121147447)) (lf 14630469684)) (node (node (lf 12819243183) (lf 109957874253882) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865737) (lf 7674638242969750470664) (lf 66526426865737) (lf 66526426865737)) (lf 3227913) (lf 868452))) (node (node (node (lf 1155085) (lf 954857684640038952) (lf 1155085) (lf 1155085)) (node (lf 175926223028272) (lf 1008926170010091610) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577798375) (lf 7674638249566820237332) (lf 16577798375) (lf 16577798375)) (lf 3391851)) (node (node (lf 119857170497674) (lf 8456536104) (lf 119857170497674) (lf 119857170497674)) (node (lf 15638012101) (lf 1130488178931875862) (lf 15638012101) (lf 15638012101)) (node (lf 7449944113) (lf 882806693040783396) (lf 7449944113) (lf 7449944113)) (lf 136348770959460)) (node (node (lf 100617059360931) (lf 136347495727156) (lf 100617059360931) (lf 100617059360931)) (node (lf 123709085556881) (lf 1103509464806129726) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956054201) (lf 8560226106682844512324) (lf 141303956054201) (lf 141303956054201)) (lf 13422362682)) (node (node (lf 106114751766673) (lf 123153758814266) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765696389844703002650) (lf 8560226073697495678984) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3408169) (lf 7822194192156302082076))) (node (node (node (lf 1433745) (lf 100059450884136) (lf 1433745) (lf 1433745)) (node (lf 5033730115) (lf 8456585316) (lf 5033730115) (lf 5033730115)) (node (lf 8121032805) (lf 765696601867157530) (lf 8121032805) (lf 8121032805)) (lf 3539321)) (node (node (lf 990895282651824268) (lf 864785694911365164) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1486237360156401730) (lf 1130507970409906202) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1007699) (lf 1044936279760633894) (lf 1007699) (lf 1007699)) (lf 123155772080156)) (node (node (lf 57727112224777) (lf 8265006136212335362102) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728659) (lf 1103512766159634536) (lf 1728659) (lf 1728659)) (lf 2056413) (lf 12885770304)) (node (node (lf 11363716796102272647188) (lf 8486457142587358347328) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832804045) (lf 7969687071156861091852) (lf 14832804045) (lf 14832804045)) (lf 3359031) (lf 819740902544556060))))))
set_option maxRecDepth 524288 in
private def p22765 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32457e822b15121c8c3e3876d0e8e1f1412886890cea37de246894c84a307b42b5860904a208f23d0c7a1016a1c122d6c6410b5929f60d381e292d315544aec5790cea1a2434345e18bf219ac2f040c98eda03243ab824f0f8d1a4e0e0869292af06f46fb40c98eda03243ab494d8a76155231cc0150012053206dc0590aea037c06d85810afe005400480a1028e069c07f45b18d1218e2064ce350a8607c4391856b0b622534299823d0c0e182c30786950cf218742f986030d3e07e4104813f019229f42b58dd3080e15d428a851f14c210247118a68929b38d42d88969129a15ac71c8600929b07c42a1856b041203244a68dd31c721a5a4a6c575129a145428f84070812388c4ab45b18a861c8c2b5852d0b6225742aa86751c731a24304886092bb121c4ae45b18a5a07c42d84e3583e225ac29987230ad608f430386950be625ac0fc813f14fd38b629f8555040e05dc12f4e25880e15d428a851f0f8e1eb420487b71c470f341db4dfd83b2097a6e5c6790ced2ba657f8b1f15d1364658f8afc8c571a243154b5d8a6607b40fd4b338122387a580c26b15f92be60f681f890c307c4127823c8d270d0c26a45eb8d2a1a4c6ed414b8bd605440a58e3490bb2be42538b00829707442f58e1b02a2052c599816f02ea05dc5928aa316ba37bc6c88e228bd7052c0e68dcb10ba2ccc0b78175164a2a8c01a85ea90bb145429081cd04b2052c6e58225163e15d4436885d10c213541a680d508162c126e5c1cd08ca1342588c34d09a92b8e01985ea9593022c716414b829607445714ab7839a1352559c0a11bd1240e4818ab71566038c55a4ab781d20394562490395922bcc0738ab691ef14cc47b45eb809a020426a414b8296073457885810afe15d4572825904ae080c108825b1c6201646f480db002a002405080ff028e382458585eb1bf9052e0a589031bd2028400480590aea036c2c0857f1c1203fa575cb1102062baa481c903001237ec71849039c6208446fc804c91ef07b46e5414b8aea3894481886911ee05d458580d5152637a400a8009029538960a88e251c6237a400a8009028e2c2c71c4e319c622b7c0808ae09c4b05445788ae5094e2c7c712810d02020ed458c4e258aea3892572cb0d0202040c57c8b1f15c938e6264886c9c6f00c46f645db8ce2176a71ac86d099221a2585c16f02ea2a622dfc6710b7d2b8e70d8ae3163e2bdc0808b0a95c7386c57181031615372e0fc8dcb047938ce34a86069c63040c0848af28b8f1a0c2e34d7d8a1215e46be866e9bd737ac2cf4e2f8a5a37ac6ed45b98b721a4c2fb4e2d80ae00c403b4e2b89922152714c5810afe00c401980fc921b132448641238246056a713c1c503252c7e02c8b1e9c4b36c45804d91806a3642711c4e116a9388634185ec9c3f00cc02645f180ba0cf404445af8b5e17c270ece1d160a044456f4e1d821204345764e1b839216042bd825704b2083c13e4e1784d6083c12a4e058406096c70b45eb8bd6076a2ebce050bad38660e482249c2f076c2f581589c2b1a042eb4e13836a06e402d81c5024e064a6f7c5810af637ba708c5751c1f016406d4e0d84b206fc13e4e0b84d6095a704c08b0099381e04f80cc9c0b1a042dd4af180b62bc2701c6970cbf1a2432f4dfb8422033258fc5751bf52bc60e2818e82a32bc458f41498292002c0a84e0185de014a578c5750202040c5848af11bff01646fd4dfd824605626fdc0a701bd37e603f82589bef04940b24df5839237ce09281669be31a6c334c4eb0b6b16d43344def80fe024413e8256809f00dc0274ded811601426f5c6930b721a1634285789bd315d46f3c05901bd35de29d8d769bcb0afc1a483b68c0b14dc15083ff073516de2db86048b6308f430386090b7216c42f986730c0207e42aa8173040d372e6e586069bc714dc1e48566825f04bc09885289b77090c6dd4de18a6a0f4c24985629bbf01ac19d4ddd81a603aa6edc53b0bed376633a85f58d1217d26e7c5790842373c3434dd78a9214d42d2822b0acd37566ce801a9ba7150c2cf4dd184c2082430985ff8d2a17fa6e7c6890c8517de2b6859e8b6717dc13085b30c2d37363498dcb8d2a17ca6e4c1fb1b3f15e46cf85f69b8f14b42ab462d8cf218b26e2c03f0295370e31f86470c1918de34a86369b83173c6dfc6790bed36f600a8017087d36ee201806b01f536e61218596831b07140c6436d8ada166c27486930d2a198a1b1c36301020db26dbc091009936d605180bc9b670a246c34db180ba0d1414483089b5f027c05e49c7938a11fc4e34dad817a00540a645eb8bae1a042f54dab8a8e15a26d4c2410b2d369e15f845f88ae117c2944da5810a006a6d1c4b70a5e113c6d0c5790c9e367e33c868a9b3b04a409585289b37152c1a282be9b33151c2b14d978a2e148c1db4d958a8a15a26c9c3fb0675364617a80509b1f0d041b54d8d893e12642a285670af614a26c5c09100a136260e084d69b0f01741a283049b0b0d042094d83867e0b6c176c281057d013e04982ed009d36062bc825f0d0e1a2430a4d7f880609142cb4d7d8d2a1a126bdc52d0aaa11246bcc6750c9b1a2432643618ae20bf41f1435b86b60d840444d778aaa16746bac6731ae71a543494d7186ee0de400d416d825a070c0b64d6f89720c6a2a9c52d0aa535b61a983571475) (q (ReplayFast.packedGroup 6 0xf8e2b883e287bf15c41ef423f8ae608fa11ec573047915662968558871714c41c5459d8ada16722d0c56d0b41113e297844e888f14bc22344498a5e11221a5c5350695193e33c86588c0719e430146478cf2193a311c6890d0d173633885cc8c3b1a04311461b8c3a186a307c61d0c1d17f630e85fc8bc718742f145d38c3a174a322c6470c8918fe323863e8c63191c31846278c8e189a310c6470c41174632385d08cbb19ac330465b8cd6196a312c66b0c49194633586508a131a5428446558d2a197231ac6950ca918463088634800b1a0c00245d58d0617522bcc6910af11a2e34785788d0f1a1c2bc466f8d1a15e22d5c68b0af114263378508800b16ac0024aab8a662be2553c5451bc12a862a38de2831b016c0c64a9d8a6a365254cc03f1b690c1602e830480f7015c03d430780ba0c1a0c9c05b0325063e02d818e8ac714d42b1439d8a6e0e721f5c57507d50fb62ba83ec87df15d41f743e98aea0fa203cc05700f101de02b8076874714dc1d1439f8a6e0e7a1cdc53707350e8629b83a08acb14d42b245698a6a15a22b3c5350acd036602c80d881bb016406e40df85f6037a06dc05b01b52a5601a8d8a952703245554a9181922a9a547c0c915412a260648a9c9207032454c485d81922a5241dc0c915211ad60648a8e8d27032454945e581922aba26acd9d029d03de2d4859681eb03dc2ca80f4869b13040d8434b879e366213dc25d03b509d671085e483ff104c1bd83ee82a309ec2c4827481bf2b7c290851501be2c7c54440df95be06fc12c8b0f0122217458785150a422c24112810d02a20ed40ff85810afe03ec04885751c3e240c06f883a82a314542908b09044a0ed42c0857f01f62c3c048857b0afa05445798b05069a2ad43498337160610ac20c830f15ce20a20a8cadf161e06fc0a885810afe03ec048857506960f6c57386b48697021426a8ae882a32b7c5878091037e02240808b0d094e0d2c0a84b0f95462c2656f81bf1c1517760ce802900c116b600285ad0bb92bf60db8afb811a079257bc0151bd12ba65748b3e95db005c1584aa381922a8a575c0351b6d2ba62538b7c95cf387c4814ae585ce014242ec05b037621740c94ae1812a2c2242ec00b00990d3642e81fe821b00c470440df87b62d62064cadf01be072412c821b019204347188ae1068e3892086c0df1c362b7a064cadf01be072412c820f04ae16042bd827d021a2b7c06f81c904b2086c3208e2501922b841a68150821b2b7c06f81c904b2086c3208e1d15d22b9a06fc5751b622b7c2ba8af700b2037c00a8e2715ee2c7c5768151019304340648ae5094e2baa576cadf039a2c44570cb1f15c2040c0888b1895c32b840838aec95ef2bf456f810d15ee2bec0ba8b0f00b62bc40e28193032a095c12c811d1c092c3e56f8ab715cd2a262f48a8904d6089257ecadf021a148428a81bf04ae09641358d9104492ba61a68afc95bf043456f8ae902062c3a56fcadf163e38a256fc10d1c460ed40878ade9c53043c0828ae09c4704347114e258b0215fc2ba8e2495cf04345734e2580b2384406f80a10112023407f4e23821e044c5768b1f160919b6336861d0c36099255bc34b156d385e1a58afc9bef016c0dd8088964b02340444b0986820222086c10d019e0ed47184b01811a2c02184c05d06112c060de808895ff020404381e295fb072c26a41a183760682086c10d02022c6257ac01f00c9179e04081e48b7f16fc2f3414b832e052a573c0c910bb21745844ae3849621fa562c5bf0bdd2a260df82588323049c0c84a7d810e0daa4a6c127036919de04f8dfa8343015c0d0818e834700ec0d18127028d190602d8e228c131e84132419180b6067c0c846078b7e17222b5c52d129914366f480a101fd0946125825e81b706ec0c940c98192094406d822b0ad61f1c3b687470f8a07b42868111021e376c11e859f8d2e155e34486088a1b094406d81ff0e8e1db458f87230b0215ac2bd850d15ce09e40bd824711ed14360ff8b1f15c209ac0828ae881b709440ff85810af609f406d85210a2a07fc58f80c9044606fc11287231bd200540b3850d048e15ac2bd87c70eda1d1c0f6823d0c0e1a5433985570f8a11842b245578a6625340bf8b2484a31c8c714877f04a2097c0bd8e170e8d09462ba87ad0eda1f1c0ff8b1f0afe15ac2bd86150c2e186c34486790c3a182433b869f047a13cc27d859f080e389420487c50f6e155c1dc8428842700fc0a641ff81921c8c2c0857b03fe2bec1098a9302ea2bf457b820f15fe09e4714421383fe2bec1288ac50066013403f809315c62c0c2708b0883ff09445628b3315261904580864104a22a2406487230a4214540ff822304561f1c3b687c50e8e07b40fd85fd0c3a19fc6fb41ff8c82084c0de876d0f8e094454480c90e46148428a822115ee08ac0b881790f8a1d1c4a681ed1bb207fa109c251158a027c39185810afe084c57b817115ea00fc05e80fb011a29f2109c0c904262bf2320ce390bd306fc12b45cb8bd219042e547a19b96185a128c7470f42094470bc56b0f8e1db43bf824b11ed1e8612887230e8e2bf411b87a1152605ec0b88afb15ee385c71ccaff1c531f1c3b6824b0efd1e86058857f0a1a147c71487a1073a0e841e98e35806e014a714c5810afe03f47148e089c4704b40e1819284a3) (ReplayFast.packedGroup 6 0x2c05e4e0581e6031a180c3f506023812780c3cb06b6109277fc24501f6386c77ec0a11bcd3bee337865d09513be63a187011def02d43ce4ef58cea19342234ef386e6153c2944da98b4e36a2778c03300a53bbe28281fc9ddb10d42234eb989f213ec75c4ee186f618f41f441e7896210240f3850309f212a4701859a83cf102425881e71dc13bae25b813f03fa17e42fd86510c621124281838c9dd314ec2a94ee7896e0eec24082991cd53b9633284ee9dc719bc312831e9dc310241ee46598c4e196276fc245098201d40da4aed80122bb26cfc24d04c11b962998d9e8ccf191c33346bb8dca11e435d4edd8b4a0d2a36fc6bb09061b7a76dc5451db316942b24421880e1082238c471088d30360ce8c0c9afb10cc2978d7c9daf0f3c7544ed586ae3aca769ce97083d3b461e68ea89d9f0d742174ecd9ae61672765c403066d2fbe6178c2501ca2fba764c6751d8f17d45ae4ec583f617f433f8dc698ff015c003805b002231fa761c6510bf11ac623f86b09d8307ac0fd4ebb8486015c02c8eba9cd30fe47344ebf8a5a093c3444d9f9b3e2aaa75bc6750bea2aaa35bc6b70276050435c46b79d6e1ada616c52d1d7d300621a844897ef016c5fb8c0101ca039c6164c0197ee015c02d8beb01c6300275fc95d1d7b12342aa4ebb87fa03ea725c52d077a1a2c2d586311c951aa635482431b313ade09e86be97e3120c22446b386e20e32357c05d00b20fcc75b46a98d661aa2353c6a10d4e02d435746b38d421aac0078007017a020c12c86b3049e2fc275cc38d03f618ce2fe86329b33015c007800700b2366407a4eb786ea0fba75ac1e5035d3ace33785b509d131fe0a681b68cd319a43374c238cde19442234bf780ae016c02c8bf718fe03a46114e45800e00440a64c839c8a12aa602c5730c452fee25b84b10db92fc602b805917f62fc461880e718092fee5fd8c828b6f16dc33f4eb183da3722757c05d00b23ab61bd83ee95eb007c024860715e91a5629f81f103f61a541044eab8b22164c07d4ea98a8e159a5fec0e901c62ff2753c5b50cdd394672885aa9d4b39cc1c54c278b2a09f25fdcc2701d22fea5f8c0e301ca2fc2604c0e7181137ce0e1812d02cd22d60de8df29157230c45a8297115504d61a48da6826704cc09a85289aef0a046bb4ea38a821672325c4b70c9517ae2f586729d430dc41ef4d7988fe113c6bc8554889b10d42264e9f83ae360274ec4eb0c2316d433d45c38c22170a74dc5a30a8e0f34116856685ff0f6c17f4e99807e030a030c60700c13a5e322868a9d2b016c0e280889d2700142de4e918c2a0982747c043029909d621d854d0a5106260ed82750311062e0908197031539e6043808102ce1a7600580508c7b0d1473c41e78c7e1a7431e865d099212a427b859a835706ac046807a83c3079c03f81e08c2f36fc30b4e8d880601d407f4e8b9d1221ec241895e9d13123423f88769d0f09f4570cae1085d192e21984488c6b115431a864a9d0b191434e4e838b4a165a740c3f90735031e05080d88183031c00480c09cff13242ce4e7d896e1a1273dc375073539e614482be856712642b142a9855200341594e778cde16d42774e75811e01ea739c6310d1539c62d18e6f881a10a2736c3f306ea0e72735c62b0c9a111c281838a9cd30dcc1e2839c9ccf0dd41d04e658a9e088a731c373073d39860f5824d0411397e337865d095939761b9839c9cb7182c72ccdbf16b9395e321841c9cab13742cd4e5388120f82728c62d0719393e29d8dc69c9b071412b4e4b9b960e3427c8dc69c930dd41f44e4786f60faa722c65d0cdd390e34281ed1c6608fa720c95d0aa538fe312863c9c7b07b411f4e3b92ba371a71cc11b01d938c66e58dc69c5f10d42564e29838a09626ddc4031b76090c0448e2780ae03ea712c5930b2a0cc2711c3f507dd388601e80789c370ff407f4e09806201e2702c41106f60fa26f5c0a701b110b62608338884f10b42c384269bc70dec1f8840d07d100ae015831700c902b606c8e0f015a0fa26f0c1e3010e0d9a6e9c2f300a936de011804a9b5b10fc294428d851a0a2e14585289b5706fc1358d909b370cfc15f4d998186100407d4d9586e60e6a55ac1ab1569364604a81e49aef0b7c15f4d6f802a02f2138c2710b2d0d96043836496fb0ffc2cb4ae1837e2b825acc3c706e618122e6c285055d17262e685c88b97007c2e5423b83da08ea59fc2f100a52c661ff839c9623024c02648f7808223da587c397055d2c3600c814c961336740a64b05867e0d92581c26d046d2be6136859695e738cc34242ab85020aaa574c01905592b9e0e684d6956b0cb403d41b38c3615e20d7c1b30b2606ba557c4b70c4523de1cb886185020aba2e5c0610b96062a2dfc5bf00950a1e2bc861b04c10a1614382850a511a562ff85f28c4f189c34542278a9e088210fc21f0a36089a348c56d1bd51a3e6cd83b68d1b15b471746898ada35da343c5351b311a0e29a8daa8d0300fc6d646798ae623da338c57310c119ae2b68dd28cc300fc06344ad8ade12b2255c56f095512a62b784a887c315c41f043dd8ae20f72225c52f08951136297844c8cb30d546b741fd8a6607f20fdc53303f508062998200872314c41c8438f8a620e3a1c6c531071907e629981f88aab14b42aa459b8ada166a11dc5730475))) (q (ReplayFast.packedGroup 6 0x15bc31144558cf6196c22a5023899213a2532c56f14c9408628081f8a03f0ef41df87889dab132476a4f4d8a863d324f6c9ed13f5074e0e9825e93db0f044f64d6b8f721e341dd87a2998b359466284191ad540760278336934714ec29f853d1345406e1aa84e8a03314b47b24dc98a6637227d6cfad0671405e19c808f06d50d86342863706c1405614183069d8b14ec76241e785fa079a809c48b0ab1404609d81f89d3b3a742b5500f88023fee1b98ffaa01b02d47b84a658ada15c45324fbd8a7e3ef27f2c5711fc9402e31190098c2a0992802c14108fe14ec80250078506361a483c4bb096e241a7becf7d09ea140476250058ad63b266bd86750a0a3b22801c4fb1e4540062048690883f046c20f4fff877239b22e7c5330b9e174c6df85790a0207ea72fc1851cbd3ff60a0813f10c53fee1e4839a9ff3153421e85289efb14b47be4ff78a5a38ea67cccf902ea2f2a7fac485112939062968e409b2b0ee46ca4ff3890e1f727f8c3f306ea0e6c73682831fdf01041564f7d9f7a16ac27d8f7c90ab3ef429e8854889b0a44058844c9fdb04ec468444d9fc211326cfc11b1b3d3fae1f983751fd3010c01f83a09c0714cc31144398872380c7f34ddf8806377a6d0cda11dd9392e05a8e4a9fcf13342a0859a9fcb0dc47524fe3827e21b27f0cec304013f7e2b6853b1f793f762a682249d4b14c47524fdb840207ec28384fb071e110c2aa4fd982361d027e0c53d1f813f5e1de8fbc9fab07ac0fc4f439e8615e221cc439099a12a27e9ce0309513f461de8fcf816a3e6a7e6c11b050d3f2e12682869f933b0c0fe4fc7877a3e6e75c8f9a9f8b023c03c4fc3819e391a7e0c46f0aa913fe2fd85fd0c6215e427f838e9f7f12f477a4f699ed20e3a7dec5331c7539ce7398390868b0a241a283069f7715bc21a84b31f7336842244efb8ade10d42598efa9f6f152c2944fb5867a0daa7d9cb5d03f607ac4ba4fb182361eca7d7c0b900353eb6184833d06753eae27c85f68e0b046c3824e318c1614ec7184fa98482098a4afc52d0a5e257a7cbc4b71f2d3e9e00b800d01853e9629a85a30b2d3e8e1be801a8c1318246e34e2f896638ba7d0c543049a16727cfc0b1019e03f27cec5731d6314cc7584dd996ba37642b54f7f9efe1a62053c0a701b93e6e6e38f6b8cea17d43158f6a9f33141c1c64f2f9e5e15627bcc56d1ef13e5e23f8f64978b188c2d586751b7e2f142aa4f95886611b425b8c229f2739cc1c74f918cbe19942744f1f8a823c7a325c64b09d605bc22a4a578996295a7c7cdbf04013e3605a87089f170dfc2944f89816a1bd2057c0cb06fe02ba7c3c00d02993a0e0ef81b884c714d474141b38366098a7c2c4c714b13e0e21184e504c917ae2f58dc69edf12c47b74f8180860cea151c2a306753dfe6e5856a9efb36fc0fd4f7b8a5a14c44a44ea389963a8a7bcc6230cea15aa7bbc0b50dfd3dd612586789dd315b431186751dd130b625b856d0a7630b27b9c1d91ced397e2978e5e9ee3046c0754f6f86ae39da7b6cb5d13692dd658d8b7b08322dba58bcb75082a106c58b4e5f8ade12cc72f4f6b871a3da628381fa9c8715cc7214e5f886a397a7b3c56d0a7638ea7b2c95d0ab12dd658a841916e925ae2b6856f12d53d8e1de87489ec3046c6aa4f2588da3c9277fc3fd1dfd18d623686349deb11bc77a44538a82114a5f8c4b717e10196014806483cf13240f34ef38a6e3bca344c52d0d113cce2018f32889b12cc226464b88da192a335c24d0cd52ad60478ab49da3168c7684f5f878e36521e8c5910b0a0f427aec35508390f461e8842497e304fc5f84f5b837a05aa7acc2af1e6e0ab27abc12502d13d5601f80c49a23350c6ab84a71a21302625884b9096e28f25ffcbff1812321a517c4811ea911de2408477091629e2457ca2f08ea12344574a2f916211e45174a2b9eaa28ac24688ac9eab123c24588dc91530a6c14c88a89bdb00c417a8dec9c13022c7044f5386ea0faa7a8c529050a3d3e21e801a9e770d1c79d44d1814e37ea267c4cf010e13427a6c4cb0b3a1a64301864f040e141422a46358866192c26586349e9712f42234ef58a7a10cc77a85549e93100c07f4f4787fe0e821c5c37107153a5e0588e689aab3a5c2114bff81d2038c5ff4d4184ca108c32286189a1f35546a084a71a1d3d1625b8578816f0fd419b4027804e02da139c3ff06e60e82032c19d00c909c6139827082b3047c0ac44538996114a7a1c5fd04013d062aa8dd903f53cfe2d384289e7b3b0c2274a918bd615aa2f6c5d50bd92a261b98e808297052c54440df81be2a425e2c4fb03f52ee65e28bb89e770f9c2094f398bea080279bc3ff1cb902de07480b69e6b14ec2cd4f33898201d419d4f318496376a797c6751d9317d40fc45c99d92156205bc0630b9202da796c4b71da53b662a4822b1db13cae2a385649e530e2c25b8e729e4f07641324f258c963c8e76181f89e4316947544f1f8996166a78ec24d0cd63c6e12f861b0d3d2f160b78bc49d1b09147464f198bea07ea625cc3f189606045c14f1787ee165a78ac63316b93c4e667817917493b9e0ba817119ad395e0b88bde9ba33b9c72b410b8212042c6e84f118156028c07c4f0f823e056a786c0c3017a3c2e200839a9c0300dc7004f099b4a0afa783c37d051e14a2782c0a31e07) (q (ReplayFast.packedGroup 6 0x43e620083a0a1ef163c2c680f8a09303a45fc4983943a26cc1278982838f071c0c9459b881235cc31b90490b3543d6298862297e72fcc61580e5186d2fe660180e317f123760738c808c2343dc87a88dd08da238a277c61109dd43de246847f08ea236287ac48308f229e2023c023008d08560b58167042a04ba879c0130559084e6ce8212a1e3090c07d50ef87b20372562cac503b543b684680bc808f05ec0235015867a4052875c3b91fed43a606c90e580124392873c1f10479062609081970311439600b82aca12b006400b90949ba7024c6e950e3806a053278dc09305ea0dac71b8363067a0ce20e1c12d03860592019c03301852b9604a8ae49d473a8c0ec8f1a9b131e0c3dd811b0e1107060e085e71b11409e1419026a007072c0b54ec99d9213dc8014ec99d9215520a7c043029d43562d190d4a08b151c822428f8a460fac1f7828f204d3afe26584751d7d401625d90048ccf0d4c14b84e90cce3d2a6b8cd710735196e32d869a9ef314b47bc44ab886a194432e84ab08913e467c884a89cab190c34b8e5508390f562d183d50ac5370e6e183dea1c304bc0b44305811e0cf41918079001a0c1286ed0dd0c293d4e1f98f528cb312e432c4ec583da3b126e6cdcd16b9437e12490d8a1bb155c86c50db816a3b0286cc1ed0479081e0f882068c2318442aa4e938a4a145c112464f9d26012a255c4ab027206140d8464b886612dc34b86990d36193432785b50c95429e23290a68b5b047c2d681588c6b150431a50d58a8e4352216c075085941ae1fd906a895712cc2554eed89663bb2860c3f121813cb62b690bc9cf70fcc73d495f8a66257a716c52d1c590cd62978f2c821704040854333866a164419950d7804a0122739c5311ce507760ef81dd011143561e68562a1a700cc02850d183b23602867c0b516b937066e08b5ca07f40fc30b4e8380d23a0a713c0591c4d433602b805d067137960658de4a197032c1124e3b99ea38ea864c5271cc91b0611c83db0d81431e29285170445386e1218e1aa18b101c214474d84961d321bcc37506f2379a861c0ff01f6028474c4da59b4a2882145c54f051543062068e469ecb12447b250bf83da42e285ec5730ade27a285dc4fb0bed3e2e2a58f8a83a7092c0e94cd58b1203fa606cd0b181a3352857c05d215d42e6125823ca16f2a3c56f814b120542d611b8220a167092448c50b18a1a165a1f6c1ff07d9143628680faa15f0a0c00d49b9937226f41df89ca93730ef44dc4ee98a5a3ba2856c1c50325052e578814a8b6716cc0fc50ab979a345c0ba8cfa9ef714cc7bd50a98392059a848c349057d422e2a18e609b4b27ac12489a48c2f092c13041d383a6185c55540d787ee035a6a6cd2d1a9a16646a840d78706035c6d28ee7a04e0fba6d2c3f721160fac18380d71b492b8e2a68cf50a51261684889849107220c4498249114d22068548ae311012eee5dd8ba31dce33324dcc3c11371427603f8256a13742746a34e3b8a9e3e2a4d1c52d134638ea67ac1f319e92eee84d8bba99eb07d400d4bc3978633d40c08bb6978705dc0bc8bc2a15309341278884a14f072c0b350a58f0e0ef43c44d758a7635d2851c237154526164da824f1309428667d8ce302e22f3284fc0d707dd42766a585991a55426e0bd816f175d346e5e88d1b02ea33fa84cc54f06fe07d42945097880235c400d80b907393b2e0f68f2e9c8701d476549f38a66390a4f7c3bd12e127b64f689f314060eec50949ed93da0efc1de89ee99e709243b84bbb99e63b9c5dd509583ee0a12849c041018525f64d5824f12f94246126824b12f1423e50584091425423605180a50a5141f683e8cf302f22eea216c4030859422e1fb83e8a11307b40f58972a10f3adc2b55085814203ea841c24b1d4541fe1a9907ea10301a407d507f897239da83ec17703022eba83dc1d90cd13dfe7bf8f34a0f30a646d050778a9611a279ecf3d03f112b60c282fb095941d611b8224927b120449e5073880e19aa838c56d0ade296a837c24d04bd3b3e1e58ecea0db0ff4217506b8b460f547674fbb88da131c7dd435986be0d64044506988020e72833c1eb1f7a41961dc90530739418e0f48dc886c315bc1b05003a00611227a7c54b0a5210ee21d8f4ea0c30a7c1d0505f8a0e0f7a1d1c0b1074541762978f968bd714ec2f543a385220e8a82dc3c71cb9135602184d4a0b313242418fba8c3b18dc75045c58c3a17127ddc4bf0a5e188c3428fbb0cca195427581970955415e319838ea06340c42f94ecd81624132331cecd0cc541560388f48a0a702c46e44fe382823f8a828c0cf01f13bae2418eea9ba30eec6e8504f9d862fc2826c3c91cb9412e249834a9fc73f8c478504989f20f7a823c3551aa911361e48ffb089a39727ccc5ab1b9218b47cc5045879e15a2483c4b1120d19b60ec83570cd912ae21a84aaa087132426389669b4315bc6d04f23827a1c32600cf23180119b633684eea083199c2774a618ae215bc5304dd186ae374281fc61703f540b68168ea0a07b0a447fd503b827e07ac7925039845a3b5a81bc52f1f7540d61db8349082540ce07c80fb0072030a6bacdc71aea16727b3c52d1ecd3a762648e9ca06318dc1ef502f802a030a816c63b0c5a0e2a07ec03d01f940ae0eb81d5113940a631186970b41409e1a38306a04b) (ReplayFast.packedGroup 6 0x33bc20c8cec973b395c5ce8171194e10646844b9d973a10645f14e579cae341a7a5c29b1e950a9e1538f469af713f46bd51118b0e0cea827c53b09f613dc531895103f3233c09f904f03f1112e761844aa21f12dc581510d802e003405e4d9386ba364a885c5a7048609da871c4c106cd363e04a8d8ea14b04fc46b4e438982390a3a6c74d19e60934127875c99ab090c13c4bf58b0e33525f2cbe5076a2fd283ec025058e012a6d4c1251d1d2f9e1b38be706d613046d449578386255c0db503f898e23a273cc12f02cd30860288e791841396e09290e297eb396c5fa501f85ea3a7a59fc037167d2f9e1b383fb06d52f965f2810317cd4056184830707ea0faa233c46308ce14a27dbc40d1bcd3c260ba804a9d3f024c02a4e658266064a72dc10717cd175e17584611cf20afa0aec5d702b938ee19090149b4b396c86c4d6b9ad6429480f8bef87821e6a001c00317dd35fe464824b1111346e4fe824b139926864d08a1b049227924c0c9831302093c4d84983849a092c4ba497793060934125897699ff0ebc1d9812e99e71d3467987828e9b1d343ad4ce5930a36924f7c98519ca092c492824d13dd33964be83bd12ff25fc12789ae95732ca45938317157133361de8931077a02d440b4a039406207405a893699972ee43d24c3999ea3992396c54f076d1bb639686ed016a1ca2619c403066130c621583d69843003415f40c5808203125ffc13f0dd52b3e29a8237159d2fde3868719016a1baa5f9c31f16ed2fb611b8e6486470c8c1a24bc38a6a08bc5ad4baf807a38ea5d1cba319ca33fc0b88bd097472ebc0bc817317452ebe666817f175d1d3e83e8d1a87cb0f94707474d8e9a1d3a5dccf8d0e952eb664b817917252e3e0bf817317292496125824d12e51b6638e871302361baa1f6c41307da0222366c0ab01b11b0649286cd0db21b0449286cd0db22e8236fc09321a51b4e4cb89d304922812367c5470792158a366c92502fa05fc0b98bac8d8305dc5cf46bb81220152358c00b00320aba353c24b17711a9608d8ddc8d470dcc7db46a186aa108a343c0b51b9116665ff8bf2817f1ac405f44d78a5a402a05fc0bf0dbd0fb62ba808500ba01641f640bf97da004c0078007002211ac3438f09079e0d2c2bd86cf017e2d6436640bf810611ac00380130022003c3438f09010a0f3c1a585a50af61b3c5f686af04ae01f402e84d700b2161c0ff9045017e1a9c35086c11b1208b435181670d7601343698bc3171e16645c546878d4a001c235805700b203d400786af0d0e0f2406146af8b0e162471346a58a8a2fb423586a50d5e0f241b98563206a161c46e46a59afe01f404181e50d491b0602e8059186230e461086c118651a96003800f017e1a9c3508011029a1a92369c17903023132352c05700b606bc3528ccb0da51a865fb86a09aff11ac76c86a89997066c0cc8c3e97db11ac86a86de97d714bc77d4be9898235fa373c4bb1d3d1b6e0f6903e8db305e40c0817f19951b562b9811b20151aee041807d08d6079476c86ba8da7015c02d8beb17d2065c5f646cf810a017402c854707aa158c2c383ec8d9b1b3c369846d0d991b4e23686e10db21b740f386d28d9f1b6c37186e70daa079c36751098c7a366c19b51078032005c0fb4e23802e0e0406c8e229607121c5815105836e023403c46678902199a86ec24b21ba185a881c29b1dd92db61638b6c8e671ccc378c751016a1bc2880c84f027e1f72476c87512a604f44764ffd896e076423d4b0d80862c341574fed9ffa3fb448250f7827e1f6a6bcc4b71af13b3e28281f89d9314d424b4e3f85ca127a616c535093d0c7e6b8831f0a6a1d2429b87a307121f04392813f070f12dc22786530bfa40846d1431f863e1d2c3868c2d0e850c7e6b88537220a0c7c38c813f096e3b2218fc3bf220a35c4295831f22021e3a18fc3bd220a35c418f8e3f0f750c7e05a91051ae20c7c375870919a61bca18fc3b91ae20e24881840d080e0e1c88280b1220e1ec42c6858f0b063b3c21780ff21ee1e5c1a7805f019e12dc18f51079ae2441471fc52b22010c7e18f8e3f07bd44166b883b9016216342c785371df21e741c48387077e0ef43c587b30f8615ac33a85b12206101c20687a920a20f7a881c58d0b06421c21251018a7615b425b8968a1ff0c8c047833d06cd2ea625f8ba896db2d940218e3a96270ee458b8b13082e106c5b64e2186563882843c2db05ca2d92824c4b7208310cc6114da189663682780c03710c138ee29b88609b5f103c7804d818e9205043e04d719ae2360423f871e9b0335c429a87249ae3120c29a848d0f81348e29a86108a9b15341144cf78572127a669c13f210d2ee62b98d80895707442554ba982823b22574c00b15d10a4e1498e5c960704fc7644963858e348a2dbce3b003511ee820844e840f093c29f847b040e16dc2b5420782ae081a492c92517722ea2492c92502ea05c466d492599a605ec67b48ef8b0215f40d890b68abf157c581418791de24940c389628bdb0484011819702f6076c2f68142808f011c0bd8ac497f310046b8476d8472129c3b648dd86e639741cd80411b5d10de73483f9078a0a4e020839a828b14c4299873c8007412446e8bf88003067400180010bb2171c2ea8065028a12dc21b8293184543f619180391ce943ee05080a507d5)))) (q (q (ReplayFast.packedGroup 6 0x37c46d0824b0586221a226c5331e5a228422688588d1f0dec347485991be29b453f8a2d0f9707645cb444d889a2164406910103da3002226cf2d0f9622cc53988d714a204fc22648b38a66046c6e78df106ae22ca450c8a71be2286a40dc9b313fe433c40d47cb8a6602d43458dc90c62141c0f6838d13820eec4ef44ab816a3ac221cc5310a6621ca19ac54706f616542c483cf20960d2c21288e505f60cd42038c7b1c8d0cd6796834b08d6412c5ac88a10f9627a4255843911c2236c46288d3066a1f6221cc4c908722fac46c48e58602448a255c8e9095623924f4c5331e5a076453789e9193e37c44f24c9f83b207b464f884f2202300264fc5330daa37c453649e990b229cc36a89e894df19a426584c914de279c36a88508f973cb43a387cb10ee25840ec8e868f9714bc7f381d910f21f2c439887510fa0cd664f811b06693f9e74389290fea1b544ad4e8789922f8c275824b0cca43d448f48a1869611ac82588a1127221c449a8e87126522865ac8f2d069611ac82585330d0a15e46b985fd114237c477c8b5d1361228645088a71fce228a895c1af1be61b02894c4b71171449e1258ea2a24b12dc3e051238b2a164c6bb82e5066144862ca85931c6e38d488fcdd30675280624c8564899b27fc2668a00a23b07641ab90649c6338c485f495392a61fbc08d89329fa3163c2c084670451346e68d8a549c9f294408d88368bab17547274dc19b820d0a7e1cf890ee93d1e40689d31fa227aa6f1cf9b195f1bcc05a87628d1f1a3c1f444258606378c206842506ba1a3a63dcdeb076d30462038fc2864b119c112409b848208da013c38506f63cdc7a389a1064a09543a68c63195e31ec608809b004d446e25b84b10f7d3fc631382df1fe11a3e1bd8e471bd61a3a6e6cdcd1e613dd609c8f74a233038c30b45eb849617aa88bc92112623cc44ad5115903202d44fe49a1875237ac72349819302268287dc595048a43ec77d49e3924627344ec88071fa2278a889c10921cd388e06c83ee815702ac06e465b88da196a18ec40106391a8e29b86a286070c0c7114cd3890e334a06bc01501ad3a0e1218e82a217025401447a18b4e1e82830c3ff20c12c0602b8b00a0b304ac0a7401f803e012a724c3f31c91412617986de886f0dcc21b4b259bd202842c08e110afe016456f80ff037e2c92710c08f1c413f2e2b68fca980312cc6004ff98ada416227fc53109fd035e00480d68a1b16042864fbb83e63fe26eac03f1ba93bee05e80c1008239ea10ec017019a086410e828c84df00f41418325055909a6134826f0b2d22f605d80b9087512ae46f852f098e12c42b7846b20923eec6d08efb0c463acc337886d05f60c34332834f117a13ac2608e250955412629782912091441e0e4816a8e0b1c143bf50798a5a19bc31186510cea155427b84fb088e372414880b1073d06ce2b981b2a0cb046c6a04cd187923bba324ccd10c913a16742841ea0bf132c759505188023d7a034c069012d411e2498edaa03712e480d4e878a82192e265864b1e3d2a1e2d383fd04863a1c8854a8181624142533d0c303711e861fe84288bbb12ec2d545d58f42185a1a1c0b501d507f62248ec303f907be53380d310b5050e26484cb150102ce54284c7150d00a61a1836a800305bc08f819d0052176400085c70baa00142ee8065028607bc25c80b31b91406625b8818a01310f40c9465b88663c7c32d84528cc7198c2744fe187fe0e6a587c041161d38ee1e2840d1bc638ec2134fc5a20e0a327d1c61504a107f60f681fc9edf04fc7f08bf08447088c11281c91cf13d960ec86d49e2712e48234f0388663d2a728c5311ca13bbe1b98e5d07363ade02082810559398629f89698a5a25a272bce770c46106c8044e41827e12dc298866f0b56368c3288dbf07123bbc5f84df1827e342264fc4cb0ada14c43118eb30d2e105478f42618a6615b4311868d1fbe185420b82608b7314ec0f68aab193e16cc2f984170b713426299866f0af219442fe8ecf089133be0f6856d0b2a4192668c61b0c2d329e2a181eb0a6615b431185790c02183c7308109217132865ac89a8993f3adc7274c978782393a63bcc9f020631da519c48108fe28ca5f1cdf10b412ede886843f1b7a3c0a5d6c1ed1e792e9e2599078972f15bc7b7445d88ba400a5cacddb0d2e22ae2ab85b120be08f2454c8a9115622e20ccc05f03323032455c8ab11520a5445648a9915222aa416c7030f3e02d43a2425d86760fd418483328313097411c8188904f16ac27e8446814b02947d147dd877614cc1ab84b702323552313c0c71d5912d601c8fc486c300e403c431d863a0f243e4431d8f8e0ffc18e879707e60bf43d8431d8fba0c741e3878e863b0fcc532831d09620ffc52084850772406218ec3f314ca0ee41b0831d0f610d8625a83f90a5a3d9446b431d87e629941dc8351091612d42968627063a0d8427c8e4086c312d46aa80e506c1189e25a852d0c4d1f761f98a6510b21f741e388268fbb0f2442d852d07fe20b425a83b91eca1f72457c985134911de23b88ae889704fc225820097272e4c5ca8b9702e232825cac17b02de2e525c9cc99172605d464b4b9d806a014a5c7c5731fed05fe25c8f7882e72e740b98bad02fe1064789417f99a205e45d34173971e05fc0b98bb708322eca5cecb9d193e) (q (ReplayFast.packedGroup 6 0x3ab417d8c971fae0ee4125837b01da1d8c5ac839b0522271c1aa831a81db092c3af40278482091488d80cf004e101c06383510a5a03b42b686230c861a5c1a185cf099a3f7c1dc8f791cda26e415c84d7077a11d44ed44d788ea273a266d1170fce107c1dc83bd1cda247a1a1d11b06a214b4120824501da15b40138407018e188c34b84cd0686445c7b383b9077a39b449744cd902e3d9c1dc83bd1cda204a1a1c0ed06a2446c2b6853b21d6090488d80eb048a009c063835101da101c1a1852d0ada188c34b8f350a7639b47fb89ed077a0ae426643438ada26bc0f686871ece3ffc4fd43019e62167c85f40ed8ee20d442968245004e031c20380cf0482446c2b986851c6603b450a893921b20c041dc8d891da50c0640f852d0d1617447368a05020a0d0a076d11b06a214b412285730c46190c01380c7080e03b44ad87f5083e0ee41de8e6d129503b62b983510a5a091401384070482446c07683b91b123b4c3dd40ed8ae6446c12283510dca04e429686851c66033c86c824713e606140f686cd018e37ac1bd8e6d01da21241808837077a3f4442a40ed8a5a1a2c2e882450d0e393c07684d700be07440d74351848a009c0638407019e03ac120911b06a2216c53a896d144227ac08d85330ae63b4c34583b90ba239b41a18a5c86a3091401380c7080e033c075824122360d422e7c24b0ada1a143488e3309f642e21a8c56d0d1e39b41dc833506a2173c49b435186a225643f9841f023619221a8c24b0ada14cc1a8433593ba26d4405892702360cd2347c56d1ef6188c2d586850d161a5c6df8e330ba21a3c4ee89b51016249c80689d08d1f185c12590bb2171185e5018b5d126d009e1228deb019e03ac120911b06f60edc01383c70c2e12ac2e784ab0ada249c2e689488957216c4b689eb14ba15cc255461786f609146f583b7004e0f1c12083b901d6446c7b38d89046e03046658c2e8b9f14cc2b686851c661e0485f876e804f16541228deb1dc2009c1bd80eb0482173c11b83248b9f091436645a18fe63d9c3fa43258b1e160419244f395e619c222cc45912f222bc86c445988b219c486f8a2088b327ac4da8d9f101510967b38fbd12f5009e1bd859507d2009c1a2442188fe24f2013c58f0b020dec12286cd0a5203642108241048a03ac118837b0b2a0fa418580c71bd60edc01383d688430ae46de435195e64362180c24b04921ffa075c24501d6151c1bd90c1081a0f3463d40eb8b121654122830108b2446c120842501d6246c3f38929123e24842b690f50236185413281d910dd03ae120824522360c0421285890b2a1164379835113a614cc12285890b2a116488d856d0af2174c12089ab1396046c65780eb019e0d1475643518b12165422c84250de614cc21089a9136e26bc2b685790cde0d442fe85b5134e412c1a5881b08d6132c80d44218b12165421286f3016a14cc2a3837b084219bc34586870ca218c42828507071a0ee42b1846b09e6270c7a589d889e714cc2bc861b02363c9c3884421816a173c2b685011392277c0fd811b1ee217ec27f80f1019e191418b842107d510962c4859508b2109437785730b421a3c27990f50c2a185c4a1893f06a2256a30bcfd90c2d13ce2b9894b128a092c08d8617050e185430984f109e6155c6b985f7182242e2347d04b0d1e251c4a5912710e51a3e2b9853121ea185434b866d12aa420c4ad466d82361b5430b81d910f916864968931125e14c4337865106a224ac825834b126624d42358f0286a343d43218531052a0d441dd8e73084603a47714425884a11667fd904d0d9e0f247f8442583da14cc2b984250d0e1162212c6fb0ae619b2180c54722360914120858906021b3c2b190d507723cb421285a10b9a19b60f686870a621b942bc8dc90c363e3437a8ef90c2e04fc36c45cda1ea185437787410e96113439b45a18e7a14cc22cceb10af2186c37d8ccb0eea1e6c226c11b0c2d10963b187350a6232bc7cc43358a663b4a180c241048a446c1808424860734ac68984e11a610c061e683c90ac2165419a830106060dec2c785812242113420387d91c8d113619a846b028a1a3c24c854706f616542c785810b4219b422682fb07d20fbc71186cd001218e429485cd08b238946c78bba8b431eec3b3871d049620243db444d8e0a05143478f2d0cda11342d088071eca1da2382c7390e861cf46e887408d1f1dec3b98775174e1dfa336c7190e2a1c8c5d3871e884b0cd42ca858f0b0216241bd830306021a3c3ec8ead05f61094203846b0f961d1c422870510b224ec43b89530cd91c164ad88750e0a248242cc52f10b221f44948f650fe921662648bea908b24e4495893112660d5c26484351f211f663668da68f9711ac22685331e5a1f2c4228859086a37c444a87d9113921665078ed513e1211650b8df111451f2e235844d0a663cb42d08807108a1f2c4f08f6514d1211646888ad02360d5c6e747cb8a6611ac42289bf0f962762422c46b0e0920260ec84c917c5201e3eb880710961c160ec84c904962f8a2d0c8590e0a10d440488050b4207b409f8c00901310d46f887d10fb313241ab8f908e0b1f644048845027e07b412587050b65216629988591142046c6f8828704962242450cdf111a5216621a88591be21686445824b09923f4c2d048598a66046c1438ed31b9e) (ReplayFast.packedGroup 6 0x7342178599060a0624087809d01a6038c3d68ca9198e129c6604189986e0404615402d87ba103c07680eb0b2a1624016842e821f32bc39a402d804e091470780c10b32015c18281a5035a06a4710808f011200b40e5810f185631ac6388c6d0eda3162087c09d01c632f46608ca90eda331a04ec3eb190d00b60c4802d18e6043c649402d81c6027463a8cbd198232746568cbf194a09fc016820502de16b20c4cc37185631ac6248c5918c231540b7818887d7040c63940ed848a03b4377431191ba0c42076c0eb004e091412085950b1e16042c480ec87bb16242ca80eb08510d0e22b8d7684c32ee40d940ed8dfa1bcc38486f501da151c86a826111ba0dcc7fd904d086e0c461db910d05be02f41a480a31b4d098629986fb06e215c4214842f080e0d0c31585b10c4609841c583dd0dee0c441ae86f88687185412881d90dd5098637d862b07160a6438040ed8dea1c1c86285ea81d7009c12283cd078a03ac076826106860fac29d8dc70cea1bf4379855703da092c06a43eb907a081c41a81b310150d0e2b687f30fce14ec7fb8dc7049619fc6ba861b09b60942130c0ed01d60f341e28027048a098439f87350e92092c069840b172909861308207016a32bc71880d30f31098613087a31d8a1d8a130cf9b0f5e1dbc35981ed01a618a471990b881db0f141e680ed0e961e9405a8f9b0f9103b612287f5079a09141e28027106e1bf40768de3101503b60d980ed040d06ce78a86b281db3e347cd40d581aa08f2075c3c5004e091412080eb0dea0f1449c80ed1f9e2812076c3cd144103ae12082450e6e1bd43bb87750eba034c1b880b5071a18a431b840b07bd009e1228241223603ac013840d036608c41dc85890b2a03b43c1856d1ef616ac6df8f67068508c62ca8589085106ce01381b3077216242ca80ed2182033c122911b04620fac1308ccb1c6232ba1f5c23103660ee488d83359efa09867b3874a8463091407585890b2a009c07681b307964304206824122360dec25582310a9e3b8411b8deb0d9a0c92118c0c104aa08c44c28c63040f1e8c38380b50e9106ce2c485951cde009a076c3c51cdd009e120824501d6446c1bd8595004e152c2a7825501da081c1f5856d066a06cc212826108b2419c3fb445999de3d9a130c52d04aa09847bc897708de2602212c52d1ece0ee41cd8291084a0984126824b121d10963f88ef50fdd06ce1f58241048a446c07580270a9e03b4103852d0a7206cc7b3891b12220ee412786911cda101c87d41b38ada0dec2ca81b320ce25ba19ac3eb0482091488d80eb004e153c07682070a7210941f58241048a446c07580270a9e081c2a58334884b16542b6837b0366419c4b943eb8482091488d80eb004e153c07682070a720fac4ad81b313bd0fae013854f048209142ca837b223603ac076820719e60faa0d9c57303da06cc5c7441fa16624a21f5c52d04aa0fac3fa826112710fae20f89b707d6261a20fc52d04aa098440687ff07d715cc83342619f9a08c45a84207840e216c53a896d144227ac4d2811b0a66107a103c7b9130a15b412a820704c21e042b68fcd08b109863f98fcd126d081e1188b4e81db009c2a7854b0a7203ac12082452236081c0768f7b07d61094266847504c1133640e84599016329c3fe42618ada09841de89a284c3098440944258ada165431186850c2a38cc21284750d22101c72380cf08b243644d183bd135511d62b6898513de268a212c56d0c4618547e6844d130a27bc21243eb8ada3dec1f584751f9a26144f78f6688eb1fcc2d083bd0fd50fae49b8f67077a24ba103c241048a446c07580270a72152c2a780ed040e256419ac95512423afc48a4207804e153c12080eb048a446c29c854b01da15b48448207100a1a1c4e54207804e153c844824101d6091488d85390a9603b42b683350d0e211c42187fb040e1f5219ac0270a9e09040758245223614e42a580ed149e29344c98207118103b6076895b1092277c52890890ae61a1a076c4ab1ef603b42b98f47125103b6076881f1272392c50240ed81da1fd47eb883681db046c4d18287077a1b4a013c241048a446c0768027066a332c23a43359252252c2b985cc804f03b42ca837b004e0fac20380eb0482091488d8335099a0ee46c487bb0a5a42f476944cd9cda02c43a584759f3a1dc220fc57304920a1a19ac40710b629d44b68a2113d6046c29981ed0ae63b4c0d9c3b920a639b2076c02701d6090488d80ed03661e0419a837b0ede33bc3a443358ada16541bd83eb080e03ac120824522360cd4125841f09e214cc2fb89591d0a1fca20fc56d0f72188c321841f0e0d06ce2b6859506f60fac0758241048a446c7bd85ab1b7e06cc1a1c617136906ce122911b01d6101c1a1876f1ef615b412590290e0e3dec08d8dcf09c206ca1a1cf7b0ada16ac6df8a4f12b227748678846863736fc30b40ed8ada16541bd802707d6101c88d852d0a760c6c3118343048203b423a831b077a1dd223ac0ed04821d7488d8475016239b41dc8f6688eb03b4120873703da15b41a8d11b1b910d0e72a8ee8863709043bc80ed81da16541bd802707d6101c88d873504961a32076c59506f6009c1f5840722361a347bc824b01da123444540ed86f6165401383eb22363f7c7bc84070a5a03ac2b686230cde189433a868d0a76))) (q (ReplayFast.packedGroup 6 0x34c338860f0d3e431433540eb81aa0c4401880270b12165401683b914ca09142968189040a03ac29f8249077210a420381cd1e6108262ca85890d2e431479840eb84921fd44a880d321ce183c2ab85790c2a03aa102c53f0492155433a86730852155c6b9840721ce3cc43fa80d312a107360f886970d32155c30191130411062612481f10d2a07ec2f98e33222500c606a80270b12165401683b9006229942058311031208c429f81cd040a24a40f58f411b920c0424589c086032d644f284bd139108162148407049a376c54886970bea11fc7d98922839b0c4406a85890b2a091401683b90816090401881890462009c7bd82050182073211ec40f085108c64f589271d8217cc2148d7320e5081629f8a65049a107c36989d7101a07ac1b88ec11e821a1c2f98509088226020e6c40b031209040188255045e318a0c4c311005a102c06a802714ca09140588e6903123dec1268543039a08142ce86890d2e1a7c311861b09c641ba102c24d0462101c78e84df1521073649381cd1015035601685890b2a0ee42148311006209041228027005a102c06a897912f629942038205060208f433a430192f614ec75e887e847b243c2998623096e260a102c68d1522376c34f861b01d7138c12f40d581d6092c1188407040a03546e687fd1332034c1f590be81ab092c10280b11cd20352102c9130fca081448b40d581aa02d411e899501c60c0206ac1ed04961fe43fe8f310d2e155c06a423d816a264406990dc81d7266c3ff891901d6034c0f68b5d0be638cc3a6823c81d702c473480ea835b07c42fa855703f6439c05880d31cd206b2205c03104823a6a1f5c60d0c1e18fc34f8fab07bd0c962718a90860b07643ed41ad949202d44a841a582ce37cc0de81ae806300c4188802d0772009c12285950b1206940d68305064a10a420387090f621e941f5874a864b09146654305848a009c0168311006206940d68305040e0c94203824b1bb61a7c30d82511522138c3464325805a08c61dc8230860b00c41888245004e00b40d283b90b2a16248628304835b153c1dc8373086e39a405880bd013e0edc20381ad060b0c142998dcd0f5e449438380d30b9d0c1612587490dde081439f41ad886e39a405e81f5013e1d2c2a783b9151239a405883730b2a16245ae85f31c661c243d880d321b2091c2178fd11b05069601683b9048a16542c78581035a10dc73481a5001e02f20d6c027048a16242ca802d077210a42038031035a1d2c66587090f620fac3d241ad848a009c2c48595005a0ee4214840721aa00c4188824b08d615cc0a281ad0e1a1d0c25b90d0835b15cc0d686fb0e02390437541ad828a15cc0d687a90e3639043cc41ad83da034c2e790b9096e182c77c8e588353092c0ec8ea304a220b43a281219d8e1852018c0270b02163c2ca8245005a0ee40188a6521aa1aac0d2846b024224a444989d31c822792090c1210e69069686a854f0349048601890d50d5600b41dc854f048a16542c78581024206961b984371cd22a2446e83b7221a0b7c2078cf51b4d0486388856d08d61d8c7208768806300c43638121096e1b0a090c0bf1ef21b22068c47f1455026e25b84b9138900c604d854f048a163c2c0803106e610dc734910d017a33d404f8325044500c62c48595048a00b41dc80271c1e0304379810f184a00c45c4842f048a1bcc08780c1185e03943b1876f0eca2f941df80d1060a06940d681a91c42319c62b8c4118b6319413f8121005e05ec3274031848a03040138e0f021e3094205803117ca0394617440b805a0ee42ca8589162210ba188c5810482102c23a8447099a16242c78595048a009c01683b9062239a40588437095607ec2f985fd1c6619fc29c859909ae20722ccc1fb0bfa19fc2f986370ad6207c50680d30852101c1ef84f91e8114e64db856b136913360f481eb03da14e2255c44708ea102c1208581095613340f481eb0a733bcc4b744cd848216042c78595048a009c01683b908160c4425589b51cd202c423a8a651b9226c424284bd1942269a255c241048a009c01683b9081639a405885810b1e16541888475088e10dc0f68b5d0be638cc25584cd09af282c51080d321b2261484c80bc899b102c73480b10482009c23a81ed14ca37242668b5909ae121c25e889689af12e44fa44cd899a121c24889f0899b3fd444f44ab804e29941228241103a372440c8485097a203c5ac8810888f102c01683b9151210c423a85810b1e16541208245004e0c441488e6914ca02c422389b1142e07b42588dc8888f14cc05884b70cde15e432885fd088e11fc7b64475848209142c0858f0b2a00b41dc840b062224dc49c847508fe24ca23acf79096e24ca188ca891cd210dc1b9854706224352237c9fd1132116625b8df0881700b41dc840b0461109606980b51b81102e01382450482101c3bb87750dea1d741b880d307be18ec6df90cf0e6d0fae069837120622d721eec0d306e2370c873420581a62e5204ec08319ea02720e6c0b513a10626494880d016a274a075c9190ffe02d44cb409d8a9e386461c402d848a03ac01684371cd202f404f80a1013a00b412280eb0311072e22b86a2831339a421b80bd013e04040848c74805b0f741da802c81db1e6405a873e805b009c1228e0f018203b407582410b2a162401682571c9a) (q (ReplayFast.packedGroup 6 0x76472b84b709622782055c1ad040a15c42a5802d048216240558921123608241dc856308d621bc49181d90a5e12dc72b42099236046c825891d03de21ba055c58920961ce41208245004e00b40d682050e86034c2b885950b0216240558209047e14bc25b8c050c2a19b211fc52f10ea12dc868824b12b508262a583b90ac611ac2978931077612dc1ab892f180a15e42d58e771ff6072c30f860f0c8e0a440f4844f05ae17b411f40ab8b12034c2b885950b020c0449880ab125e0a64104902c815714bc1e48ffb0d9e072c148846108d602ac25b83571b46322c438816f1ced0c062c485950b020c048268ffb0d9e072c0208db4860314bc2b88301128a0dc414c8f288603447438642619c1e321c64085611911081601382410eee00b401381ad0e7e1e9c38d811b0f521d940f6813f0b66092c3d841ad804e091437e802d048a1bfc2c4824501361bbc2b881ad2096202c42684b721ee1b920d6c24501361c1c12281ad0dde15c410286fb0b1209142ca858f0b020dcc82686cf04c202c488682bd20c6369a130c589048a16542c7858106e641347fd86cf221a010422b8bfb15c508161c28261040a190c315838b0d661bdc14c8ef8840b0814130c3bb0ded0816102840904c22032102c41d06ae1bda0f7c1d906ae35020d6c2450dde091404d87070b120904122802d0dfe165437a85710a96412c116856508d606b43e681ed0fa21f5c25b87dd1b923b343e941ad8a6609140d6882303b22e5c42541ad8ae2116206ac7cf203237c440c409b835a081404d81ed0ae60354016802716ba17cc31b8e3303de0c041888dd91e8213e482780d31b9238f41f184a314e50c4624581ac86032d742fe867f060107be10280d5013606b40168245062207bc6ec88488623081406a809b16ba17f433f81ad06030f0480941ad840a026c0f6857301aa009c12281ad06020c441ee86f716b237241f5c6f9097a1c021eecb5d0bea18542fd85d103da15cc22686a51b9212dc5314311840a035404d830116ba17ec2e881ad004e09141ee86a506210f7606a8205035a09147e3809b03da15cc6e484b710650c467e38b5d0bea1854417844d14910c060d68205013607b42b980d5048237247e38311060200c2188c4b713e10c0610280d5013609040f685731b922d643bd84bd096627da0d6c205013603540168027048a09040d68a0f1082297c0698b5d0be638cc85f8a6c835b12dc102809b01aa3e7204dc30106e6081401681ad004e27542b8809b137a122c18889d8864b14b45e243118a5a3e5c25b83b920f1026e1b983c716b2026c4ec847f20f10c06102802d035a009c4ea857101aa272c18084b713b10c0629686230b5619d46df862d1fb627620d6c30101aa0814122802d062206b41de85511112443c4f141ad848a3e6c401811b03590c46180820501aa09047e389aa860309043ae82450de6081406a811b060206b60d682650c12185427d8f18835b3df4271811b1efa156433e864503590c062ca83b907820dcc1cd82910ebe2d643b087691f7e0ae43b54231826606ba104c4091271081608c802d004e090406a87350e7e1d0439b80d31ee2174430c844d0e9507c627190648233091437740ed878e0302075c04f1e35035608c80eb004e09140f880d501da1fb20f8c0eb02321cf206ac02d01d61d0406a855104823d8c39b81f10e9504662ca8551016203ac82d837307420a4429681190e8e24ec2108da082330dcc2ca83a105221d1c3a1852d090a3682085c00721e503ae07580d5005a0914120810b070a333405a91150f9e121c09f8eca821703ac12081190ef602c42ca8e5d0772042c06a4119848203ac4fe84b716062262075c0d5016214b401680270b2a03ac82d8119016a081410481cd01a6291c58188be8413046405880eb0b2a416c25b8ef6840b15cc52588c1090e11620becce31a2e05bc67d4119816200b4122859502320ee472e817d10920ef441b417d816216541dc8e5d01aa009c122824b040a0ef42dc87d302fa1024417417d84963cc4548869f0c3605f4128420581aa00b412287d519a6210208cc0d5005a091408c88490baa04047184119848a009c01680d5023207c410285591fe6213a102c24501aa009c016811903e215cc29686750cfa19fc31186450c363e0c122802d0482362208cc839107e04642ea41f1881217aa0f7c4910fa907362b986d50dca15e44f981d10272174c0c281af00be38e2075c0b10aa200b42ca80eb077239746b541ad89ca108a075c24501d603540f68701048a1bdc2428bff1e5d03ae07580d50236175408587c283130d5c7b0410b8ae64172075c0d5005a009c12287a70dfe034c71887ba81ab009c06a80eb0ae21d92075c52d1f2e1da206ac245016216541dc8e5d005a0354657891e81ab0ef440280b5124100c625b89fc805b009c122802d0622102c53280d5006203ac0588e691ef6062408583b9049208242ca85890c4610a420383251e39042e0588e690312042c5dc8836821702c4734810b049207c40d680b50c02185433a8e2d1191042e12483b90b2a162408587f512a2252c86283dc821709241dc82090aae439c0f8853f021506260588e69040d03ae06a8311006209240f885890b2a00b41dc840b004e0914075818903f617cc2ff8e3321ce07bc36d8103211506264b6894f0fe6) (ReplayFast.packedGroup 6 0x12165198a2c88fb14bc6114475852235e2197c3731e9d0c3e197900e861b11d423e830f061a304a23ecd33062e305223acc171a7e0c4c69a4473a12a0ab2212c245084911c657e81b088df367474744698dee02d439c445585361e12226c11b1e25111e241845884bf097c0c281d11dbd11062608fa8884b130403a81b68847090413e44218ada1e3a14fc29f1fc1107e23f8ba8883b05bc54d441782ae11e47a6440b989a2e1c0b88c3e87c70fcc73343e19c2a16ec78443df8c9a17d47678bf087bb15c46f843c1848a01d426081b887170e5c84943858866115207ec04101f90e0e2978f94870313fc0fd85010a0e3e4a0d4c1a909d10c6e7a484030b260cea073cfed11d9038e07180e701ca30d2071cbe501c6301a18cc103198503460688a2f1456120c45843159992106c6b34311832e302a182c02703710c0645d8483147d0a2e14585b685af0e0c1c0801a84db13046c9426590d6075c452426187e239c211fc36319d5082601d814c840b15b42b989ea83fb09b484e401f8096007c0108be483e314cc05a8f4283df148c1a283e8839b0bac2eb84610032308403f816683530c5418684a8831314dc5be4143a122365a09ec13d19861054662413d882e331208ccfe310fa04f409f88f0822f0dec1db40f581ea03fc1fb8de6822b078468a40f1812a0daa059c143016503562f081828157146c2928468813704fc2418bac806312e4342402d890637c2013c2450b2a026c018811901e2009c405857303da00b441a80ab096e2132055c84d0a6616ac323885320a610cc1b9905b074220941488470805b03c404d8245070a081c04d824501e2009c08c880b01aa2d742fa8615060a094442d4027805a026c07887b9013603c43b780f10136009c3d7811901aa034c08d809b015603c606a8119006209142ca85890b2606540c48115022e06a407887630b120914018811901aa16540c48115022e06a40ca859301e2046c06990dd0f4903c608d8425016a0dc408d85710a8e14cc0e685fb0bfa1744318857901e21acc1c7805f07720eec14883190ac62bd406087611702407c19d41cd816a0804388813f0ed106a606a82450b12165401881890dd61bcc0d48708822f009c12286fd0b12165412280310312009c3cc811501aa009c1228031023202d408d85890b2a06240608c2f039a045c1dd8c370ac230ec3d5847d0e3507365638589069611ac38d84590f51045e05a811b13761b6c5134115804e00b4122803101aa04643d385890b2a062408a89db100a272c05a888b13b210cc7b741158ae2151c2c4811510623ddc0e6846b108211643ea41158f36045421240d5823200c404d802d048a09042ca858901aa26bc40b8a13142206244fd80b5022e283a0e6c563077206ca08bc433022e227206ac0270482091408c8031013616542c480d51416205450489ad031227e405a8a07113610cc08bc13f08e612dc0fe40d58482026c3c085890b2a0904122803101aa06243ba40d58ae2090412281190b1207341dc81170a8e158c235875d01aa034c21290cf082e18742f94117870a026c0168027048a09044da881d01a6045c750831b0c750736120824502321d747c481b2835b18cc359411984821cdc018802d035a04620c4c1890d9d06b60d6870c83971ce43a083bb0e7906b60ec81ac831341347fd8189221a0b7c84841ad8e6a1d043a2811b04ca184c6b990830e9506262a38373079208fa077c52f1b4100c604d802d004e00c40778959129e0624204896c8313026c01880ef124e06b4013894f01a6090449b802d12b2046c0c488ab1d2106264938937049625b208bd08f144103be120809b006203bc4da81ad004e282c069802d1426288408b84b71431045e12089b50ae614cc4f9868b0d0a18fc2cd8e53094e287a077c1ad004e026c01887af0ede034c01687b9023602ae86e87c8806306b42a5802d004e091412085950b12164c10285710156045c0c483b90ac611ac01881ef016202d482680ef1496116446040ef8b2a0904122802d035a081405581170b1206242c98027006207bc058904d016a034c299811b039a437425b8a548063152c1dc856308d6034c0f685712096072c5ae85f30bf618dc2e88ddd01de017c018889d08b2283a018c3b90ae2105c6e48ea107be0f841b782fb0062237466883b71b0a0cda0e5c0b1016a41342374189822e02ac0d68205048a09042ca85810b1206240e580b1016a41343ba41cb83661dd4356904d1ff61b3c0e5910d0082028c782801a831308140d68117015600b41228241031207be5ae80d30be617ec71985d1217e36246ee4189835a02ac0168595016202d4826879b0b2a02c482680ab035a02d4102811701a614cc2b885892096009c122811b0f0e06241304117815606b4102802d048a09042ca85890412045c0f780b1016a41343b141ef8ece14cc2b8904b023607bc36780c118761d7c0c4c18906ae07c20f7d04b08d6046c29982d7031207bc25b888c85af221c22c89be847f23741db4117935e15c482589a706ae14cc4d884b7022e3552104c0ab040a15c42a582410b120ee42b1846b041226c422c8884841316242a583b90ac611ac05582050ae200b4104888b08b22762104c5890a960ee42b1846b015606b4102904b023614cc2b88209111a221c25b83571b9e102444942098a66))))) (q (q (q (ReplayFast.packedGroup 6 0x284849478f9c523b7a3c4c0931bbd19de20c80e68ccf00647c345d196ba2a0486c44d18cee134407c455588fe155424586670eb5155624587c68a7f14bc55741938326036a222c0b5040211147b444f7891a122a27ac52d0aaa13dc27a8c228a2b1e543ce82950f1511563048454864b0c9427a85011e810a0e1f9828286ef0fcc29f429f86ee0a7a12cc57515be0d24209857b0afe0e9c2178581037e095c13585d1017e14841da851504b208940038ae50bca0b94768846109391ce62be857f0e71034e2b980d2813712dc04d410f81c2043a09ec4070279085610a82288f0b3bf407f4553877e154a0bfc48d0f121e140bf84b716061c9a3c4c7c30f0b30247bc4781897a380a0bfc17f0e95154603f825904f105fe2a88e8b09163a240bf89408eff09ac0d746f38aee1bcc4b4477d8e8e04fc47047778a9e032c1bf90348447032c111436186c2173a3b9c53b12d1064e01c81928edf021c12b476d82c208a23b5c401017603fa3b3c401048643c407f80b91bcd031e06383e28b6f0dcc72e8293221a16da2a9c0b51d723dac2a94765816a415c86d4763812206e23b0cce3179a05ec68b40c7a21a031a3afc57311251d762ca81b8877b0ef43dd43619be6057c23841938da60d8403f81928b3b169c2ce4741989e2e2c0b88c4284cb1d0413245f1959217c23abce010ead01f602d805700fa020c75a40138022004c21f435986b212aa3abc5950b26043488f474d821a2bac0da45cd8b9a36423a4c3550e2d1d060ec87408e8b36746d6474183aa23f239fc4b922511cf625d84b710c91ce680e83388e0f12dc383473780fa014231bc3530c6d1cd61ab8353105112d625a842e86d32ba4142843e814b006c052809f076d0be617c82b706d11ace35586b28de713dc379470789762412124c249124a25fa382c52f20811c0e5188a2305fa289237ac6f50e0d11563c384550f1517c62ca859306760ce404985f08dff3ed419c4599a00e409c2cc46f98df2132452b46fd8aea3c5a124c9df142a09244ce46f99f0a296a369d10503610936369897d049609344b846c79ada1b1a37bc4b9096e28fa37ac7b902361e022cec5750b391bce2978fb88b6716cc3be45f7898e17da377c4bb097212dc48046e59cca06ba279c3c509ae0a0427946d5893e1b52350caff01e11a6624f86a08d231a6434846958d2a1b9416582d11a411b965df82c317791a5634a8bc0820304040818693163e20ea36ac0d10bc91a162178429012a0d041b342d3874e0d1472442cf8d0a239a164c6d505a60b5416482cf17ad138e7c584e300351b6e5c1816f17091b5616986d505960b0c5ef46d597b60b446af46cd802e0aba364c35706a622da352c6a50e450b4e16986c9058a0b1c5f046c997ba0b346b246c794460d5451446b38f0a0d543c446ad86c60dd2355c35706a61e4a352c71d0e2e1c6c0f387268d430dd424246998d322ecc1658d008d330b441618bb085a735846ae82d317b11a5e02082ae8d2b258c6924691976a340c1638d048d1f19f46fc836a8d1b0cfc0784689812a3782343c1dd035d0dd61ba868705a60b145e4468797a20b1c69d46638992198a342c8bb05fa233233fc4c71c5519f6043825887df42a411243759a922f2c1668d3485070dd429f828307dd19ce13a843b15c506ee1e084250376399230bd0bf22322d722aac5550cea372c3268616871f140c1c746718d42041c7ae466d80b6015c0db464f9c76135a29fc3751dce3d4a26dc64f0eae193c246853f0efe1554339867f1ae6186c3e38fa120de136c7bc464f891a193c2588f790eb519ae73687a88ccf15bc2598e608c9f12342b784b11cc1192e09f8fd48c9312c481246479df230ba322ce371de203fa31fc175195518ee79990af1c8518de1ab8a368c671c047d8877a8c5b09048404261879a0982306c5410c1915de27a85768c170b0430546298b4e41b206bc01701ad14362bf850c8c4f0ddc83046258b0215f406dc1b901b606da30ec533180918662b78c828c2f14bc413460d8906192a2bbc5771af506660e881988c170b4c5b64559897a199a256c5730dc90d1e21284ad08590c1e006807300823eb2063c559060e031c1a3460985320a5c3c8406b80d63d22301c5850b1206c2300c85f03ae22622ffc2fd0cb117de2648a7a8bdb0a8419d45eb8a7e14f44cf45e185ba0eda2ebc5730ade279a0c4c4c103110cbe29b832e8a370dcc1f983ef0d9a146a046c08d06c1173e6f985ce8bab00ec01f80fe8ba70ff42d38db88ba309dc57084288b9f059c0de81b08b9b01fc043836884cf099c57c45b78b6e02f22dcc0cb045116de2a78de48b671c0c08d87b48b63153c1b98522842b06f410a45ad9b7a42622d0c29d212d167e09981b08b3b0fc42cb459ba19239e21a3cf53068e15622ccc3e321d23d4a2acc3f30c4d14e61b983c7073d148e29b85290afe0e7228dc5370aea0dd429445098526006a27fc10d09f7009c0db4209836208240da44f3886e13ca27cc437078a13ce1568a88891b11fc246435b86b610ba272c56d0ade29fa246c48d0e3d138e1be8f4e89af0f1454444cd881a045a255c3fb085d12a612284a380ea100c07d40d381a613ca248c5a719a911d609c8474890b1e343c5847f090a122c3c54485884228b44c48485096e3982245c4b71ef1121e75d8a870f41) (q (ReplayFast.packedGroup 6 0x1c4c0d4871f0a5e1c9c2b684b30e22092c11d86eb0c1e3d12259c1a90e3e1c2c28484bf0bd9122e393856d0e261c7c29784b71f9a092c38840d38e4e1c7c069870b0a1212fc136c5ed0351034e2b6848b0e4a09b437581a90e3e14bc3fa871b0e4612cc2bc85fd01a61c3c6eb871116ba0f245fb40d38e3e14bc069871089171c7c246848b0e4d09b60d4871f0e4612cc13685090bdb12b4388426d8e3e1c8c21a856f0f761c741368715090217b23ddc71f0e4610d42b785ed0e3e1c8c259852f08d612343928ed90fea1c3c393871b0f761c423dcc46b09020f5438a470588da12f429783c906e61c9c2b687b90e0a0d541488e810e391eb628484ac835b06b4760418b82f6062a3b5c2450ed51eae12290808f370b2c86b435b8b4e0d6a3cbcd951ad5198e2588662892316941fe83cd09210f8635d8cd482b3008c1f081588bbb14cc2ee813b1f1d154e2a986068b430dcc2d041d783aa075c453472b8e561ff21d9c3b3207d1d2e71b80551c6a1eb206ac1d5027603548084743896e120c09f8fc9089d1cee7b7872989fa111a386cc690ac231ba353c9d91242277c2b6844711150fbe82184ea80c308dc1f7401f80c2007a32ad0951fdd1866256876889ef0764353436d8c521e841a7836c83531d0c38684830e961d1c26484f703521ca227bc74b1ff21c321fdc4f70e9506a63a39037027203bc148896b0a5e12c4311866507f6195421a8eb30c322fac0d484eb069e061417d873b03a238941a642fd90ae20f417e882a8be73474673817b17a5046608c88df121204ec4b045098fae17ca14fc29f0a1106d671481b48ba3023c2e847919c6e00ca2dfc1570205062e0c580230b7d181e4a2860714951e1e2b684468c0f230430384468e5f2e7440446f3896219a2303c56d14a10fae25b813f005a140479242658e5e181c1f58265096e1bca397c60704ca0fac25b8f790231181e30b814903c208dc66b85f38e5e1d0c09d871e87d71234132c1e102920994398823719ad0c5668487aa827b04f418a8cc48767132c26488e085af0fac3f484ad100100c616b82df0696169435783a70d0616242c3857b0a6a0ecc1d783b505c20a0410985f30c0a20641168cf50452091c2f486c10e2e1c44018870c8be70b5c16f834b0d5e15ec29a83b305720a04817801b1b7a423216bc2df0696169435785890b0e15ec1d3853507660ebc1da82db05c20ae4140829120d203e479d903505ae367467f82b11c86078479686c10e420e0c38f45d1865a438c73a430987b20c222abc33f05ca369a083c6070055040e6518107076a040c63c41079946041c67e45318f36046c37d43fb8a5e39f21aecadb15b2165a136c07509820fec1ae879104d90b5e16b909f003511a62348786844f33d4113425f950a15b453c879712c900c62998573097200c42bc8e330ba108ee74680b116ba17cc2fa8e330c2a097c11d44a3849601d425186150bea155c5ae8f9f21b1128e12881d109460f040678f74870314c41c045d18bfa17423ddc543049e40021c7c631071d1e5e22388e28b8b125c3088d5685ff1e5c1aa87ba80c709fc18982ff0b8a018a40cc4010a6e0d2c2a38373056a416c2bd812f0f963eba1c2c53d070a3f0240bc00b1add1ffe0a487311659051e2ea81468d0b0ae406842cf82fe0b3a080c10110b90fc61e683f089231a14248462b88023342222c62b0bea111487a476d8a0a2fc239bc4b1091a3a720f3c8df1172236c46881e71195185e3ff86168a33149c28c876c8c2f227c0ea88f8800f001c39b460f8c3617f43078616902b08b42a482368a2f15b46658ad0842b145c2928215218d05660b7815890271614888481188d64112000c11f000205bc0ad4033806603fa0dbc5890b0a07846fb81b6901f010c01e80da8ee7015c02e83368cdf12343b9465d9b360b222f6c4b30a5e03bc81b866f052204e432e8346881b14cc7a1435d86ba17b21f8c40d07e23cfa406cae91d1d1cae0ea81d90e55202e44088828bcf021c2f346cd80121b32404c10d0ec601521b2c07f06c9201e71b8033a10a00ca398cd810e6108862c38c26809b013472d8def0441201624b86110bc9200e76b8a008fff07640eb88648ffb1c2c0eb87128ff7091453347f9848a130403a84032161038e0718c8501c62ff4614428b99ea006c1458e11015d1cd639a88208447153c67a822300351fde06587d1013a059a18cc31918f91fd62ba83f508810db6203836c8fa3153c3e847f38f223cca3f8cdaf011102be0fa80ae8fdf14cc43b414b8296240a3f2c84f0fca25823f6c4cb14fd1f9605a8a548fbb02d446347db8ada140a2acc43509921562281cea50a0611f204bc06d012d1f663a3813f0fb11d7e2b6875e8dff1bfc1b147d98e8e0504434459b8a9214d42cd821e85371c5c14d87188faf1ec4385813f0e511f460fa90ca8f9f0e0c41647cd9e0e361a2c9c5850b2609f22d0c3c70f96168207ec401017603f487c47cb81760a9487c47c796320ab41cf47b98ada417a3dbc3630d8e11dc24a8d668f6b04cc36947b182823c8a3d7c05b00ae06d23d6c09306751dae037876a8f5740dc3a347a7856a02722d0c5a117f10abe157869720a91e8e20180711f011e4603a824508063a343c880fa8547100c03882a2877b0ef43d247939c1a09da3c4c78900a1052e0a58a8e8f23) (ReplayFast.packedGroup 6 0x1812069c1c31eb606c2054c0330181028e03f8a7c80f304341bc80fa80cf011c0d480790b4a15142b1849300ce375c29980a30f16035406986bb1c6a01547788053173a3a7c03f800b0c420594054816f18c231741618c5e81a714cc06a85a50a8a158c6eb853508ae03d406981170eaa07ac08787a8822f15d48468efa821f15c41a840f58a66035406086b50b4a15142b184570926375c29a879d0eaa1c0476085fb0c620af423080f5029218e4087836f0a5236740fb410f8d6a1e2c3b2838d05960b0c14a83bb171a1e543d9835f17cd03d67908dd70eaa102c135874109d21f0a06ac0b11df2034e79b8e631cda39a41488a610f2a1ecc3d485ff0f7d028e6eb80790a8a16942b1849308d6019c29a80a301ea043c234873303d60354376811701a60a643fa84b707ba1e6208bc06700f2043c2d285450ac6124c6eb8535014603d4235873303d604fc25b8f3c821f019c29a80790a8a16942b18493014603d4060813f021e38d45ce8e9f0c4208ea087c06700f214d42a285a50ac6124c05180f501822a3422340f5827e11ac23f810f01621a0479c845b08c2115c48185df173e42340c180bd03a203d421b83630ba1043e1b984b7057611ac79b8e631cd21f1c14883630086113c5d2865308b6178c5d584e1030503d61b98f3707fe1a041498457161643b2051c5450b4a158c249846b0146108422c40a3819204fc2d285450ac6124c29a80f506e6043c22f80b10d0207a40518743017a0a4416582c7086e3f8411f410f896e04fc15d846b1e6e13e473184bd06c61acc1488461199e05d423d40f58b4a15142b18dd7096e04fc23580f5089e194c2fe82011faa1bc207ac2990ea2192c2fc86510e522fc206bc13f0276240203cc079066a06a40f6857306a206a203cc0671bae02c403c8e63105a1ccc77c903b1bae1ccc07a80d7021d03d63f380d79996093c20b40798566169416f834a80ef01dc03c80270699033640b8041014902a66298c5505863142033cf211bae06a41b38067019a09ac3c78f21048614d42a385a50ac6412c201864504d6035c0a4814b04c602a406782470a1219e419a40d788060dfc31c8f110782052c22f40cd80ce1064483809a8153100c819830f1d55026e3d6833480cf16942a38563209618ac15480a90136002406b863900a6019c66a849103a203341b640678012005479082431b32151c29a85a50ac6115c1bf83b72096014c31c862b055209ac85688ef09c6423478880670a821644104409b8b4a412c07a8c090c56026a07acf21022e09ac2d285470ac6412c31582a9048604fc3c580f507fa0fc46f3903281eb0d8c1f08e371de203d21f0c69508c205bc34841178152090c6cc85a52096151c2b1853519aa12440e883e1019a1bf408b841103ba130a1f0c5a5209612441f0862b05520db412185a519aa36640a482bd03b90db61b1823b0d560db2066cc09027e298430640a98b4a090c79085350bae02a40668cd4815313446fd857f015103367908dd70bae14d41358adf01520332306c53308d604fc3c586371ced175e2d2854708ae158a2e8cbab174a13845d0409b866a186422a809a815302a47c5454182920d8c11d86ab0a120db65d28ce9059633aa1b3c36706d9103e04d833486db0db40d44033821a00ca1b6c5a50a8e158c23587bd0bae11621b3c36d08a20ace2d285470565019e207824307fa18a47d28e1b06ce019c2e8436d86da1694175834a86db3b7423581a906da40ec3e1841709d3093c19a44198b4a14d456f8be886db0db46eb875486db0db46eb875a86db10cc5f8864d0cca04fc25b8dd70a82132c306836d0c6a13a42758753082a10640ba8b9a8c43311462482c3188d0ca6194836287070e0c12f460f8a5e1fba304c1d90ef5102e20586db02f605d461e45ed83aa076447d45318d82011a0abc157131513d68158862897b3cdc4068e62896714c43ba447f967e3bc4731444d95561a9a225c56d1be206a21d1c56d071f111c02343358ee206a42b68047088e1da214dc22b15450a5e05a826d827e0804225838f0bf508ee023878b0352108422340ef896219ba069c6091df1017e5dd80478e3e034c38b84bd008e1c94393847f1ef1011e38f804701a608ec14d80ee808f034c38f823b05361c6438b84bd03520e0411d8bf701621c7c0698717097a14bc02383b908d61c9c2b6829b0a8e1ee42b1871d0e923b8c02f8bf48477011c1dc80d30e2e1c7c11d860f0e0a1c842a2826d08d61ee419a856284db034c13683f907e61a92136c71f01de40f4307423b808e0ee438f80d30e2e12f40d4840104761c9423f8325074613d211dc71f01a617b438b40478e3e011c240846d09661c52023c60f0e4e1c7c06987170a5e15b42a380470e2608ec058870b1cd2413438e8401089a1baa023c60f0b4a1c7c136804708d612042b183cf0e29011e38f87b10c1e169412d80d30e2e12f429787270ada1a2c310870b0e0a1c845538715052e0d4c83f804705b11c2e393871f01a61c5c25e871905361f6a136c71f01a61c5c25e826c8c1f034c0bf8724891741342c38aa084771c7c069871704761c9424585ed8bda1c5414b848101df03bc39145ed8e3e034c38b870509670ae4390448b8e3e034c38b84bd03521c6414d8380866b1c7437585a5091508ee38f80d30e2e12f419a40d381a6))) (q (ReplayFast.packedGroup 6 0x153c7498229028601cc779843f057a0dcc29b845f004e19b400d80b90142135c018811703061e2c0c9817f0da60ddc51887031cbd064e1b983ff1fc20cc41d39014822f0d8c34681168307135c01880270a6e0b241ca859704ce16a20a1c0bd0a9e01cc114810b1de63a4c0b980270a6e10f40a183950abe165a0b9c0730216153c29b828c8217009c09a80310da903b6013866d00e60dcc1cb872d05020d2484882ad01da15ec2ba825915be06c40e28359082503b61b985371de619cc45e80ec817b009c33680730a9e0dcc29b80cb017a010409a8165050a0ab400d8133084a052a05ec373017a15fc1d6839a817b05cc065854f004e0dcc29b80e307fe3f844d0810b0179038e071819282e70dcc1d68f0a82cb2a8c6fd8ade825704cc27d410b87fe0c1a063c031093d01f62af82288063042c82683c906e60a4c063854f029600c42bd856300fa01d4286407d85be3bba018c07306e614dc2a780c70792042c149904d02960a14033821300fa425c09984251fde00c42c282df0ac500c6013810b0a6e04ac1b9854f209a084c06383c9052601cc0a5828500ce01f484b8133084a30247f78ef3026202e433980b11f4a165c0d884fb0aba2ccc2e68e05050600c4532816503523ac4353416594ca302409e81730c1e079c2bc846d0bfa223c5ae8878825701cc2a78537018e0a14779904d07920dcc1498027029602e40338aa1014a389c2c2812b026604c411385e90361052e07680bc8217031c1e480730a9e009c1b985370b22161c2bf83ff0802158c779828508be039621f874501c7002c3da40c7879201cc2a78ffb201e398c2c3857f0ac63bcc22b8bb680e701cc07181f503e6039406383c70a7241440b280bc81cb01cc07181f503e60dcc1e481651e1a398a063c073018e009c6cc81f303ea0dcc07190f90176006c05884d708021e5c15d849b08ee03741b186c70166133c6b440dd8352172419a407381c607d40f98072818f05fc0638b9d01c6135c11d814b041a127c06883630d8e0c62063c1f501c6031c06e84d706e605fc08583a1017a443401c8d87093e03441b186c71986358c64a8c1f01ca0bf2085c0e3018e135c0bf823b03e6009c2c8819301b6398c71b810b0296082c24f80d1015d052e24f86ac8217161c2c880e309ae07cc290854f004e0dcc29b82091cca42b40e3808706ca09e418e8413046e1b1c84d407387fe1304866807304e6006c05e8289085903fe37a8d5481c707d40f981cf01c6015c07f40e3839e07d40718e690c9e3bfc05e40e3839e07cc0fa80e301ff0a0400d40e383e607d407180ff039e009c0858d99017a052c82d40ff804e0dcc1ff84c1053e391406d40e383e607d40e790af0a4a153c01383c707920e5c1c980ff0a3603640d280e30c4e391467a40e383e607d40e790af0a4a153c0138397072603fc28d83c7079203640d2813905220d8c4af817f0d8e038c16b8a6503050696532829101b61304194817f12be06920e7c29103ea07cc292854f004e10dc0398041054a00f440781650b220f2419480ff12be16640bf851b01b208140d2c6c701c620ac0c1c84705fa1962039c02706e6130403982a7007e036a0b7ca7114ea28ec514855914d5059e24f837482cb009c1b982930b2210044078e631532064a0a5c591029a19b209dc1510b5104d671b876300a102de14e8538815f05fc35d86c706c633b45ef8d0702e2011a052c01b1b3202f204ec17f046e1bd40818cb119362e646598c0302e20c4c45d40778cba08ea030c2690429003e0fa8015004e18e4007806d09ae14e47af82b9016216442bf85cf03723bcc086843100c21b643198f6f035101865c98046801f07d400b8009001e00541b985370a9e01dc0308ffb0792161c2bf87c7014a04d42b140618012014c29b8061046e04ea03bc0cb002e00240078015004e0dcc29b80ed00ee0a2c3e383c9046e018404e900880ef005487284c1041101b616e806d057201dc29a806080ef03b403b8e69029501de07682df00da0a440078009015e38441bf801705720054111807721aa08da03bc2b9008e03d40d48077081e18ca03bcb1d18761f3c77c406d85ba059407680af0a9e0dfc06585e105720adc16d82e105be383c1f284cd07ce01dc12983ed02ce0054576814f098201b405b416784a600540b387d104d614c203bc54f01960ae416f82e103ea002400a822902ce37cc03f81bd008e18e407a80772256142463b416581da39a41e3814b9cda1dda076c0cb03ea003c00a854f029603b415c82df02ca43540b785a701820a841cc84b50c720d6c0bf82530452429c0d287310c2202cc678416f82960b7c0b290d50572018606581f5002a153c0308bec82cb05940a580cb0a9e03b4170837f057217842038291018214dc150816f0c66362432d85b282df05fc033880500ce426421882050c221bdc23e87c082cb052c17082b9018214dc42e85ac81db03b40a5c639002e002400780150a9e014c34b90e5161e02940a5857d0b02096456f90ad041242da0a5c00900a614dc065854f07fe16dc1bf81f508be119c114814b037e14c20a5c0cb0a9e07d429b837f07fe16dc233822908be0024029813b1c1614c209dc37f03ea1f445518466822f13040dc820900da3a52087c067046503d623c84830f79035626781ce80f3100c77880a900f2) (q (ReplayFast.packedGroup 6 0x1b626b806100ae03cc05c8401001e001c013836300da37a476f81891c5204ea039c00f00c61274030837480db02541b184c10dfd018e02b80bb001e18f41408d831c860ab2030c0070465015e1b990f905023a341b990f9001e1dac156404d804e0624668800f8572003a01dc0b3099e08cc2e24037929a06e2007c0070076155401d8037001e0a441028382807700dc1e38b59000e1f040d487950bd612e4308832512d202c42b8866a806f003c1e3800700ce00c62a382df045a15a2007c539001e4144340400f9ebe161c00380372072001c15c8f5f0b222d6429c90510062023427d816d09ae00dc1e38e7b1b6602340bf800f013a025470f403780622d6415c853909ae0f1c03381df092e387c17c4031804e3d7c2c8905116b2161c00382b9078e06c40dc816d1c12017c01880670466017a018d0390469003e117825f061a22ec2df898e800f0dcc2a780730062003c00383c7006e00ec28e852315be0ae42ba854f1bea01342f0822506921a046c184130c5208da026c0430a9e032c0b28211009900ee007853700e6001c01b854f06e611ba01bcf5f0a7241442bf8ef305722eda003c53706e6153c039800f000e00c401b847709362e742f240378cce1d12003c00f006201cc2a7802706e614dc0038ef300ae018400e8437008600fc7f580351fd200ec73182a721f21f342c8803706c6127c11d8375075a08a41358e12806f08dc74983a9014e000c24f80d1006e34ea030c3730a6e001c2a78b09001d015e1b9854f000e01cc29b80ed1de500de60d8d531a86018c64840139fd20532003c57f0aea0dcc15d82bd000e135c1d0839b08262acc1d68e1c800f2b7c1b9800f0afe3fa42be8027055a004c00387730f5e36ac551401386e6003c2bf8fe9055a2b7c2ba8013082600dc1d68b9d10760444549403786e61474039854f004e148c1db80cd019601e40b2401386e6003c2bf8fe90af60f147348359029606fc0e28ede801f01cc2a783730a6e00dc007801100ae004c3128528801f00dc007807d20a20a741b987cb00da02e403080310a9e14dc00d80af1be604bc11b857d09fe2a8a057c373001e01f43e59051053a01b405c801b006e01841e38b59006201cc2a780270a6e02dc2f082df056e0b6c1708345015e04cc11b90b517462b9c2f481b107a2184409e8d1111a502de030803100e6153c1da9074815f059456f909d1c3d01f6007806d078e0dcc03e839b0526052a03ec00f00da2d642a7802706e614dc2c8857f01c501b61e38b5900e6153c01383730a6e416c05b85390b6241a42c8857f054a01b4336832f01c9018600783c716b201cc2a7802706e614dc01b80611de601f482d80b720d21644072407d806e01cc0308ef30026003c5ac854f06e614dc5db84010b4204cc03e828f03de3814208868680fb0dcc29b854f00c200dc0398ef3001e2edc82884010b5a0f1c5ac87cd00fa1cb46c18de7056e18a40ff407d8a6e01842a7800f00e60dcc01b8ef300262edc2d08133026210046ff862d056e0774044825301a9018600783c700e6153c01383730afa15ec28e85750afe19b4291839b0526052c56f80b91d06094c3f890351c3e059201bc2b9001f00c403983730a6e02f47348061018e003c13983a107c616442bf854f0f9a05fc013872f08ce0d8c06886c7015e358c36082ce801f0184018807306e614dc71a800f0daa119a007c061018e003c71a84510062009c03980bd12be39a42a783730a6e0aec01b83ff09820a9c336807d15461f447a8407d804e1304336854f0daa099c2dc8f50806f05fc156803d06c6034436380af16e2341c6768d270002307a007c0c7006202f47348373001e164426083a1065208dc06886b31a91003e0638031017a39a41b9800f21f209cc0bf86f50f8208dc6588cbb0886326a007c0c700c201cc05e8e6900620dcc29b800f0afe0ffc200839304ea05fc7ac86f5006e08dc65b878d19760b545cc400f804e19b403080730062153c1b9853700fa06e471b803d01ba15ec13a8f51055a0f0400740dda146165a03ec373017a0e74013853701ba38dc137807d0b2e2a8c06f820f15bd01f603080730af63bcc231807c81bb02f401380c700c239a4018853701ba03da03ec54f075a01f474940dd89f614742ba86250c8241dc5748db122160cda030c031093602f4039854f004e0dcc29b80dd07fe130458c862701fe3bcc21f8133026206c4779854f06e614dc1d6822900c217a207fc0bd006211dc07f40dd817a00c423b80dd01ff009c1b9857d0afe17941d080370269037605e80730a9e009c1b985371de60da487c83a10b220a3407240bd8a6e0dcc2a78073017a15f477980ed006212bc26084f30b220a347f7879707360eb41698117074e02c407f8e370356037422f853081bb38dc260849508ee1b0406e88cd11aa23ac20487b681db0a3407640ff86e6153c0398031017a12bc2be84c11de613cc2c88537051a3fbc3cb839b075a0b4c08b80271d2608a407f843d0266205c15f81af010e02043b381e481ff257c532810b014a02e40bf86c701fe05ba08bca650a6e0a3400580bb007210fc4af817f08ce1b1c0b78e93045203fc085d0ad0efd02f601380bd001600e406d40bd80e6153c1b9853702163bcc0b980bd01db04bc233843e817b05cc039810b1de602f4013813501da) (ReplayFast.packedGroup 6 0xe6017805d08c22d2a017c05d005e00145a384dd08ca2d32017c00509be139c2328b72800b001415c802e800b05cc002402f9a46001200dc17f00e5001608982e3067e044c00282e516ed0016002814302260b04063809f00ba0b9416d8b4b165a00bc0bd804b0b7616f470a85c71e1e2ce401c8b410316385c00d8b7f094e2da201cc05d0b1e162c0968e95011e06e40c6401b80ba0b945a5834506460c2c0328ac0800b044c160809f05b600bc0a182e5165a01745a5817b009617042d785bd0b8e421c22880c70b1a143c289858f0b06162c02d82b5063e0d740b38039025605945b48b3904fe056408f8005040602645e1801b04b604dc0ed819515e1059e596805d1696163c29a858b03722b04398817f06160192095c05d169605ec0b28b3902b2080c5e1825b03b604ac0ca90fd1581059628890a9002a3c320a1c535155a125c15c81138a6a050c24f8aad02262dda0a1c535093e060a063c0c705c630b40a140c7818e059429a8e3e82cb2ab45bb82b9022716342c785830b1608ec0b3816f0082042618f835c818f031c29a849716be044c5bd40c780ba3b245a58aad013e2cb40bd8b5f1b062d94017858f0b0614d458d8279018e17042d7827b032a0992063c04b0f360e9c0b2402f818e2a940178a96813f05b404f40a180ba05e40bb8a9e813f35c40c2858d0b1e160c29b858b05ca06241ae8e99013e02845778109160d06260c282e505c62fca0c3c20902910616616823b02e62ab40b3816503070e9c1d68b7b02222bba0b9c53501a105be29b82db10c105b6021805d0b1e14dc2c581490cce0534158832b006d05760ba815d1e11059e16a82cb16c905965b182cd16ed031e0128023164d02ce29a830080bb02cc02e853519ed02ce05980c704d635c40a1cb5f020a2c6a063c535018e2d6a09ac5350d0902ce02e85350572127c068823716b5017629a849700b9020e29a87fe80bb14d4308805d0a6a133c0598b7e80bb12342678b7f00ba0644596808301e6131c3a3813f076503ce26387ec810712342678b7f010602162fb8a76810712340c88b2d030a14dc2678b7f0df207442c6858b01ba19d4326865f0efa3bb48818e2f0522021417d81a10671017629b848d099e2dfc37c8a8b03a22d0402e80830e8e29dc54190050a7615ac25b84ef121619d41a78781088a290c428842508ea3cca041c5f7094214dc37c848d01ba19d433d864d0b6a440c04280f301060fba079c4a1091a129406e86750c9a112409c8eed0522197c1a3890d083e061a042c7371489020e222867e80bb131c3f6848d151603ca02dc58d0a6a14dc02d805d0106021405f8eaf15162d045b484d317f62dfc25386e30dd21b443a386c50dae1b7429e81ed026905063988aca827b111c0d440619e4e186c030413b91ee3a3209ac3711af904c612284a2825706740ed412983c2335a08bc1a90aa62102085c3bf17dd03ce25b80f281ff1b2438a40fd808e1acc67c8d14811b30340468311181d03ce29680f281f7090c3c290f081ef039c22681a881e7257406e40ed8c7e2e62053c141014d0396502856d13fa2264223892e816f2fc476180b681c737242838e5081bf106c79340dd891a15ac06ac72722361f0c58181a881a72324066c4471295032e29b8d9d09aa37141cf40c7891a01ca05ec1d711fe076443640bb87623f7205ccc8d1a1608e468940b7888e04fc81040af9eae034a053c4bf1a11029655083c900ce08b204eca6312a2233c22384fd0a0207e2046cc0d0332066c66b408b891a081a044c10d04821aec5ce8593037101f63ee887a80f301d470d40738f821f242b681a9088e1c92036c0a10715018e060853721d901862978f4480b30f340334057879e019a028cad5159a138456e404d84a6022201dc1a916ba0cd2007c0570076009c007840100b20dcc07e8051009a001c030823509b609546728bc71a5a08ec3e287c90eb20b54168806280c30dcc01d8f0b05020dcc013805901fa02e4003803b0d52006c785800f09522ba201dc397004e003c200805906e603f40288061009a001c29b803b04aa37e433e8be700d9018e2a1866280770e5c1e28027001e100402c837301fa0144026800700c600ec260836300db121411981668077018402c84010c5a0e5c1e28027001e0dcc07e805101720134003853700da0d8c01d807900e609c434c407998fe10ea01dc00f078a10041cb80590c5a01b4026800702fe00ea039c007004e0dcc29b854b0d4607dc094859e80db01d437f8f3280c70e5c1e28027001e100402c837301fa0144030804d000e14dc11a84db19ca34a45e3823b058e34ac3d58b05067e0eac1d38fc5202a10b2028c051011603ea030c059001e001c56f8df91c0e434c41d81090d25013600383c900ce013412a8ade809b403c200904d000e0dcc2a382810172009c02c80fd001e14dc02686af014a375409984250ca9016620083730a6e016402b80bb017203cc0308547201e1434140804d003637542c2812a80c3015c05c80bb00b2003c00383730a6e0184031854b087601cc6c58aa30d4607dc09481bb090a11cc036816680e7009c003805701e60184031807309b6095403c8ce516a501e602c8057017602e421d854b01e6001c1b985370d4607dc094823080e705442c981b480c7015c0078ef100c601b400780730475)))) (q (q (ReplayFast.packedGroup 6 0xfdc00e413387e60072098c37b003904be2018130825b12c4811412b8082052a093c0572071048e25b87da8227030428b41018a8e200a079c2af055103be240823a81cf06a435380e70959004e03e801280b7016c10340d580b60f0a039c05b00e502160798084802f005400480170fed016e06a80ef00b61efa077c05b09ca03ba06ec3e30039036e71b85950226036c048869c80b70fec06e8675020204fc02d410181ba19d424685770a7d03ee1f4801c809704042bf8575021a03ea00dc0590096006a08fc075004e130401b81b90f4618e431d411d84c2007208bc53320f5044e2c8875c804715bc0114005800a155a085c0050ff104260028e78820f001437240e9800a099a070c0050ba50346002821c818f001423340b3800a084a050c00517d1027e00290e0813b00147dd4099800a09c2045c005025d020e002813280fb00146ce4079800a3632032c0050b2d0176002852880b71d7c29f405187ea0072025c00507fa169c12084c100f22fa403a84a90b3a0c1c57b814d01b5010e2a48564807312dc01ac4830042076477240338ac21792015c3530475007604e856d035200740234029853208ea011c4b101c5008609f83de803b111c3d44005800a0074175801d000a0b9c011805d0a6a008415c801c80431844015401d8a6a30b4068800500421b7c00e858d0b1e160c2c58108804308ec00e8535004230b40688b6505862dba00ec535003a127c00e82eb00090076011805d003a00a40198b78803b00741d685350085007629a801d006a00e4021c0d116ed00e66168035804600745bc805d1692001401a82f509c22daa01ac01d00462de402e80339692137c5bb401d874e00140198dd3003900ce00e858d0b0614d429b8029186100ae5bf8b4b09c22dba014c2e90009008e002858b0b1e008c0a48035029a049c3a640238056008c002805d0b1a163c29a858b00520bcc17782f7021a06e419d80830e622ae4059402980520c7c011800500ba163c29a858b16561cc408681b8805300142c6858f0a6e02a42c5805d0b1e00a40dc80230a6a0502015c023000a01742c6858f0a6a14dc2c58b9d1c6e1e440dc820700720502011c537098a008c2038033091a3dfc0158cca806700cc002858d0b161d2c0bf40338046101c29b84c5000a16342c785830b1600cc015803915ae12341ae8f7f05ea10bc1de4033800a14dc17982f7006600ac060403380ba160c2c5858d0b1e012a011c023005714dc002858d0b1e00ca014c10d0009008e002802305ce00e40118029000a01742c6858f0b06162c01582f70086012e5668ad509ce0d72021c5350a6e022c5ba802f8c0e3ddc0d4402b8072008c0148537098a00ac0178043162a2dac58b8607035202d442481051ae9010e29b83891626181a017c039000a16342c785830b161234175835c805700ac017831f15a500e629b80c0805f0b84002402b800a01745a48b6b16c60bc42738b76804700a429b80050476042c011802f00563c045b1402f8a6a14dc1eb402b8a6e042c5b58b17058a181c14c81168047008c0024029800a16342c1842b1ba610a2011c0930051008600285371e01007e161823a803b142c28883b6800b00bc02e85350072114400f802b000a2a7c59e8b31024638542dd801d058228bc24f8b4a803b017429b8db700962c8c00e80210c72030c56640058a6a00ac00f803908a200bc002805d0b1e162c01181490c720654104800b023a010c0288b3702b6176c70a85ef0b76076c12d805b058228bc24f8b6e80a301742c5858f0292082400581950c7216342c1853709ce019403e825b158a012c01080c306ba116c028407d80ca14d42c5805d0b1e0524104811d001618e4228805b0b7638540ad82370205019629a82c1093e182a02dc537009600840618ace808700e40028098805700e40178005008600ac29a818102ea33dc59c404380ba00bc01c85351662028467b8b4a803f001402e80650292049c0d18195029a010c00f8b47153e2af403e8b44803f007c0328127029a010c0a48195034600bc002805b02ea2cdc55d8b3500fb0c5c1638af480b7001400f8039005e00ae5548a9b0142016a00fc58b00ca068c2c68005024e0534021833b007e00740a48195007200bc39f809f0132162c2c6833b08a214d429b852b00562cdc55f8b6115aa22a4160804b02ba007c2e0820301c203a403e85af0aaa076c7e587e48057139c270802b16ca116c5b3402ba0fa16f42e3802b1582116c561409f80ba2d1c54f8abd168a041c83e4065807201740118065026a2d2a032c05d00462c8c0178b31023e2a7c29a80650072114424f82c11b6e16ec70a815a804700e4002802301332aa4273805b89c22ab422d8ab0804700e4017800500462cdc27384e11672116c59d4023807214d4017806500b6008c22880051e1e176470a85c70b763c241608a2f093e2dbc0b3907d175e2d9202dc0051652139c270805b165901960328099152e05d4590409982f61072032c05d153e2c8c0b88b3080b7116c5974039800a14d4308849716de01745a584e1099e2dfa017c00500ba163c29a858b02a600bc24b86111be62ab45a58b6f0072016c59681b102f61cc4433886509c20e1202dc05d0b1e162c0928186807306540a4805d16962cb40cb8b40805f00e4017800508c211945b784e116fd) (q (ReplayFast.packedGroup 6 0x164003803d05563a34030406d80c20284154405980e6001c0338b551a6a01645e5815b1a92156c04440599c6e0c6c02c4067800e01cc0498d490182019c2a285650b0a23dc69a815b00b22f2c40980710f11019e03980931a920e9c31e80670102151c86985651796161c0ad80fb1a6a01b403d409380e62d542ad88f71a6a001c060808980c2028402c4067857e001c7d3406180361cac08a405b803602f409440578036052408c80bd03c23362028c0070c0e06a4536802901de42941c3404d9c6a3bc406e4033828612e4059401d803600740198d1b0036039452a8dfd0c2a184c6b98a530c9213c473f404b81823bdc61740339186007600e8607006615c406983a3035100ce08e8072803b007400d80e5023623248388060803b006c2b680e5023614bc25b80611afe0a1a00dc01b000e1e74023801b000e06a43c387a480373cb4039801d0352006c604804d00ce0ee401987b30f2a0cd430e86430ce100ce0d48047027e012a00ec01b003a00cc027c09b0351012e25683348067006c0d48047000e012c2238ef8803b001c25b890700963be200dc073003608ac02784bb096e015c4798073095e019c00d8561006606a41dc85a5035a0074377805104c61d5c02d405780e612dc25c84af00ce006c2b0803303520ee47d48057035a01443ca405780e6006c11581a900ce0ee402b8051036625d202bc073003608ac4c6404f80e6019c1dc80e30351006e039801b0b4a0402020c0291df1008e014826c8037011c02780730046411c020801b000e015c04981490c722c347aa8c6502ce02245c440938036001c0608c4080af01cc76d801b00ce0ee40038ce10cc21c32011c073208e01040d4813f09ca015c04980ad02b23b4403981a900ce0ee40118a68815b01cc76d801b00ce0ee400380c10e19024e0d48007139a07b46e484b114a5015e0d4813f0036015a046ced100e5013e003801b035202343f2804f09fa02da046c01b035215b42238057800e3be2027c007003606a422387e4808301cc76880730b4a01043c9868f04821a840a8404180e60d8c020832706563b64027829b0882023407881510036001c36686b101b2063402b408d80e6006c1b18041064e013c14d84411db20c8419580870682063c05686a100af01cc23582910036019c1dc80070d9a1ac4062814f000602343f087df02461f8a027c04f008301cc1b1801b0b4a0104049836b010e033c13e879300ae3b62067c2410be1015e0398a9501260dac19e83631bda1ce435084410982036a020c68d008201cc2d2842302923b6c230805e80830cfc346863d0442164c07c401b80ae010400382a9021e006c02b8041019d043e03980570082090c2d2827d0d1201cc00382a900ce0f341d38059021d033e1b180070d66016469a404180e61694121804b04ee09f40df824703522bfc0f18dbb0082033c0588da50669043e0a48cdf196234d433b8d38809701cc2d2804b014103a62be857f15462d5471b804f01261bfa04cc16d1cd6187a02dc07300663b6400385a501d2026402b8047021e1ccc0a1805b1995043e03980330132001c0608fa9021e011a02bc05700e5043e0a48509189500ce039805700e6160476c810f0096001c0608032821f01cc2d286bb0aa20152019c0330d6903e680b836281971db477540bf81ca046c3e940b9818230da059c02b1ee502960d487d5088e2102035c14b005203bc281401d84860074032406383c21cac05c83348083090c035403184120494301400f871e06a2003c073008200c4003800f1d6d001e0038ffb0b0e0292007c3c9000e151c018806706e60ffc149822d00a62a8c34180b30932115c2308063001e078402f40318792019c00381270b0e00c47af40418792019c003822d0915001e00380410b0e04cc1ff80730d9e11ac06580be81c306a43eb86ef1a11032e37785090ae20c5205fc04107f201cc1e480670802001c2bf83730a9e032c31981e10c2e142464c4041800e01cc1e4806701f2010435f86bd0d961b8435c86b703a61b0a020c0f901c201cc7fd812b00820f24033800706e6043c05f88bd20b2078430b84cf010a142466e410f835203e403983c900ce001c08781e10c2e14240a48cda821f01cc7fd8007021e052459f85091205043e1b9800701c201cc7fd812b008203e427280b1021e22f424c8b590dde1424206410f8a9e04d207cc37300e63fec1e480e1008203e421880bf021e06a205fc54f08d602fc2b1857b026b01741408cf4821f03e428280e1016201cc00381fb0bf2194421a8ffb0522241c3ec844e81f306a407080b11ede011a070d04d00e501ee0b78d3e80b3115428a404d9d2e013402c405b84f2090437681d509d2347a02cc05900b500ce02d8bf700ce2a8c0a18032809b02c4026801b0b4e0ff412180f91c3610ac04787a107960f3487f810f01c20cb403d80090269043e70d8e370da901360588073079a090c2d3804d04f2386c31483fd048603e42d3823d164a038455a80091f6d013670d8629011e169c1fe823d1d7601340878486826b04d407d416f9a8e0f6c64740fb826203ea024c2c10091035616080d482db0b6411d4167858e08ea0b2c2cb04750576244823a82b70b3411d415986ae08ea0a9c2d10475052e1dd823a8287123c11d414187b2101209bc3d9082504d61ec8de6803b) (ReplayFast.packedGroup 6 0xc4041805b00b1002e0b7800108c237cc08e85890af61614005815d037a00c4000811d0af605bc2308589002e002c0ae815f1be6161c00f8147000205bc2308df3002e04742c2857b0016057400f81bd09320b943d382a3000205bc23084cf039a11ac013856d008e17cc0708084803f0364031400b8392034a000c16f00020bac0058047000201cc0b7846b004e15b400f87bd018a06a42658116803f011c005816f08d6112c013400b8096011c5dd8103023a16240058587011a001c604801f00ea430a00fc4b7029e03b2005c00700020514039804b02de11ac013856d02922eec39e86230cae199400584cb09d601c42198452801715b443c88d9014e219a000c04b00a2000401b800b02de11ac0468007004e15b40a2814917761cf473b817b030601ac038400b806e009408e85890b0e16140468007004e0cfc1b5808f00160c140a685d50206011c85580ed03961e1c0a74001809604742c28e3700a200045ce830480030524003808d023a16140b7858701d600940158e37102606a423580270ada1264228800102fa035c00f8cde80a338d40258007161a017a025c08d00a21a34012811d00ae00dc00382a9052202bc0b7846b004e15b43f98159008e02940d4860701860a5c7d8804a80af05c4032405180a2001c0a281d102de11ac013856d099619a4039812b008e014401384cb1aa207440b784b7018a0234751824b0d4e132c23580571e3e016e20a82e50049015e34d869f0b6a186c06f84ec80a3011c02880730f7901460d48787004f011c013807300a2001c094846b00ae259c52c8a7b027e1cec1c4838680af1f0c1f581a880a3009c028802505ca04a2028c02700b601cc0958d5116ae02bc0ca8047069e137426c8d4f000e048c046858500ae040c02884c702aa01dc17582df06aa42845e68139033e069c6868c191026172c51a81f1128501464b3844714f5009e02d808d00a21a34013405b808e016c06e81150166026c2c2858701e20144003807903b2056404980d5004a00a40a580eb00ce34da03cc05b022a02cc06e809b01e2001c02880471a2e2d0c0a580cc80b705bc235805b12ce02240238a7b03b212dc5a18df080b705bc24c804700b6040c17582e5215600940468077083603b202dcdf3023a16242c2803100b501de0d483eb14d9016e0a4811900b501ce059811480d303fc1b1802480cf42ac6d4876080cb024454a8e3702ed015e2c48df300ae019c45a803080b3106c65c4037806e007c0a98bc8806f34dc0b38bcc804f0564012401182b21cd2005c0110016126200ac159005d00460058019019e01da005c0f9024e03740058585013615f409684610a4e0ec42a680588017004400a800b087603e4013801919ea058401b80bb00f100de01b83b104222b7c04e40378016058400c801119ea049c2a6402781f2118401380af00f9009e00c8081000e01cc1d78037084e03e4358813108c2147c03f8027017e01940b9825d0d65019603480970282019407980fc806f0254047803701f2118404a807d80b201f2041c70701cd01f60a4805e806f009c01b407381ba37e456f808301f201f4045807f00e6016408e40738b1203cc03980af00bd03e606e80f90b0a15ec2c481350116020c03e807f00e602bc298413581ba03e408a8135076207f428c413580b20452000c439000104b604e8058800322a407f8c1d1a4234040008ce8819f001c35840cd819a295205fc0cf017e35746ac812d0296056a05fc0cf017e356c0b28bd4817f04b401481348153161c2c480a88037006c05f4187803612ca039c01b08e1018e00d80628087010c039418580361dba0c1c01b0c01060600d85ec82ff006c304417b803613d20bcc01b0e5505de00d81b682eb006c40a417380362bea0b8c01b0bcd05be341807282db006c4054101820201ca0aec59b00e5056e00d824882a3006c7e1414f803618ca0a1cf2b00e504d600d89808267006c36c412d80360932095c01b038104a68228072824f006c84e4125a0d601ca091ced700e504767548072822b2a74039410f879e01ca07cc56300e503ce2ae807281e3168c03940e58a9201ca071c54700e503762a2807281b70f4c03940d580360392069c01b04ad033e00d8254818b006c3bd40c380361de205ec01b0f0502ce2498072815f006c0f040ad8ac201ca04dc56700e5024e00d8a1a8113006c50e407b8ab601ca038c01b0c2d01b6039846b07aa0572030c01b01ca00d4299856d1d4e04b44624059803608b2024c01d1065010600e86fa807f4354039403d803a1faa012c073007a00946708059092606a4023813f00c10096039803d008201cc003803d079e01b46a4863905be0bac69a8bcb004a030c6a28c69071206a4023806107d61e7a012c073004a00f41e78d45007e31a41c480490b860352036c073102200f2033c01b06c202ba030c01b008e1f0c30487bd1a2a132c0e08d4a80b301646a480f5008d0166039803d0083124c822403d80e6010401e800700b22f2c71b8ea90b0e16244038bf480b301cc01e8007008235140b28d3505023aa42c480f28083006c65a803d1a8a06a40468007018212cc634814b1eed00f60398ed1003632d4003806718d200f42598059008234d202cc0070036011c0d48b0d0c6604fc670403d80b2001c0338b55007a2fd4036403d80ce))) (q (ReplayFast.packedGroup 5 0x267ce8334800b06a40928335007600142fa8fa30f8500160368022800302340004003803a20da000c007008e06a40008113088e002a000c04b002e0004001800d000a087c2308005043e058c8648aa30086161c2c486af000e0aec61c85d5002a0014072802700de041a000c001021e002400280031546003400080130036007c1d68fdd156e02aa00fc217018d004e001801280370e940004013800201ec55180130142007a009c0af004d002605180d28007003400180131c6e00047008dd31de200240124013800a000406d80b30056010a001c001021e000a005c0c10061000e000800b2092000c018800b069e000c0228001077214bc07784b70026181c8388d55096e0354303803d006a006a009c0290131002e0128007018205640d48607005e002c00940158d1a02bc01287f30d65003600a8001074e0eb4087804d006e0032026c57b0201003615f800d00a62e440888bce802b0324000810f002a0eb401b82ec802b0134000810f004a1acc0b38014809b0324000810f000a028c02580d302b9012e1d68000802b0004087863d004a0e9c00383b9002a100c61980fb095e133c7f286f91a790056000810f000e030400a8c64806f0014043818502b900c60a786468027053c61740058002043c002400986361aca002c009011a00140008013015e007c09d8f3280270024012808d000a009c08f86b28013023400480dd000a0d3c1b1868d01d2100c01384c100ea0f0425487fb06f2004a015c10d01522fd200cc1a90023011c05e878701890026000810f011a00241b180250022040c8838f5b200600aa004c047000a0024018816b02d2021c00c82be8063100c55180010062028403a84c100f62e8c3339108806302bc24c874e805700940ac815b06050046015806902b2055c51c40098002002417b849880130434002800917ea050a004c001021e3bc2002c0070009000e00080db1c6e3bc402a8e0100a6374c02680810012003401290ef000600441848332804f0524284817919ad007e3598024800b001400bc10f000100160468004801700a425b8380800b00140178ef917ee056425b81a9006a0542002c00101820ee46178133029e061c01483910c5e194406581a8800304742c28589000200140e1800b006205c45808956801700040b7800b08c21262005c11d0af6001400080e300e6027c0988027011a441c00381450ada070c0b7845d120e16ac6df80f708120df40b58087061204dc0578d2f1a32343c0c0816c800b000408e85890af61614046816f01c6009c23081cd1be6133c005821b076a08641d880d11a9a0014084805d004a021c0de8343006e) (q (ReplayFast.packedGroup 4 0x60078009008e11ac00181a9003214cc0ec80330bba001400380011481001e299800d147a04bc4f04005921223d40908250800300040854003800a000c0234005800a06a400c8533008e1e5400587c2800b00140098700800b001c00c8013008e076402480150296001c02481a9016a001400c4015800e06a400c80130092011c05a81d9002a046c002c0050f65005600381a9009202d400480150171004e00080070036002400a846b003206a402384ab069e007425b8012803b04fc004846b00523ff200dc00908d606a400c8047027e006c003860702b200e2001c1a9003a1e1c001401d835204fc004846b003700a41c34017802e031400b81a908a2011c3e184cb0ada03d488d811680030004004401783520fac023401181660022006c56d09921bca001c007000500260d48011001a005c0d4801b001212dc3e1812f0669002600d8017001a06a474680b10011006e483804e802f30240d48047002e02f4062856d0059005e0038047181205140d4803f002e1f0c17f8034802f13dc19a400d800e005c0d4800d016a0514023873b0f8603140bf856d000a053c88d900a801b011c00681a8802f001c020400181e6000200ac0ad0001004e001803d00c20122006c7010f0e1c22005c56d0065001600e800102ea011c0d480051812) (ReplayFast.packedGroup 2 0x8011002e000c023856d027a1ef2001c01714f6011c0d48019004218546fe81051e4d00060d48047000213f405b84e4800300040078047000606a400c853303b200cc0028149015e001c08c89091932041437340078032002402381d9035211ac299800d0f7d00160588e8d0f29))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22765 : (runProg 6 (evenMask 217) (s22765,get4 s22765 0) p22765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h15 h28 h30 h46 h56 h64 h76 h80 h84 h90 h93 h99 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s22765 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4968 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5613 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2393 126),(R Z6934 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3574⟩,⟨⟨(R u71 Z322 71),(R Z5089 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5864 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u56 Z2678 56),(R (R Z7297 u28 28) u80 80),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3866⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R Z5262 u114 114),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨Z1899,Z6272,Z1899,Z1899⟩,⟨(R u57 Z2944 57),Z7607,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4745 u12 12) u76 76) u114 114)⟩,⟨⟨Z989,(R Z5437 u114 114),Z989,Z989⟩,⟨(R u121 Z2126 121),(R Z6733 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3199 126),(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4995,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1389,(R Z5652 u127 127),Z1389,Z1389⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7053 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3658⟩,⟨⟨(R u65 Z418 65),(R Z5122 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1749,Z5988,Z1749,Z1749⟩,⟨Z2723,(R Z7412 u80 80),Z2723,Z2723⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R Z5333 u90 90) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1951,Z6350,Z1951,Z1951⟩,⟨(R u121 Z2960 121),Z7707,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4763 u12 12) u76 76) u84 84)⟩,⟨⟨Z1105,(R (R Z5498 u114 114) u127 127),Z1105,Z1105⟩,⟨Z2187,Z6795,Z2187,Z2187⟩,(R Z3235 u64 64),(R (R (R Z4864 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5036 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u126 Z1541 126),(R (R Z5742 u114 114) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2561,(R Z7085 u28 28),Z2561,Z2561⟩,Z3756⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5150 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1818,Z6094,Z1818,Z1818⟩,⟨(R u126 Z2818 126),(R Z7475 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4392 u93 93)⟩,⟨⟨Z882,(R (R Z5367 u90 90) u114 114),Z882,Z882⟩,⟨(R u71 Z2012 71),Z6486,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3029 57),(R Z7756 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4792 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z1165 71),(R (R Z5531 u93 93) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,Z6835,Z2259,Z2259⟩,Z3357,(R (R (R Z4892 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5065 u84 84),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5824 u114 114) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2649 99),Z7124,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3806⟩,⟨⟨Z652,(R (R Z5183 u84 84) u117 117),Z652,Z652⟩,⟨(R u99 Z1848 99),(R Z6176 u80 80),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u56 Z2888 56),(R Z7526 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4692 u114 114) u127 127)⟩,⟨⟨Z958,(R (R (R Z5407 u90 90) u114 114) u127 127),Z958,Z958⟩,⟨Z2074,Z6610,Z2074,Z2074⟩,⟨Z3117,Z7813,Z3117,Z3117⟩,(R (R (R Z4815 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5573 u93 93) u114 114) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2319 u46 46),Z6879,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3512,(R Z4931 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4975 u93 93) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1364 u28 28),Z5627,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2404,(R Z6942 u80 80),Z2404,Z2404⟩,Z3591⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z5105 u84 84) u93 93),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5890,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2682,(R Z7305 u80 80),Z2682,Z2682⟩,Z3875⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R (R Z5302 u114 114) u127 127),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R Z1923 u117 117),Z6292,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2948 57),Z7630,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4750 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5453 u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2151,(R Z6738 u28 28),Z2151,Z2151⟩,(R u126 Z3203 126),(R (R Z4842 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5005,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1393,Z5691,Z1393,Z1393⟩,⟨(R Z2503 u80 80),Z7063,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3707⟩,⟨⟨(R u65 Z427 65),(R Z5127 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1759 u114 114),Z6010,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2740,(R Z7430 u80 80),Z2740,Z2740⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1962,Z6382,Z1962,Z1962⟩,⟨(R u121 Z2964 121),(R Z7733 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4768 u12 12) u76 76) u90 90)⟩,⟨⟨Z1116,(R Z5510 u93 93),Z1116,Z1116⟩,⟨(R u107 Z2222 107),Z6804,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R (R Z3315 u120 120) u127 127),(R (R (R Z4877 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z5041 u127 127),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1554,(R Z5767 u127 127),Z1554,Z1554⟩,⟨Z2582,Z7091,Z2582,Z2582⟩,Z3764⟩,⟨⟨Z493,(R (R Z5156 u84 84) u127 127),Z493,Z493⟩,⟨Z1832,(R Z6112 u80 80),Z1832,Z1832⟩,⟨(R u56 Z2827 56),(R Z7486 u80 80),(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5380 u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6518,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z3048 121),(R Z7761 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4797 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z1172 71),(R (R Z5541 u93 93) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2271 107),(R Z6840 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3375,(R (R (R Z4903 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨Z287,(R (R Z5069 u84 84) u117 117),Z287,Z287⟩,⟨Z1634,(R (R Z5839 u114 114) u117 117),Z1634,Z1634⟩,⟨Z2661,(R Z7132 u28 28),Z2661,Z2661⟩,Z3829⟩,⟨⟨Z663,(R (R (R Z5189 u84 84) u117 117) u127 127),Z663,Z663⟩,⟨(R u99 Z1853 99),Z6200,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R u56 Z2899 56) u64 64),Z7541,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,(R Z4716 u117 117)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5413 u90 90) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z2080 u120 120),Z6666,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3121,Z7848,Z3121,Z3121⟩,(R (R (R (R Z4820 u12 12) u76 76) u93 93) u114 114)⟩,⟨⟨Z1235,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1235,Z1235⟩,⟨Z2342,Z6887,Z2342,Z2342⟩,Z3524,(R Z4941 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4980,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1373,Z5633,Z1373,Z1373⟩,⟨(R u107 Z2438 107),(R Z6992 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3613⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1712,Z5964,Z1712,Z1712⟩,⟨Z2686,(R Z7360 u28 28),Z2686,Z2686⟩,Z3879⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z5314 u90 90),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z1930,(R Z6328 u80 80),Z1930,Z1930⟩,⟨(R u121 Z2952 121),(R Z7650 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5465,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2162 u46 46),(R Z6754 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u126 Z3207 126),(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5014,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5703 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2507,(R Z7073 u80 80),Z2507,Z2507⟩,Z3713⟩,⟨⟨Z440,(R Z5136 u84 84),Z440,Z440⟩,⟨(R Z1763 u114 114),Z6026,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z7445 u28 28) u80 80),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R (R (R Z4028 u12 12) u76 76) u114 114)⟩,⟨⟨(R u65 Z853 65),(R Z5345 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1971,Z6406,Z1971,Z1971⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7740 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z1124,(R (R Z5515 u93 93) u114 114),Z1124,Z1124⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6810,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,Z3331,(R (R (R Z4882 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5047 u117 117),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u15 Z1569 15),(R Z5773 u127 127),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2613,Z7099,Z2613,Z2613⟩,Z3780⟩,⟨⟨Z606,(R (R Z5172 u84 84) u114 114),Z606,Z606⟩,⟨Z1836,(R Z6131 u28 28),Z1836,Z1836⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7498,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4576 u117 117)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5396 u90 90) u127 127),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2041,(R Z6535 u28 28),Z2041,Z2041⟩,⟨Z3071,(R Z7765 u28 28),Z3071,Z3071⟩,(R (R Z4803 u12 12) u76 76)⟩,⟨⟨Z1182,(R Z5549 u93 93),Z1182,Z1182⟩,⟨Z2279,(R Z6846 u28 28),Z2279,Z2279⟩,Z3456,(R Z4909 u84 84)⟩⟩,⟨⟨⟨Z291,(R (R Z5075 u84 84) u90 90),Z291,Z291⟩,⟨Z1643,(R Z5848 u117 117),Z1643,Z1643⟩,⟨Z2669,Z7169,Z2669,Z2669⟩,Z3854⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5207 u90 90) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1860,Z6232,Z1860,Z1860⟩,⟨(R u57 Z2933 57),Z7566,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z973,(R Z5421 u93 93),Z973,Z973⟩,⟨(R u57 Z2089 57),Z6683,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127)⟩,⟨⟨(R u57 Z1248 57),(R Z5592 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2377 126),Z6892,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3550,(R Z4947 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4985 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1381,(R Z5641 u114 114),Z1381,Z1381⟩,⟨Z2463,(R Z6997 u28 28),Z2463,Z2463⟩,Z3618⟩,⟨⟨Z387,(R Z5117 u84 84),Z387,Z387⟩,⟨Z1726,Z5976,Z1726,Z1726⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z7400 u80 80),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3883⟩,⟨⟨(R u15 Z768 15),(R (R Z5326 u90 90) u127 127),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1943,(R Z6340 u80 80),Z1943,Z1943⟩,⟨(R u121 Z2956 121),(R Z7694 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4758 u12 12) u76 76) u84 84)⟩,⟨⟨Z1079,Z5486,Z1079,Z1079⟩,⟨Z2180,(R (R Z6783 u28 28) u80 80),Z2180,Z2180⟩,Z3231,(R (R Z4860 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5029,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1461,Z5733,Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R Z7079 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3735⟩,⟨⟨Z473,(R (R Z5142 u84 84) u114 114),Z473,Z473⟩,⟨(R u107 (R u99 Z1799 99) 107),Z6046,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z7450 u28 28) u80 80),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R (R Z4168 u84 84) u114 114)⟩,⟨⟨Z864,(R (R Z5351 u90 90) u127 127),Z864,Z864⟩,⟨Z1975,Z6442,Z1975,Z1975⟩,⟨Z3018,(R Z7745 u28 28),Z3018,Z3018⟩,(R (R (R Z4787 u12 12) u76 76) u90 90)⟩,⟨⟨Z1128,(R Z5522 u93 93),Z1128,Z1128⟩,⟨Z2242,Z6816,Z2242,Z2242⟩,Z3341,(R (R Z4887 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5053 u117 117) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5782 u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2643,Z7114,Z2643,Z2643⟩,Z3787⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z5178 u84 84) u114 114),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1844,Z6162,Z1844,Z1844⟩,⟨(R u56 Z2881 56),Z7518,(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R Z4652 u114 114)⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z5401 u90 90),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z2058,(R Z6560 u28 28),Z2058,Z2058⟩,⟨(R (R Z3097 u28 28) u64 64),Z7771,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4811 u12 12) u76 76)⟩,⟨⟨(R u56 Z1200 56),(R (R Z5566 u93 93) u114 114),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2295,Z6859,Z2295,Z2295⟩,Z3500,(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨Z295,(R (R Z5083 u84 84) u90 90),Z295,Z295⟩,⟨(R Z1656 u80 80),(R Z5855 u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u56 Z2673 56),(R Z7217 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3861⟩,⟨⟨(R Z701 u80 80),(R Z5241 u114 114),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1870,Z6248,Z1870,Z1870⟩,⟨(R u57 Z2940 57),(R Z7592 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨Z980,(R Z5429 u93 93),Z980,Z980⟩,⟨(R u121 Z2119 121),Z6698,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),Z5609,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2386 126),(R Z6922 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3568,Z4958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4969 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1341,Z5615,Z1341,Z1341⟩,⟨(R u126 Z2394 126),(R (R Z6936 u28 28) u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3575⟩,⟨⟨(R u71 Z325 71),(R (R Z5101 u84 84) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1692 65),(R (R Z5865 u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2679 56),(R Z7298 u80 80),(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3868⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R Z5288 u117 117),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z1902,Z6276,Z1902,Z1902⟩,⟨(R u57 Z2945 57),Z7608,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R Z996 u28 28),Z5438,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 Z2128 121),Z6734,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3200 126),(R (R (R Z4837 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4996 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1390,Z5661,Z1390,Z1390⟩,⟨(R (R Z2480 u46 46) u64 64),Z7056,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3661⟩,⟨⟨(R u65 Z421 65),(R (R Z5123 u84 84) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1751,(R Z5992 u28 28),Z1751,Z1751⟩,⟨Z2729,(R (R Z7413 u28 28) u80 80),Z2729,Z2729⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5334 u90 90) u93 93) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,Z6358,Z1954,Z1954⟩,⟨(R u121 Z2961 121),Z7708,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117)⟩,⟨⟨Z1108,(R Z5502 u127 127),Z1108,Z1108⟩,⟨Z2188,(R Z6796 u28 28),Z2188,Z2188⟩,(R u126 Z3302 126),(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5037,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 Z1542 126),(R Z5743 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2576,Z7086,Z2576,Z2576⟩,Z3759⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5151 u84 84) u114 114),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1829,Z6098,Z1829,Z1829⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),(R Z7481 u80 80),(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩,(R (R Z4400 u93 93) u114 114)⟩,⟨⟨Z885,(R (R Z5372 u90 90) u127 127),Z885,Z885⟩,⟨(R u71 Z2013 71),(R Z6495 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),(R Z7757 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114)⟩,⟨⟨(R u71 Z1167 71),(R Z5535 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6836,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,Z3359,(R (R (R (R Z4893 u12 12) u76 76) u114 114) u127 127)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z5066 u84 84),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5827 u114 114) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u99 Z2655 99),(R Z7128 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3826⟩,⟨⟨Z653,(R Z5185 u84 84),Z653,Z653⟩,⟨(R u99 Z1849 99),Z6184,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u56 Z2891 56),(R Z7527 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩,(R Z4696 u117 117)⟩,⟨⟨Z961,(R (R Z5408 u90 90) u117 117),Z961,Z961⟩,⟨(R Z2077 u120 120),Z6614,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3118,Z7835,Z3118,Z3118⟩,(R (R (R Z4816 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R Z1231 u84 84) u120 120),(R (R Z5575 u93 93) u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2320 u46 46),Z6881,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3515,(R Z4936 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4977 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1369,Z5630,Z1369,Z1369⟩,⟨(R u15 Z2417 15),(R Z6949 u28 28),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3593⟩,⟨⟨(R u71 Z361 71),(R (R Z5108 u84 84) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5947,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u56 Z2683 56),Z7328,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3876⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R Z5303 u117 117),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨Z1924,(R Z6300 u80 80),Z1924,Z1924⟩,⟨(R u121 Z2949 121),(R Z7633 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5457,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R Z2157 u46 46),Z6739,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u126 Z3204 126),(R (R (R Z4843 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5010,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1427,(R Z5696 u114 114),Z1427,Z1427⟩,⟨(R Z2504 u80 80),Z7064,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3708⟩,⟨⟨(R u65 Z430 65),(R Z5128 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1760,Z6020,Z1760,Z1760⟩,⟨Z2741,(R (R Z7434 u28 28) u80 80),Z2741,Z2741⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z5340 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1963,Z6386,Z1963,Z1963⟩,⟨Z2965,(R Z7736 u28 28),Z2965,Z2965⟩,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z1118,(R Z5511 u93 93),Z1118,Z1118⟩,⟨(R u107 (R u99 Z2223 99) 107),Z6805,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,Z3319,(R (R Z4878 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R (R Z5043 u114 114) u117 117),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨Z1557,(R Z5768 u114 114),Z1557,Z1557⟩,⟨Z2584,Z7093,Z2584,Z2584⟩,Z3775⟩,⟨⟨(R u107 Z535 107),(R (R Z5166 u84 84) u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1833,Z6114,Z1833,Z1833⟩,⟨(R u56 Z2830 56),Z7490,(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z4448 u114 114)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5381 u90 90) u127 127),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6526,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7762 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127)⟩,⟨⟨(R u71 Z1174 71),(R Z5544 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2273 107),(R Z6843 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3378,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨Z288,(R Z5071 u84 84),Z288,Z288⟩,⟨Z1637,(R Z5841 u114 114),Z1637,Z1637⟩,⟨Z2666,Z7141,Z2666,Z2666⟩,Z3830⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5192 u84 84) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u99 Z1854 99),Z6212,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7557,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R (R (R Z4733 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z2081 u120 120),Z6674,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3124,Z7849,Z3124,Z3124⟩,(R (R (R Z4821 u12 12) u76 76) u93 93)⟩,⟨⟨(R u57 Z1239 57),(R (R Z5586 u93 93) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2344,Z6889,Z2344,Z2344⟩,Z3545,(R Z4942 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4981,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1375,Z5636,Z1375,Z1375⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6993 u28 28),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3614⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1718,Z5968,Z1718,Z1718⟩,⟨Z2700,Z7366,Z2700,Z2700⟩,Z3880⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R Z5319 u90 90),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z1931,(R Z6330 u80 80),Z1931,Z1931⟩,⟨(R u121 Z2953 121),(R Z7688 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4755 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5466,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2173,(R Z6779 u80 80),Z2173,Z2173⟩,(R u126 Z3208 126),(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5015 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5707 u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2509 57),(R Z7076 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3715⟩,⟨⟨Z446,(R (R Z5137 u84 84) u127 127),Z446,Z446⟩,⟨(R Z1764 u114 114),Z6032,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u62 Z2777 62),(R (R Z7447 u28 28) u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R (R Z4048 u12 12) u76 76) u127 127)⟩,⟨⟨(R u65 Z854 65),(R (R Z5346 u90 90) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1972,(R Z6412 u28 28),Z1972,Z1972⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7742 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R (R Z4784 u12 12) u76 76) u90 90)⟩,⟨⟨Z1125,(R Z5516 u93 93),Z1125,Z1125⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6813,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,Z3333,(R (R (R Z4883 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5049,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1584,(R (R Z5775 u114 114) u117 117),Z1584,Z1584⟩,⟨(R Z2634 u35 35),Z7102,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3783⟩,⟨⟨Z609,(R (R Z5174 u84 84) u117 117),Z609,Z609⟩,⟨Z1837,Z6138,Z1837,Z1837⟩,⟨(R (R Z2874 u117 117) u120 120),Z7499,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4628 u114 114)⟩,⟨⟨Z917,(R (R Z5397 u90 90) u114 114),Z917,Z917⟩,⟨(R u56 Z2042 56),(R Z6536 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3092 u64 64),(R Z7766 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4806 u12 12) u76 76)⟩,⟨⟨Z1193,(R (R Z5550 u93 93) u127 127),Z1193,Z1193⟩,⟨Z2282,(R Z6847 u28 28),Z2282,Z2282⟩,Z3458,(R Z4911 u84 84)⟩⟩,⟨⟨⟨Z292,(R (R Z5078 u84 84) u90 90),Z292,Z292⟩,⟨Z1650,(R (R Z5849 u117 117) u127 127),Z1650,Z1650⟩,⟨Z2670,Z7184,Z2670,Z2670⟩,Z3858⟩,⟨⟨Z683,(R Z5216 u114 114),Z683,Z683⟩,⟨Z1862,(R Z6236 u80 80),Z1862,Z1862⟩,⟨(R u57 Z2937 57),(R Z7578 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R (R Z4737 u12 12) u76 76) u93 93)⟩,⟨⟨Z974,(R Z5424 u93 93),Z974,Z974⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6686,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R u121 Z1276 121),Z5596,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2380 126),Z6897,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3563,(R Z4950 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4986,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1384,(R (R Z5642 u114 114) u127 127),Z1384,Z1384⟩,⟨Z2472,(R Z6999 u28 28),Z2472,Z2472⟩,Z3619⟩,⟨⟨(R u1 Z389 1),(R Z5119 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1729,Z5978,Z1729,Z1729⟩,⟨(R (R Z2716 u84 84) u114 114),(R (R Z7401 u28 28) u80 80),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3884⟩,⟨⟨Z774,(R (R Z5327 u90 90) u93 93),Z774,Z774⟩,⟨(R Z1945 u46 46),(R Z6342 u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2957 121),(R Z7695 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4760 u12 12) u76 76) u84 84)⟩,⟨⟨Z1082,(R Z5487 u127 127),Z1082,Z1082⟩,⟨Z2183,(R Z6789 u80 80),Z2183,Z2183⟩,(R Z3232 u64 64),(R (R Z4861 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5032 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1469 u30 30),Z5736,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2547 121),(R Z7080 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3737⟩,⟨⟨Z484,(R Z5146 u84 84),Z484,Z484⟩,⟨(R u107 (R u99 Z1805 99) 107),Z6050,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z7451 u28 28) u80 80),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z4184 u84 84)⟩,⟨⟨Z875,(R (R Z5357 u90 90) u114 114),Z875,Z875⟩,⟨Z1976,Z6446,Z1976,Z1976⟩,⟨(R u57 Z3019 57),(R Z7746 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4788 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z1158 71),(R Z5524 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,(R Z6829 u28 28),Z2253,Z2253⟩,Z3351,(R (R (R Z4888 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5056 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1606,(R (R Z5785 u117 117) u127 127),Z1606,Z1606⟩,⟨(R u99 Z2645 99),(R Z7118 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3789⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R (R Z5179 u84 84) u114 114) u117 117),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u99 Z1845 99),Z6164,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u56 Z2882 56),Z7520,(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z4656⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R Z5402 u90 90) u127 127),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z2061,(R Z6562 u28 28),Z2061,Z2061⟩,⟨Z3114,Z7787,Z3114,Z3114⟩,(R (R (R Z4812 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R Z1203 u8 8) u23 23),(R Z5567 u93 93),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨Z2310,Z6861,Z2310,Z2310⟩,Z3501,(R Z4919 u84 84)⟩⟩,⟨⟨⟨Z296,(R (R Z5086 u84 84) u90 90),Z296,Z296⟩,⟨(R Z1657 u80 80),(R (R Z5856 u114 114) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2675,(R Z7248 u28 28),Z2675,Z2675⟩,Z3862⟩,⟨⟨(R Z702 u80 80),(R Z5243 u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1871,Z6252,Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R Z7593 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z982,(R (R Z5430 u93 93) u127 127),Z982,Z982⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6702,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3195 126),(R (R (R Z4832 u12 12) u76 76) u114 114)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z5610,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2388 126),Z6923,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3569,Z4959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4972 u93 93),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1358,(R Z5616 u127 127),Z1358,Z1358⟩,⟨Z2396,(R Z6937 u80 80),Z2396,Z2396⟩,Z3579⟩,⟨⟨(R u71 Z326 71),(R (R Z5102 u84 84) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1694 65),(R Z5868 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,(R Z7302 u80 80),Z2680,Z2680⟩,Z3873⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R Z5292 u114 114),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨Z1919,Z6284,Z1919,Z1919⟩,⟨(R u57 Z2946 57),Z7623,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4747 u12 12) u76 76) u117 117)⟩,⟨⟨Z1023,Z5441,Z1023,Z1023⟩,⟨Z2136,Z6735,Z2136,Z2136⟩,(R u126 Z3201 126),(R (R Z4838 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5000,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1391,Z5685,Z1391,Z1391⟩,⟨Z2501,(R Z7058 u28 28),Z2501,Z2501⟩,Z3675⟩,⟨⟨(R u65 Z422 65),(R Z5125 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1753,Z5998,Z1753,Z1753⟩,⟨Z2732,(R Z7419 u80 80),Z2732,Z2732⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z5335 u90 90) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,(R Z6364 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z7723,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4766 u12 12) u76 76) u84 84)⟩,⟨⟨Z1110,(R Z5508 u127 127),Z1110,Z1110⟩,⟨(R u107 (R u99 Z2217 99) 107),Z6801,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,(R u126 Z3303 126),(R (R (R Z4867 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5038 u117 117),Z141,Z141⟩,⟨(R u126 Z1546 126),(R Z5746 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2579,Z7087,Z2579,Z2579⟩,Z3762⟩,⟨⟨(R Z491 u90 90),(R (R Z5153 u84 84) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1830,Z6108,Z1830,Z1830⟩,⟨Z2825,(R Z7484 u80 80),Z2825,Z2825⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z887,(R Z5375 u90 90),Z887,Z887⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6502,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z3046 121),(R Z7759 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4794 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z1169 71),(R (R Z5536 u93 93) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2269 107),Z6837,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3372,(R (R (R Z4899 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5067 u84 84) u114 114),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5834 u117 117) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2658 99),(R Z7129 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3827⟩,⟨⟨Z654,(R (R Z5186 u84 84) u127 127),Z654,Z654⟩,⟨(R u99 Z1850 99),Z6188,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u56 Z2894 56),(R Z7529 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z4704⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5410 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2078,Z6622,Z2078,Z2078⟩,⟨Z3119,Z7844,Z3119,Z3119⟩,(R (R (R Z4818 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5576 u93 93) u114 114) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2325,Z6884,Z2325,Z2325⟩,Z3519,(R Z4937 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4978 u93 93) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1370,(R Z5631 u127 127),Z1370,Z1370⟩,⟨(R u107 Z2428 107),(R Z6972 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3595⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5109 u84 84) u93 93) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5959,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u56 Z2684 56),(R Z7343 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3877⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R Z5306 u127 127),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1925,(R Z6304 u80 80),Z1925,Z1925⟩,⟨(R u121 Z2950 121),(R Z7648 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90)⟩,⟨⟨(R Z1070 u93 93),(R Z5458 u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2159 u46 46),Z6743,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u126 Z3205 126),(R (R Z4847 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5011 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5697 u114 114) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2505 u80 80),(R Z7070 u80 80),(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3710⟩,⟨⟨(R u65 Z431 65),(R (R Z5132 u84 84) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1761 u114 114),Z6022,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2744,(R Z7440 u80 80),Z2744,Z2744⟩,(R (R Z4000 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5341 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1966,Z6394,Z1966,Z1966⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7737 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z1119,(R Z5513 u93 93),Z1119,Z1119⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6807,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,Z3325,(R (R (R Z4879 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z5045 u114 114),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1560,Z5769,Z1560,Z1560⟩,⟨Z2585,Z7096,Z2585,Z2585⟩,Z3776⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5170 u84 84),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1834,Z6126,Z1834,Z1834⟩,⟨Z2836,(R Z7491 u28 28),Z2836,Z2836⟩,(R Z4532 u114 114)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5393 u90 90) u117 117),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2023 71),Z6530,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R Z7763 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4799 u12 12) u76 76) u93 93)⟩,⟨⟨(R u71 Z1175 71),(R (R Z5545 u93 93) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2274 107),(R Z6844 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3415,(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨⟨Z289,(R (R Z5072 u84 84) u127 127),Z289,Z289⟩,⟨Z1639,(R (R Z5842 u114 114) u127 127),Z1639,Z1639⟩,⟨(R u56 Z2667 56),Z7159,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3832⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5201 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1857,Z6224,Z1857,Z1857⟩,⟨(R (R u56 Z2903 56) u64 64),Z7559,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R Z969 u67 67),(R (R Z5417 u90 90) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z2082 u120 120),Z6678,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u62 (R u57 Z3125 57) 62),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117)⟩,⟨⟨(R u57 Z1242 57),Z5588,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2345,Z6890,Z2345,Z2345⟩,Z3546,(R Z4944 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4983,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1376,(R Z5637 u127 127),Z1376,Z1376⟩,⟨Z2459,(R Z6995 u28 28),Z2459,Z2459⟩,Z3615⟩,⟨⟨(R u71 Z370 71),(R Z5115 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1723,(R Z5972 u80 80),Z1723,Z1723⟩,⟨(R (R Z2713 u114 114) u120 120),Z7390,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3881⟩,⟨⟨(R u15 Z761 15),(R Z5320 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1936,(R Z6334 u80 80),Z1936,Z1936⟩,⟨(R u121 Z2954 121),(R Z7692 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4756 u12 12) u76 76) u84 84)⟩,⟨⟨Z1076,Z5471,Z1076,Z1076⟩,⟨Z2175,(R Z6780 u80 80),Z2175,Z2175⟩,(R u126 Z3209 126),(R (R (R Z4853 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5019,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5716 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2512 57),(R Z7077 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3732⟩,⟨⟨Z459,(R Z5138 u84 84),Z459,Z459⟩,⟨(R u107 (R u99 Z1793 99) 107),Z6040,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u62 Z2780 62),(R (R Z7448 u28 28) u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4092⟩,⟨⟨(R u65 Z856 65),(R Z5347 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1973,Z6418,Z1973,Z1973⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7743 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93)⟩,⟨⟨Z1126,(R Z5519 u93 93),Z1126,Z1126⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6814,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,Z3335,(R (R Z4884 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z5050 u127 127),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5778 u114 114) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2635,Z7103,Z2635,Z2635⟩,Z3784⟩,⟨⟨(R u15 Z615 15),(R Z5176 u84 84),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1838,Z6150,Z1838,Z1838⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7502 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4632⟩,⟨⟨Z921,(R Z5398 u90 90),Z921,Z921⟩,⟨(R u56 Z2044 56),(R Z6552 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7767 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R (R Z4807 u12 12) u76 76) u114 114)⟩,⟨⟨(R u56 Z1195 56),(R Z5559 u93 93),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2285,Z6851,Z2285,Z2285⟩,Z3489,(R Z4914 u84 84)⟩⟩,⟨⟨⟨Z293,(R (R Z5081 u84 84) u90 90),Z293,Z293⟩,⟨(R Z1653 u80 80),(R Z5852 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u56 Z2671 56),(R Z7198 u80 80),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3859⟩,⟨⟨(R Z699 u80 80),(R (R Z5229 u93 93) u114 114),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1863,Z6240,Z1863,Z1863⟩,⟨(R u57 Z2938 57),Z7585,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z976,(R (R Z5425 u93 93) u114 114),Z976,Z976⟩,⟨(R u121 Z2115 121),Z6690,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R u121 Z1277 121),(R Z5602 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2382 126),Z6898,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3564,(R (R Z4951 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4989,Z35,Z35⟩,⟨Z1387,(R Z5646 u127 127),Z1387,Z1387⟩,⟨(R (R Z2475 u46 46) u64 64),Z7011,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3620⟩,⟨⟨(R u1 Z392 1),(R Z5120 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1740,Z5984,Z1740,Z1740⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7407 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3885⟩,⟨⟨Z811,(R (R Z5328 u90 90) u93 93),Z811,Z811⟩,⟨(R Z1948 u46 46),(R Z6343 u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2958 121),(R Z7696 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4761 u12 12) u76 76) u84 84)⟩,⟨⟨Z1088,(R Z5493 u127 127),Z1088,Z1088⟩,⟨Z2185,(R Z6791 u80 80),Z2185,Z2185⟩,(R Z3233 u64 64),(R (R (R Z4862 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5034,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1470 u30 30),(R (R Z5739 u114 114) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2548 121),Z7082,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3738⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5147 u84 84) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z6058,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u62 Z2789 62),(R Z7457 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4232 u114 114)⟩,⟨⟨Z877,(R Z5361 u90 90),Z877,Z877⟩,⟨(R u71 Z2007 71),Z6450,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),(R Z7747 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4789 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z1161 71),(R Z5525 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,Z6831,Z2254,Z2254⟩,Z3352,(R (R (R Z4889 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5059 u84 84) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1614,(R Z5788 u127 127),Z1614,Z1614⟩,⟨Z2646,Z7120,Z2646,Z2646⟩,Z3801⟩,⟨⟨(R Z650 u93 93),(R (R Z5181 u84 84) u114 114),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u99 Z1846 99),Z6166,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u56 Z2884 56),Z7521,(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R Z4680 u114 114) u117 117)⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R (R (R Z5404 u90 90) u114 114) u117 117),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨Z2067,(R Z6564 u28 28),Z2067,Z2067⟩,⟨Z3115,Z7808,Z3115,Z3115⟩,(R (R (R Z4813 u12 12) u76 76) u93 93)⟩,⟨⟨Z1210,(R Z5570 u93 93),Z1210,Z1210⟩,⟨(R Z2316 u46 46),Z6874,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3505,(R (R Z4920 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1658 u80 80),(R (R Z5858 u114 114) u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2676,Z7285,Z2676,Z2676⟩,Z3863⟩,⟨⟨Z703,Z5245,Z703,Z703⟩,⟨Z1879,(R Z6256 u28 28),Z1879,Z1879⟩,⟨(R u57 Z2942 57),(R Z7594 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z983,Z5433,Z983,Z983⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6708,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3197 126),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨(R Z1312 u28 28),(R Z5611 u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2390 126),Z6927,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3570,Z4964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4973 u93 93) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1363 u28 28),(R Z5626 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,(R Z6941 u80 80),Z2401,Z2401⟩,Z3589⟩,⟨⟨(R u71 Z332 71),(R (R Z5103 u84 84) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1695 65),(R (R Z5871 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2681,(R Z7303 u80 80),Z2681,Z2681⟩,Z3874⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R (R Z5299 u114 114) u117 117),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R Z1920 u117 117),Z6286,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2947 57),Z7625,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z1032,(R Z5442 u127 127),Z1032,Z1032⟩,⟨Z2140,Z6737,Z2140,Z2140⟩,(R u126 Z3202 126),(R (R Z4839 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5001 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1392,(R Z5686 u127 127),Z1392,Z1392⟩,⟨(R Z2502 u80 80),Z7059,(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3677⟩,⟨⟨(R u65 Z424 65),(R (R Z5126 u84 84) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1756,Z6008,Z1756,Z1756⟩,⟨Z2735,(R Z7421 u80 80),Z2735,Z2735⟩,(R (R (R Z3988 u12 12) u76 76) u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R Z5338 u90 90) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1961,Z6370,Z1961,Z1961⟩,⟨(R u121 Z2963 121),Z7725,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩,⟨⟨Z1114,(R Z5509 u93 93),Z1114,Z1114⟩,⟨(R u107 (R u99 Z2220 99) 107),Z6803,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,(R u126 Z3306 126),(R (R Z4876 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),Z5040,(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z1553,(R Z5762 u114 114),Z1553,Z1553⟩,⟨Z2581,Z7090,Z2581,Z2581⟩,Z3763⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5155 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1831,(R Z6111 u80 80),Z1831,Z1831⟩,⟨(R u56 Z2826 56),(R Z7485 u80 80),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4416 u93 93)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5377 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z6514,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7760 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117)⟩,⟨⟨(R u71 Z1171 71),(R Z5540 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2270 107),(R Z6839 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3373,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127)⟩⟩,⟨⟨⟨Z284,(R Z5068 u84 84),Z284,Z284⟩,⟨Z1633,(R Z5837 u127 127),Z1633,Z1633⟩,⟨(R u99 Z2659 99),(R Z7131 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3828⟩,⟨⟨Z657,(R (R Z5188 u84 84) u117 117),Z657,Z657⟩,⟨(R u99 Z1851 99),Z6192,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u56 Z2897 56),(R Z7530 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4708 u127 127)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5411 u90 90) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z2079 u120 120),Z6626,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3120,Z7846,Z3120,Z3120⟩,(R (R (R Z4819 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R Z1234 u84 84) u120 120),(R (R Z5577 u93 93) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2336,(R Z6886 u80 80),Z2336,Z2336⟩,Z3521,(R (R Z4938 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4979,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1372,(R Z5632 u114 114),Z1372,Z1372⟩,⟨(R u107 Z2432 107),(R Z6982 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3596⟩,⟨⟨(R u71 Z364 71),(R (R Z5110 u84 84) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1704 65),Z5960,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2685 56),(R Z7357 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3878⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R (R Z5313 u90 90) u93 93),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1928,(R Z6316 u80 80),Z1928,Z1928⟩,⟨(R u121 Z2951 121),(R Z7649 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4753 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5462,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2161 u46 46),Z6747,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u126 Z3206 126),(R (R (R Z4848 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5013,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5700,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2506 u80 80),(R (R Z7072 u28 28) u80 80),(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3712⟩,⟨⟨Z436,(R Z5133 u84 84),Z436,Z436⟩,⟨(R Z1762 u114 114),Z6024,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2772,(R (R Z7444 u28 28) u80 80),Z2772,Z2772⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5342 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1969,Z6398,Z1969,Z1969⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7738 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4778 u12 12) u76 76) u114 114)⟩,⟨⟨Z1123,(R Z5514 u93 93),Z1123,Z1123⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z6808 u28 28),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,Z3326,(R (R Z4881 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z5046 u114 114) u127 127),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1566,Z5772,Z1566,Z1566⟩,⟨Z2586,Z7098,Z2586,Z2586⟩,Z3778⟩,⟨⟨Z599,(R (R Z5171 u84 84) u127 127),Z599,Z599⟩,⟨Z1835,(R Z6130 u28 28),Z1835,Z1835⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7496,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4536⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5395 u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z2030,(R Z6533 u28 28),Z2030,Z2030⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7764 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R (R Z4800 u12 12) u76 76)⟩,⟨⟨Z1177,(R Z5546 u93 93),Z1177,Z1177⟩,⟨(R u107 Z2276 107),(R Z6845 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3454,(R Z4908 u84 84)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5074 u84 84) u90 90) u93 93),Z290,Z290⟩,⟨Z1641,(R Z5843 u117 117),Z1641,Z1641⟩,⟨Z2668,Z7163,Z2668,Z2668⟩,Z3833⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5203 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1859,Z6226,Z1859,Z1859⟩,⟨(R (R u56 Z2904 56) u64 64),Z7564,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,(R (R (R Z4735 u12 12) u76 76) u90 90)⟩,⟨⟨Z971,(R Z5418 u93 93),Z971,Z971⟩,⟨Z2083,Z6682,Z2083,Z2083⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4824 u12 12) u76 76) u93 93)⟩,⟨⟨(R u57 Z1245 57),Z5591,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2346,(R Z6891 u28 28),Z2346,Z2346⟩,Z3547,(R (R Z4946 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4984,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1378,(R (R Z5639 u114 114) u117 117),Z1378,Z1378⟩,⟨Z2461,(R Z6996 u28 28),Z2461,Z2461⟩,Z3616⟩,⟨⟨(R Z386 u80 80),(R Z5116 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1724,Z5974,Z1724,Z1724⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z7398 u80 80),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3882⟩,⟨⟨(R u15 Z762 15),(R Z5325 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1937,(R Z6338 u80 80),Z1937,Z1937⟩,⟨(R u121 Z2955 121),(R Z7693 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4757 u12 12) u76 76) u84 84)⟩,⟨⟨Z1077,(R Z5472 u127 127),Z1077,Z1077⟩,⟨Z2177,(R Z6782 u80 80),Z2177,Z2177⟩,(R u126 Z3210 126),(R (R (R Z4858 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5020 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5732 u114 114),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2515 57),(R Z7078 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3733⟩,⟨⟨(R Z462 u12 12),(R Z5141 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z6044 u80 80),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z7449 u28 28) u80 80),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z859,(R Z5350 u90 90),Z859,Z859⟩,⟨Z1974,Z6430,Z1974,Z1974⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7744 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4786 u12 12) u76 76) u90 90)⟩,⟨⟨Z1127,(R (R Z5520 u93 93) u127 127),Z1127,Z1127⟩,⟨(R u107 Z2238 107),Z6815,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3339,(R (R (R Z4885 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5052 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5779 u117 117),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u99 Z2642 99),(R Z7108 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3786⟩,⟨⟨Z632,(R (R Z5177 u84 84) u127 127),Z632,Z632⟩,⟨(R Z1841 u35 35),Z6154,(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7512 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4636 u117 117)⟩,⟨⟨Z926,(R (R Z5399 u90 90) u117 117),Z926,Z926⟩,⟨(R u56 Z2047 56),(R Z6555 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7768 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R (R Z4809 u12 12) u76 76) u117 117)⟩,⟨⟨(R u56 Z1197 56),(R (R Z5565 u93 93) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2294 u76 76),Z6858,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3498,(R (R Z4915 u84 84) u114 114)⟩⟩,⟨⟨⟨Z294,(R (R (R Z5082 u84 84) u90 90) u114 114),Z294,Z294⟩,⟨(R Z1655 u80 80),(R (R Z5853 u114 114) u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u56 Z2672 56),Z7213,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3860⟩,⟨⟨(R Z700 u80 80),(R (R Z5231 u93 93) u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1864,Z6244,Z1864,Z1864⟩,⟨(R u57 Z2939 57),Z7586,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z977,(R Z5426 u93 93),Z977,Z977⟩,⟨(R u121 Z2117 121),Z6694,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3181 62),(R (R Z4830 u12 12) u76 76)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z5604 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2384 126),Z6920,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3566,(R Z4952 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4990 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1388,(R Z5648 u117 117),Z1388,Z1388⟩,⟨(R (R Z2477 u46 46) u64 64),Z7029,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3653⟩,⟨⟨(R u65 Z415 65),(R (R Z5121 u84 84) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1743,Z5986,Z1743,Z1743⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7409 u80 80),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3886⟩,⟨⟨(R u1 Z814 1),(R (R Z5330 u90 90) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1950 u46 46),(R Z6348 u80 80),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2959 121),Z7703,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114)⟩,⟨⟨Z1103,(R Z5494 u114 114),Z1103,Z1103⟩,⟨Z2186,Z6793,Z2186,Z2186⟩,(R Z3234 u64 64),(R (R Z4863 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5035 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1472 u30 30),(R Z5741 u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2556 u114 114) u117 117),Z7084,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3739⟩,⟨⟨(R Z488 u76 76),(R Z5149 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6082,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u62 Z2790 62),(R Z7464 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4292 u90 90) u114 114)⟩,⟨⟨Z879,(R (R Z5362 u90 90) u127 127),Z879,Z879⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6484,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3022 57),(R Z7754 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4791 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z1163 71),(R (R Z5526 u93 93) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2256,Z6834,Z2256,Z2256⟩,Z3353,(R (R (R (R Z4890 u12 12) u76 76) u114 114) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5063 u84 84),Z247,Z247⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5817 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2647 99),Z7123,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3803⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R (R Z5182 u84 84) u114 114) u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u99 Z1847 99),Z6172,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u56 Z2885 56),(R Z7523 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4688 u114 114)⟩,⟨⟨Z954,(R (R Z5406 u90 90) u114 114),Z954,Z954⟩,⟨Z2071,Z6594,Z2071,Z2071⟩,⟨Z3116,Z7810,Z3116,Z3116⟩,(R (R (R Z4814 u12 12) u76 76) u93 93)⟩,⟨⟨Z1222,(R (R Z5571 u93 93) u127 127),Z1222,Z1222⟩,⟨(R Z2318 u46 46),Z6876,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3509,Z4927⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5088 u84 84) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2677 56),(R Z7295 u80 80),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3864⟩,⟨⟨(R Z704 u80 80),(R Z5246 u127 127),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6260,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u57 Z2943 57),(R Z7595 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z986,Z5436,Z986,Z986⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6710,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3198 126),(R (R (R Z4834 u12 12) u76 76) u117 117)⟩,⟨⟨(R Z1313 u30 30),Z5612,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u126 Z2391 126),Z6928,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3572,(R Z4965 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22765 ok22765)
