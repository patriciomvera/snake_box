import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s27666 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125353654517846) (lf 57349) (lf 57349)) (node (lf 7449468967) (lf 9150611983537613340730) (lf 7449468967) (lf 7449468967)) (node (lf 104576584825607806998102042) (lf 7453160227091591118868) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244303)) (node (node (lf 3288604689) (lf 10469687324) (lf 3288604689) (lf 3288604689)) (node (lf 35738356244535) (lf 116556688965716) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564909264) (lf 828753601236353050) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3211583)) (node (node (lf 15944730714125) (lf 136347495350324) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 1103472078591655956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960203) (lf 828759099599880230) (lf 16040960203) (lf 16040960203)) (lf 3457383)) (node (node (lf 88859811120685952352403462) (lf 1026926274868150326) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101206735) (lf 1103496271203270726) (lf 15101206735) (lf 15101206735)) (node (lf 7986667575) (lf 909831590682116158) (lf 7986667575) (lf 7986667575)) (lf 9328754740))) (node (node (node (lf 1597587) (lf 123154631475296) (lf 1597587) (lf 1597587)) (node (lf 11215908654132681342992) (lf 116561118134336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510321749) (lf 8560036929110215540756) (lf 6510321749) (lf 6510321749)) (lf 3244315)) (node (node (lf 14161240211) (lf 1008900880973856812) (lf 14161240211) (lf 14161240211)) (node (lf 175926223028272) (lf 14228111444) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162520101) (lf 101166075904032) (lf 59930162520101) (lf 59930162520101)) (lf 3211591)) (node (node (lf 1302559) (lf 125351037075508) (lf 1302559) (lf 1302559)) (node (lf 1908945) (lf 909811795379175450) (lf 1908945) (lf 1908945)) (node (lf 15906676909) (lf 8560145025396877279270) (lf 15906676909) (lf 15906676909)) (lf 3506553)) (node (node (lf 10994520702001000833034) (lf 704566) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 51133264076821) (lf 6272559594774731063308) (lf 51133264076821) (lf 51133264076821)) (node (lf 1040507) (lf 936859785516154954) (lf 1040507) (lf 1040507)) (lf 116557561364534))) (node (node (node (lf 614411) (lf 85765531271196) (lf 614411) (lf 614411)) (node (lf 1387172460461703204) (lf 1008922871206674508) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825498701911) (lf 7453178242589612261398) (lf 69825498701911) (lf 69825498701911)) (lf 3309863)) (node (node (lf 84023517546408279781031942) (lf 8412580083304722071596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4765294659) (lf 126452293746774) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 936853181466918944) (lf 1892455) (lf 1892455)) (lf 3342673)) (node (node (lf 14966841503) (lf 704564) (lf 14966841503) (lf 14966841503)) (node (lf 59928820162629) (lf 1103496268921569316) (lf 59928820162629) (lf 59928820162629)) (node (lf 811091) (lf 909828291207708714) (lf 811091) (lf 811091)) (lf 3506559)) (node (node (lf 59926403964941) (lf 7822284280641524072506) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232775720983) (lf 6493947545257412608012) (lf 52232775720983) (lf 52232775720983)) (node (lf 1810621) (lf 7453376422963449479230) (lf 1810621) (lf 1810621)) (lf 12482723851))) (node (node (node (lf 385041) (lf 10469425180) (lf 385041) (lf 385041)) (node (lf 11585104751532957843482) (lf 1026943867054456908) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690018385) (lf 7453340372176197894166) (lf 53332690018385) (lf 53332690018385)) (lf 3375413)) (node (node (lf 85232590831888008332066826) (lf 8412724198492798189612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11953868503918561476612) (lf 125359358771296) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8781695141208057757862) (lf 8560081973902582349860) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539291)) (node (node (lf 15235113123) (lf 16643981364) (lf 15235113123) (lf 15235113123)) (node (lf 14027448523) (lf 134702926594110) (lf 14027448523) (lf 14027448523)) (node (lf 958565) (lf 972878686393663536) (lf 958565) (lf 958565)) (lf 10470121500)) (node (node (lf 130303739076749) (lf 8265096210403906191418) (lf 130303739076749) (lf 130303739076749)) (node (lf 136904298930389) (lf 828755799320117260) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260675) (lf 8560262136579375169606) (lf 3260675) (lf 3260675)) (lf 125353654517836)))) (node (node (node (node (lf 155655) (lf 1008926172627337306) (lf 155655) (lf 155655)) (node (lf 12819243183) (lf 136351925076026) (lf 12819243183) (lf 12819243183)) (node (lf 122610245001371) (lf 7010456383720266088468) (lf 122610245001371) (lf 122610245001371)) (lf 3178773)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (node (lf 69823216672815) (lf 9150566961834990714964) (lf 69823216672815) (lf 69823216672815)) (node (lf 6778806307) (lf 7453250302382673575962) (lf 6778806307) (lf 6778806307)) (lf 3408193)) (node (node (lf 10478164980977407000588) (lf 954865381221548084) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 126457663250626) (lf 1103500665894404116) (lf 126457663250626) (lf 126457663250626)) (node (lf 16040681643) (lf 855785095410728998) (lf 16040681643) (lf 16040681643)) (lf 3342703)) (node (node (lf 15436464295) (lf 116553870311478) (lf 15436464295) (lf 15436464295)) (node (lf 6107603027) (lf 1103500669920936016) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543863466164312) (lf 1044939579503476798) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 119852807651339))) (node (node (node (lf 2483134469) (lf 15435874315) (lf 2483134469) (lf 2483134469)) (node (lf 12886352046) (lf 119859653066816) (lf 12886352046) (lf 12886352046)) (node (lf 6241820701) (lf 855785094202769428) (lf 6241820701) (lf 6241820701)) (lf 3375389)) (node (node (lf 10182836931262867980292) (lf 94563100704812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115691421873) (lf 14630469718) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930162274341) (lf 972868784883023904) (lf 59930162274341) (lf 59930162274341)) (lf 3342663)) (node (node (lf 6375612447) (lf 8456339508) (lf 6375612447) (lf 6375612447)) (node (lf 99739700883462732043010058) (lf 16443179040) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1648378493358686254) (lf 7969885243834116915238) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3375485)) (node (node (lf 102815948431523) (lf 1035951066443415606) (lf 102815948431523) (lf 102815948431523)) (node (lf 102762974726246480931749908) (lf 7231790286609372577804) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007709) (lf 1071967774337515594) (lf 1007709) (lf 1007709)) (lf 119856096297014))) (node (node (node (lf 1663115) (lf 954848888547082268) (lf 1663115) (lf 1663115)) (node (lf 34638307581975) (lf 116556688949324) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364418591) (lf 7305658333195195957270) (lf 69825364418591) (lf 69825364418591)) (lf 3195179)) (node (node (lf 1515671) (lf 1026915279751970860) (lf 1515671) (lf 1515671)) (node (lf 97322144410151951708749891) (lf 8412724223781565628506) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61029808136231) (lf 909835981346619424) (lf 61029808136231) (lf 61029808136231)) (lf 3490133)) (node (node (lf 10625756967207516225564) (lf 14630469684) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 100344827939109294114897932) (lf 1103509463061299236) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023669) (lf 7453340383171314171946) (lf 2023669) (lf 2023669)) (lf 85771235541020)) (node (node (lf 11068532859376786292772) (lf 8486367067296275890234) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 47834326425623) (lf 7453178237092054122508) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093884496544902529086) (lf 8781541996272953114686) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 105562445103168))) (node (node (node (lf 647215) (lf 102265050841116) (lf 647215) (lf 647215)) (node (lf 105015911211163) (lf 1035953265466703948) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 8781541974282720559126) (lf 53332287299617) (lf 53332287299617)) (lf 3506485)) (node (node (lf 102814874558611) (lf 125355869110316) (lf 102814874558611) (lf 102814874558611)) (node (lf 14295802051) (lf 1035951068054077536) (lf 14295802051) (lf 14295802051)) (node (lf 1908841) (lf 936849888569327652) (lf 1908841) (lf 1908841)) (lf 3342687)) (node (node (lf 6778298403) (lf 954865381221548086) (lf 6778298403) (lf 6778298403)) (node (lf 13893198023) (lf 134704134553680) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 7453340386469849055280) (lf 2007269) (lf 2007269)) (lf 94561490010123)) (node (node (lf 8707709976289488486540) (lf 954865384040333370) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16711885013) (lf 8560081960708442816524) (lf 16711885013) (lf 16711885013)) (node (lf 3449251) (lf 8191291228506517274698) (lf 3449251) (lf 3449251)) (lf 116554004594699)))) (node (node (node (node (lf 548875) (lf 119855223881739) (lf 548875) (lf 548875)) (node (lf 16040452267) (lf 105558888251456) (lf 16040452267) (lf 16040452267)) (node (lf 999920078253801626) (lf 765693303332274196) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162391)) (node (node (lf 5570224147) (lf 1035913684658733084) (lf 5570224147) (lf 5570224147)) (node (lf 864796144299262110) (lf 123159530176596) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789635) (lf 999900282681540634) (lf 15369789635) (lf 15369789635)) (lf 3547567)) (node (node (lf 103914386137229) (lf 105558217064500) (lf 103914386137229) (lf 103914386137229)) (node (lf 1712327) (lf 134702523662358) (lf 1712327) (lf 1712327)) (node (lf 129757540335786) (lf 936849888703545382) (lf 129757540335786) (lf 129757540335786)) (lf 3424627)) (node (node (lf 7046832167) (lf 622646) (lf 7046832167) (lf 7046832167)) (node (lf 14295916739) (lf 1103509466550960216) (lf 14295916739) (lf 14295916739)) (node (lf 136905775456441) (lf 999906881764573252) (lf 136905775456441) (lf 136905775456441)) (lf 125353654517812))) (node (node (node (lf 4630814725) (lf 1032203) (lf 4630814725) (lf 4630814725)) (node (lf 3959857203) (lf 125357211287616) (lf 3959857203) (lf 3959857203)) (node (lf 14832853149) (lf 1071957876316946452) (lf 14832853149) (lf 14832853149)) (lf 3178785)) (node (node (lf 14295408787) (lf 94566456148012) (lf 14295408787) (lf 14295408787)) (node (lf 141300197695665) (lf 15033172054) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076771388835266596) (lf 104465953177632) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342667)) (node (node (lf 4228112407) (lf 1026937269984591924) (lf 4228112407) (lf 4228112407)) (node (lf 14698537163) (lf 134704670638112) (lf 14698537163) (lf 14698537163)) (node (lf 131407076245678) (lf 8191264187117543702566) (lf 131407076245678) (lf 131407076245678)) (lf 3473789)) (node (node (lf 12550791339) (lf 15301640246) (lf 12550791339) (lf 12550791339)) (node (lf 9003002018649834406084) (lf 7969660049559096819724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105581) (lf 1071971072872398928) (lf 2105581) (lf 2105581)) (lf 125353654517814))) (node (node (node (lf 81000833945388945089052676) (lf 1116978477548339228) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503480342) (lf 704588) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123710025195679) (lf 7453277321781414592534) (lf 123710025195679) (lf 123710025195679)) (lf 3326251)) (node (node (lf 14564139157) (lf 8412670155297269645356) (lf 14564139157) (lf 14564139157)) (node (lf 14161600707) (lf 125358956118106) (lf 14161600707) (lf 14161600707)) (node (lf 135805726957799) (lf 7010510435711887654948) (lf 135805726957799) (lf 135805726957799)) (lf 3178841)) (node (node (lf 2886000675) (lf 1117015860944044084) (lf 2886000675) (lf 2886000675)) (node (lf 6376005711) (lf 1103489671985922086) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 7969903260431649685546) (lf 2023651) (lf 2023651)) (lf 954848892238331932)) (node (node (lf 97318390292621) (lf 102260353368122) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777753) (lf 765688905285763084) (lf 1777753) (lf 1777753)) (node (lf 17249018049) (lf 7969930293024530235454) (lf 17249018049) (lf 17249018049)) (lf 105561572507659))) (node (node (node (lf 1695883) (lf 864776898818342940) (lf 1695883) (lf 1695883)) (node (lf 846779546229620890) (lf 16643981388) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025212113) (lf 765696601867157530) (lf 123710025212113) (lf 123710025212113)) (lf 3424567)) (node (node (lf 120409073901723) (lf 1035922480751755308) (lf 120409073901723) (lf 120409073901723)) (node (lf 125358554259650) (lf 126459138850916) (lf 125358554259650) (lf 125358554259650)) (node (lf 8121032805) (lf 1071957877390688292) (lf 8121032805) (lf 8121032805)) (lf 3514795)) (node (node (lf 6778298373) (lf 1035930175722176566) (lf 6778298373) (lf 6778298373)) (node (lf 16040714439) (lf 134705745166440) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 7453376415266868084784) (lf 8121147495) (lf 8121147495)) (lf 981879282806915083)) (node (node (lf 3288719403) (lf 12482953274) (lf 3288719403) (lf 3288719403)) (node (lf 2040025) (lf 936849886958714892) (lf 2040025) (lf 2040025)) (node (lf 3178765) (lf 8781695136252470034526) (lf 3178765) (lf 3178765)) (lf 1026937269984591883)))) (node (node (node (node (lf 1204363) (lf 15033171975) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 105561572606016) (lf 1450033) (lf 1450033)) (node (lf 6510321755) (lf 1044916484389994516) (lf 6510321755) (lf 6510321755)) (lf 3293463)) (node (node (lf 14161191059) (lf 864785690750517292) (lf 14161191059) (lf 14161191059)) (node (lf 105565935485086) (lf 1026937271729553492) (lf 105565935485086) (lf 105565935485086)) (node (lf 1859779) (lf 7453376403172240179226) (lf 1859779) (lf 1859779)) (lf 3227973)) (node (node (lf 990895282651873428) (lf 105561572507700) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1712325) (lf 1103500666028621846) (lf 1712325) (lf 1712325)) (node (lf 7315693613) (lf 1071957877524906022) (lf 7315693613) (lf 7315693613)) (lf 3408249)) (node (node (lf 162734700625956) (lf 14227767350) (lf 162734700625956) (lf 162734700625956)) (node (lf 1744981) (lf 5682263784414951669772) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812360920) (lf 972886383511928902) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 8456142859))) (node (node (node (lf 1138699) (lf 8412490002516081475612) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 136352327729216) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 8191264177221939052564) (lf 1826911) (lf 1826911)) (lf 3326241)) (node (node (lf 1237015) (lf 7822284272944942678060) (lf 1237015) (lf 1237015)) (node (lf 1153027620231151792) (lf 15301640278) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9003074085041039229092) (lf 114361557975072) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211601)) (node (node (lf 12819095707) (lf 116556688949300) (lf 12819095707) (lf 12819095707)) (node (lf 59928820162635) (lf 792723702625468452) (lf 59928820162635) (lf 59928820162635)) (node (lf 974899) (lf 8560289140584953397286) (lf 974899) (lf 974899)) (lf 3383707)) (node (node (lf 26941055131685) (lf 16643981366) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834291348) (lf 7453160222693544607756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007261) (lf 1044957171689521246) (lf 2007261) (lf 2007261)) (lf 102259682131979))) (node (node (node (lf 10470137994) (lf 85767007682588) (lf 10470137994) (lf 10470137994)) (node (lf 34638576050203) (lf 1026940568519524428) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708908190) (lf 972878684648833046) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506477)) (node (node (lf 50031738724379) (lf 1026915279752052780) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 136354072559706) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 828759099465662500) (lf 135805726941383) (lf 135805726941383)) (lf 3359067)) (node (node (lf 15235063971) (lf 1117018059967332404) (lf 15235063971) (lf 15235063971)) (node (lf 7449731147) (lf 1103509463463952426) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 855785096081817648) (lf 1859763) (lf 1859763)) (lf 1008892087766876188)) (node (node (lf 130304007577765) (lf 12482871354) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526963769429) (lf 1044912086343483404) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 8781695118660283990078) (lf 3195139) (lf 3195139)) (lf 119856096297036))) (node (node (node (lf 113261375897738) (lf 116558702215196) (lf 113261375897738) (lf 113261375897738)) (node (lf 12953559213) (lf 1026937269984608340) (lf 12953559213) (lf 12953559213)) (node (lf 9445746397716005191888) (lf 1044919782924877850) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3391803)) (node (node (lf 8043618172539877081226) (lf 105557411676212) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12027664488512300269574) (lf 136354877866086) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016103) (lf 8191327236412815376420) (lf 16712016103) (lf 16712016103)) (lf 3457381)) (node (node (lf 15302172834) (lf 105558217064502) (lf 15302172834) (lf 15302172834)) (node (lf 12396644407632502292496) (lf 1103490773510832196) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800663) (lf 8781560002974881234992) (lf 8523800663) (lf 8523800663)) (lf 3624304651)) (node (node (lf 3154468903) (lf 123157785346106) (lf 3154468903) (lf 3154468903)) (node (lf 104576584825608357357961290) (lf 7453376395475658784780) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3293453) (lf 116556688949259))))) (node (node (node (node (node (lf 155653) (lf 704523) (lf 155653) (lf 155653)) (node (lf 7449600047) (lf 1026922978078392378) (lf 7449600047) (lf 7449600047)) (node (lf 122610379350219) (lf 6051225691885624573972) (lf 122610379350219) (lf 122610379350219)) (lf 3260687)) (node (node (lf 5436088337) (lf 8412697168098940895260) (lf 5436088337) (lf 5436088337)) (node (lf 69823350956091) (lf 8265123246295321624660) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214430691536) (lf 7453232287984164061210) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3309887)) (node (node (lf 18143888187405) (lf 8456159284) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893165251) (lf 1103478675661520916) (lf 13893165251) (lf 13893165251)) (node (lf 15906463915) (lf 7010555472807673069606) (lf 15906463915) (lf 15906463915)) (lf 3228009)) (node (node (lf 11678310562) (lf 1035933474257109046) (lf 11678310562) (lf 11678310562)) (node (lf 15034097870) (lf 1103500669249847366) (lf 15034097870) (lf 15034097870)) (node (lf 16712130791) (lf 936853188446388286) (lf 16712130791) (lf 16712130791)) (lf 116553870114827))) (node (node (node (lf 1597603) (lf 15301640199) (lf 1597603) (lf 1597603)) (node (lf 106114751783085) (lf 954868682575216704) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510321741) (lf 7453250299084138692628) (lf 6510321741) (lf 6510321741)) (lf 3277083)) (node (node (lf 7748434236364146507923) (lf 11543150636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223028256) (lf 1117009264277127252) (lf 175926223028256) (lf 175926223028256)) (node (lf 55531981545509) (lf 855774093314916384) (lf 55531981545509) (lf 55531981545509)) (lf 3227975)) (node (node (lf 2214846491) (lf 126450682921012) (lf 2214846491) (lf 2214846491)) (node (lf 1908953) (lf 1103509462390210586) (lf 1908953) (lf 1908953)) (node (lf 1957999) (lf 8781505954281794551846) (lf 1957999) (lf 1957999)) (lf 3539321)) (node (node (lf 10994520702000933650442) (lf 136347495612470) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48933972254741) (lf 6493920523659648335884) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007707) (lf 972888582535184458) (lf 1007707) (lf 1007707)) (lf 5771804683))) (node (node (node (lf 1155211) (lf 837755296490618908) (lf 1155211) (lf 1155211)) (node (lf 1387172460461703188) (lf 1026937269984591948) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 69825498701903) (lf 101165136347158) (lf 69825498701903) (lf 69825498701903)) (lf 3457321)) (node (node (lf 10604437650) (lf 105564659515436) (lf 10604437650) (lf 10604437650)) (node (lf 5033730115) (lf 16643981398) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 972881979022753824) (lf 61029942616135) (lf 61029942616135)) (lf 3375445)) (node (node (lf 53330676293661) (lf 136347495612468) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535388872717) (lf 1103500666968145956) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 936849888971980842) (lf 811059) (lf 811059)) (lf 3539327)) (node (node (lf 26941055082509) (lf 8043645209526441345082) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 828747003226963980) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153055660864929980) (lf 7969885257028256448574) (lf 1153055660864929980) (lf 1153055660864929980)) (lf 12483387450))) (node (node (node (lf 647185) (lf 85770363125788) (lf 647185) (lf 647185)) (node (lf 11585104749883086422042) (lf 15033172044) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690018337) (lf 7969849206241004863510) (lf 53332690018337) (lf 53332690018337)) (lf 3391797)) (node (node (lf 85232590957989897410068490) (lf 8486511174787770613804) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11953940561512599404548) (lf 9150612004428334268512) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076843046387410583718) (lf 855785095276511268) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211615)) (node (node (lf 8338730055520019054755) (lf 1032244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027448519) (lf 134703329247300) (lf 14027448519) (lf 14027448519)) (node (lf 958549) (lf 999900284157935664) (lf 958549) (lf 958549)) (lf 1116978478823964700)) (node (node (lf 6936768500368374268044) (lf 8412670162993851039802) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101272277) (lf 7453250294686092181516) (lf 15101272277) (lf 15101272277)) (node (lf 3285391) (lf 8781623065464292442182) (lf 3285391) (lf 3285391)) (lf 622599)))) (node (node (node (node (lf 286727) (lf 1026940568519524363) (lf 286727) (lf 286727)) (node (lf 16040468655) (lf 12483280954) (lf 16040468655) (lf 16040468655)) (node (lf 120410684874907) (lf 7453178241490100633620) (lf 120410684874907) (lf 120410684874907)) (lf 3195157)) (node (node (lf 1812111379) (lf 125354795368476) (lf 1812111379) (lf 1812111379)) (node (lf 96111964126363120197550110) (lf 981901275455766612) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913024067) (lf 7453277323980437848090) (lf 6913024067) (lf 6913024067)) (lf 3440961)) (node (node (lf 86322065875085) (lf 12482723892) (lf 86322065875085) (lf 86322065875085)) (node (lf 15637995717) (lf 1103509461987557396) (lf 15637995717) (lf 15637995717)) (node (lf 130857723248842) (lf 882806693175001126) (lf 130857723248842) (lf 130857723248842)) (lf 3482023)) (node (node (lf 126455515504802) (lf 5771984950) (lf 126455515504802) (lf 126455515504802)) (node (lf 5704933443) (lf 1103503968455868496) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264583272) (lf 1071961177267748926) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 119856096297012))) (node (node (node (lf 4630618117) (lf 15436177510) (lf 4630618117) (lf 4630618117)) (node (lf 12886352044) (lf 123158187999296) (lf 12886352044) (lf 12886352044)) (node (lf 6241755165) (lf 909828289731313684) (lf 6241755165) (lf 6241755165)) (lf 3391773)) (node (node (lf 10182981046450943836164) (lf 1026915279751790636) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691389105) (lf 1117012562409111638) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076773038304280644) (lf 909820588183601184) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162443)) (node (node (lf 2080595991) (lf 116554004594740) (lf 2080595991) (lf 2080595991)) (node (lf 12175202411205714526218) (lf 134703328296992) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503584176538181550126) (lf 8191246172719034187814) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3391869)) (node (node (lf 11611234467) (lf 15033172022) (lf 11611234467) (lf 11611234467)) (node (lf 102762974726248130400518164) (lf 7305577262904345001996) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 893021) (lf 972891881070067792) (lf 893021) (lf 893021)) (lf 123151745204235))) (node (node (node (lf 1155085) (lf 1008892084880834588) (lf 1155085) (lf 1155085)) (node (lf 11437260579116744491030) (lf 123151745466444) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 105784551419033653416149022) (lf 7453232285785140805654) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244331)) (node (node (lf 1777815) (lf 11543347244) (lf 1777815) (lf 1777815)) (node (lf 13356277955) (lf 8486511200076538052698) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 936859778536783904) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539285)) (node (node (lf 10625756967207516225552) (lf 119855223881780) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1695823) (lf 101166210785318) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 7453367404769078444074) (lf 2007267) (lf 2007267)) (lf 864776894657298443)) (node (node (lf 11068532857727317475340) (lf 105565599039546) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232641372183) (lf 8559982881516640485388) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902398014) (lf 7674755366246876266558) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1008911876090232843))) (node (node (node (lf 81605370723245044590002182) (lf 9150422815860589019164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 855787295844221098) (lf 15301640268) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12986944728738600517712) (lf 8560262110191096102934) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522869)) (node (node (lf 120407060603027) (lf 9150611975841031946284) (lf 120407060603027) (lf 120407060603027)) (node (lf 15369543875) (lf 136354475212896) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755045) (lf 972878685588357156) (lf 66527500755045) (lf 66527500755045)) (lf 3408225)) (node (node (lf 3557138469) (lf 981886979388424246) (lf 3557138469) (lf 3557138469)) (node (lf 14966972619) (lf 134704671424600) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 7969849220534656024624) (lf 2007253) (lf 2007253)) (lf 94561624227851)) (node (node (lf 8707709974640019669132) (lf 1008908577555529786) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16711950553) (lf 855785093665898508) (lf 16711950553) (lf 16711950553)) (node (lf 3514795) (lf 8191327257303536304202) (lf 3514795) (lf 3514795)) (lf 116557561380948)))) (node (node (node (node (lf 286739) (lf 119856096591962) (lf 286739) (lf 286739)) (node (lf 12819226791) (lf 981890277923455040) (lf 12819226791) (lf 12819226791)) (node (lf 990912328639266970) (lf 101165002129428) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211543)) (node (node (lf 10134659219) (lf 136349911810076) (lf 10134659219) (lf 10134659219)) (node (lf 105565935583406) (lf 1008922873220038740) (lf 105565935583406) (lf 105565935583406)) (node (lf 15369789603) (lf 7453340374375221149722) (lf 15369789603) (lf 15369789603)) (lf 3457347)) (node (node (lf 121506572181645) (lf 954868679756480564) (lf 121506572181645) (lf 121506572181645)) (node (lf 1777863) (lf 1103489670912180246) (lf 1777863) (lf 1777863)) (node (lf 130857051963562) (lf 972878685722574886) (lf 130857051963562) (lf 130857051963562)) (lf 3539315)) (node (node (lf 7046832165) (lf 136347495530550) (lf 7046832165) (lf 7046832165)) (node (lf 14295916691) (lf 1103509466953613406) (lf 14295916691) (lf 14295916691)) (node (lf 141303956185273) (lf 1071964475802632260) (lf 141303956185273) (lf 141303956185273)) (lf 425995))) (node (node (node (lf 188423) (lf 136348771008632) (lf 188423) (lf 188423)) (node (lf 3557187619) (lf 1026926276613275712) (lf 3557187619) (lf 3557187619)) (node (lf 15101305045) (lf 7453340371076686266388) (lf 15101305045) (lf 15101305045)) (lf 3211553)) (node (node (lf 117108525670547) (lf 102266124582956) (lf 117108525670547) (lf 117108525670547)) (node (lf 869299194305118384) (lf 1117015860944044118) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 107598678076773038304034852) (lf 107764488110112) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391821)) (node (node (lf 6375596055) (lf 1035944469373550644) (lf 6375596055) (lf 6375596055)) (node (lf 14698504387) (lf 134705073340448) (lf 14698504387) (lf 14698504387)) (node (lf 1007735) (lf 8781559997477323096102) (lf 1007735) (lf 1007735)) (lf 3506557)) (node (node (lf 12550758563) (lf 125352782102582) (lf 12550758563) (lf 12550758563)) (node (lf 9003002018649834406036) (lf 8191020978444014092300) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105565) (lf 999917876880851032) (lf 2105565) (lf 2105565)) (lf 442379))) (node (node (node (lf 81000834017446539126980612) (lf 85770363109404) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711688377) (lf 136347495612492) (lf 16711688377) (lf 16711688377)) (node (lf 123160269373646) (lf 855785094336987158) (lf 123160269373646) (lf 123160269373646)) (lf 3391789)) (node (node (lf 1777849) (lf 8486457131592242069548) (lf 1777849) (lf 1777849)) (node (lf 15235342531) (lf 1026940570264436826) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777063) (lf 7453232293481722200100) (lf 131407277777063) (lf 131407277777063)) (lf 3227993)) (node (node (lf 11208532131) (lf 123153758814260) (lf 11208532131) (lf 11208532131)) (node (lf 7449747535) (lf 1103500667102363686) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 8191264189316566958122) (lf 2023635) (lf 2023635)) (lf 85771235803164)) (node (node (lf 103915460059301) (lf 981886979388571706) (lf 103915460059301) (lf 103915460059301)) (node (lf 53332287348821) (lf 101164465258508) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248821441) (lf 8191291221909447508030) (lf 17248821441) (lf 17248821441)) (lf 116553870311435))) (node (node (node (lf 1433759) (lf 1026906483658948636) (lf 1433759) (lf 1433759)) (node (lf 12953559227) (lf 1032268) (lf 12953559227) (lf 12953559227)) (node (lf 123710025179345) (lf 101165404782618) (lf 123710025179345) (lf 123710025179345)) (lf 3473719)) (node (node (lf 120409073868947) (lf 136350985551916) (lf 120409073868947) (lf 120409073868947)) (node (lf 1630279) (lf 1035953267077333092) (lf 1630279) (lf 1630279)) (node (lf 1621361843598311524) (lf 7969849213937586257956) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3375461)) (node (node (lf 55528894341157) (lf 12482723894) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040845519) (lf 1103500668712976446) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 7674755358550294872112) (lf 8121147479) (lf 8121147479)) (lf 1008900880973791243)) (node (node (lf 3288719399) (lf 1116994970223034426) (lf 3288719399) (lf 3288719399)) (node (lf 1794139) (lf 999900281742016524) (lf 1794139) (lf 1794139)) (lf 3195149) (lf 1026937272601968724)))) (node (node (node (node (lf 1335435) (lf 15033171979) (lf 1335435) (lf 1335435)) (node (lf 4362477615) (lf 954868679890862144) (lf 4362477615) (lf 4362477615)) (node (lf 6241869909) (lf 8560027921910960783380) (lf 6241869909) (lf 6241869909)) (lf 3326231)) (node (node (lf 10403111059) (lf 94563100688428) (lf 10403111059) (lf 10403111059)) (node (lf 105015844126878) (lf 126458065109076) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859747) (lf 7674755346455666966554) (lf 1859747) (lf 1859747)) (lf 3260741)) (node (node (lf 990895282651873420) (lf 116553870311476) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1777861) (lf 1103503964563554326) (lf 1777861) (lf 1777861)) (node (lf 7315497005) (lf 7305766428382346068006) (lf 7315497005) (lf 7315497005)) (lf 3424633)) (node (node (lf 1400875) (lf 116556688949302) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 666609712812425228) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445854497302812229816) (lf 999907981276201030) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 102258474139659))) (node (node (node (lf 106507) (lf 8486276978811053899804) (lf 106507) (lf 106507)) (node (lf 12550824083) (lf 12885934144) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034775) (lf 8560199058696801173524) (lf 53332690034775) (lf 53332690034775)) (lf 3211559)) (node (node (lf 10256632915856606773254) (lf 864785692227010604) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1153027620231119024) (lf 1117018059967332438) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9003056068993060733092) (lf 118759604551712) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244369)) (node (node (lf 14966579355) (lf 119852807929908) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921869) (lf 134702523777060) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007715) (lf 8781650069469870669862) (lf 1007715) (lf 1007715)) (lf 3408255)) (node (node (lf 26941055131661) (lf 1032246) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106587207) (lf 6051225687487578062860) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007229) (lf 1071978769453793374) (lf 2007229) (lf 2007229)) (lf 954865381221548043))) (node (node (node (lf 11543879818) (lf 954848888547098652) (lf 11543879818) (lf 11543879818)) (node (lf 32439015923739) (lf 14630469708) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269275294) (lf 999900282413105174) (lf 123160269275294) (lf 123160269275294)) (lf 3178801)) (node (node (lf 50031738740763) (lf 1035922479141011500) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 14630764634) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 7010555471708161441828) (lf 131407143297191) (lf 131407143297191)) (lf 3391835)) (node (node (lf 11476983971) (lf 125352782102580) (lf 11476983971) (lf 11476983971)) (node (lf 6375989319) (lf 134702523875376) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 891813893100847152) (lf 1728691) (lf 1728691)) (lf 1026906483658555403)) (node (node (lf 103915728511117) (lf 1116994970222952506) (lf 103915728511117) (lf 103915728511117)) (node (lf 1549291054346977364) (lf 8560027917512914272268) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3219847) (lf 8560199085085080240196) (lf 3219847) (lf 3219847)) (lf 123151745384459))) (node (node (node (lf 2214731789) (lf 1008892084881113116) (lf 2214731789) (lf 2214731789)) (node (lf 12953559197) (lf 1035944469373567060) (lf 12953559197) (lf 12953559197)) (node (lf 1013431976714764496) (lf 6272631660065350516762) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440955)) (node (node (lf 1286173) (lf 5100716084) (lf 1286173) (lf 1286173)) (node (lf 12027736546106338197510) (lf 15436071014) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016101) (lf 8560289139485441769508) (lf 16712016101) (lf 16712016101)) (lf 3506533)) (node (node (lf 15302230181) (lf 954868679756480566) (lf 15302230181) (lf 15302230181)) (node (lf 1513254010252525584) (lf 1103496271069052996) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8523800631) (lf 8191327243009885143088) (lf 8523800631) (lf 8523800631)) (lf 102258474123275)) (node (node (lf 4228243499) (lf 9150593969139103825978) (lf 4228243499) (lf 4228243499)) (node (lf 104576584825608357357961242) (lf 7674755338759085572108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326221) (lf 116557561708628))))) (node (node (node (node (node (lf 286725) (lf 8456421387) (lf 286725) (lf 286725)) (node (lf 11879702699) (lf 126456320278586) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066955) (lf 6272586620770541846548) (lf 122610245066955) (lf 122610245066955)) (lf 3293455)) (node (node (lf 5436219409) (lf 119857237147676) (lf 5436219409) (lf 5436219409)) (node (lf 69823350956087) (lf 8412697198885266473044) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 6494019610548032061466) (lf 1859683) (lf 1859683)) (lf 3350935)) (node (node (lf 10478164982626875818004) (lf 864793387331960884) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15503777987) (lf 134702523645972) (lf 15503777987) (lf 15503777987)) (node (lf 16040878283) (lf 7453277330577507614758) (lf 16040878283) (lf 16040878283)) (lf 3285391)) (node (node (lf 126455515504802) (lf 12885426230) (lf 126455515504802) (lf 126455515504802)) (node (lf 1728595) (lf 1103503967784779846) (lf 1728595) (lf 1728595)) (node (lf 16645021926) (lf 972881985465417790) (lf 16645021926) (lf 16645021926)) (lf 116557561364532))) (node (node (node (lf 106663500726410) (lf 15301640203) (lf 106663500726410) (lf 106663500726410)) (node (lf 105564995961004) (lf 1008911876090413120) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510321693) (lf 7453277320681902964756) (lf 6510321693) (lf 6510321693)) (lf 3293467)) (node (node (lf 1220629) (lf 1116987273641361452) (lf 1220629) (lf 1220629)) (node (lf 175926222913568) (lf 1026940568519524438) (lf 175926222913568) (lf 175926222913568)) (node (lf 59930430971973) (lf 101166210138144) (lf 59930430971973) (lf 59930430971973)) (lf 3260743)) (node (node (lf 2214846487) (lf 622644) (lf 2214846487) (lf 2214846487)) (node (lf 1044953874766020804) (lf 134701180551200) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 69826438291535) (lf 7453367402570055188518) (lf 69826438291535) (lf 69826438291535)) (lf 3187075)) (node (node (lf 102816082665643) (lf 14630469686) (lf 102816082665643) (lf 102816082665643)) (node (lf 102762974726248130400632900) (lf 828743704692031500) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007675) (lf 999910180299456586) (lf 1007675) (lf 1007675)) (lf 9328836662))) (node (node (node (lf 1269899) (lf 864776894657495068) (lf 1269899) (lf 1269899)) (node (lf 11363716796102272647188) (lf 14227767372) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909938767) (lf 909809593067241494) (lf 52232909938767) (lf 52232909938767)) (lf 3522857)) (node (node (lf 1237141) (lf 94563771973676) (lf 1237141) (lf 1237141)) (node (lf 5033746499) (lf 1032278) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 999903577189629984) (lf 61029942616103) (lf 61029942616103)) (lf 3391829)) (node (node (lf 10625612834976808796176) (lf 8456421428) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 100344827939109294114947084) (lf 999889285082234916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 679987) (lf 972878685991010346) (lf 679987) (lf 679987)) (lf 85771235524636)) (node (node (lf 59926403915789) (lf 8265006138411358617658) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232641470535) (lf 7010456379322219577356) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826438225983) (lf 8191246185913173721150) (lf 69826438225983) (lf 69826438225983)) (lf 105558217064459))) (node (node (node (lf 385035) (lf 7084387479601361141788) (lf 385035) (lf 385035)) (node (lf 105016045559979) (lf 1117015860944044108) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332689952801) (lf 8191210135125922136086) (lf 53332689952801) (lf 53332689952801)) (lf 3424565)) (node (node (lf 102815008792731) (lf 123156845821996) (lf 102815008792731) (lf 102815008792731)) (node (lf 11953940565910645915652) (lf 1026943868799320160) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 891813892295540772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277151)) (node (node (lf 1351717) (lf 136347898544180) (lf 1351717) (lf 1351717)) (node (lf 14966989007) (lf 134703463465030) (lf 14966989007) (lf 14966989007)) (node (lf 958517) (lf 1044936280431722544) (lf 958517) (lf 958517)) (lf 85770362912779)) (node (node (lf 8707709976289488486564) (lf 116560715481146) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16711885013) (lf 8560054939110678544396) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 8560289158177139441734) (lf 3318163) (lf 3318163)) (lf 622603)))) (node (node (node (node (lf 155659) (lf 14630469643) (lf 155659) (lf 155659)) (node (lf 11745452199) (lf 1116994970625966138) (lf 11745452199) (lf 11745452199)) (node (lf 999920078253867210) (lf 8559982885914686996500) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227925)) (node (node (lf 5570207763) (lf 1026906485403975708) (lf 5570207763) (lf 5570207763)) (node (lf 106115691405487) (lf 8412724220483030745172) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504023779) (lf 909828290133966874) (lf 15504023779) (lf 15504023779)) (lf 3473729)) (node (node (lf 103914386186381) (lf 1116994970222805044) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630405) (lf 134700240994326) (lf 1630405) (lf 1630405)) (node (lf 130857723248810) (lf 891813892429758502) (lf 130857723248810) (lf 130857723248810)) (lf 3359091)) (node (node (lf 3288653861) (lf 119852807847990) (lf 3288653861) (lf 3288653861)) (node (lf 6107619411) (lf 1103509466014089296) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264583256) (lf 909834889216999492) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 123154631229492))) (node (node (node (lf 2483200005) (lf 16643981323) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 1008911878103760960) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 936849887495585812) (lf 15101305051) (lf 15101305051)) (lf 3490077)) (node (node (lf 10182981059645083369476) (lf 11543167020) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 141300197744817) (lf 1026943867054456918) (lf 141300197744817) (lf 141300197744817)) (node (lf 107598678076773038304280612) (lf 101166881308704) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195211)) (node (node (lf 4228112411) (lf 981901273039798324) (lf 4228112411) (lf 4228112411)) (node (lf 12175256455500754599946) (lf 134703462531104) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 7674755353052736733222) (lf 16040911055) (lf 16040911055)) (lf 3416479)) (node (node (lf 12550774955) (lf 123153758814262) (lf 12550774955) (lf 12550774955)) (node (lf 119311307530437) (lf 7453151215494289850380) (lf 119311307530437) (lf 119311307530437)) (node (lf 1711434936395595868) (lf 999913478834339920) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 123154631229494))) (node (node (node (lf 42334217805837) (lf 1026906483658752028) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544503578662) (lf 125351037157452) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105785658228184424395685918) (lf 7453250300183650320406) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3260715)) (node (node (lf 1515669) (lf 94566456328236) (lf 1515669) (lf 1515669)) (node (lf 13624713411) (lf 123159932829786) (lf 13624713411) (lf 13624713411)) (node (lf 108203214755541699262988326) (lf 1044946171204288544) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359063)) (node (node (lf 1335331) (lf 1026943867054456884) (lf 1335331) (lf 1335331)) (node (lf 5436465227) (lf 134702523793446) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 7453376411968333201450) (lf 2007251) (lf 2007251)) (lf 85767007469579)) (node (node (lf 11068532859376786243596) (lf 9150449853951027707962) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 103367511432038939215151174) (lf 8781343810401557757964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544365527102) (lf 7969903271426765963326) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1008911878976176192))) (node (node (node (lf 1302667) (lf 837755301054070812) (lf 1302667) (lf 1302667)) (node (lf 855787295844221082) (lf 125352782102604) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12986944728738600517664) (lf 8781623039076013375510) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3359031)) (node (node (lf 120409073885339) (lf 1026915281496997932) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377182403) (lf 15033417824) (lf 125908377182403) (lf 125908377182403)) (node (lf 7047274597) (lf 999900283352629284) (lf 7047274597) (lf 7047274597)) (lf 3440993)) (node (node (lf 6778363941) (lf 1008908577555300406) (lf 6778363941) (lf 6778363941)) (node (lf 16040714443) (lf 118759604838488) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 8560145030894435418160) (lf 2023543) (lf 2023543)) (lf 94563100622859)) (node (node (lf 8707709976289488437388) (lf 1026922976333447226) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1843417) (lf 882806691430170636) (lf 1843417) (lf 1843417)) (node (lf 3547567) (lf 8560262138778398425162) (lf 3547567) (lf 3547567)) (lf 981901276328181844)))) (node (node (node (node (lf 548883) (lf 1026943867054456843) (lf 548883) (lf 548883)) (node (lf 16040452263) (lf 1008911876090331200) (lf 16040452263) (lf 16040452263)) (node (lf 999919527894007962) (lf 855765297221861396) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227927)) (node (node (lf 10403094675) (lf 10470015004) (lf 10403094675) (lf 10403094675)) (node (lf 105565935583390) (lf 125358553464916) (lf 105565935583390) (lf 105565935583390)) (node (lf 1892579) (lf 7969849208440028119066) (lf 1892579) (lf 1892579)) (lf 3178821)) (node (node (lf 846763051944411276) (lf 1026926274868150324) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1908935) (lf 1103490770423824406) (lf 1908935) (lf 1908935)) (node (lf 1941613) (lf 999900283486847014) (lf 1941613) (lf 1941613)) (lf 3252619)) (node (node (lf 1333122667527847972) (lf 8456339510) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 14698569923) (lf 1103512766159634536) (lf 14698569923) (lf 14698569923)) (node (lf 141303956054201) (lf 909835988728627270) (lf 141303956054201) (lf 141303956054201)) (lf 1138740))) (node (node (node (lf 319495) (lf 774704901304713244) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 126456722931776) (lf 3959873587) (lf 3959873587)) (node (lf 15101304989) (lf 7453367392674450538516) (lf 15101304989) (lf 15101304989)) (lf 3244321)) (node (node (lf 14295474325) (lf 9150422824656682041388) (lf 14295474325) (lf 14295474325)) (node (lf 9445602264933595545776) (lf 123153758814294) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108474179749) (lf 108863999754272) (lf 128108474179749) (lf 128108474179749)) (lf 3457357)) (node (node (lf 6375858207) (lf 14227767348) (lf 6375858207) (lf 6375858207)) (node (lf 981897982089117834) (lf 134705744511008) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974947) (lf 8191327237512327004198) (lf 974947) (lf 974947)) (lf 3539325)) (node (node (lf 6862972516324592599178) (lf 15435874358) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9002984002601856041108) (lf 8559955859918876213260) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2105533) (lf 1044953873154637912) (lf 2105533) (lf 2105533)) (lf 1138742))) (node (node (node (lf 81000834017453136398098442) (lf 837755296490635292) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16644571321) (lf 8456421452) (lf 16644571321) (lf 16644571321)) (node (lf 1008928926708908190) (lf 909828289865531414) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3440941)) (node (node (lf 118759605059732) (lf 116559775957036) (lf 118759605059732) (lf 118759605059732)) (node (lf 14161633475) (lf 126458467762266) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 8560036937906308562980) (lf 128108608413863) (lf 128108608413863)) (lf 3277145)) (node (node (lf 11476967587) (lf 1035953265466703924) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 1103503965637296166) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 8560199070791429079082) (lf 2023603) (lf 2023603)) (lf 981870490002604060)) (node (node (lf 95119232770189) (lf 1008908577555447866) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882133) (lf 855760899175350284) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303889002688) (lf 8191327250706466537534) (lf 141303889002688) (lf 141303889002688)) (lf 116557561364556))) (node (node (node (lf 1695903) (lf 10469605404) (lf 1695903) (lf 1695903)) (node (lf 12685107373) (lf 136347898544204) (lf 12685107373) (lf 12685107373)) (node (lf 141302345490649) (lf 855768595756744730) (lf 141302345490649) (lf 141302345490649)) (lf 3522871)) (node (node (lf 6862900449933387776138) (lf 11543756844) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 47834057990211) (lf 136354743648356) (lf 47834057990211) (lf 47834057990211)) (node (lf 136904835916005) (lf 8191210142822503530532) (lf 136904835916005) (lf 136904835916005)) (lf 3391845)) (node (node (lf 125905692565667) (lf 1116994970222805046) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712209) (lf 1103503967247908926) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 7969903263730184568880) (lf 8121147447) (lf 8121147447)) (lf 11543085067)) (node (node (lf 4228259887) (lf 119859250413626) (lf 4228259887) (lf 4228259887)) (node (lf 52232909840411) (lf 7453340366678639755276) (lf 52232909840411) (lf 52232909840411)) (lf 3244301) (lf 14227767307)))) (node (node (node (node (lf 1597579) (lf 15033524320) (lf 1597579) (lf 1597579)) (node (lf 4362477613) (lf 8043735284817523802176) (lf 4362477613) (lf 4362477613)) (node (lf 6241869901) (lf 828753600833699860) (lf 6241869901) (lf 6241869901)) (lf 3162395)) (node (node (lf 14161207443) (lf 954857684640104492) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 1035944470984310868) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 7969903251635556663322) (lf 1876069) (lf 1876069)) (lf 3342661)) (node (node (lf 8117414155484147122316) (lf 5771984948) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1908933) (lf 1103509462121775126) (lf 1908933) (lf 1908933)) (node (lf 1941733) (lf 7453340380972290916390) (lf 1941733) (lf 1941733)) (lf 3449251)) (node (node (lf 90067113590792198824411146) (lf 123151745466422) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 46734814781461) (lf 6051198665889813790732) (lf 46734814781461) (lf 46734814781461)) (node (lf 9187586568371679461560) (lf 1044943977549987910) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 5100716043))) (node (node (node (lf 221195) (lf 94568469331996) (lf 221195) (lf 221195)) (node (lf 102266595197074) (lf 1116998269160849472) (lf 102266595197074) (lf 102266595197074)) (node (lf 53332690034767) (lf 8781559987581718446100) (lf 53332690034767) (lf 53332690034767)) (lf 3227943)) (node (node (lf 10256777031044682629126) (lf 8043645201829859950636) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1153027620096901296) (lf 125352782102614) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9003074083391570215076) (lf 122058139484192) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260753)) (node (node (lf 12819095703) (lf 123151745466420) (lf 12819095703) (lf 12819095703)) (node (lf 59928551710789) (lf 101166076616740) (lf 59928551710789) (lf 59928551710789)) (node (lf 1007699) (lf 7453277332776530870314) (lf 1007699) (lf 1007699)) (lf 3441023)) (node (node (lf 24741897609229) (lf 136347898544182) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 6125012663782550487052) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941725) (lf 1071984267011932264) (lf 1941725) (lf 1941725)) (lf 102260353220619))) (node (node (node (lf 139275) (lf 981870486713974812) (lf 139275) (lf 139275)) (node (lf 11585104751532957909034) (lf 1117012562409111628) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610177917086) (lf 1071957876451164182) (lf 122610177917086) (lf 122610177917086)) (lf 3211569)) (node (node (lf 50031738707987) (lf 11543429164) (lf 50031738707987) (lf 50031738707987)) (node (lf 46734412128323) (lf 1117012562812010586) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870068535266394310) (lf 7969786163542802956324) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440987)) (node (node (lf 12013854883) (lf 15435874356) (lf 12013854883) (lf 12013854883)) (node (lf 7449731143) (lf 1103489672657010736) (lf 7449731143) (lf 7449731143)) (node (lf 1108019663920054450) (lf 909828291610361904) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1026906486276390940)) (node (node (lf 130304007577741) (lf 102263037722682) (lf 130304007577741) (lf 130304007577741)) (node (lf 1549304248956297302) (lf 828753600296828940) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3227907) (lf 7969903275824812474438) (lf 3227907) (lf 3227907)) (lf 123154631229516))) (node (node (node (lf 3288473613) (lf 1026906483659030556) (lf 3288473613) (lf 3288473613)) (node (lf 12684992669) (lf 14227783764) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942040) (lf 6493992588950267789338) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3506491)) (node (node (lf 18143888236565) (lf 125351036895284) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027736550504384708614) (lf 16644030584) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136355080093924) (lf 828755801064947750) (lf 136355080093924) (lf 136355080093924)) (lf 3539301)) (node (node (lf 3691307043) (lf 105558888153142) (lf 3691307043) (lf 3691307043)) (node (lf 1513262256791076880) (lf 1103500669115629636) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986798679) (lf 882809992917844030) (lf 7986798679) (lf 7986798679)) (lf 105557411659787)) (node (node (lf 7449468971) (lf 1008908579568877626) (lf 7449468971) (lf 7449468971)) (node (lf 104576584825608357357895706) (lf 8191264172823892541452) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162383) (lf 119856096297046))))) (node (node (node (node (node (lf 548869) (lf 9329164374) (lf 548869) (lf 548869)) (node (lf 11879702695) (lf 1035930177333149754) (lf 11879702695) (lf 11879702695)) (node (lf 122610245066907) (lf 828747003763834900) (lf 122610245066907) (lf 122610245066907)) (lf 3326223)) (node (node (lf 1204243) (lf 8412724189696705167388) (lf 1204243) (lf 1204243)) (node (lf 69823216705591) (lf 119860995244116) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 828755800259641370) (lf 6913040483) (lf 6913040483)) (lf 3375425)) (node (node (lf 10478164982626875817996) (lf 102259682132020) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15503843527) (lf 1103490770289606676) (lf 15503843527) (lf 15503843527)) (node (lf 16040878251) (lf 7969786164642314584102) (lf 16040878251) (lf 16040878251)) (lf 3309935)) (node (node (lf 15436406946) (lf 1116998268757737526) (lf 15436406946) (lf 15436406946)) (node (lf 5839167571) (lf 1103509465343000646) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 999903583229689918) (lf 2039929) (lf 2039929)) (lf 5771788299))) (node (node (node (lf 1409392645) (lf 15301959780) (lf 1409392645) (lf 1409392645)) (node (lf 11879694508) (lf 12885606464) (lf 11879694508) (lf 11879694508)) (node (lf 6241820749) (lf 8560081965106489327636) (lf 6241820749) (lf 6241820749)) (lf 3326235)) (node (node (lf 46732801187861) (lf 94566456131628) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691421881) (lf 1035947767908483158) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731139018789) (lf 909818389160312864) (lf 57731139018789) (lf 57731139018789)) (lf 3293511)) (node (node (lf 4228128799) (lf 136347495530548) (lf 4228128799) (lf 4228128799)) (node (lf 1663051) (lf 134701583253536) (lf 1663051) (lf 1663051)) (node (lf 69826438291503) (lf 7453376409769309945894) (lf 69826438291503) (lf 69826438291503)) (lf 3219847)) (node (node (lf 11745468587) (lf 1026943867054456886) (lf 11745468587) (lf 11745468587)) (node (lf 102762974726248130400632852) (lf 7010429357724455305228) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007725) (lf 1044946176573243466) (lf 1007725) (lf 1007725)) (lf 119852807667723))) (node (node (node (lf 1400971) (lf 85767007666204) (lf 1400971) (lf 1400971)) (node (lf 1387172460461588500) (lf 1117009263874179148) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825364451415) (lf 828753600967917590) (lf 69825364451415) (lf 69825364451415)) (lf 3162411)) (node (node (lf 12416376981) (lf 1008900880974053420) (lf 12416376981) (lf 12416376981)) (node (lf 5570617411) (lf 136347898544214) (lf 5570617411) (lf 5570617411)) (node (lf 57731273252903) (lf 909834881834975264) (lf 57731273252903) (lf 57731273252903)) (lf 3424597)) (node (node (lf 10625756950164884652048) (lf 1008926169741606964) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 100344827939107644646129676) (lf 1103503965503078436) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 111830139851395718072385586) (lf 999900283755282474) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 85765531074571)) (node (node (lf 11068262641749675245580) (lf 8412580091001303466042) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232641470487) (lf 7305604284502109274124) (lf 52232641470487) (lf 52232641470487)) (node (lf 14093884496544902529118) (lf 8560181067388035842110) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 954868679756480523))) (node (node (node (lf 647199) (lf 8412553052910864777244) (lf 647199) (lf 647199)) (node (lf 105016045559963) (lf 123153758814284) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555735073) (lf 8560181045397803286550) (lf 53332555735073) (lf 53332555735073)) (lf 3473717)) (node (node (lf 120407194837147) (lf 1008900882987483180) (lf 120407194837147) (lf 120407194837147)) (node (lf 11953940565911115702276) (lf 126458870415456) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9076870067985174806694) (lf 909828290805055524) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163)) (node (node (lf 3557072931) (lf 102259682132022) (lf 3557072931) (lf 3557072931)) (node (lf 16040730831) (lf 134703731900490) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 1071957878195994672) (lf 2040053) (lf 2040053)) (lf 85771236130844)) (node (node (lf 8707655931444491223180) (lf 9150539925943575281722) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777877) (lf 7453277316283856453644) (lf 1777877) (lf 1777877)) (node (lf 3326211) (lf 8781650087062056714310) (lf 3326211) (lf 3326211)) (lf 116554004594695)))) (node (node (node (node (lf 286731) (lf 14630871130) (lf 286731) (lf 286731)) (node (lf 12819226795) (lf 954868679756578880) (lf 12819226795) (lf 12819226795)) (node (lf 999920078253867162) (lf 738671705165398036) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277077)) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (node (lf 106115691405471) (lf 8486511196778003169364) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876195) (lf 936849887898239002) (lf 1876195) (lf 1876195)) (lf 3522881)) (node (node (lf 121506572230797) (lf 102263037575220) (lf 121506572230797) (lf 121506572230797)) (node (lf 15638077639) (lf 1103472078725873686) (lf 15638077639) (lf 15638077639)) (node (lf 130857723052202) (lf 909828290939273254) (lf 130857723052202) (lf 130857723052202)) (lf 3391859)) (node (node (lf 7046750245) (lf 125351037075510) (lf 7046750245) (lf 7046750245)) (node (lf 14698586323) (lf 1103503968992739416) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988130267224) (lf 936856486981271620) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 125351036878859))) (node (node (node (lf 4630683653) (lf 16644137080) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 8486529200181396406336) (lf 3691421747) (lf 3691421747)) (node (lf 14832853205) (lf 999900282278887444) (lf 14832853205) (lf 14832853205)) (lf 3522845)) (node (node (lf 10537312403) (lf 1116987273641377836) (lf 10537312403) (lf 10537312403)) (node (lf 106115557171377) (lf 1035951066443415638) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678058756990325784612) (lf 909823886718533664) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3244363)) (node (node (lf 6375596059) (lf 1008922871206674484) (lf 6375596059) (lf 6375596059)) (node (lf 13893198019) (lf 134704133701664) (lf 13893198019) (lf 13893198019)) (node (lf 16040911023) (lf 7969903258232626429990) (lf 16040911023) (lf 16040911023)) (lf 3441021)) (node (node (lf 11745452195) (lf 1035953265466703926) (lf 11745452195) (lf 11745452195)) (node (lf 121510330785989) (lf 7674512144379207122956) (lf 121510330785989) (lf 121510330785989)) (node (lf 2105589) (lf 1044949475108126800) (lf 2105589) (lf 2105589)) (lf 125351036895243))) (node (node (node (lf 80999653353768227677749252) (lf 10469408796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512784544503578646) (lf 126450683002956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195727) (lf 828759098526138390) (lf 123710025195727) (lf 123710025195727)) (lf 3309867)) (node (node (lf 1777813) (lf 8043735273822407524396) (lf 1777813) (lf 1777813)) (node (lf 13624729795) (lf 9150593986731289870426) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 828753601907441700) (lf 128108608643239) (lf 128108608643239)) (lf 3490135)) (node (node (lf 2885984291) (lf 15033172020) (lf 2885984291) (lf 2885984291)) (node (lf 5436465223) (lf 101166210834470) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 7674755355251759988778) (lf 2007219) (lf 2007219)) (lf 85771235721244)) (node (node (lf 97318390292645) (lf 954865381221695546) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151126) (lf 738667307118886924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018081) (lf 8560199081786545356862) (lf 17249018081) (lf 17249018081)) (lf 12885426187))) (node (node (node (lf 1433739) (lf 105563585773596) (lf 1433739) (lf 1433739)) (node (lf 855787295844155546) (lf 15435874380) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025212121) (lf 738675003700281370) (lf 123710025212121) (lf 123710025212121)) (lf 3408183)) (node (node (lf 102815008776339) (lf 126455380754476) (lf 102815008776339) (lf 102815008776339)) (node (lf 15369674949) (lf 1117015861346893920) (lf 15369674949) (lf 15369674949)) (node (lf 8121032807) (lf 1044936279626416164) (lf 8121032807) (lf 8121032807)) (lf 3490145)) (node (node (lf 6778429477) (lf 1026922976333217846) (lf 6778429477) (lf 6778429477)) (node (lf 14966972615) (lf 134705074077790) (lf 14966972615) (lf 14966972615)) (node (lf 8523817079) (lf 7453367408067613327408) (lf 8523817079) (lf 8523817079)) (lf 954857684640038923)) (node (node (lf 1433647) (lf 1035930175722405946) (lf 1433647) (lf 1433647)) (node (lf 16711950553) (lf 909828289194442764) (lf 16711950553) (lf 16711950553)) (node (lf 3383707) (lf 8781623067663315697738) (lf 3383707) (lf 3383707)) (lf 1008922874092453972)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026943869671735392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040583343) (lf 12885524544) (lf 16040583343) (lf 16040583343)) (node (lf 1810525) (lf 909808493555613716) (lf 1810525) (lf 1810525)) (lf 3277079)) (node (node (lf 12013707411) (lf 94561624293420) (lf 12013707411) (lf 12013707411)) (node (lf 864796144299262110) (lf 9150611997831264501844) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007331) (lf 8191210137324945391642) (lf 15504007331) (lf 15504007331)) (lf 3195205)) (node (node (lf 990878240020267148) (lf 12885426228) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15638077637) (lf 1103496267982045206) (lf 15638077637) (lf 15638077637)) (node (lf 7315693645) (lf 1044936279760633894) (lf 7315693645) (lf 7315693645)) (lf 3375481)) (node (node (lf 162734700544036) (lf 1026937269984591926) (lf 162734700544036) (lf 162734700544036)) (node (lf 14698569875) (lf 5534689831825006821388) (lf 14698569875) (lf 14698569875)) (node (lf 136904835801273) (lf 936857586492899398) (lf 136904835801273) (lf 136904835801273)) (lf 136348770959412))) (node (node (node (lf 581639) (lf 774704901438930972) (lf 581639) (lf 581639)) (node (lf 3691405331) (lf 1035933475868033088) (lf 3691405331) (lf 3691405331)) (node (lf 14832803997) (lf 7674755343157132083220) (lf 14832803997) (lf 14832803997)) (lf 3277089)) (node (node (lf 116558702747794) (lf 864785691555921964) (lf 116558702747794) (lf 116558702747794)) (node (lf 1153027620231151800) (lf 1035953265466703958) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041039229124) (lf 111063023042592) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178833)) (node (node (lf 10671579287) (lf 1117009263874179124) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921925) (lf 792723702222815268) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 8560262118987189125158) (lf 974931) (lf 974931)) (lf 3359103)) (node (node (lf 1417261) (lf 126452293746742) (lf 1417261) (lf 1417261)) (node (lf 9003002017000365523092) (lf 8781316788803793485836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 1071975470918910040) (lf 2007277) (lf 2007277)) (lf 864793387331960843))) (node (node (node (lf 94568470126730) (lf 864776894657511452) (lf 94568470126730) (lf 94568470126730)) (node (lf 1531963) (lf 1008926169741606988) (lf 1531963) (lf 1531963)) (node (lf 123160269373598) (lf 936849887629803542) (lf 123160269373598) (lf 123160269373598)) (lf 3457325)) (node (node (lf 1269787) (lf 954857687458938924) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 1035947769519194202) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 8560054952304818077732) (lf 131407143526599) (lf 131407143526599)) (lf 3342681)) (node (node (lf 12013838499) (lf 15301640244) (lf 12013838499) (lf 12013838499)) (node (lf 6375989323) (lf 1103509463195516966) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 8781559999676346351658) (lf 1859795) (lf 1859795)) (lf 1008892084880637963)) (node (node (lf 97318390243469) (lf 1026922976333365306) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769431) (lf 909804095509102604) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 8560262132181328658494) (lf 3187075) (lf 3187075)) (lf 119852807847947))) (node (node (node (lf 1695919) (lf 8412670146501176623132) (lf 1695919) (lf 1695919)) (node (lf 12685107357) (lf 1008922871206690900) (lf 12685107357) (lf 12685107357)) (node (lf 141302345490641) (lf 909811792090497050) (lf 141302345490641) (lf 141302345490641)) (lf 3359035)) (node (node (lf 8043492070650799079562) (lf 1116987274044571692) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 56630151012419) (lf 15301853284) (lf 56630151012419) (lf 56630151012419)) (node (lf 15638257893) (lf 8560145024297365651492) (lf 15638257893) (lf 15638257893)) (lf 3424613)) (node (node (lf 11544076450) (lf 102263037575222) (lf 11544076450) (lf 11544076450)) (node (lf 53331750412365) (lf 1103509464806129726) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800679) (lf 8191264192615101841456) (lf 8523800679) (lf 8523800679)) (lf 11543863340)) (node (node (lf 7449485359) (lf 8412724206189379584058) (lf 7449485359) (lf 7449485359)) (node (lf 50033349713947) (lf 7453367388276404027404) (lf 50033349713947) (lf 50033349713947)) (lf 3260685) (lf 1117009265149542484)))) (node (node (node (node (lf 1335443) (lf 123153758814219) (lf 1335443) (lf 1335443)) (node (lf 4362477585) (lf 8265096213702441074752) (lf 4362477585) (lf 4362477585)) (node (lf 6241869853) (lf 7453232284685629177876) (lf 6241869853) (lf 6241869853)) (lf 3195163)) (node (node (lf 12013756563) (lf 94563771777068) (lf 12013756563) (lf 12013756563)) (node (lf 35738356162593) (lf 136353669906516) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930162520133) (lf 8560199061995336056858) (lf 59930162520133) (lf 59930162520133)) (lf 3162439)) (node (node (lf 990895282651824268) (lf 123151745384500) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1777873) (lf 909811794976522266) (lf 1777873) (lf 1777873)) (node (lf 1941677) (lf 7969849215037097885734) (lf 1941677) (lf 1941677)) (lf 3473785)) (node (node (lf 10994466657705893576714) (lf 125351037157430) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 51133264076869) (lf 6124985642184786214924) (lf 51133264076869) (lf 51133264076869)) (node (lf 9445854496202495295672) (lf 1071965575314260038) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 116553870131211))) (node (node (node (lf 352267) (lf 774704906270769180) (lf 352267) (lf 352267)) (node (lf 1387137825643986964) (lf 981901273039798348) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701915) (lf 828747003898052630) (lf 69825498701915) (lf 69825498701915)) (lf 3260711)) (node (node (lf 10256777044239291965446) (lf 8265006130714777223212) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1597507) (lf 15435874390) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 909831583300042784) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293521)) (node (node (lf 14966579351) (lf 125351037157428) (lf 14966579351) (lf 14966579351)) (node (lf 42336231399437) (lf 1103490771363348516) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007667) (lf 8560081977201117233194) (lf 1007667) (lf 1007667)) (lf 3473791)) (node (node (lf 59926403964965) (lf 864793388137316410) (lf 59926403964965) (lf 59926403964965)) (node (lf 65427317923927) (lf 6272586616372495335436) (lf 65427317923927) (lf 65427317923927)) (node (lf 1941693) (lf 7453367415764194721854) (lf 1941693) (lf 1941693)) (lf 1026922976333217803))) (node (node (node (lf 253969) (lf 1026906483658768412) (lf 253969) (lf 253969)) (node (lf 11585104751532957909018) (lf 119855223881804) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 7305766419586253045782) (lf 1843297) (lf 1843297)) (lf 3309873)) (node (node (lf 85231410240267290920763402) (lf 119858310889516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 8486529217773582450784) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 8191147092427720228900) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490139)) (node (node (lf 15235080355) (lf 126452293746740) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 1103500667773452336) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 936849889374634032) (lf 991349) (lf 991349)) (lf 10469212171)) (node (node (lf 103915460010125) (lf 954865381355978810) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101272277) (lf 7453232280287582666764) (lf 15101272277) (lf 15101272277)) (node (lf 3252619) (lf 8560199086184591867974) (lf 3252619) (lf 3252619)) (lf 125351037075467))) (node (node (node (lf 5435957261) (lf 1035913683047989276) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 1117009263874195540) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 7453223280784909303834) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522875)) (node (node (lf 18143888236557) (lf 442420) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736550504854511622) (lf 1103463281961631756) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040960227) (lf 7453250308979743342630) (lf 16040960227) (lf 16040960227)) (lf 3424615)) (node (node (lf 6912663591) (lf 1008911876090232886) (lf 6912663591) (lf 6912663591)) (node (lf 1513262256791060496) (lf 1103509465208782916) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 7986798647) (lf 891817192172601406) (lf 7986798647) (lf 7986798647)) (lf 5100699659)) (node (node (lf 4228243495) (lf 125356808634426) (lf 4228243495) (lf 4228243495)) (node (lf 104576584816600607743361050) (lf 8560199054298754662412) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211535) (lf 123154631229526))))))
set_option maxRecDepth 524288 in
private def p27666 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4b412c808f0376068432786e70c4a3b2406f461f86b6184669683111a4d015e02b861f1912313409681f50442184439286310cb632ac040829f028a03ec75f8e8a8c3f187c6208681010231da340c249026205440fa8c77053e1a0432ec7150cba3232340c03f0c6a192c0a2819f01f606dc745465d806a185478f8649819a302a30fc151007e07d409682590346192c32487150e4e185431986810c3e02046228249043e3baa30fc12d04423154622829f028a03f40668c00844304b401a82491dad015e64180570102329a02bccff04b207d430f80fb1d16015c0db86490e4e1974653829f0441187e625808f025a096401f80df0c3e1c9c3198f03194d17fe02181b700b5015e01f8043034206dc02b406b8c96192438a87270c2a17fc03580bc9e47022c6004ec981fe329a035c44500d51a0e0d186239d92188a15dc6e70d050ace15d85b505651ac634286b08c3b1c9430e4f21803e060a78fc08901753c7601082f09e37011478cc13b1e113c5e0b78e0c9e2b054c789c21503053c4610382269d3f3a7c0d14f0f86de139a301c60300d53b8e01a8ee29e1b0fb42414f0b86c601e2784c36500f1219600f80c290ab215414288649e0f082c114460f8e0a183a782c20905353c0e14f81449e0300fc74c4eff9cf61a8277ececb02953bee35086ad8e4e1ab277cc047040a01e2742c06b1d0a02f277bc20700f13bc6096803d1de13bd603b82269de70dcc22e4ef1811e092474c46078c0e01aa73ece7d02893bbe0db82269ddb01cc11345fd8bfa01aa387c72d0e1e151a775c25905153ba6232837c9dcf0a741144ee5853a06dc1124ee3811e04ac01f82590492037c76b8e870c4139c6160834f002e01ac73885d89dc31b9c32746998e2a1a6276fc15503d11aa634286a89dbb075476dc15502ed3b662ff806a9cef09640358e7701bd3b5e04780ba833b09640ce4ed588320e3421d83fa9da710ec572429784120a5a768c07304513ac62af8eb0854b08741524ecf85060a82766c73b0cf31cb433c4ecb9d0e18d2764c7050c993b1e36086850bf53b1632786e70bf13b0e0eb82249d83081c1144ebf836e088275ec71b0d153aee0eb82269d73081c0c14eb78b163ad62d687190e5a1caa759c6670c871c2c32145eb8bd61b22736c2071cd93ac62b7858a9d5f1cec36dc72d0db51c6e38e871a8c0b181403546c58e5a1b1272dc5650462090a33bc2a11cb619da2e5c5790882172a756c23104813aae09c829a9d5313ac7064ea7846a0a1c12f47378e721cdc7314ea586ce01e2751c37308b13a860cf8e9f80d639c432446478e4a191a74ec14108b93a6e0a884c9030118f638a863c9d3300cc0358e8501813a5e39c86769d2b01d414d4e938aca0904730858a8be71c9c2f94e118a8e16b4708870c9d2317bc2e54e8f8abe17bc7314e73895a151c73986f29d1b1c9c3244e8b8086015a300c60100d51a8e38a86a286030b141e583009d1301241b080788bc7178c0354e878e2a1852742c6150e2a18022f1c5e30c05197e18884dc8bcb01ac30282210bca197a741c7250c213a060b788a28baf00cc2eb4e7f8426060a30bc7050c45178e2f18617017539f614e829280b3010c02c4e7b8e4e187a73cc36b08b91a7e392869e9cef187c738c7270bfd177e31881468bb70a741a5814500d639c431845d7811e01ac2fe85ff0c02175c2ed85df0c62187c30a814701c210ec05e463f8c2e1c1431f4e758c66182e393860a9ce71ce438646418bca190207cc045013603e2738c7250bf939be1098e6d82a6060a735ce030b1139a601181769ccf17242f7c7370bde1ca639485ac9c0b011407c467586de117214ac56f1c090a4e14a8073052517b62f686749c9f393c33b415f82ba057c2ae4e658ace0f9427c8598847f059411f45eb8bd61c82731c56f1ca51b3636686769cc31c64331c72d0cc517a638d85e90d160a8272fc2190541397603b845a9cb717bc3434e598af6172a72bc6870cdb1ce43364e55816a0462729c5a10b95199633282a30bd21a2a728c7371c9f1ce43304e4d848638962d68e250cc916362af858c9c9708bc0bf824c8e231c442a346c78e3a1b1a36cc6d90e7218a2724c6df0de219f2723c7390db1391636c86cd8e721c5a361c5e90ce2093a1e6c3cd0d861ce43664e438e3a1992720c27b0b8538fe10781b49c7b1624376c46b0e361c743764e3b8ad212dc2de83b09c7315ec142824c9c6f055c0aa82709c6b05540e981b49c2f0b3c70b4e3389de28122cfc5cf0b3d38c613a8270800f09e42e14001800e000c000834f07860be405e8e2f8d4a38b638286169c5701c40124e298ac212cc713c5ad0dee389638e872e9c47055c0ac855c9c430dcc03c4e1f8ba2167a70ec5830b39386e2b3859e9c33082c2984e1780920da419a447788ee11c42e1445780920b3470b445388ae01d42294e1786c20cd270ac5ad05421cac39686889c270fe42d686d91c231ce43944e0f82b606d2706c55f0b1612b438c86f58e5a1bd20e4c1c91c1716b432b870b0e61382620c83fa9c0f0e0403c4e058b161724701c7171c031ce439b4dff814203da6fdcdfb1bfb2a441ea8ab09bf70f5c1ec8a7c9bf3157c2ba858c9bef0e441c980249beb169411a828104b9062e0ad820d031537ce20c85a308760e341fc419582fe06522c4c55f0b11) (q (ReplayFast.packedGroup 6 0x3026bcc34b06a601e410b8d789bd3010c02b8de919fe32246a7803503e600f40428deb019a034c6558c231aa2048c6f7c0fd08d2177e2fe85de9bd70d446f581411aa537ae1a5835300f2085c6ab4de9807e07c46f48c83193600d40a88085019231dc62081250bfe067c74681911db2327c1a78315193137a60f8803f0086015c0058c17006a054404080cd01a63c7c08bc1230c9a3a3430b8637022e3b62666c2170a6130f61d180aa987338dc0bb443d8c6e39f208bc123022e03f4045814701c20fcc21e8c39028237a42348dea9873117c1a58079042e30e41a984691bdd30e622a8de8822f0d2c61b835106a630e461e8141022d332e01783a30116332616080ab0c1e178260bcc170015331e1658308982f06440a8803503e200fc65b8ccd019a0324190831d062a305c6228ccb198e3324045812b010a00bc7384f2b84ae0a42794c4c10611188e06f862303453c7e2ff819e9de337b42638ddc9dd3131c76bc2c105f53b1628f81e483cf2f5c6e78c17004e013a0f1c1e70b7e078a753c17702b2144274dc6b706f13a4671384b0822f085c03c400b80ae329c0058d0e800b013c002819e8017045c066800a9d1f023c09185f10bee187431b80df028a095c72cc29d0521002e0f8808117be06ec07f8029024600fc60f8ed70116009c02785f50be217dc306861d0c8e18dc05580a901c2067c0a3838908363ab400586610bfa391c21e83f8822f010c08b461f8a3e07a2014c029029e18460278ec5033d045e040812303e200fc06480cd01a6312c60f8d2f0066023c07e81170bfa18043188e87028e02f423483c30c21045e08b81411a620d4430f4e098b5a1a3c151473986a60dea39ac21705311cce07d80588e630934397c66d0cc11c9e080872688d71cac377846a8e5b032462647278116193a035c13300d5175e09785d68e4b1684748464f83f6193a0cec03f03391c761a88ee88e2b07fc7784713806e3a6a180c35706011c462d08e8e852b168414a470b824a3c7a384c5a51d4d1c1e2d08e588803168c20043fd8b460ff21fcc5a307f112be2b084ae8963158425840df807a037a029c03b00a5067e01f819e81c300f407040e3807a038a17ec03705f90bee01b82fa809f00ec027432b80820caa17cc03705f10bfe01b82fe830300d40c040c18066030205ec033017902fe01980be817700cc05d432980820ca2028c03b00a1015601d8054848b159412242438aca090a123c565048d0eae2b183aa8753158c1d443a78ac60e9a120c5650481068e01f81a2865b0104196458b8abe162a2e3c5a10b8d09762d2825c87ff168c1ff43fb8b460fea382c5a31c11098e2d2826284c31694130425f8b4a097a2c7c55f0b1d0e962b183a48b9316842e445cd8b4217320d0c03f034112ce2b084b28957158425544ad8ac212b2381c71d0e211bfe38e86fe8ce31c7433846f78e3a1bda378c72d0e251ace39686b28ca71cb4329462b8e5a18aa2eec7150bb91b4e38a87028d571c54369460d8e2a18322fec7250bf91a4639286aa8d1f1a44347467f8d2219fa335c6910cd5191634886448c5f1a4431746ef8de21bba36fc6f10dbd1b3e37886ce8d931bc4364462d8de218b2164c70b05911c0638587008d6b1c2c35a46f98e161be22f3c7390bcd1a1634287088dd31a1437446d78d0a1b5a360c6850d811a76342869c8dcf1b9c38346e58e0a1b9236ac7050da918de38286368bb31c9c2ec46978e4e1a5a2d6c7350b591cae39985ac8e271cac2d6470d8e6216b2349c72f0b59151e38985468bcf1c342a342c98d260b2200bc5e7002d17862f080168bbb177400b45d98bb2005a145c259025a07ec1454ec982463b22756c5651d593b562d18ed48b9716842e54e658b06399271fc0471c7d167e2b3859e9c3b159c70e4e35808e38d270fc5671c3d0cd6024833480b7010c02d44b98ad212e20dac0470369383e0238e0e8b33159c2cc43b38ad60eca25bc569096d12fe2b484be897715a425d44bd8ad212f21dcc56b07710ed62b583b4876315ac1d843b78ad60eda2cec5670b39166e2b3859a9bff01146ff40f7808a03da07ac04501e9045e1a58079042e34cc1a9835d0c21015e02b81171e4f03246c04f259b960c446e04eeb836e05da76bc03f17be307c0dd808b0202068431180de9d9300f404580fd01bd195e24c80248c2b199c0fac70b0cad045e02b81170192357208bc0570c2a07d47644115822e170408a4ec9819235026e7cdcf01fe03f45d64dcf97ae040460b41f583ea1a0e0648c8c83eb05440fa86830c9e022c6b4c0c9018a30aa341c0c9018a197665b80fd1855193e01f812d04b21a0c06f46158192343a02bc0571a3a35a46498d4918c207cc01e8151197e020430a8bf5037603fc0cf864f0dce17e402780271866196e0668d808c2b36046498151011e04ac01e81f3006a17fc0cf864b0e2a18540c88dcf01a60c5405e8dcd0786370202bc0571916341469e8c51007a09640ff81511d91015e02b865b0cba32246268be300fa32ac14f80ff025a088476581448cbb07d401f81510cba31045dc812d04b201f40dd81a30c9e1b9c2fc8625188a03fc027800301bd19760a8803f03ea04c41248ed7179206ec0cf865d0c953b5e0a8803f03ea0964764c1a31d7f192c340c7150c2a088232dc1f519fe320c6258bdf007e) (ReplayFast.packedGroup 6 0x1540a3802700560ddc61a8319186d01ae0fc815100d606845eb8123018a373c5d6808b0c46095c5f7813d04120aac14841a1827a08240fc8151007e00d402180c900f20d2c65b812304b6181430180fb1dc218dc0a28ee5033d01ae0fc8151006a0b7417b8bb917de023c104803f055608940db819f019a373c311806b04ae06845fe42f785ba307c17b8c55008608240fc8151007e00d4047862304ae0e2c0a08da500d6122e777819e871707e401f8035071632da17bcc1f05ba08240fc8151006a03ec5ef825b036e05040cf864b1d0e0bdc62a438b80f2176c14842f7811e02f465b8da5078203f46d180cf185501ae3268617011e01ac07042dd824604ac62242c9836e067a12dc03f00863a2c03c81b706963a82002c1170002096c649868317ce2f2463b812716422c7c0fc8151007e00d412487271816009c081870b0112184c30c8e2d0bc217cc3058e8d0c82180c0028051015606040e0842705ba0e2c24582f705921c325f3c68318ee2f9c63f8c6183ae016a5f3c24917ea03ec5f38c4183f2054401a870b005a0224309860b1d1a02a40b5819e97eb07e40a88e8b036e067c3258e8717ea1a0e3418c4097eb00d4124870b17cf302c393c0cd1919096e08b800117ea347410c87271e4e096a32dc4190d25096e0fc8029194e0544630808f0c46096c32d8c61011e32fc6538c331b02009c0698d6f1b9a3a0c05e83c31b820c441868dcb1b7e11a41a18be68e4f05443938ee319fd347602581f902a203fc6e78cbf04b2068c3258e87044203146224c83841608925facc83022e05445fa81171a3a3c9c68e8c6103f205446938d809a5b0c8c06a4d27811e32fc65380d31b9a3c7c325864d1d0e18dc05e8147078611a47924d1d82a2193c771808b19ff35a460080cd18a92fd65fa864f1dc6022c5dc80c51759334e6c081510c9e022c6154c83822e07e40a8873319062fd2653c12d024632fa641cdcf04b203140d18ebf17712f7e07d8e8a8963121c25841a182820a4206fc25903f6187432380df0026068a06fc259025a037a08bcc830002045c6878bdf19fe068468e8c1f85562ffa0d0c1a1019a307a0d0c101011607ec12c812d0e4e037c0a6814f0c4a334c7708eeb03412ffe1048228822f00046418cff194e343c5ff81171a393496147807883b307642888159091e05e2682c20902823c22657c2091d75322e0a0843c98a314c4625c4950a2130ee72c8144984b11a41bc4c1785820be208bc2ab041208940db803d00863b0c06680d30192334c60f8c4b029e00b40458033022e0184041819f1a5a192c18883190bba349c1608d24822f312c0198c1f01fa022c6978209024600f464e8d3102823c2421e8d3303fa045c0cf4bff84b207ec09180cd183e022c07e8623029a053c66981d702ed015e28f81ea8003015c0008d5c8127024c0614be7828e0144324c5f30c65000602b80011a81184621385ac8bff0dbc184443d842e388217ac48f0a2101f630685f480171254271400180ae3234005815103e600040dd819f1dc217e4326863700fa00fc01a8057182e048c07f8d73028e181402a802b06ee363418c8da08003015c646805717de305c091800b00ae0bd421e8191018a31546d380cf06420c546d18da10002365221ec00b00ae10f40c8802f1b4e0c746c642f580ae18442228c170016015c2ff82f48c23305c09180810016054401f81f3006a015c21e81910116369c190831d062a36846c68e711b2911160628c5485eb00d4040803f024607cc0a8819f1d1a3b643258e87011e02f42ee82f51b2a0c540c88da6887b30ac02bc057187610f469e80cd17ce34140fc8c8b195e03fc03d8029184a009c68281f902460544045862304b600f401a827f1ade3a0c30e85fd01c2111405e80c918a111161f9834b088a3a746bb4029837a00a221ecc3b00ae002c6b8843d03e632245e481510c92020408180270c211cb6118825c887b10f4396843d17c62ffc01380cd18452ffe047843d17c603fc0918081006a09fc0c681911aaa0c846a780cd01a6308c6a88469028e18d4319860d1d0e39ec054870b01be08bc5fdcead1c9e09725fcc34300a12fde0478123007a32646a784691bd6177a21ec03503e605440c88bf90006048c0408bf7037603fc0cf86230c9a095c21e4bf797fe03345d6802f063a2fda5fcc0811ae62ffc6ba832117f6048c01e808f063a0c545fb8e7117f135d60648bb89ae7020407f8611837618426b8cc77182e32aa005cc83001633fa6b7c6090c6202a40a28d4d8482198c34482a09a9711a40a34ccb817a18fc0c04cc99c5a17820efc1e103be170a089c11300b130ee6b98c3b1a0a322c69e803502a200f465780cd01a630946ba80fd01160c646b78311005e0e8c6648d70987735cc61d8c891956048c06680d30192308c6a88c4d01fa022c64c4c9d88c60f040a38ecb0179326618c83111a96353401783a3078602ac05e8e830c1130ee6b981f11af2054461d8c77019a034c0648c0b0bfe32746208089033e04943258e87017a0f0c1888c98987735e40a88035007e35cc60b8191063203340698321062230ec6f68ddb1bbe03f46654de9874600bc6644d798016320a6b9c04300ae37a46828c8b1a7a35cc01a81f9007a35e406680d3195e30946ba8123010637ba6bcc3511af205046bb4e7d8796))) (q (q (ReplayFast.packedGroup 6 0x1f860db8dbe8f17012402385190fc11e1613d8043008a370408a811b014a02d420b84310f02396c334866b0d921e146e587d51cb21f623c2c5a50abe39c23c0c5a50abe1e343c087850f16146c6d34e718a3616b272cc389074d38ee1d383890f5137be0248045085e37ba717c3a70486388633586ca98fb010c0238045177631ec0dd8c7c9bdf0e3c2094ded803605da6f5c06d0032030a6f4c47b03d531c638686f9095530160218047008a2efc63881031809377e40982870f5137760f48d9580de08a260ac01b02f11f8614887e097ab16943784bc5808601145e28d95182a04045ea4c758cf219ba5e2cbc518e930263358c089bb717b439147b18092011c28c87b09b9f08c4726471188720a1c3884dcd887e0fea3d8c2910f61372e3ee83d90fa91eb63d083d90f5937060218045086a046a6dfc06f044d369e1ec838916432c843494da398760e92604c7230b152f1660481031789365607e80ff174d36061038d769af300fc0f886049aef054c0c24d7580b609f402c4d7389920bfa6b8c08f1a9135be0e8805a9ad315dc2e44d5782aa06d239bc7370e2d355619d8337175131a675783fa98cf0cd4289425198ce31a42628c488497092c29c82509aa71bbc3954c3d805e30f26a8c047041e01e26a7c089011e2e626a4c0331d0935061ae84c305f534f609b809b018534ce13f819b04d534c6721868a9a5f0a1c6fc8e031ca5349e1f6847c9a3b258467fc4f112ad339e65f82bc99a70fbc2cf4cbf9a0a120a64fcc9f04fe0ada657c487095932ae1c383d3074d327e1c38c9e994f121c7394c9f87a6172c1d386c78d8e1cf264dc3ef193310d423e4c938ba2170a646c433076103d604a80f499130ec42ab84b698ff083c14c4c77871e0ec262ac3e1186531361b98530988b16642a884b8988308bc335824098771b243954c35883211b2619c42f071e0eca2a0c6c50dea12ac2a083a49857109c16f83468803111c2004c23871e0eda605c28304c130062e9847897fb08bc142824e97ef19ec7218e5a97eb06b47184be787aa2d9c1d34be3891e142a5efc27f04d92f5e21880ed081d2ee61778e3a87fb10fc1fe4b678d921c842c64b218d8e0e9a58fc56f0b1917c621285f08e4f09d42e145d78836175a385cebd05451a0e05a83b28d03029c084465d87aa17e232bc1ad0a19193e06881188c9b16b4299858c8c933ad42c44623835a09aa30bc23104c517e675a858c8be300f401d8143020d178676a86dd0bb71c6c2c645d787120ffa26bc20f04d23aaa1acc04106b217f2245c5f30d41120601983cb060238bc060404f8206013a23dc56902f1111624a850a871710d408f4377880e37fa17bc4c30a510bd61f682dd890216cc23d42d1809e19240a342c98262092405d405380fe00ac1a180528523147417a425b8936195a0d1c3f308a905261b2845a822f008404b80990612135c26c855c822710dc2e1406185a60b442ae405d807e07ec73b4005807e07ec12c8e9e80030004002805f1956020c6a7805d019a350202eccab1912308c04580fd1a82032462680d31932354202ac07707050006002811700020154030805d192632bc63f8c770106326c0c78321193d0176393805d00c32f2403d8c7680bb302c63b8bf501f6318463f86830492310202ac005022e000402e814900aa03340d140558292031403080cd00be32dc0418da1019a044c110825b00863414104815118aa369404780551d0e02f41e0831f1b45096e15482ad16ce170a110c1dd00b505260a48c1f03472fbc03d8cb680ab192c02a4149808608240a8806300be018460f8cb70106068c06a813d04423414785805b0642369461581b70452022c07e819f053a192c32686a30c2e18dc07081490876118c6ee8ef105fd088665b80831b41068e18f8da080bb068c02e8117019a360477184448347045c002805d019a018468e80fb018a0b2202ec117000a01840d18cd302a2017401a80c901a608846198cbf1b9a022c0418dcb06320c446df8de91b8108860a88ee31e46193a0d1c15104b609640d1864b1d0e088414880c90cb90b260a88bef1d1606dc0cf864b1b021a0462a4291988a03f4600425b986603f465f422587120fe2002c0051912045c000825b1a82082415580c9019a0a441128c4d18462f8c0db812b011e009c0808cab009e17d42f885f71d1e3a1c30e8637028202f407081470876354a148c0cd184632ac07e80c9189a023c09580350086034c6a88bf7193a08046a98c8b1aad096e0028d49022e350464480cd1846022c09680c9189a034c65582211aa203f47418c990c62352c6a741d9827a01e20d0c2ab044901ae360837c8053395c1504005822e00040028029041208a41558c8c80ab0b241124029841201ac02a80c9034200a40918cb6805307e4014815119ce32dc12d8631028a0a740ec822484b7191c24541a18192068202ac1f902a200d416e80550342096c0a08c55011e32dc1488da3193a3692148c1f9007e0c4c6d28d9506b6175a12dc03502a207e416e8055034200a412d8c55003608240fc8151011e188c12b8ce7196e05dc0db819f0c9a18dc61d425b85ba08240fc8151007e00d403c834b1db23a340d182570715079e24784b6834303fc65b40558096082401f82ab019a08946e781b7033e19347468ee10c6e3b642fc81e7009e) (ReplayFast.packedGroup 6 0x5bc41c4eef82d605b44264eeb835a07920afc5510a96155c0af820703093b9628b84aa8db315c424386d90b153b8e28b8e0c9d97106c1c483a4834711cc0d14ec3881203da75ec12501023522755c1331d3f0f2c05e4e9d867e014203ec02700f601f2747c48d096d3a1633582469cef15cc2c64e738b1639c673082429cb31cdc7584e3b824a052a717c539048537c635286a31c5a180400680bc832f199c32181969bd7123425c44e58cc6091a270c4e50aa2138203ec10300f937a62b785c69bcf0a0c7314de5858a0ca26b8c12b1ae1377e38c8dc18cc60902375c16f1d5901f6028807d015511b636286eb084211b25f0c27717c10fde28c83f69aa710643924d4d8916014269dc387074934e61178d4c9a5731f41204c87990e34e469584c31a75321e6438de5098a379a643c4c7099237c2625c2850e0e30fe1508c058d1e1d0a5f0c43101da04625e8c2730571208621885c2903b123427148178b7637a204fc09f012e0462409c27504d9203e43e83d7110d201e21b83b09003007401187ff9bee0ed2357c6990d5d1ff624a85128ff714b424a84dc8fe70b3419a47ef880e38123f6c3f501c51f56095808f01811f0e01981330c090b5e16b855c8f6307e40c0409d813a030a328c19f0ca21a1429447ad980a14a23d4c5730aea268236cc7190dea12aa083c6d9020d1e9613985c2800f174c00347a198fa090a3cbc54304891e3629b85391c5d11fe21a847e8e8b12343a2478b891e069c28643498e1a1ad41a44777883210fc1fc476785d600923b1c51902da08740e64761850a0a8a3acc3e318651d56024804718951d3e2b2874e8ea705fc68b42a78cc609120e0c5d107d2166a000c7c3054e07042e980010e921d46038806f0092011c2a885831ce11d261f7859a80030004417474589ee12da388c797014e1d8a0e0c001038220ba1fbc16d096507061fb87490ea607043a482a70e2201c403680450ffa11543a241c1854e07043a487fd0ffe10fc40347498e920fde13d82a70ba20fda3a4c7b5054e01c4037806d008a1c4422a829b0e9232446c382871bbe03643b347498e92202422088128e9310ec22388208e8b036464844158036060a0e0c5d103821052388c1c1054e174420ac3f10b35071611e855c838301c40368049008a154c22d8414837f354c23640018f6a37ac1538777037e1d14000876117a2157c0378043008e006c022841f01b208d42d28c87178630fc0e085ad0cfe097c1248183190100063bb81bf0e8a1d842af85a50092011c00087ef08520a4440b85190b5a19ac3a4878c80031ddc0df82a70e8a07143b080490086011c022800105221fcc3ea8519009a10ac5e180d90fda104438887fa80031ddc0df82a70e8a07143b08429000216fc2e982a707ef01bc036829b056d00060248047008a14442ab8413000107163bb81bf054e1d143ac842d082e16f411a85750abe16940008049008e07143a88755071214442428e10800308d42d285750abe01bc0248043008e006c0228511090a12540c280010f16146c0268e1117860fdc407478b8f161f5470883890fb11d6615387590fba01343f78049008600740238291102e0bc416f8bec8f031b241d2475d884e17e23a2cc11103906fe3bb8043008a1e940df874504f61ea23a2c7770f4a06fc6f7855f0b4a1d5420c81c50b5a19ac609875d0e8a1d260b98eac838b0124023851905221d720dfc74908be1e0415387490aea157c2d28043008e1d4421083d90e8a163438c86630de23ab40e281bf17c11e0611a855f0b4a010c022827b0236045420b8431014a1e04121866b1cb216b23a4c45f0abe169402180450f621d2413d88010f5a1e84210872b0d92046c08a8431014a38ea400c27b0fd7010c02287a9886e046a3d2c7770abe16942128dc10fd61ec43d087291bde391c3d480d91daa1e923f5cdc1084a1ddc2af85a51002146437887191ce637e41eb87ea9ce71ddc2af84250b4a200428c86f10e3216b433f82351bde39cc12f80d91bf20f5c3fe4e739bde39cc06c880e9ce737bc40782870eee10942af85a5100214643948e471daa201a738c5310a2520062ba84250abe169402480471cb21bc438c858d07ae0a444004e598a361e2a6e0c4250eee157c2d283d9182637042ba858d0e321bc428c88269bdb148c2e44dc187b210942af87b10de21c642c685730f49304e02480470521301e6098c0701fe2e92153c2a71b821dda6e5c2430cd61c8c2c64dc18092011c14882790086011c00d817900ad369e1ef83b0990b12b463ec6f90ccd31ee1178242854f0a9c3e14c1184f63702602c6e70c091e4660780ff17391e162af828705290a9e03781b7044e0a9c2e085b300de01b4602474f9c4a3ab2153c253105e1e14153874f0f212f466f7880e8e9f06dc0378ded044e2f146d3874f01b21f625e2c07100da0124022845b08212f0638c87e18cc63ab23c8c1b700362f043f0879102ee31f25e0c06f036e010c0238045177e37b463d81c3044e32123c8c043008a06f40dc8bc0854f094c41787850ec206dc00d8c1102ee0abc1538049008e03345e88bc504b231f4148816b02da1e42608c5d3036e01bc0368227180b0a6c15c4bd1808e30145e880ff020230425e8cc050086011c5d080fd17a1369e40787610086011c02280d9009a31f45e081b9177d)) (q (ReplayFast.packedGroup 6 0x11941a2504b9c0237b27aec55f1eb9412630586a0a08f391c1fd4e1f87e2094c70f50458ece12da821c945082541068128c7f84e231fc13642a7854e1cea81fc4230842246a81ec6f10e76171a81dc6f10e76173281cc42714c540de2118a44a06b035c08c4a83845e393225fc5b1097d295e24684ba8cbb15cc32e4a41845e093a326ca570c9928fe10282b88ddb1bb42c6464d8c9a108c20c8a3e8c9b290420e8a828bf3193433582410a7e14e42fc4dcd87123732819c22f0aea0932818c21d054140be0228dd0a05b4094135502b9a7a0352814c56f1ffd252e220843f155125161b5845a927724ec4a5843b128924ee220843f1275409e277895c9eb7157c7ad4dd184da09bc0239024998333046e984691989330623184611981330e6618dd108ca3752812c2390476009208ec04500860472811c58d12fb15d42b9897c9c9b1594726464d8e461932810c0ab1cea051a72ac0d71ca9407e27a859ca03b10dc05a83e70771406e05a811e875b154c1d68598987f30fc2e4501982d6090279fc4471e7d405e0b28e92a02b388c0bb501387e238727f2c16b1fa53dae2d18fe488db0f4c2364dcb9ed614cc29f8dcaa0233ac46e0ce0d0e32150c6e04d2b8a7234aa807c0a507a23e042c7500d816a0ee2082c4250209402e1c683f89f5710fc7d54a598846106452c5009850a172a803d007083a10645325007959e108c52e47979c861e5a802c447087e2aca7b5c55f1ed5400e2af85f8a003298420e8ac89fff15c42b98ac08c93157c3244fc38ab209aa7b5cfc30d2614e47b54ffd990a091a7fdc3e707653fe67fc8423084a21ca7fcca610856221a7fbc1430ec1212e7fb891f0856212a7fbc423084a211a5efce6301ae2f7a7fac56518813fce1428e149fe3087470a45e98bd2162a7f7c2851a713fb61c68a7e8f03146437846fb8f021bea7dccfb90b113fae20d842714b13fa637386a69fcf145c16f8da29fcb0e246d14fe3888e2ab252bc41b084e108452b4fe187aa2ad25f9c04d17e53f7e2a4854b09b93f7622085c69fb7109c3864ea9890e15c475445e7845e15fc2f34e5f84fe397a7d1cfa315193f6663e82468d971b2c6554da38ac6368a6efcddf1bf13f5e2d085ac9fab05cc7e9c22f04813d3621882771e990b5e16a82d69d0b3a142d64fd187aa0f645564c41988216b27e7c66b04893f361ec8fcb814e1e32704c2851c113f2610c81e49ebf0f643c6c78d1ebd398673085889f6b029c3c68fb49f8f05bc6574fc58cd219ac36485ad0a7a0ea236cc5170db13f0e2b285f888db11042368caa9f433e8457141bf888206fa7e0c07705313efe718826b027203da7dec62b0d113eee71384ac9bbf08bc6ef4fb98e321b6c6f94fb79cb6090c117896e9f6b3e042c64fb3809237dc1d883b3059a3ec605980249f5f15e422387249f5b01d414c4fab88822a922edc56f0bb5324e13c8c929f53157c2b089589a5f15cc6974fa7845e09127d2c5670b9e170a7d1c3d714f13e861e98aba9f3f15141204f9d8af60a142e44f9b9c9e1cb26e7c5a50aca373a7ccc3a91f2f1b2437d416182c2055425c4f6f9ede1cf27cacc7b1f2739442e44f9187aa25027c7c0fd05453e3609b809b01ed3d7e2c687190cc61b147af4f8b9bbe163a7b3c5a11ecd3e2638c858e9c5f1bc434987191c8638bc2c54f87814e223a747c4f51d1d30ee61d83a89f0b19841204f8387e20c927c0c4e50e3139161c487770ade39127bfc447155d3df613f8e589ef710fc72c4f798882312a7bbc4471b0d3c5e2788f1697cf0e1c5f34f759c861b72722ce450b153dce2a485c29927159c6494f718c2e393c75647378e6e1632738c28313e12f9e0538be6986313e426f4be78ae62f9a617c3d5185d1b2e365866b18f530be11780a71ce237e2614cc29186217146174f6f8e363ac27b6c893014e2a7a7b5ce4304853da62af8563126d3d9e37887191d613d9638c8588820b050c0824f6382aa05e27aacf5508c211a45994f6184fe0ae27afc3a70a8a090a7aec5a10ade17e27adceb50b1d3d662b7857512053d5e1ec83d312853d565988465171d34be1eb85f8993b15ec69742d180f60b42096c12919390176096805c800b04b400240ad805e02b236cc4eb0db1205e2db88168ea713bc3a94f5386ca0e0a240c13309010bde1ae82f6822f0dc408b443d808610f2775c51f1dd51fb609787ec9ae70d746b94bf980fe2fe2027c027009d10061c6840087fb10641fe419d83f6067238ec0830e391c4e0fe8712860300dc18042958abe0a526d3c4331b4d3d0e2178f429e4f0d347934f23840e3c8a78fc13b1e3d3b0e09d8ec28f17147c3c541c184a607027a8c2850e0d3d3e0a08734995710846554be38a3a2f8a050c13b0141057e267815e86ef04ec1bb4e0f841a383a7a6c0ed1e97103c2ad82709e9300f401f86169e8f0dcc10880789e8b05cc0e54f4381da3cb27a0c5bd0b620ec42a9859a9e7f15e42e34f3d89da05b428c8cae9e77081c0c440ad874602b279cc01f02f13cde0a981869e6b0cd41484f33891e147425c4f3185820bf23d8c1510f611fbe21983b28def1b7436f86f70e8212b429a8e52814302843f74f2f88d20df2796c38f081d39ae2b78e6b0b8d3c9e161833706513c9614d829904e609c2791c4d303113c7e1b58ef188121162777ceef106a) (ReplayFast.packedGroup 6 0x42ae118909aa15302d43ac50a785da0e441db50a58a72394a851c1b90e59338e2e28ce2a143011402382709b270a0c8184d919afa36442e28d92a12b012484a509f828209b284ec19b1815426e141825ea00f03ac8035099840a082c2864bf980562fe284bc01f02ed42561668024a12702f400685fca123022405e4acf87c60ee204fc48f013d2aae8028aab08822b3a332c66504813da62b28f68a11f084c0c24bfd8af62ff26b8c3cb1ae1423650682811379422e14182a2a11336146d985c51b6d421e7e9872f17f94216073840e9d1f02cc13b80e90231261e7478986a107146c0e6507f843a071a766c48f0a223b6c25c4135826a361204fc09f0a19380e10a8184939b15bc7014987939a0a1c4c342618506394c7668260a0eb039c08c506d815e045282dc4371bee009405983b2997736146b0829f19753dd6141825c92f72704143897a9d1f0a1414189748b9b0a0c12e8ecd0b9939ae338873c9ca310d47d24097812e02642ae4e4587e21662523cead05063e6a4b5c231045e25b23c2cbc11d6116267288f9c838b05fc71c409f8a3e123c0e284b902ea12dc28882cd0f0a012413e856909a210c473585c30baa027c2c4496993760a04505409f8862123c2b485830aba027c01245898f0a147c2478511038a12dc25c817509a210c41668e6b06da01242988073004a03ac4b444d1859a0b561b68334838b147c5238785091e147c288836d096a162474784d1021e15a428f827d0baa170c247851108620cd4010817505aa07122c4c48f0a3e14441b6853102ea1e14247851f0a220db4024852300e6082c2c4843106660094075839712d3116c207458984fa147c0f4848f0a220c9c087833500420b542c4464d9eea3ab22c4c17509d215a411e855d0ada13ec0b285d503be10dc2c48969137219347e949698b161c643318ead1fa625b44b589771c8a25a22c4c58912c11e1628f8785148d40ae20e8faea00f0e5c2074fff8b163ac47ff4f4f815e0462523c27d1e0e07923c2c10f0a3e09f421a8fa5091e14441b681750f0a12dc16683351cd6291a7a5c2811a7139ae0248f4a948f09f428f848f0a220db408784351f4a15a40ba8785096e0b3419a8049148e14bc18c807908a20bd23aec55f07aa1d723c2c0490f0a0ccc7358f4b872e0092735c333086a123c2b48a4709a2157404f823c948f10d402480250b0a027c2ae478586da123c2b4833500420b5411e855d09a21612326c6610cd63804391858b13722bf47ce8a388b13242c4b1878511fd043e13e848f0a3e06b42868589021e03b42188f4b1e9e09ba153c1410531043e247851f035a1434288836d066a0b3425b8049054e13dc13e8ccd021e09ba153c2a70b1215a4247851f035a1434288836d066a0b3425b827d0b8613ec2ea42a78b1239ac28f848f035a1444286836d066a0b3425e82d5096e09f421a8fa5200e08b40b280490c9a0f8c56c8a4715fa10d429189b912c215ec815807901ca09bc08c827f014a0a9c2e4502b8a46085c13780d72055193621a852307621934523826f01ae2b6457e902b94ba2b0a735c48f0a3e06b4286851106da0cd416684b71cd613dc70c4fed871a0ffa7b7cf6f1bd139ae0d6848f0a3e14342c4851106da0cd416684b704fa39ac2c3825503d20fb47f6500784fa38c413580e50e69191e32386309fdb13dc666826f021640aa735c51f091e06b4288850d06da0cd416684b70b12123c28f81ad0a1a14441b680490b0e09f42b485d50e4e043c137864d89ee3332087c27d01ca043c03c820b03d11626247851f035a14342888049210615a484081ad091e147c288850d06da41fc2ad827d00920c9c2918589066a0b34692826f01ae039403c822303d2043c0858c93076e401c56c8fed07fe1b7c3a08afd20da40142e34589a0ea06b4247851f0a2214341b6907f0ab609f402483270ad20cd416684b71a4a09bc0728079044607a4087810b076e06b413e8d2504de039403c852f205213a42c487190db6035c84085230c9a39ac1ff85d7071a29dc1fe8a809cd740a42c487190db62b3482d894b1cd534961468d24a10709f407684311e96322c1375075a0ea15a46fd90818a3e10d4003507f809209f4718826b01ca0a3403c507587a2123c28f81ad0a1a14441b6827d0ad210dc2e1907504fa38c413580ed055a07a419a810b0fe620027fec1731ff941f61c4841b208d41ee275895ca0f3111c4a0501182e6404283bc0ed082541d62ad8682a0e71074831507184120a62837c28505413e7e3358f9ea08f411c394506d8af215ec4d14c698b06173c1f58a8989f2166252ec579088e0e3463485c6948f297420d841d148d2976544842714b93fb61c48feca0d710dc1d94d2f8abe34ba695cd2b09590fee2a283fa97bf1c6438b86db1c022f7c1fd47378ade1cda72ace550bc1176e2e585db0e7917861eb85e0a0d33b1c1bc4f8987b210842b085f90de23dac2538f88923f109c48f45818af6160455a50679c420ea2832d0470cc1418e2bc838d088e31a472941c1886e0702830c43b158907060e0855320ad417e0b788a6a0bb14dc382505b95b63b5456250599ea239467288fd2a0af02d41f483b2a0ab0a1447f505388422a52828cd310485413e0bf84caa09b0c0c16c406180c20c227cbcf970965380e2c68e030b9117862b985e0868b)))) (q (q (q (ReplayFast.packedGroup 6 0x1d463c88c0282032f3c6378101181d002e005882e882b2e742538ba8801701c4037806d082a1d4427483f100e201bc0248047001616642d8850e9f030a1c39240ff81fe051a78bc6a305f53bfe0238045199309cc137430186023bfc3f64b8d8452078a0cbc19704892e06278816f1f023ac211ec023004208f25bdcfc108b52cd62d58b2f89e2451a596c48f004206b411d8657052238c41b680f306692cae0d68275164f01640f5415f8316057c28642fd8ad20bf258bc36d199900062a785bb0b6e011c02190a103d20002586d07b12ad24ae28b8d2a90f705bc54b47e786d60dcc28546d78aea30247e94613929a05b4450460b82de05ac47042fd83ae05ea056c5430481005e78b83d10b7216bc00b83a3015a0bf45b88b7f01920c6458e8483171a424409284691d0e18d46a580fb10f50bf678b8017074602b41e885b90b5e0c741908b6316f6120c064846916264244092893d1d0e029c31a8d4a815b2cd418e8b2a802f005c2b4856b14f205bc4954017a2ba3c5c00b80ad16922cec0648b0f2122186c36b832107b611a45a040ad9e2e1f9c5b880c9163a022484886130c361a5c30586a90dae0f6c2348b8d06320c445bf8b87058202b417e47e78ad205e40a68321062a0c743f380c916c62da45b28469069e0f6c60b8a778d3e1b423f3c56b0fce1fa453b846916f62e0458b802f058202246649136802f15a45948b35164a03241908b0d165e05e40198089029a0554593803f062a2cb418e8b2b005e43e41608016a2bb0f442dc85af0906117c78b915d1e2e0c841ed8b710da203247419091163945761908b34a2b715a42b58a8d02de24ba7b2c5191ec9455e1e88f5522ae2cba8acc69f0d29455e23184691715353603f90f7067635323fbc5b90b5e1c460a0847c823b02942dc85bb0ace15ac08e87110fed43ce08f88929e2f159c561856914ff13c455c40ad8ace15ac1d1802f05820b9487980ad14fe121c28b85711e2d455601790f290f715ac43d893d014e29da5c2c3c307822e128a9c4950a1945460b78784a09f15fc827514f812a3b0a7e4c2811bea0a840cd8fc8a29b10a4726514b8ad609f40894bfb84622fea04bc09700493d960b98d2a8a8315047b25149835238c28a3c16f1a55451629084b89bb70a1c2ba84ef21b2376c758509f8276427a86cc17f21b1450e2de85bf02354506011801b04ee40b2808c56f0a32404289fc43f1bd138f62b9843b1c7940860448125204144f6216843501ed44262de85c103d1306621b91088d5f0b0c19586af05c50f3669d838707992f0e143823504b927264e48c19178544ee21b83b6946f16ec2dc81189393040c5e14983946e27241438982a26f0f0c848505d824e020c3034e718afe05fc86946779bea0a0433b4cef9ce233bc6b2818d1a2d39c67388193031e3402738ccd90322333a2e3c43f1c02391c82e85c6980b30143b04c79944e39c4562400b801614c25e1cbd301fa2f0a60cc10118e5303660c8bb501fe30324acd139226d23f6081810118f122ae0b5816d12b1225e44b88fd02d622aa44bc16f02da225a89cc4ef09e22bc289bcaf509da2be220ac41500f144d604780bc9e13123c28e8f08a267023c07051318a5e06bc2864f09a1323c22897c27b023544b61b587f2830b056c2698184a2570fcc07b512987860f6a893c13f012544962e9912188664482891c23504bd44861f184829dfb049477e80baa23f174c21983e3223b0c64241469d8d3a17ea88dc17902ee446629084b6a22f09f428f8e50a22b173c2414d4b8106352a661ccc11985444e0ad820d030544461b482cf06113fa67f48528a1df14748774dc1842a0622695cdc10a6a34aa6e0cdc10b151e3605384290f1930d621d8c348bd717ac73b510f869a0dea2edc3d70bb5443619385230336143a885c36b06691b8e22580e11cf61b8a884cdf707611cfe380873ea20f0ccc20651058abe10ac7b351038b9e0fac2cc510187aa434458f50878af6421a87fc4c9098a367200bc6a9002d43f61848023030d43ee1ad8c16a1f30d3c1e18c16a1ef0d5416282f8a1eb026c7614e7d826639f2879c2c121e30e8c17050ef891e1432796c42f1e5943b617785210e8943ae24a86569ebf10847af50e98a464382873cd99098e344a872c50d0336185a6c5cd8b099235fa871c27704d94386193850a8d0710dc34150df81b23b5286ec0a718f53fee21b80b51ff502460488089074d436e118825ea1b308d412650d781ae1c22713ce271dc943561f390cca1a708d4140824ca1a31c643628d3a8c4709d431150cf8cae06b47e146578a3e195a866c2ef18ed432e1778744a193136c7015077886241da82bc43720ad11fe2e9847e887b050421e4eeb84ea3baa64dc5cf1935013e03d804ea00f10c4803508d8a42423263bc42f18ed3ea62b28fa88bc700cc2f14df1806637c2848c12521211e062b08780a18f088c03c50c5883a1a4a861c0a71cb51fbe1f187ee8e171c2c2c550c187c611f2828d051211542fe21f8706a17b154c2aa80a2a05f09dc036806f053240ba248c49105da12da7b5c41b1ed542ee13d838aa173108c69750b7871e0e4c7024e8f886e3a3c012508d892605d425c4a3da11a28f285ac02501d23742859c2850bd142c6220846a9f270a0c7c98eaca13b035c84e50af887211f2856ce750155) (ReplayFast.packedGroup 6 0x1016202871d1765101618a82cf08d22bfc8b18353176e141470b8ccb080a2e748a384d91c46446a6a7c2af06ea2eb459f834d06f1332e18a916a8c070dc402b820b00f2002c66544db84163a920ecc1fd033d056e6f882f880d7015c0f7807880cb19043d8405780d62eac26d8057173e056c5d7806506a22ecc0a08ba7027e2e5c1248b9b0276353c15784691af23bf2032c15b175e04845cd8065174e04f409c8141172e353c5d9916717620f0405e84150c3501960ad8baf055e07640328b9b00ae2e7c01a812103fe180c31b8d73172e04fc5d98465029635e6039829d053e08a45d14d7380ae2e7c01a815b175e0abc032812103fe180431e82490302004c2f1406582b62ebc157806b1756015c5cf803d00ca2e6409b813902762e5c5d38bb3001e295e1e084db86262ec220ac6c10e390abe0418b9a83b313040358bab02b62ebc5cd830d06262ea45d8846900d62eac888815b175e2eb459f82c306560de2035c15b175e0d3c0358b97026e2e6401e812100ae2e7c01a8b9b010604f45d381ff0c021a8c09f8bb300ea01cc0ec8bb1077a0bfc6b984c10a622eda0ecc32306362ed47748ba880d745a45cd815b175e020c6bc806a82b72e6c8b38bb103b2186c80c8b9700d60c445d5406b80ae2e7c8ae806b02b507663548321176a015c5cf831f06220c645d88bab1752131c79883bd07862ecc09f8b9682b709245d340b98a122eb2035c121027a04e40a08b971a9e3a7c5d94057a2ea444c5d0803f00e6060c0c480331736015c26d83130622056c5db8bb1175e2e9c0fe8353010611a4035905c80af01cc0c18153173a062405c84d3176a064c5d28ba300e6060c889815304523c44157805681732eac03981831736444c5d0803f02a606242608121176e02e41ae81fd174e387c5da8ba501a62ec41e1907b05fe020c3528baf1c5a0c6405e841514ae353c0ec8abc9c3f2e6c191832117622ebc1e1808320f513561e582fe83b3171409d8bb28343073c113415b89b602e60a98213092e006c05c8bab09aa0c4c183830d176a076425d80d51c3e06848b740b982b62e845db81fd003e13041ae918105fe02e48bf8b9681732e6c10980b9024a37c4040808317462ebc18f8229055603528c0c01f22fe2e5c1e19168a2ff04f4061517d86d62eca6bccf2f0d82186a665c315176914ae01882c1069e00dc35d86a321f2305c17d8b97077a13045d9818b027e2e8401f814f0bba021c061420d898208345d0803f040e2e8c10a8bb7006607bc6bc85fd0dce18c4295807700e617145d9845b08be2e6c14f814a8f5b08345d0803f040e2e8c10a8bb7006607bc04283530f59003e0988033049200343008e990c7a004c0c0400d801a003c665517b83de081c1048b9f174e054412487d5830218fc3ea517986222eba849c6bb0d6e3a1c84951778092002c5d68bb506422ebc18a81f11755458687a8409071609dc07c4d55807e07ec30041f19aaa07c45d14ee784ee0e2a6aad161063a35548b48083006e0d340208469184a1adc35e85fd0c6e07bc773814a83e345840f85175a0322e5a0f8c185006e01041a680830bfa1adc8b380831e5e2ec20c2c1ef03e207cc0fb8ba1173e06145db517185562e9270fc15b02a6078c5d08313062a0c445d88baf174a03245cd8b9708d200cc09291711736020c5da829d1c3e052c31882ab1736020c01f8ba703f6256426d85fd22e70d4c5db517182b6054c76081e2a2df2e748b6c193174545ae0c98bb4a2c702141be465183fa19428b0c125024645845cb46bf83222ed435f8321175d1afe10084c906ba02145d280d317622e6c79791630d7d45a65d8916781a62e928b2c08117350bde0fb8085069e00dc0c88193173e2e747378b9b174e049c8b28d410022181c34282f6a2cb07dc35386e705ed458e3738528a2c334f45cc501981922e925fbcbf721b5301e8188d31203103d61d9868301e928f628c8517119927264e48c069307260c5038281136d271e4d98a330502280a4c0c96f13020a1c4e3496f850a0a0c4b7497193060a141418970930f261c51e49c59bf226ca4bfc97f050e27127e0c2751f81421602c81e2986f10c48424b3f967e30dc19f8bae967f0d0c19b8bac961f2d0c5878b3f229a2c028afc2c11a8143261b890c909b6008c184515d824a0f0c05f4f2f869e3cba8adc0890bc545361e1801685e315a42b582f0a26f0cdc887832b8d721ab419542f1859a0bc2887c337221d2b8e2b3856b15c644dc1e983d7126d44de5718567226e456a571c5690ace45348ad83d502de2b8a8a6c5690ace15ac1e983d710f52e161e183bd16352c561e08016960f2c545c18b07170a005a8a3c371061144de1ea89509d8f3b1c1bd507b9a9237c4828c01505f13f06718813904d52f160b28eea92db0a0c142896c88b311645e2807893d3266c4f482811445301628d81ca904f1b1c7654403880644b23aec5730eb9002e609800a90130e1c1ea83a68fbb029c8a646cd9bf21b346fa400b8016209a3ecc8090fba10643ec4809883a108c404400b89e2002a3fecc051ea1002e417800b00e200743fe830898a3010c02385b10b6a07aa3fec4e907e21ff42c1807100de012402385990b623142724c273214131be28f8754981f39241ff47fd8092011c3fe4c038aaa156426e4bcf98a2143a3c8c23120a1)) (q (ReplayFast.packedGroup 6 0x148c5cd800d00ae138405c80c3172e39b48898e6f024a2e8c5d08ba722ca355205cc5230146030427091130171056e0fb86008173028c5da806b175e0c645ce80c117560d745d482c105f61a847468ba122de053c1038227036e0762035d16902b620a40608bab01462ed4157835d006e002c5cd8f2f0d761b0435182fb05fe0b141de83c3175a2ecc5cb80b906d601ac303415b81822eac0518bb505ee2e8c157835d0a46002c5cd805709c23bdc0ad8ba906362ec479786bb0d460bec17f82c5077a45f45d6415b81822eac29180a309c22ed4005805705ee2e8c77b82af173601a429586a317661aec1b5910f17590306060830701820d8c5d78b9b06de2ecc2328ae706260b72060c0a3176a002c00680c1174606440c98b9f173a054c01282cb05a6446a060c0a3176a002c0358b9b00ae3be403c8ef7174208245cf803f02a240645d38035172e049c1888249175e0604157863d0e39028e05183151755028e0608ba3030a40645cb8321175e2e6c157916900230d3c09283c30146004483d40c1973645dc0ad80c1176d056e1908baf1736015c30180bb175607c45d640c1863a2ea41908baf17360c545d5852b03e22ecc57f8bac81770db426c40b99736015c094812317662e641b591611de1028e09283c302b501a61a78ed680cb2e6c1a78373176611948b1405f869a44da007c48f0979003601080bb1756028c5cc800d06960d6c1aa8bb3175a102419a400d801a2ecc00780b9040240645cb8069010e006402b8b9b024a01e41b58bad00823522007c20103462e7c05d8bab20322e5c034805f041a2edc264800f174e082431f405f80ee08040d18b9f001a2ecc05d8bab20322e5c043805f055e45945d78ba30592082c10280c1176e2e8430c84c900c9083610081a3173e40645cb8069010e085c1088ba7174204c41248f00840340645cb8ba501762eac1e180d31761068e79084cf040e2e8c8b29019172e084c5d38131041902e600c8057055e01e41b28bae801b007c0068b9f1cfe2e9c0068b9f0c4a2e8c8b29019172e04cc00f8187041a060a006d019172e0034124828b174d00360d18ba301762eac05c8bb70992080480c8b9702660f2c03480870902003474c428b83462e8c05d8bab01722edc26483f5040302ec5d59019172e021c102820917422e9c12486271cf902e60d18ba320322e5c09980bb17560f2c03480870416080405c41a3a0322e5c09980bb17560f2c034808722ca068c5db80b99a9200fc02080b91741068e05d86bf1755038e1ad8d70814700640d18ba30146015c8b280e28347068c5db801900ae082c10080e380f2068c5db9019172e04ac01e80bb175600cc034834b06da0dcc3038bad17661aa416283cb05f1028e8b281a3176e028c5cf9019172e04ac05d8bab010e015c03b821704222e9c5d0824904b20a2c2f180e306b60fcc19641a381462e7c05d8bab0c7e0aec03b80bb1756028c5cf84c920322e5c095808700ae08141048ba1174e05448bd825904921f541e1871309ba2ecc5d8863b055e39ec5d781a301c50aee05d8bab01462e7c2649019172e021c00c805705760abc8b2848100f22ebc5d1824906ca0d845d38ba517662eb41558f2b06010aee05d8bab01462e7c15d863f8d7e2e8a15dd019172e028c5cf84dd174a09245d380570575137605d863f1755120605d8bab20322e5c043801900ae0abc03c8baf06ca0d845d984811759028e05184cf803e061a051c01f1cfe2e9c0518bb5099e134c26e463f86ba178e80c8b97007a04ac04380690bc5137605d8bab176e0d7480c8b97025600f40198069010e008400f8625174645940c191131db201dc5d08e7b04b2038c1f98c66865b11745d940a3a03202ec06b84e90146085479040a3a17a300c26e855701450aee155829881770aec26080bb20322e5c00f8b9b024a18fc1968ba68c7f0aec00c8057060e0c545da80790412084c5d1840583222e7a196c249173e060c3d69178859340645cb801900ae0b2215dc02105760c22164cd05174e3bdc1248b9e857740645cb8069010e0d2c1b7836906c62ecc5d68baf026601041578d4920322e5c1b78a57176502ee05d836f176640645cb834b02660d8c5d782af010e01a41b48bad0082178a05dc0bb0c361b04188830d06262e6c5d78ba9176211a46a7840517460aec3019172817740645cb8ccb20322e5c04380ba857740645cb803300d2021c010832d0416081c1048205176e2e7c5d38ba1026200fc15d8601055e2ebc1878bb5098a1ec432086190591189e31f87b0865b00641964625840e3c8215dc63d1e521ec2145c62505763b840a88249033a087414543f5a2e208a2196c05700f1095e1f9845c8403006402b82af00f20d9c5d7406983de007c0c18057003207bc03c8b9f03fe2e9c0f78057053608045db836d175a0dc45d582c506e62ecc0fc8ba103fe2e9c034808704ae09a45cc83f50fda189c358832c86570d4c1ba8bad167e353c161832a999704945cd47d584020f2c26487d48e3b0d4c10186008a572eac66584c1098613245da8b9f064636045d88b9d0a561c72665cbab05820d3c17d86a30d761c7257fcba917560b041a7803700920abc02b836b15fe2edc5cd80791dee3be41048b9f17422e9c26481271e2e355257fc05706d613661058078880b0abc2028f2f1755) (ReplayFast.packedGroup 6 0x313a790c3c31b2d3c5e51884f114713c560a98f15222643bc0bc4e25891e389452b45478aca05bc7e785469e2306041b68656978b08645e24f01a1862a52506c5a10b4a283277ecdfb15d62b0c1e98a9e9df72b8455c844115ed3bde0a881f9033d3bc628f849b03561432774c18b0a193b8613a81ad0c3d3b5e2b28429014e3a12245c085221d014e66b848b00a521b60238f4690af0f04095485590aa215c43644af890e05bc257493d92a6111c49e4ae59fc62b9275fc27304d53ade0b6905e9b7b36f487f8d16974310ac5d04eb3a0820a4a752c071066210442098c8b0aae144a750cbe5048534166828efb21ed3a7e759819898bf0ef41e08c5e9197146428b88ca9ce309f444944af89da12ba0b1c1ab0936058a38ec71d054500a614080291ce13a667058c751ce1097e33c86db04be15143824e4f98f6393c7054e2f8aea39ca5ecc55f1c5d23f647e8bd901fa2f2a73ec57109de162a73ac4f71bd533ae6758d61031a344a737c25501a9387e37086df0cfe1d0470f4e5793b2145c4ff4e258a5e1112710d08d208921c606c90651cb5218e431863487f7036420f83fa90ab215c42a48639d0e04aa42bc86310e20a1c42b45398506168439487251d2e14e484d4e1fa14a426a435c9fb084a21aa705c2812245218e141828110c538264f28e0390d2029c4854791814e1e426f8c575132937960ff81fb19f937361af8650848b3884122473785061cda4e3c88b12ae2a547e58af48f23050c3c849819302271a6bcc2871f2935ce14385ca9ae30a1c3834add95562b72058c0b1004903fe09180fe89ab0d6c26a4011810600426aac0831e5d353e2bc8fdc9a7f13c48a8468188521a02682c3551bc92e7e2198b9e99cf174c5654c998ba6326266bc34f182d02ee02480ba9997010c77b4497892e44c2649c361070531f61de90fa83cf007481741378a3a079a07cc13701f1319e2198ace983f1684704465d8ac61972601c277216917e62b285f897d3168c7c44be58ac63f125edc4291f692f5e28c8f44978310dc7d94bb7886241d25dac41b1b992ece2148fcc855b05ec0bc8155221103fe03d80fe825704ac89a42a985520ab42e14bb1842606222a0c42305be0f642a0446b8e563dac36f846b07f12ebe338824c975b11045d14bab8e523a5c8914ba98afe43625d3c4411f012e961c78ffa9747050c3fe4ba18ac21c925cfc3e10765024e04e809307652e762e9843504f6339c15d4b9b85d20ec25ccc3e30d052e5e21a8482967f0f7c8664b21814a40d257fc55f1ecd2b2e21990c0954f13e480941cd809a10ac70581cc94ef05ac0b6895694af14442858945842214c23f6c03f1d411f562158e248f63444c0c4821304d51eb67ec8cae8f4b33f412c8d088ecf158c590471d9cae0932389c5750d7f157c75b400f8a3a003a358c28711691aae0b784ac8d4f169411a870e8d3b1bfc827437b869e0dea320c02b05c21a7402844ad8aca1c342d686f90cd612b231fc51902e61bd433184ad815a12b231ec4850a6a37b4286463b97822c7a313c3d71ced18961e981a28c3304940a34547890e15f42a3461589a637021fdce630e7619e436d83fb04bd0f6e2e987a480c70f6c36886ab0d3e18d417c806700c6051a301c35b08c60ef417c8a7707b5178e1b0833488d70cdc19e846a8a77352c73a8c3c8a5701d41c144dd82a23afc0ce44ab8d2614ec25544d984ea06b4596810f1f7d133e28f8c928903025407b444d89a21442202caab15dd0fd62288c36874b05bc0dc824686c70f64324434b8a3e06b413a81ea865b159470a432b85be3b92183c53b1c190c0613e8118837331f425740b981722fa45ed81b917c90bfe52d851715a10bee21f8ab085ef2a9c2208aca85a72b344a58ada85972b9c21f8afa8593380c28642bb8ba609ec15b42af838e1854120428b84fa03a413881d50229093e7128fe4841b148c5f141a184ee0682100c76703cd07c612783c10e0d070e1429030837b0f540d1c38705be109c1d241a197ae41dc84f8944830b050422d41818a3e06b4288411384ee15ac089415b8b46158c83e414b8102056a060c27b057102e605c8d3f037a338205cc1c30376335a051c53106da1442035c465089901961eb83d91435015e8898e6d03d5003606084c1001a052c5d1400d801a2edc0518bb50016015c0328baf06ce01aa032c0c1098202e45d5800d176e028c5da800b00ae0d3c0c2821500f20db40328bad0d760b1478b40c181722eac0518bb503022e7c263800d176e002c5cd8057030a03045d14185973e028c0c88bb4829702e45d5800d176e028c5da800b1736015c060c4db041602ec1148baf00f22eb414e82af069e0dcc1628bb305f604a423286a50c6e052a05cc00d176e180c5d1837101462ed4005805700d701e410a8404801b028c5da800b001a01ac26284c3173e2eac1888baf055e0d4c05c8b9d02a6009415f82cb059e2ea489b8bac8173028c5da806b09862eac1888baf098a2e7c0058b9b00ae0c341898ba9176211a419583691dee45b2035c06b175e03045d5835d06322ea416082fb0d4e190405c8b9f030a1afc5d19019174a2e5c1248c1f174d06160518bb50f6206440c78ba117462e7410281a0817302e40c0c0a3176a3cec79b916e817303045d5835d014601ac5d7831917520b0417d86a3006e))) (q (q (ReplayFast.packedGroup 6 0x1dc74a49d193a210ec4ea49d793ae10ac43351319116036456846498ae60f5c324485d8a2e2bfa42cd13110b2107442e491b92363d6a255c58b0e321c6c37a84aa9bbb011c0218ddca2e3169435f4fc582863f128b7c4230d7d37be0b28fc88fb337bc3ec516d909e107c4a45169816a09d48509169016145ae2158712a2d308e40d482711f82120273cc409027639e2772c5b504ee3b926e6c17d1b99459e0b78fd2a16f087446e509382de05b444c40ef81ae0c0200cc01901dd15061ec8540860f14cc183406b86a201aa71ec3d71c7930960418c24972f174c5cb5045886a41127e1c2751f85184e27d8612979300f45e441f18af207c2226c44d0a1912ae2b084aa86c710841b150018066424a371c12f0dc50a2e11d828a860f169c183406b825201aa07ad0b701e92dee0a08b7a9657147c59545e78aca179a612c34f18491d3e2d2874e9d9b1474766409f8a3e027a784cc131e11296652c90008167002c27482ef086e12440598024a2cb13c44ff515987be456480e5161816a10dc180515d8b6216d40f251598ba6454618c8b9694a32ac42118a50a27703b463f4f0582823c12862c4ef14dd296e1f6902c9107296c441505389de2afa81fc66b1fc940b62e98482923726ac1ec899889d726c427589b4908f246c4248427108d246e214842b1235197632e89409fd7263c215885e9fc313bc4474fd189e226c27d5ca9507aa2ae27d1c94f07b224d2659c5730aea267a4f4c4ef136925ee4f289e9050625ea5e9c22f12e5014e65e8cb917a632cc65a805318852e6e09c8734959337dc542c3e707660f9c5cd80b094873eac5644a1f943e0f647f040ef84ea00848168dd1034a03bc03c498389de25c64b8898290ef3fac521841d150921ce43988769eff3f447d142f785ee10fc7bf501ba0a643145304877a03621da497c8cd0846239a48fd03f123e24ba50cca1905022772439c429084e21ca89bc3e718ed44d616f8a1890b744d44c4842b10b544d6214842710b13a8611780a705be3a8252dc41f15a121d652d8875083a221252dc42b083e296a898c42b083e2632441c883083a21ca891c56f0b91443e0b58dde8ecf10a43b351078852109c43a50ff8cc219b471c50fb81a20ada704ce09048d43662778a9a9ccf242c4b18e67122d17be21185ef1a9d40e650b851b1185390621a85d31c8140de81c9037152140e62109038950337dc540475d8eba249265fd05d056e32fc23e50cf89de23ba710c4ef15f52a4e2908e20951f0f9c1d84a8181621fba164c18b0591080600584e90401278654789e107ae2a02547c3d907aa13bc5574a8189de2a3a4f0c4ef14f5277e4ef83d713c120761868f151039287e54983d7150101960328a2507aa287a0f4c05903d11d9e0538766a0b70ba482d50cd885a170a6bbc18b1aee079280dc42b14852b9613d901a95932b9456450c5884e2a322aec40d0b721572860c45b0276104a85ec17903c942d61c68870839b146c0e64871883e21c2852c42d090611f42288e0697cf10a45f3509b9d5a34c47674bdf888e0e341ea841b17be39da83ec44f0662103283dc5e115a102ce05983b69ccf0a0c4e643a78b42399a122c387014e09141d3507784ea433a80bc22f202d41d6052913a84bf0a1c85f843f01b2097c39d5065a15e1c9282fc2871c023a5c383843920be448a6a9c43f1aa5417e06b8f2c8ffb10fc3fe40c18ba6030282ec5d305792e766088b9d193136865ea87188a5b14b429780788ff714b43fd8369088936362b08c70820f041c1ff4bef81ca431a5f6cda117de0cec19b8bec97df36341a18bee9b432fc46d0833f1b1d38f620c8e3c9f9708a40f24ee5886e2e6405a83e308fa02847e54645966a1aaa0cac16d1e7a087437e86450329368e12d86568df7368c29b90028a83109c16f85410a6a14dc37d8ee49f0b05bc243822f0bce3e12822c3ef222912a625484a51f1541060258114977309d45dc4fc3835a3f0c0c050359e56441c012502f8a3e170a709c5a31c25014e1e58052a0330e1c3b350138ba60ada7bec4391ef93f8e6cc8d13099236da7eec5171b853f3e2e9827b05791b2e05386ca99433284676846519d13f3628f850c984710bc6114dd9869e0be26e4c3f30669348e6ec8d23098e37227e5c1191aea04526e1c5a3218931966e18c649c5f08bc71743a5890e0e92636c27d0a4239422a0c5170a8117ae1ea85eb085231b2713c517090e389a7e2c281054537fe2c1859a9913339466784c919e131b61ea8d3a98c70f2c6364c3b9b86318a5f2c55b1e562eee0d98270977306b45fa826f0ab2050439a8656928f0e3c6ff493d99b2165c66e475197ca090c29f8545187512fe27d82ef07ca16642d885b3191106562768194897713ec25f84fb0b32154425d46138aa2154c1f28bb88973124c0a984b88c17182c30941018ea2040408180fd177524ee49d893d128d3efe2d785bb05793ed61a1802b058201a48ac82e2979300ec0208bc89f670f545504f9591ea087451d4f8984ea09aa7c0c21d11e53d9e21983b8876f37dc1db4f47850e272a071c03d01c5370e7a383cb0782370a7a3cdc5078637527a2c3c300a5180e1d186029e6302c41da42e5874600bc1724f2b872e3caa797c43506013cae1ca8024891b05e4246911a9e2f0a7c78b45e5853e1792794cd5b0786) (ReplayFast.packedGroup 6 0x20e4840854b0a9e147c608829b0446193c0e8850d0a460a5415dc8ff050e242a0e8c223086a09e40e890bb0236135c15d80d1205a3c6c64c464f8a3e06b432b8fc10a5a45e214dd0810a3e10d413c8fcf01823bac0f2820f09ae0a6c32787f6907320e4492884b10b92166492883f929e150449a483990721f562b587d49073211c42e89248fab147c8be4781a36e255a183c307232e1afa322c92305be24ca1fbd1b707ee191437ec4f115ed191625684f10f02191402d8ae48c8b19142b785a120363dfc37e90028f0319142d0855f1ff21bf42d6866b107e34bc4cf8fe5127d1bf628d8a4d1242263c53083d7221d19162c388cb1a3a19148ac816b1fa23eac6ef46458b0e34742d0855f1fa2222c53587d51fc918fe7d58f5c895b13c447443f7a36e18fc41c83f7147a3adc2568f6512c512b6183892f095a229a1fbd1b70c7e1bf432288391d621c6437a83f705b640442d0901d10961e02322d1b70c7e20e475887190cc646ec2d088590c8a226a42cd1b70c7e20e475887190cc646ec2b785a122de182c69588a09073275c75887190cc620e48ec88c890733ac438c86630ade168441c851b22de20fe305894d1fa6269a41cc8e10846477a37ec63f236e20e44eb883f12721bf453389951cc224a237ec2df0a820fdc4a989ad207e1bf241fc8e7119a150446b4839a36e18fc48f8eb10e32198c8e98eb10e32198c48f88e92386476231fc8391dfe3adc4a391b707c6474441f897f060e216431f918310a5216638c8858907f0f8c8e88eb7060e28f441f88b122d6233277fc839236e275e4ad89b3237a23b24a3c839236e2bdc47a894707ee24e416f897f9eca24a249ccf651271251e37c871f10b3162c7b28f58907325fc8f088391d621c6433186f5236e251c8dd83f705b610cc2b785a107c631dc1dc80a510b1251e4a389d69073478475887190cc646dc41c91bb1dfd251e1f18ce71efa251a41cc8c9119620e48f0c3e323a120e6882883892ff46dc75887190dea47844bf901107ee24d416f892492ff3ac438c866323b2146c57f91d9084e25fc7f28930a3c33ac438c866323c246ec5978aff113a109c44d51e191a2232421391df91962bfa8eecb35108d476e57f8b2f109547664908fe5131d475e18c91d5819a0ee277fcb2f15fe20d4215889a928f4744673912506ca10cc2e982731dfe0ae47768ef9199209ac4a38239150947468e88b9ca3a746ec57f491fa0362cd448f51bb8a3246ec28b91671135474602d80cd21750b5e10b82b8847b08f416b51cf808a012420851cd80b60e2a8e5c16b19b1252e4a58482a3930dd41a44ae5886e2b928e3c51b11e947162118afe98070bac6014e8f83663a3a8e1c51b15fd098e11a82629d6743744a48dc31249374669d89f097cb390413b80ed1c5637445f283f51d6539861ec8e60a38335cc4a050dd9146146c4925067814e419c86e4f3187ce3cc2730c5751cc23f9242cc58b0e32198c42c86be98030d9c1b98c00889b06b422651bf8b8207b28dec16b0dad216642c8c7b22d943362e990cca377145c28c88a893af3ac438b856f0b42275c46586be93af220c4eb887320be3faa8dcc4e91e6546de799831d001d46d6216840e836b43bc5f181b500ee1fca459d1b511653e060d5844c971b011c021806f171927ee02a822893e73e0451c49e793f6279c1e989f2a36b146c4ec51b3a36605fc8d851b394de145c57851b1a34626c28d7c19b064e0a428d6c8ad0a3626428d5c18d049946a60b68ed2a34f088c8d2ce0709053e867d08a969c4f0b7c71351a38a2e2642853c433214d293628c851b1499460628e8187230212e28d0c2ef001d467e6498324a33b13a409b519b93a623ca8c8c1ad232142962da83ed214932ee0c28cba9d2315847484add95ba29c24e1c5a30b4a270a8ccc1ab164d29b6286850f09320cd24e9c51b14e127464e889d294c72b8428b8a62947b28f45364fb39f662b128cbc5351da5132e24384caa32b0dcc52b519387f2402c1c48a7893d728841ea8a2693bf277c1ea83d913d525fe4cb8427131d25b628b85ac8a0f141c4b6897e94db29b428d88eca32309c481e84809f330a0c142897286570b7c7cc832a9fcf109c7f3518f87ea01e214cc26b053240f6135813904e13eb628c88e489ff126c27f496792ce0a1c14289be92cf259c141897889ff096c27f804722e538ae0768431072a0ccc2094d1b80ee3eb2516c4c50986346a16cc5530aa20b624fed18f15e9141e4fe8a2d050226b227fc25b0a0e13fc0378e2a975f15ec2e48baf0e792aae2d0903c85ef0bdc5554a8b8b42168c5454303859e0c0c52b518f8a2e29c28c6c5a514153eee52a898b050a2842769c5611f75291653183d914892b4e7698ad2a31706d48bc4e2b893245cc7158530a087410c20751898bc6385c1924add85be2a7a465c8cb11d2146c53542f785ee2b5c21d8ac095570bdc57444059556101456e843b158d461e62b8d8304923442841c04d210546163f98a56a30710ac3c05181a22618548774dff8ba237fa8bec433000d45ee8bd84c5098e367a8bdcd0d098634628bcc0a30a1945de10881b4a2eb45cc70c80a3093238aa8b9c50d0a1e012412d4e7f9d7239fc15c50619b0e316c1248d1492970d9423e473f8e7e1722169c94b15622bb422382d29297252c83082d29d2b)) (q (ReplayFast.packedGroup 6 0x59440783631eb2162c38c86f509660b6c2f184372019178e0e8816506c63d642c587190dea12cc70684851d520fd41e8849d11c2203c32288590a3e18fc5cb90810a9a05e40aa84970a2224e42f143f583a205942c787190cc60fd448f8d2a8c7f008c0bc43f583a205942c787190dea203c1b184b305b6407442c83f5093a0744407816511c2163c38c84e5014a42ec0eb880f03a21274470858f0e3219e41fa827b02ca18fc69543f583a21274407817902aa05640118c1102ca23841b18f590b163aa438c86f50a3e42043ea8ef1096614442a6864506da14b41fa833491cf396c59090da8c7f127428a91a306c61b5c0b28eeb0c7e0792470c17b03a1226e28c91a8913303645da48879b8e132469045e7890e179a42fc6911d351dde89f90e90eed203e24e880e8c7f066c31f4853835a43ac2978298908b1b5c8d148418aea405c12e480f89e2203c12e81650dae09740b291a31a550c1e4588306901f24944078845108210ac28b825d02ca157c7e886fd0b423102422ccff1081210e1188bd29083203c215851704ba0594183480f89e2213c12e816512551e06193877684bb46dc12e8a6b04ba46dc4078843108221148db825d0f0242e45704841910e210c8db825d101e3fe43c0884117ce217c42983d715c1214e4298dca90bf239c5464853814a248a407d1b710a61bf440748458b462b42407c841236e09743c0842b10be1c4c2d18ad10f0221042158887108a02943ac880e910f46dc12e895690a7210421591b704ba214c3c0855f0b423d7439489571572217c117828510cd217e8db825d1361210e12e91b71571203e12e91b711311e0642991b711361e048db825d1966238440788870b1a217c47c89051086189c5314905933e189c4d348f9927e189c4a648878e321c8c33186790d1e26c44588c7b13fe0a047c78e0a90cf380433681f09087210c556485f93ee0f5c4f6484d933e176c4d3480f909a221c407885f10fa219c3138ddf05021c8c3478193054123868db825d1966162c38b87230cda1a3c47089b114c63f1472b48e19966213442f88670dae0a04869818d0bd1226e44d91b710a61e048db825d15ee46dc12e85ab12de26c44588e5715722384898906315a123863ac905f014a19847db489ba36e09742d588998b0e3eac4e3485383a246dc12e8a30908b09748db8e2f1fd614fa421c143045e15d4140871d031e1992420c25d236e222a41ac2df07511e0659588ca87ef188c72f8eea855309fc10c85e884bb0aa459a825d12490aa641a825d09e2074442085750b161c6439186630d1e459c1fb82a91dd6086478388e105410aa6278889b0f020aa21fbd1b70abe22c41fb484191f6468c597483584ba07444bc857509e22444604916684bb09742158517108a2cbc27891dd22da21044298eb1050a1c5c391905f0d1e210c8188b2b1069097628b84f1060e2bfc597851709e209745958eb6908b074444c8b350856211244cc517165e23e42ba851709e2074418386bf02da169444c8b2b120923e628b81d1165e23e2483c19b1ee9238613f90768a6744dc4a444ab8abe12ac29a853318e1235e21585171d4109762af890f1eb2214c12e858a9193168434948b186c6255a3c0c5190a2e226a29fcbd90a6614fc739463f8f02212a309c51d0c7d12fe30984be914315e45d34873886a0462083c41f020d017e161805e903b0c7440e42458852091242ec5651f0920fe8e790348c7f01dc71243f797aa241a1b1c51712490aa60b68306853727c41ea89e484bb10ac6d041d186c613c48db83f706c61bf40e8829b0696097214dd1b707ee0d8c59581d104bb2b844ff8fd1050e176c53f41d186c60fdc8db858703a21bf4278825c83a3147c2749081053615342a4854b12b2088c0e887fb1272144470b833509c6008c75c425d87ee0d8c3ea82a9236e21cc450863f0ade1f540db84ef13fe23247e88a95111608c43308287014e38043368e971cc609748198dcd1af105f60be865086c720fc1b182a9165e212e28b8a72907f0d8c8db8af686c722c41548363126620fc8e288e0907f0aa44588363125e34fc4fc4363909620fc1b188b11d621c6433182a907ee46dc4ff8e5b014a45844918ab901ae41ea425c92f236e2b821b1c8b1125e15bc2d082a9128e24cc42e884b06c6235a42ecb3510b9251e49791b720362b84535856f152a0f6457f8efb15721bb41a09100916320fc1fb834b9dd60d2c02188b11a4a3c442ac825b01d22fd249ccc11086a41f48c7492f87ee20fc840854b0a3e10d42e9829b03a214342918f6f0872349a46bcd3f13a920fe15491b711ae228441f892f23b624ce28b88e0925f3ac438b8e010e321b6c33c86631ff22bfc53185151cae396c052892305fe44c489f8617221a0ff2491c3e7186524860c08f110669247e8b391a291cf222c5d98a9491af174c15483f704f246dc450883f0866339c89283e30872396413f91d7056d20fe46b883f11c334fc4ec48d79d621c64331887315fe232672b8f011115228659583f6909734fc4e7483f8a2e2cba41cc57513350aa615489628fef427c22d4781a3462f0c72b42a9a36e161c68e892507ee147c3fb8781107220fc2b584372296314445082a9109622c60d68fc3199241dc1b68bee91433bac425ceb10e2e38044a7890b238223fa3fbc3f70f02) (ReplayFast.packedGroup 6 0x49409640df861a34340678d131aaa3292067c3ed0005019e0dd800300ce2f741448d0b019e3444652810b1902048c22f80fb0106051c31a86390d821a8c31883d105ba044406f8d0d1d26335a06fc0df1c2e0de419b8d0e8223033c688806717ba32940858c810246000c22f80fb0106051c3198e7b07e644cc74240df86a60d3468c8d0f087a142468480df19f9033e1888d0d0512342c16080cf1a2600dc0338bdd194a042c6408123007a044407d8003169a016c0f0822103ae35bc23b8ccf19fa3454018814f18fa1a8474d85d883c3117c5a68d010102051c31a86a318fa34540f0832119dd0a2618c806717ba32940858c81024603ec001845f1a22020c0a386390d820c34686834f06f9019e65284151a22000c0338d0b0512033c68980fb08be0c34686834f1d0a049430c83c3025a18c220ac06706ff0c64685406780ce0a2603d8ca480cf019c0ddc0cf1a25019e742806707863434001802b01f6117c1448051037617da144c34305a1019e00183d1173a03ec14486a50bee019c5fc8d0d05a30c44688428981f6000c22f81bb8c6e18646524067858200ac22f82f921ee019c1ae8d0f1a32329416881b7190634040dd8e7280d73e8c487400380d6324c06280cf1a26311c0358003078602f61888d0c8007311c68782891a1601ac1888d0d21ee1a8435285f31c5a04ac640800301f6042c6528bdd005601ec74e400380d60c4468690f70d4a38b40958c810512342c6528125017a000c1bf833f1e010dfe87b86a50daa1a8434b82891a160b0c68282e307e6203c24083dd027639aa144c31900d734440678d131daa01ac68580cf1a2634446528083061a03146868c4707860d3c008812503de04b431886b71c76458c14e82291a0104b634f8e8305f2005405e40f7882a18e2035c0cf1a2634441bf8d15194a3a14094808306a211841e086e500d6112c1f980f71902023c42b812d0c3603ec3608f0f06f103de04a86e91e1e03dc1bc81390d7640046848e87051202fa374c0fb02163b145ee46e581061b9437486bd0c720de4789861886ff32941bf9127188d0dfe68880cf1a2611a40418dcd1e1e0dfc640809502763b0c42f80f686ff37341bf8d11019e344c23480ff1e010dfe6888dcd1e1e033c689846901060dfc31c4dcd824a34440678d1301f6352c31985f317f22f740858dcd19013c4e07d8f0f86863c0602c8bdc9dff08bc87f8c7a9dab11a46524ec780fe3b1c028464186861902762c34320d22fe2754c3131a19217e68783f3069a217c793437f8d820dfa750c30d1a193a6e0478e849d270f0c742c0c5188d032e0658c469d033b0c6404e738a1233f2735c4631a29398625c8f1296172c2c2e1475181da06b43a848e784fa239c7624e5f82ca46e272bc17b04563382717c5830b31389e7b689608c2f430c3308e471d2e175c8d786169c4b42640f4475197723d32221c5630ea105f61268bc3088605f24bfc56912fd209e41390be9c3f16847f94bd58aca2f523aac7550a5930ee10a818b22f12cd659a8c3a9c1b10248854df193720fd44d84dcd8c6639ec04780e11b970fcc2294dc7a38e29ca6d0c17b169223ae47588ab02de2292475c8ab11d535ee0a08d508e93173c3a44d798b06407a6bac17505d934d67cd8e5a9a67043c5954d2f8af6093473587069a5705ac7f74d2989de1b5a67fc16503a1339e1438ba8839334cc0e44ca7877a0f2c6354c9993ae28c2624c21d11bd22be0ba80248d631ac445749159a520f0462448c1a12624540b588c083d717042de81eb03da31c61028228903b20743a24c658b6a16c41158ed11df207aa62fca311116050c5704c51a2261382569c40507ea290e5698a43157931061eb8fb898332fd42ac8180920f150c483863c98130a443098d5697df15940b58e8497cf158c7ed44b182e612c25ecc5651d092f4e05a8ee507152b3e05a8ace976b13b424384cc83c335d402d81e108ed2ece0e7817a8eef1c6438b86db1c021dda5d3ce830d3e0f2c1ad90511d552b4e5218ad2972f33e46bd818d1a692cd662f8c64964342dc5134ae580ee08a241dc17f10752a368898f3b03c514c61b38530950310c48214a619e16139a526c3731e1d28f6686835b1a2927de01a899a93af087447449d5843a07324e7c4931bee369a1dbc493086e02d41db499b82a207e43f644938a42124c0ba84bc85db10cc1f18a811bee0bb41d8497f8a3a39024b7c2db02ca003a4a9c48f22f125361c7856b20290b260a982c8911b22344a6895a92a3158c2b28934929b029c54c4899a13245d23cbcee50f2d1c0e3a185ca8dbb0a0c21f889901b2387a242c2310af210942d080d9071a297486f85230dba1b84381867f090a4392259c5190965251e10e88a2927305b474042e9865e0ba4826493395d6108c538492f8ac2109c713491f8a32247a491c5a12161247e0b98ed2921f25447ab89368967168425949058ac2329a47cc0fd1da912ce0b985610965239e0d5853490b3147c80e8ba51ff6155c7c08df6908b01140238043228607aa41fd05b18311e5e05a91cc8deb10d478646458cc619e447345e3a32a142a29ac431200e20fa1fac4f107e912ce34987971da50c160748f4e86070c1418143f583a205941fa84b30a6a2114706856f1be114d628b87a91c1912ce29a85431d250fd61fa83d103a2))))) (q (q (q (ReplayFast.packedGroup 6 0x9c6878041010611a439985de8027018c68980271a1e000c60e83a3002600cc0048037188e3434033833705a1019e0138d0f0586000c60e802f05c21a5434d86910c1e0ca405583f301f603f47c68c808027018c68980511a12004c041807b010234445ee8d010642345c02f86950d3e457c05e405f804e343c1618003183a0b942538c61199d004e0138d0f0082049c10182c3000630741d1802f0c023b641ac860d0d323a3431882e1067e2f7402c805b01f606dc0658c3d1a02004c6b781d919f901460018c1d00c6344c02f8d0b074634540138d0f00a2346421e8c8b17ba011419f807d01163202028c05f1a2a050402883651aa20c8467e81fd1a16345c05e915f09863fa202fc31900a3018c6898d110106009c6878003183a0144686805f1a160cdc04d806680bf018c6898d111a2a00545ee80431916346404180511a1a009c68782c500be0c7468b4067866e455202fcd410d461aec6aa4051804e343c02f805080c7018c68a401580063074081801480c70c6c1f6831f06260c8c68580271a1e344419b80831a1a345c0318c8102760dec35d86b90d461ab40348f2722f60fcc7514063804e343c68883370106000c60e802f06aa2d2c5a780fd002a2f740338063199e129c357406781fa048c0458337010600bc162803700821aec35c86bd0d46183434c85dd1cf618dc87b806901520b8c119848901c20e342be84a5028e119c7084063804e343c19b848b0e72340468c820b1d7501768608452804f009c5ee8ca50006307408180670029009e65280671a22020c013836b00c5009e0138ea9019e009c5a6805900b609f402e847508de40ba02ec05b036e016407d80671a220d3c01b80cf194a020c0018c1d1e3e3204180803d0116048c21884550282342402e8cfd0a1235bc68c8d0104061792067cca500ce344404180639a2a04a423280630e66051a031c0271d52018c68586350d46345404a8cd681330d3c75583cb00ff186c3548c1680cf0c7c01340638636009e033802700a30c346854027804e03ec03382cf06d2014464080631a2a04bc0018c1d0116344c61e86090c3a37240704027804e3c02033c02717ba01640318d151a2634341de8a3d000630740288c81011603ec04c8d0b0632344423086e3063a0fcc68b84d122f6138416e8aae80c7018c685802717ba016407d8ca50006307468980511902022c61e860d024614ec6888067027e033a031c051004e2f74001805b08060c0402c4051804e2f7439980511a22344c0318d1506d610243f98d0b0006307403f8c47011230f4304869f21f2045a04dc6990d76309203fc02717ba018c68a840901f2026c09d804900b63bcc6d1406380a23444689846100c63294094808301ee051a031c0270e662f72028c02717ba1ccc03f840b169a009c5ee805100c6037e61b805880c7009c5ee8e8900b201fc5a6802717ba014468a8d130092401c652812900c607bc02d8025036e069c0a68ef119fa067c32380de80c7118c0018c1d057e0b341678d0b1a1a0e8c1de806280ff2d340138bdd00a234541b08d13000630743f98e17066a342c68682bf0c063292028c4090276383402c802109320434702805b0a3e195c23b8ea2804f344c0018c1d0096009c652807b0206014400a8d1500fe3204204813b08ae3a2468583a301fe311c810845f1e3d03fe20490f501f209dc1c5805480ff32940288d150006307408180151a26033c09f80670c1a04aa033c635022101460018c1d1a2601ec094810308c600540a383190c6a342c3518c7d017900560018c1d002a0224623808b00cd005600a830d1a22343400a812d1a26014416680ff194901460968d1100fe000c60e80271a1e0cec02885f50c1a02ac00a8003183a009c6888d131a1e0cec03f80510bf61b041a6837907a63534750412d863600566888d0b0006307401380151a2604b4754401597f217d4306807f074630f400a864081ff0d3c0018c1d004e3b1c19d8d0f00fe11a46aa86bd0c6e051c07f81291902383468a412d869e0d0c763412b8006307407e808b1a2630f41bf41119d120d840018c1d0c423b240888d011df208243d241118006307404581230c4203841f98e8901be346408881179c2e3432088c123007a00dc1ae814a81bf082c10b8d0101963422067c00307a20352065c0811e05026663e9049187902561de83cb0196344a001c0031d09019e69e8c808007044404a8c810006033c06f8021003e02646868d0b1a26019c5a68ca5025a344416e8f0f01060c5468b81170bfe3464260848d0e72333c35d8031094e3a1c34c86d305ce04ac1ea84f2825b026405e41118132343406f80cf00ce000c65280b708660ec463b855307221d24188912105ba44942d885ff0cea432c0398141062a08a46848d171e2e340204cc0df019e344c033800308be04441cc8433076202640628c47078644a4368869f1d062e9c87b812b1a2a3a0468741119d0a0444687835500ce01645ee80df1a160cfc01582c1019e344c001845f0786305c35086a50d2e1b54171880f07b90446033805917ba0bcc0678d130006117c0628c470786044451e8ca5025a453c640412d90c603fa088c067019e344c06f8d0b0786305c3528e2d0256320404a80b681bf037c085c3191a21037e1868d0d019e344c1a780df0d6e03146238ca50786) (q (ReplayFast.packedGroup 6 0x266209ec0a500c503562e8859b0aa602941d985bd18662e7c1da906b11fe26ec2a885551bfe26ac2298565134221843da899105a626948c2848500ee25cc02c864f17e622b2031c27b0ba2166c2aa81bf057a035403182091a7a04f48368d6f1e49018e2e88063056d122614189728903322c15c447782d6236223ace5b13f111be10e88e488cf08bc82c82851896063469740ad8b5a3a4433580ac88ab3ab44fc444d891e38944a9444b95ae0e345604415845e1cc463d440b890e247a201c58315110fce47c8c3487bb09f481743cf87ce20fa1bfc57506f7390c38d8fd31cbe162a1bcc48722ce05bc2768c8486d3106421f903a86b3145c21186aa86af026c36b43558aea29020dacc13036901462bd805081c3392407043538c2a39821a6c81d1ce90d0e28c84b086833cdc546433f85de273a174c39105d10c1613b83048677109c41a43398ad645f2112c41b04490cae21b8ace865309f4422430780ce2582181c7d9206d0ac615891a685cf011c74742e58b4217ba171c42920cd0b8628f844c85a3126418142cf884e0caa162c49509fd0b0e2e783ef215d0afe66983ef06424452144c321224906fe12981be84d70a0c48342218aea3fbc14281650441093e756823382ca46da110d1b90bd107f611c90bc83df03646078c0a83c302044cd41d985d61d120dfc5d1056d06ee03b8334836b02f469941a398ee403c61141999d3e3ab20a3cafd050628e20a2d177036904be27a8e2e825b4264114412b8b8209ac137823b2279049e2bb8c3e822f338c67641118856146c349410d9cd23b6c79a410b81b2185a081c28f17a103fe8bd8dbc81f33adc476816b12b503de777860b02862302070cd251d7d032e29690ea815315e4220838707a616842b181bf2032248c3958aab0e4a049c04186cf06a6080c8ad83ce812b05fc47f4067819e258c4858067050e23fa033c8ff12c60254054851d019e03842b7890b00ce24d40658949071215a42af91b718120c9c07b8e41122e03e42c5919d08ae44b417a40f98e321c5c33c86a71c02241a070c9630196252405480f917c6148c070896300ce24d4065894908360b6c880894081f30c9c4b180cf1216032c0548569012a03dc840809f086a245c0cd827d236e385c0ea850901f23ac438c86790236035c60540f989d2314481340f792c6033c48580cb1292019c49a884f01b2175c370867f0e1223fa067c0cb129202a424780cf03023c4432b852312c61fcc070d19d20f23dba04ac0a9091e1474065894900ce24d44a78fa3012a2c7a065c067015215a428e80cb019e09e48668fa3129e258c49a8925084e3d744a0856f084e440422083410dd9033e4a090dd12c61684033875d1269032e4b185a100ce24d449284270196437432e40cb92c602a48db8795017a242c065891700ce24d421c8f910e6d032e4a08963122e1e5405491b7017a242c14181751e5615bc033893507aa176c2c68e67129e1c6429191b50cf2427487740bd891e06040ba8b2d06660092055c2db233902a6033893512ae25041ea8e770e321b140d18924812b0e243bb4067924a019c4a78423012a09740b280a901560c1c4ab40ab85de14cc055806721da257473e87190ae202a4492894f0846157c2d189411c7a310419c86f081570bbc05585a30a6502ae86e80a9124a019c4a784230c922502054c095101e255c04dc2ef233902564a08067129e0f5c73b871b0abe1e545d288591d65019e3ca806712ae203c42c879680cf019c03ec51d2195019e4ae807d12ba15c449289490b461074033879505de273c8ce90dd0d7d019e492841d0b46161c4ae85711162019c35f407d80fa0f444928c7705b61b64177895680fb01f44a490d500fa25244ab90a9101d01f649285a3083a258c2b7807d1162400a03ec963163e1c6c8db83f30abe1e546ba8eb280f705fc0014067961a2582031d17f01a9017e2b2824e80a30874013c285187d00560b6889e80270054009802711d2255c0b586d71361009e00a80131272009c451804f8dae22b2013c013002a24e40138917128e013c7ac858a809f1c7c3218198804f004c7b28015802605ec2568d1d04aa13c41158c992395004e11589f302f623ac12a8cd8801343443134003994a00240098d1108ca020c0138d0f06ae000c60e80151a1a013c685802f05860cdc1bc86bb06261a648788d12809f3a8400ac013002a2f740048d110252009c68782c5009e342c18d8d13077a376435286370e66352a027c0271a1e0b1400480131a2211940418357066e0de435d804f0d463762027c0950011004e0138d0f0632342c161800900063074188831f1a1a180c6894009804e343c00483551a1a0d341684009802634640288d0900c63454001807b0012013c6f2805f10d900260318d13004e343c0018c1d0066002401b8c471a1a01f4688830d1a160e8c19b806680fb00dc05e407b9a2a018c001808300f602046888bdd1a02010c26d805f827e0352027c0131a320144684812700c6344c0138d0f00823b642fe85f30c62013c5ee8733024e009c68780411db217cc2fe8631009e2f7430086990196352c6808d1106420c6468b805f1a15013e0938003183a040c02780cb028a06dc680829d1905004e0098d0b00fa2f7418c801480fb004c68580511a12080c0318d13061a343401b810b024e) (ReplayFast.packedGroup 6 0x102441887cf0f8209842bc88028813206c418844110050b16162803d0082206c3e78831101a0ff421f86df0e823d443d942c5903620c43e7803d007e1d443e08c0b0506200c33f870281971d4407280e9035a3bac06582f7058a22621f5d117208a10241f585cf08ba0c840668e1a88bb16fc8e6440998d20fac21a85cf1ca212841c0847d094604ec190859908ba15442048a56894709dc634805b105200f401d803f177e2f247078509177a2f3426484c5178e0c3c5e544a1886a445224fce0b0ef112361f78062890b20b4173c3f100c506f61c9838f07220bdc012406587ea12841738065206e12a44be848520461c64252848d116e06f445c448d8db6203c1fa855f0962283c4bc8387001212344df86a70946127c3a78910891b1d442468a1289631b6c40783f50a2e06f425889c10ea2123450e44b197aa244a252c2e7095212841fa8a15037a2a42173c3f50942285c1fa84a1101e121417388bf0f9a2162173c80f086e12a425083f5090a12c413b82e7094a395445e44a5894a203a246c5e1091a37ca258c517101e12a425083f521722e944e144a987ea12844078485117628443e48859144a286c278854085cf09dc3f582e6894b09dc25244a1901e128425484ad87ea12742c38012895309f4252c7eb10b1128627884a0837b15cc0de83d516cd128681b880f07ea1214250851709560b7c25485a3094a12b429f80a509622f8446744b18ea22a2a256c89d0ea224b2252c51709560b7c59784a4895340dc389891a894b3d648b88908894329142c787230d1e1c5c70087190d8a40dc40783f5090a129425687510942299c4ca8a491252295452f822f1a7612a45f444a1a06e29142c787190e461a3c24287171c0212942568aff0942253c47d9009123912861fa880f0ea209f42c787230d1e1c642508f8b0dae08b44c4898b17be2632250c5a10f520fd42af816509423bac1fb8219045a17a4837870f1f760e1c4c444ad8a3e203c13e86790cc60fd42568967052a396429184391de214d44e88d3f127512b64ca892913ba37bc7e944a5919a231c45490091189123606b832718310b9e71580ed05ce4094138448b871e38ac81281a0890b0fd42c381b7093a004a23bcf15000511d623a894e88e3011c024806f00e22f3a22acc130a4222bc8cc802488a70bdc0bc444b9dbe07b217bc0230a3e126c17b4363808e0b3a17bc1ab059d0b66012902522910b561208306859f143416a8510857f11544a742b5890e13b444d4253960a170a031c25300c50ab60a98178851326ac5318a8284bf062403b90fc8447444c79d81e4838305bc27687ac812b02544ae41bf8a2e26c209eceed0205005609e8015127d04f60b7847681ab0ab40f6406381aa174470d825f03820354031892501aa258c4a785a10446121c2e8859b1c3613a42a885551bfe108c17b889b1145018e1118487027a035403185d11c3613a414481be838303542e88e1b0382097e27d8956838304f406a856104be070414488ff12c6213c485894f084a0d8c450425f8446121c09e80d500c6174470d84e9037f24d41c382cf124904f64a080d5844637fc09e85d11342097c4cc83871376168411180631c36035413988430a8e0afa06ac7b50ba2166c2a88555037e0354809905d1e0a08243278226837f097c4cc85d1134226ec0df80630b36154c16e8c9f1355097e0df82230ba2386c274859b0aa637fc64683b5076231dc7a082dd0b820b4c27d82b5062a0af415b827f0412089c12f832700f626ec4d089b1134a05bc8d186f72015097e2a8855505b245a474a8a56837f097c2e88e1b037e0afe27d89b0837f06fc11142b38cae25ca12fc2db0446018c257816f1fb1088e2e88e1b09f617442cd855304460acc16e825f00c637fc70d82bf036e05ec22589b715e603e41178519167a3932225c5a1036e13a425989af00be0cec53442dd882e0ec481b42bf9bfe26d4111825f00c617442cd856d0aa215546ff82dd02de13947d3873b0cc23a5c15f8ae911c60bdc4fc82870e5a066c6f68fcc85ef3c4432b8ccd0c450afe12f82dd0ba205bc0318fa70cd21b24272873b0566088c2cd85550aa637fc2298cab057e23c454e827920ae0ed463b889105ee112c56b919110e2281a15fc25f05ba05bc03184e50e763e9c33486c908a632ac15982231bfe172c6a78d7304fe11c40bd88d3057e045a238c5d10b3637fc2aa86231409114e159822304be17442cd85551bfe2b0446d84cf08a61c1c17b8c77086229ec52788d710fd114e13f82870c4627ba16ecdff15e10afe63b84528567174418e8e1a8447088c144c5d10512386a111cdff15362e742e88dff1c360acc13c882b14de0354809905d057e05042388223063a01e402c836b17d90ace16e825f00c6174470d84e91bfe2afc477838714de13ec578817305650b762e88dff05ba386a19dc51b11dd0b76537851709f62bc2159c2df1f2e0cea12fcdff12b903562e88e1b06420b72031cdff056625740528063056637fc7c38dff05662a6c2e8859b0aa6029483582b31bfe223c1598dff15f602942e8859b0aa60ed41598dff173e30cc17b8453076616f483580d50aa229bc5738ad504be28148c28f1111de3a2c5f942b597623cec15a42b381aa06fe6ff813d82fe000c5d88f3b0565035647f813d01aa029c43040d581aa))) (q (q (ReplayFast.packedGroup 6 0x3cdc1114233982a0ca20e5c2e709f9071e7a38a3a838728cc89a8a22836b0c9c1124109989228a2083c357150e0f646ef410390860b52079cdb9098e366a05ecdd71a3e06446b5404d84f60a3c0728103023635bc664404189da3f1a01fc96f088500f62b18610807716844ea4039924e214402688a4804f20c40838233004e1c643d98e7d1052125401c873b0d123e740e185230cae1dd201cc7c1007e08cc3d981070cee009c38c85750b1619bc0c890d2804f00ec0b281cb00723bac13180f3020e09741a2858d07a208cc14e875105ee086413a81ad07fa148c10582990ab206045e0879f004e1fe201cc679046600f401c849f0ef500e601d816504c6072c07986790cc6041c01c8f490f761e6c2ba8df918f6162c1e880a523720ddc40781bd20d500ee02081cb0cc6041c119829d04ea00ec3bc879d094a09043d7822d1256214c275403b8cc600ec20f81cb0a3e03cc08385751fa6162c27480bd101e1e3c24781b50922248205ec1cb0db6090a020c6790cc608cc01e8109055d00ee13181cb0d6618ac119829d007200f401d8041038e1d4405e826107d61e3c340875a84c300f401d877f0d021d320e3c6b30cf209841bb83eb09090106020803d0db6175c1cc8663038e3f4c3d34263808200f436d85d703961acc33c8233053a041c12e845d07d6128a0e5c26303961dd43c981731049072e1318653007600fc17081cb0a322092131c653236e059413142e18cc6115a157c77b1fa61e6a131c233007600fc83f8774848708cc14e803d00821d443bf87870f1210747f640f38f2619e47a487c101e608cc08382630e36194c14e855f007200ec01f8243236e097413b882517ae1db428b8dc30ee238ac7a19025213e44ea121c6630ca605947e9879d08021daa079c6630466041c14e803904861d4412e8165048208b45fa862301e62e6c6d142438466041c13187230d1e198c157816507ee09742ad822d0ab2090c1709074855f198c252871b0db609047e98545055e1f94083855f0a2e370c3d342af807a01043ef82af101512966998165048208b41ffc1b509b1098e13187d304c60ffc020803d0db6175c33c862b04660a7401d87d70efe3d2434087b90ea21d32251c7d70ea212163dc8f490efd0ffe1ff91b70eda05943298233007600fc83f43ff904a194c119803b0ec61db2131c3ff04c612148db8824890b198c32981650802115e3b48fd30ed5098e020803d0db6115c2eb867908ba0594131445d84660a7408391b704ba202c3a8837684c719e4331862b08ba3f4c7a482630f5e043c3cd445d8db619e41198039007e1e3c3bc81c71bea02f43bd44578cc61fc48db8165083f1e0c7e9879e880300ec01f8c0487ff1c5c70086b30cf2194c1198107007600fc28b83eb101e1e7c3fc8df51f3a1eec29183fd0ede05b40e543fd84660a7428f81ad20ee1d441fe42af883a0ffa119c1070f9e0abc08382330f661ea46fc858b233a0bbc3fa83d510050d1608385750ae61e8a119c7cf04660d121f5c0410076145c61543778f1e3d243df4345820e0abe1fa882484671c64331823284c700f401d87470d021e7a119c79304661eca0e3c03d0082071a130c679007a00fc130877904c61dea130c6791e92198c3cd823384663f4a0f7c1ad0899071e3c185d70f11041e24287cf038e041c3ba41c7838e05ac3c941c7843a11744168261007a00ec01f81c70caa1964721862d0be20abc34081ef048e1eac3cf80a507d61d641a242af843a00ec01f81c703ea1a343bc81c30f3107be117803b007e08740b582ae82133d2424f410788ae098401e8041007607bc4088765020e1fe42eb86e10c5e128a083c82d020e07bc40f85cf04c21d9422b8811083e00f4020803b100a0e341ff86e10c5e0424052834483df041c40d8377105a117401e8041007600fc252841f080212c42548c0b03de19f41c2862d021202945cf87f4895320b42e78567095240bc21987e88963129401e80410076175c370862f0d021e4a200c03d0082100436f8741088e0e3420f803f03de3d448318a5d04fe148c83b879a895309d43de43fd9a3629b2083c45d090a115c01e804100760ff440887d10286041c1c6880487fb00f402083770be218a472383fd094b203422bc4571061128e340879888af12143e784570b4200f401f845d084a17c4314862f1d2e302c3f284a10f8206d441244a18ac225b222ec2610ebd115e28f882d0ace0984242803d0076115c3a587cb0b9e10b439387b70efa3d2433e862d0d021f1c62a80a50f8a10ac08444578a3e1684416826108ae09d40da845d0fb6205428b87570856158401e804100761c342d686b50c5e0d1c08482db05be02946118a9088bb10b47d244578f8200f401f8c0b0cfa18b43c9882d04c200f401d875f10361a043fa8c550f66029472743eb8b9e206a1bbc4850f9d0d16219912107c6319c3f7805908ae11f41bb8bc884c3098441642c587be20fa130c48507d61f3c1628261103e1dcc3d5894f050a122a130c2c50f9e098422e87710f4e1e241a2848b845e301a22ec7b310620a1401e804107fa3abc85f43458f4e0a14408426184c20b143e78039091640dc40d8775068a20c43c987e50b42159428d870c868b010401d86b510621ecc3c987e5050a15ec2b2851b0e4a0d1460f44098b0630c2130c03d007e) (ReplayFast.packedGroup 6 0x16ec2d785670ad616dc5848b0b09e207ea0e5c06901a6068409c41c39702287a09cc13922ae15ac6fe41398ad22e247aa813915c1068603485b90b5e034c23e406980d20344090831316e200245ad85690a9615242b389590342138a090c0d116e200245ad8b6b01be064423b8b3a81a30c745b1832316d60c545b2832116d200245ad85b90b7616bc2b585b716523efc2348a910746094c0628b1100220f0c10d8a2480d303442dc85af00d22dc4191848280d300245ad80d116d2021422f81c306260c6c5b28b63069e06441be80030d761a8c03484c10241070e06885b90b5e120a068c5690a9615242b3832106222dc4068832116e200245ad81a19e2a064c59d41998b7216bc78641398b5e203c37a80648243152c2db8c3b1dd102ee1d1839f1b9d020e1b28f1910e60e0a035d11303c9011e0db80128087131c57c40098012011c00d8043102e36fa004c00900d6152c2db91131e461432035c06b034200242b481ca80d7068400485b90a96152403583150642139c52d85bb0b5e0adc131854b0a92153c2a6813916de02ec2ae854080d700240d085b900d60c8452d406b80120c540e1812103420aac00484e90a9e032418e83210646033401380df00d62c3c2998ebe804f2c645988b8916a62dcc5c18b090492020c0ff834f004d01ae10c85670ad6153406f806b092206644f341c383420aac0e180090a9615242a7854d0a76032418a832300f20334273836d06e61574583854117162ccc5aa8b75171e2c6c0ff8010844f159c2b58efc83f73dfc7d041c38a9616dc84c41a19d8208a410585490a9600242b4856709fa067e18a84e681bf15a42b3856b00d62b8c0b78f7f1575034627189588013152c2db9099044e00242a585b7213214fc06885690a92153c2dd85af0ace15344ac87fb09c6431c327805722263ae4288802305e20cd406f80591e0a04ec2288a3721f6467a004c53f001203442dc819f0ae2136c5c9854714b615020cfc535036e2e1c2a585b7213215242a790c70c9e068426084e31cda444c75c8b4916b205340e1823316ee07ec12c819f1646192c09d8d3d0d462e4c26a8b1c84670aac5b841c38ad2159c500816f121906862b38af9031238645ab84c917290026068854b0b6e002409683ed0ad216e42a585bb0b5e16dc65f8d2711c2074415884510c7e14cc16740098ad20194570800905b615ac3d4856900ca3dfc2c687190cc640dc2a585490a9e153427f81c306ea1bb421c84050aba0d840d0893f133e1e347f2887d11b230dc119853e834315ac3d4856900ca3dfc2c687190d8a40dc0d08808838716e42a585bb0b5e16dc19280d316522da4232909916de15c40c28459056e3b420d0c0a50ad61ea42b480651efe1634391868f0e3219e433190370b7216ec2db854d06ea1bb421c84050882103c4ad888d1366047c0768fe505fa280c4768fc903a2070a004c56b0f5215a40328f7f0b1a1c64362824509fe15ac2b480651efe1ea42c687190d8a091433c90370a9e16ec2a680091d960eac49f8abd133e2a9405280a710fa06845db8a8121ae27b227fc56b0f5215a40328f7f0b1a1c5c70087190cc6153c53c8a991262265c2ed8d731fca09fc4f1862311a109162b590370ad22a4469d8aac81a3152c2db909901a23b44572807881a316e4068831114b503462b9854b0b6e42642b485490ace175c06889590ff6091427f8eed02f623ac785845b164a2d1c2328b4089ff159c2a585b72132153c3278a090ace15a468e856b206e27f4296874e827316e42dd85af0a9a0adc0a0813909fe2dba122c5730ace15a457a40d18ae615a42b3856b01a23e842c740d18ae6152c2db90990b7215a42dd85670ad62b0c1838efd153e37c42968b71172208bc5a4824501a23aec87945d78ace2baa2e8c06515c115ce2b4856b0ae601947bf858f86262e422b9c56b0ad201947bf854b0b6e42642a785670dfa347447081d10c9e059431d89fe89ff103c2a044db80ea01dc2a585b709b613fa2b8c54b0b6e1f9a2a3c54b0a92153c2a683310ab910162b48567080a019452145418ad2159c569453f8a7e2b942db85bb1bba3b442a5909900f114fe768856704aa15a40bd8b3b1182225c83880f9050a2d8229dc54b0a92136c53045358ad2159c6d045338ad22eca296c56702de0c1a27fce890a1513ce0d390990c3d04167fb8fbd020913ae20085ac89cb158428c8ff089b309d408781ee86af09d40f7408d82fe3fbc2c484a308ce421c1ab8eff0436087c292808d05a9045e08b8cf087fb15947ea8e4307f913461158cd8896740dc4078f7f0965133e11c8bba896312c403344b38b0e271a258cddf235a17e2254c16511cd128e42e85a706f1127e2d1904689230f4410c8587019a0ed4035819913bd121638c86630207161c08142d784160b5a119c233218d040e081806688bb0ef463143f7966a2afc1fb8d2288af110423342d582660b5220fc48f165a2a4a200c285045e1a3c33585ed05423f4c0c68e38854b3f9469882a487fb168c32d43f7945a221a1f5c7190cc60f667568e08878f111c590437782f609721abc467210e0f1c42e4027804e456a054c02701510d1601385de8297009c0a54329804e3af2170c0270f850b560138d48855f009c303428f804e181213dc0270bb9098e1b9818484c3253c5fd89f88487)) (q (ReplayFast.packedGroup 6 0x6661e38f94828b01a44d841398dae2f142f4412f86be0d12090cb1f1389047655e8c9d13d90436242858c811314741a980088087022402182e71451042627d851d096d02260448948820f172c363862481a716842b284ea8113269456d80d300860a740448c9b222e10e40848c4a81fb08bc142866481bf05ac10e856503923852023ceeb0552011a021c0fd01be2b6451489a50086042456d82211291010e56c857501be28a4247851d0112043c8db894913ea0594117837f05023d2c33d872d00862b6a07ecad915a20bfc597894881bf2b641fa894901122b6456891b702ca25fc566810713490346247851d059e355c0dd8c0881930b3c0a281af1aad0236247851d05220b3c166832f021a003a044c08915b2269456d85a1129208bc04688850fba2a1c06f83ef0b9e15ec08e8565050a10cc43a9064811b0234064810914522b6c4a489a51a56237a046c08901be02342e78ad8811b022456c82ff0002037c1f7808d023a14543938433025e26945438adb1292221456a80a702fe3bfa046c0c91452022456c80d112922b6c046851515a226944fa884315aa05bc140857b2136291c24a8042811b2b6c2d38ad1134a05bc04640d181be0fbc0978adb1292269444289f510862b542bd82811d3205fc77f80fd0e39022604480d0823b032451440df95b626940648a291292034e169846681930b9c0648ad901a3203c56840c985ce2b64044c94904ba05944d288850dae026c5438c2f155101ae2b08517094238546c68e290bda150c8d5406980d2203c518406980d21bf4420806680d3034c407806b0112034414280c90ec202042ba858712b23264875882322ca064410d823500d1034e14280890a46448c39d86630b0e09740b28fd31a39034683780c98d161c6c6fc8687050a161c53f8867045e347204cc80f1115022603582850aea162c14a8e590e2e1c8c336868f054207dc1af82850ec204a4041c08100ff14a434286e7055e0b8401a824a80d701fc4078285098215d42c389591932208c2c582951cb2376c0bf851f0e3e1c5c29289ff0e161c04700866d035a04a40a581c5049618f4743806a80ff13042ba858712b242ca035c2371d561332023c1ad0a3e09d413780cb04b9009e4c08587060e27fc421804711d2147c01340478b0e011a034cbaf0e3a34bc1af852902521b9c1474027936228c401384c12271009e2b78af1092a009c021872d1a6a1b3433d867f0cf219c43a1868920660d542e48e6303e20a8c0f9808906be0ca2021c19b0a1a148c7c9818d175d009e2b78c3f213619dc625835f029e1942004d11322a5000603485b900120f442d780cd0002120c11380088003009c00480010b7215a42dd85af0ace16dc19083111fbe25645c38b1d229a2c2a013c00907a216e42d780270642032424180d0804f000400483d10ad2152c2a4856701922dc409089590cbe0662004c001034200242b4854b0a9216ec2b385b7004e0c5418384fd09ce3c545a1911302d605bc0f288e8804f06842b38b910ad22564000800916be2e442a5854909be3c540c98b42802f1b04157400180d2032406980cd0002005c1908315063a2c1c013813916322e245be8b8f01120262013c06901a603340648001002e0c5458383210b5e16e423e807f0ace455c5c28ab2802f005c00080690b6e16ec06680d3019216e42d78b0b17222c7458a8b92802f01a400b800101a616bc2dc847d1e2a01fc2b3856b09d2009c1888efd0085009e27485690ace06644ac802700d5000603480cd000101ae00b847b02aa16dc2a58510804f01a400b85b70b7615a40bd847b019a16e4004844b00b2046478a85490a96138c186854d01a618fc78f9189186e1d5200bc06901a6070c03f85690ace15ac0358027002e0c541868b4916fe0e8c43d8936802f070c013801700fe04740528069001216e42b485bb0b5e159c2db80c9161e23ac57181ed03ca120c23e821101060162013c06b00fe070c08e80a500d200242b485bb0ace16dc5a18b9106420c5418e8b8917062df447581e5019208445988b19024a022404c8b8f1916009c2698d7680d701fc00485690b76159c2db84e90396037c5a1804300d623aa06fc1cb038601fc03480df0632032400b80a5161e07fc5bc83c31625037e0e181cb09d2029403483250b7216bc88e80df01922c3a0e5c1c300fe0c340e58245219208ca122c5670ad60e8c54f423380122d440c88b5c83ff15a42b3856b0746129c54b41cb8ad2159c0e58b42838701a40e1813883972df42538af480872d4c5c8854b0a92159c5c184e3008504e60698138838701a40e18321019a066406f8b00838701a400485b90b7616bc2db80cd16022c0c0c98b0a80ff01fc0e180a5000301a406480d3001216ec2d785671cde000424041c380d203340d0807f001216ec2d785670192070c0058c8b057239ba0e1c1a100d20334584807f087215ac29185b90b7616bc2db8b0b1ede0c842418a1e8343034c034407f80d2068403f80d30ad615a42b380cd161207ec0e18fa282730334584407f80d2034c0e585b90b76029408c81a1027202942b4856b06220c640328d3d1efe2c645838b31171e2df41e5909106b601fa0e5c1a100d203340e58321063e07fc03480cd0ad6148c00485690b7616bc2b3880f01923dfc4468e6f1ec227320ffc5b90ad2) (ReplayFast.packedGroup 6 0x234149918104aa000c0338111023a35640c886d701110476046802713061b5c3c28972822308ac1498f951ab225c4086c17f13750236088810d236e02340274111821a46dc027810f02710236087808d036605da086c1d30a3e013c2388291021a114c1a5410d8b0e009c4ac80471ffe1c8c27e851f009e09dc1218255056e1d4c4d8404f809e04346098123067e013c28f8027021a0d5c12e816500ce04747f08110823b009c814804f0a3e04341ab825d02ca019c1ec811d0cd62f6c39183d520a6162a091c10d00ce013c013812301360bbc7ff87190cc61294033825d02ca009c7ff87190cc63ab439086ef0db6048c08681a30086091c0de89f113f20f5c1f9412384ba05940868067009e147c0138357023a048c7ff87190cc63ab40f04123809e147c013810d06ae09740b280670243388471989e10c750476027851f004e04341ab825d02ca019c86c8fff0e321f844f2411187d63ffa086c067004e011c0868ab7133e13bc420410d809e072c13c851f021a0924229825c821b12cc0e58067009e147c0138047067209740b2810d07ae269c6948ade821b011c09087190cc609740b280671fa626c2027c06706ee009c814804f021a3882027c0272052013c0b586d7137604362d0804f02d6009c2af810d0dae0dec7f081112189043601389e910c226448d69104809f009c12e8165219e013a078d1ad1bb622ca064c07703610266477821d146902264568069843a2612013c1d9004e125413a81ad00d2011c0448c6f0c7e2484148814518de125431f8921052206b4788809900b23b8204cc275218e3494078826e80d307440914027804e09e428f80690492011c04481a1013203244ff82871361032602385db1571026604485d080d302240238af7008e022465980430a3e125403480c911060434223809922ca162c7b787190a461b6c189409981120a1c1fd8098821b011c55c40c98112011c55c80270496010c0348047011232cc28f8495071a03248b289f90eee162a064cc6f0a3e0a1c16680c880d3011c04489b0804f0224023855f130204340218027110601a44d9898f133e06fc7d74027821a022402382f7023a26040138183008e32cc17b804318de147c24a8fcd0a16066c1938e1709c213a42c587190cf21b6c16288772326068422381e5133d060e02389810a3e161c2ea914b0191047624a9113030614bc7e640c9808e29640218587033e290c0fd811d02420e34064410d8112011c4c0810d004f148c0d08027052907965138df513d9067e023884d13650436044819f0aa6011c0a284950a3e142c1988fcd021a069c6378587046e463c2ea419f892a3f34889819f09bd076604481d38b0e2384009410d83a609f412e40c98e2e380438c86db008e010c52183f9064e11142918de915ed022628e8e7502ca125486581d90f520794044810d0a3a0594609902507fe3b6c16782450962216c6ef88468113079424a851d03b239d46098089204a0ffc76d8177059e125c2168227214a0a62044c1e50a3a432c73a87a90e8a07640b28c1301123b6c0bb80c921de125c291806705363ecc7c990a5049227aa044c587060e1474865829b03ca14748658e750f521d1416d84f702ca022475682310cc2380474b8fb3049e148c7c9912313d60a1c4bf8999134217ac430424f8a3a2f8c87784e10f16066c71a8e1717863dd4124898483cb14748658dfb182613dc24a81e515262cb428e90cb206e39d43d4874505b605942c687190cc61b140338ead1ba227920f2c51d219640dc73a81651bf612c20f0ce031ebe27e20dec067049e21a2000c585000106ee67f87848343011c57b413981da04e2055cf5b01561bea09cc277187104b61c783910aae147c1b181bc808f011c28b8b2f00cd048e28f812d03c9033e89b82f680cb308c0214047808e0fd450b404794e6011c69f8066808f276427880cf095a147c2b7829d00ca203c1ef81e7052206ec02340cf89e2068425683f5036e1ea44c88a730fc6285c2c582850e321c5c39182951cb219e4336868f06be033c4ec8e0b21a6422c6fa8ecf02460782067c139019d068640784ad0a3e11c42af851704d60a4402185a3083a0c6c2788eb5034109ae18d831f07ea25ec27883f51442157c0d087190e2e1c8c38d86791c021a3c7ee82a100860864550880f095a147c2b7826b1bce3b8c21c84a8863f279418dc51705be109c27884aa8627438480542ff982a2e3217ec32705e3103402142e19e5a010a169c96714310b3617b83ce837720fc011849b03750ade4d78955145e100457942b1871a353c52e873b01ae1b6c3c08c18855f168420c843f1aa61ca429b8e470e090aae2b2872885530e24210846a852303b421881ad0ea233247528d24851f173c8904281914e240c48c819512bd098e131821d10dd098e41d883684c316f48df423d98d22afa000c0010479096600083dc84a70004817424b80024202124c001219909160008be4846f000441042338002390204bc001012d089e00083da80c30004030422180021c9a003c001000d077e00081de8423000471141ff8002170a0f8c29307ee31e428389710876321a0f6cbd91506225a0e5c80f028906c60d880e0839325d44358a8283872f84021401d8046007417640c98a3a123c06441bb82aa0b3a0d7c50704c1068675888390b15)))) (q (q (q (ReplayFast.packedGroup 6 0x3040ff80270a3215840f283db06aa16b431285a103f6046c08e40c9809a060a060c0c1206d0126024839481830e7c181811a809b032c009826b03ce10d413b85b1009a070409e84950182155411c8e7f019211fc5268256819311cc21a8d268183032c1358145086a070424a85b103ce0134608823b01920304703847e8183095c73c83731dea144c13480c0827b04f423e426b846609aa139c025036645cc288827186da372211dc1e7004e09dc136827f03fe14642b081bd205607920f3c43504ee03b40378273099e079c85082710a060e541bd802483cf09dc07684cf086a09cc2ad823b072a012401240ad97b20e8c056413d9296095a08dc43704ee03b413984cf1f620462037c0ed00dd01c613b811b0196016a037c377055e0124036806f00e2079c09e823308b10abe13b837704e6133c182802484e70dfc199839484d7032c00941ff8112032e0ff824b04d6039407480cb03ce1cd46d1410f828a079483981bc819707fc125826b021e06b48a081790a3e079c065426b83fe0abc5cc81ff086a0c04052810f004e09cc12a830704d606f4055841d08850abe2ad8bf484e707fc21a824b03ce09cc033804306fe0b62139c1ff04962ee20ffc1ff06ee03b413b81ad183209641378049066234942ea41ff828a168408780270ac209dc0ff81ad17ea09bc2ac827f0cae060c12a852306d107fe0c183070832051406b85a1021e095413990770a4607fa139c10f04aa051406b80270ac209fc15741ff8b8e0aaa09ec0ed06ee0e5a095ce471c0212540c181e507ae0c9c28585231a9e051205bc18321d60ac40a24039870e0ea2006c1c10a3a123c52b800d07d6003c1758dc906c6296a006c1c1091e147452b80010ba6003401c81ff06c639a46e440398b82296a006c1c112fe00047458165091e147452b83d9025609cc84b8e69049e0d8401c800d066a02da01cc25d063e00e2095c48f0a3a295c60985d303fe0d8c6e480230256462c16b909921de38fc15c412b827a04aa000c1c10a420e04003835700010fae7998317001d001e1b1800687030e040e08521091e0bd41b585e280030704125827907ba2f8c0008dc887bb14844a2844c8383009c12a829b07b20704183413d8ba604f21edc8c902710c8e0d880f1216a0792146c4870646102a095c07904e6174c1468a3f02550f661ec83db091a0a721edc0a52176092c02d43d9814a447c633403997b200e21ebc1831be6079215bc2b7033d02b62b080ac87ab13b44cf43d1809e0dd41d943cf936a0f1e27689b086c30d846e443ab846e048c21d812e873f106420e81ba8087103c02143978822010a1cac41300850cc6198804281cf039c02143338666010a1c7c44f00850e2622880428707101c02140ed81da010a1bfc39500850dee1cb804286ef10c40214375885e010a1b1c42d00850d5e28e84d886ab15847ee43538a3e13ca1a5c57f1c9504262478108867f147c23842e989320ba2054c42101510cee13a8852867316945d54335967e010a197c0a708d90c8e2d58ffc863f06f421581b084a30c8c197831f04a10cbe2618ca68647117412883c11bc50c7e48a83c1098a378218dc94f13f2182c3a74313846208bc06842f7929e2fdc4fc42b18a460ac2167cc13083d07f613a81fc81ab016406a40eb81d6010a166c4231141009e0138af48393009c0e442c9804e22aa01cc0270071051e0138146858b009c49942b7804e1ac214ec0271c4d0a6e0138af8852b009c7b64291804e274a135c02715b90976013919a84ab009c4fe424f804e2832124c02713e5091e0138e70848b009c4c34237804e4012113c027105d07ee013883283cb009c56141e1804e268a0ecc0271285074e0138a3883a3009c4c941cb804e249a0dfc02714a506f60138a708377009c53241b1804e224a0d1c027121906860138900833f009c47b4183804e2baa0a2c02715f904e60138a74825f009c5634123804e2bba090c027137904760138aa28223009c4ed4103804e22d2078c0271411034601389748167009c4b240ab804e2a7a046c0271371022601388f280cf401c021404f871e010a023c08103ee04ba013c0670112013c01380ab236e05d460983ce804f02cc0138047011a02ac8db81650f0a2792013c047004e4362059c0ab236e05940468a0b1d5a19ac39180470156022402791b702ea147c0138fff1cfa02cc54e4047873202ac02791b702ca0234013804712fe019c09080d0808f011c27780d1804e02ac8db8fff0e32198c08140478112147c055848f004e013c8db82c90b0e0954001809f03aa073c0468293008e25c46ac8beb0322362425a8321062a35f46c18fb51afd02ae055808d004e011c2c3895915ee27fc0dd83068157034402181a1015603c40468027008e161c4ac89ff14620a0c7bd40ab809e10d405540f1811a009c0238adf13f2376c4d340d1809e10c4055c047011a013c044827d004e161c4ac8af713fe0c1c5188fff0506191438c409b8a3e126c77881ab09e6028a044c1d3004e161c8db808d011239a42c2894d01a10226027808912fe40dc04d802720520234055811101e2371a088c08d15fe463435f40ab804e29bc57d833b15fd026e027808912fe023401384ef219e431404d89e1140a2a6c573851b08461694055410382ca023408140898b0e009c8db81650456) (ReplayFast.packedGroup 6 0x1a024c0450091013612e8113060e07940268447028901361c685a30aca0aac7008e13009a3cfc0a2404d864e083400640138282095a006c04d000e004c000800d086e175412c404d800e004c026800d016a0cac5cc8f2f01420c6417a40278af2394c21c844705c1004e000800d02b60c7c12a830701e2009c2b0824f0d26390c375400d8026000600380010866003402783e3224a019e18c83b0801b001c00087d5011206f4183800107b2146c20e85a317dd000603780670002001c03e80271f520954046800d00e227e406883fd020501c60378007000201f412a8fa900ce0234006802700e2048c0cf83fd024101c6003800100fa3ea403783ab04aa0e7c033824f011a1bc439d809f001a0c4c2d6866b00e240ac08c8240813f04bc6b881e0811b001c000807d04aa01bc1cf80671f52147c127808c80df001c0278ffb00dd003600681ca80df001c027837500ce093c000831f00de09e418390ed0aca0c4c12a85ad0cd6147c19f83e7150a0f440d580a5047e2c9a037c007000201f4003825d00ce0c7c7d48071001a0f9c1e880a501ed019e0338001067e0c1c2b290eb0a4612540c0806f16560c7c0a281e5030606f405b82e50666095459688ae80cf0974037831f00cd0236095872880e304e40df81bb03a22284088400d83b202cc4a781a3059a0682000c071001a0004046800705de124c6098ac8811b001c038800d05de124c6098df704f210dc1ee82e91e610006038800d000e0bbc2498c1300020f9c3ff4001801a01c400391a121de073c13c80010b66033415e4001801a00040038071060e123c32b808d075646848778edd0336059404f912f01ae3dc4078409f814a0c8a046c00705de124c609837515910036003808d013e10cc1ef8c010019027e0388007011a468473481650a3a0bbc0bb8edb1d4e055c1b6827101c2019412780a5058a0974074408d800e01c48d080711db643ba038c1450b4207044ac8307004e060c1ac81bc809701cc72e403f8e2204f2003c071007e06dc05581bd084e158c00381450b4202340ff824b01e2060c02581e4811b0c1c00381a680e302ac0de8427000e019e0a285a10182022201fc307007e019c18f8007052a373c0ad80f0807f0c1c0098067036202ac003803f02363b5a01fc067052a02ac18f8007007d019e03780ab048a0c1c189806703a6301c0444067848a03c418380070aca01c404681bd084e373c05280ef0671012e45080a8807305fc5d74007800e0972007c0a70071001e00380ab03ca0c1c00781450af2001c0ad80f103a60a0c12a848f037a0c1c0258d351cb6066c330904b1f99012e025829c801f056c07881d3028a060c3c881d4800f0514046857b013e1454003818304aa089c00781b501e208d414380c91cea0a6c183817f1a5e2ebc20a84390a460a747788be300ce4252064c287046a15ec0db8165060e09043308e010cda3a5c6b885c9069605f2007c2550a2a003c3a2816505360d5c18380f1046209043978ce6813f0c1c04f80cb01e206f412a8145015603244bf8183087e043c04682871dfa209a087c2db067a003c11281650c99032e04f825504f2145406582cf09ee07ba04fc15b01e2051405581e703060c1c0a382550192027c0cd810f1a69079e22f81d30dba075612385d5036201c412941b5891e0ffc0da8180839342f40a9915c834f0c7c046829d1505056e065815b00b2069a0dac3332049069e2ac82751dc20d4c114415b835a147c13a86231f8241c40f4411f845e15ec38e411985920ada07bc31f1b9e093c0e440eb803e08e471b8155207a44aa073c8c10c1603e444b80f70ff9012e1ec80a5086a089c0da806f01e2051c0ad811f0232012c07380eb0a2a097412a809f091e069c0d581d5097a01e484a8025071e0dfc178415b83a6046c13e8ee5060e022412e80ab084e00f43a7832d0cfe428a025c3d9036a05140e980a5086a046c08f81190096035c07680f103ce319c055815b0079079e07680f101ae051421a811b05b6079c5cc80ab0ac6109c5f385390d6a10e417e834683cf0b6c08d804f070602ac17a8563084e47220dac1b5015607365e98b99025a016a0dac06f083a158c08781b501120f6407881d302361bc40a286891b2506d61ec806f01e2074c052843502360c0406b81450b5a056e33f90ab060d043e052806f07b203c421a825d0602035c0a3810e823b159404481bd0856097408d8bd9039a0f64124411b8b420512085c089058a09742b2808d1fca19ac7eb814480df013428e806e819306c408580aa81773c1c0f44071817606f428b8027091e01c42de806f086e0ddc183825d028a02ac0e980f1013e0a0c118819b0e5a173433e85230dbe06d428540bb886e02ac21a843706ee06f418380c9082e3da403885bd00de060c0ad80d70b460aa40788dcf017602948208348819310d41bb85a3082e10dc7b487291c8e01c40de80ab044a0cdc77e8f6a80e310d41d5837680df032c12e806f00e202ac20d85a303fe0306046805f060d01c6183807102d607fa038c1ff0522032411980c1086e01c406b806f07560c1c2d185650b5a3e7c24f40c980de0324089c41d0379032608985d500de168c06480a501d32f6418340c980de0134238843704ee429c08c80e9091e09ca026c1ff060e02347f286690d92390c33580c9009a)) (q (ReplayFast.packedGroup 6 0x2ac4fd41cb8156346a0e0c0ab0a0d06fe0558966837b24f400041bb98da00020dac4bb000106c60558854835302ac4c041a7815625c20d1c0ab11810686055897a833f02ac783419d815631e20ccce450001063e634800083070eb40004181815631fa0becc9b000105d6622800082e302ac39a416d9cca00020b4c59f0001057e70e800082b70fc4000415387de00020a7ce1b000105362cc8000828f164c00041458b9e000209cc583000104be0558a20825b02ac50b412b815621ba091c0ab052504860558a30823b02ac114411b815628d208cc4f50001044e27c8000822302ac4c2410f815608aa085c4fb000104162cb80008207167400040f78b360002071c0ab1185033e0558a2a818302ac51d40bf8b2a0002047c3e10001022e05589ca811302ac5ff4087847a0002030c001223215642a880611f0501168228000806b033c43c403181562dea017c0ab144d00ae0678848804b0d8c23c4007800200c427d802b19d2001c012816f15ed00964b18007800202ac01884f9005633a4003816f005e00940448db0805f0004055803109f600ac674822b1182251c6af4025806200ac67480070a4605c40b4816d004a011428f8ef10116000c01a802f1a86143418e83151dee096c6c78d970c96021c160827a8117000401884f9030d001e00080ab006213ec27c802b19d2022c53b8957146223a4778808f1abe3bac0c6800700060a0c8478d82811f000401884fb005633a453b88e90a3e13e4578815f00f626c2045c001015600c427c802b19d202267838d5f031a370400140319b5e02ac0158ce90326063c6af8ec1000500ae0008aa7004a34f4000802b1b5e13ec79b817b004a0fc46d5817902aa05640188dad1cf2147c2f140319a86000c62b81b702660f047e6851f1dee028c32582171d0e461c05f402b800202ac2748cd3004a34f479b80030322357c7838ed115ca36c4838845b098a461c0448dac804b000455380251b5e00ac79b8003006206446af4031800202ac55383f1004a00ac79b80030b3a15546d7822b1e0e073c7688db11c620a5c26289711b0500ae00080251b5e2a9c6748193031e03046af4025800202ac27d802519d200ac11588c11abe24e44eb402b80020094553802b1a86062c001802f815633a40c68c711abd00ae05581b7004a33a4647814f0056000c01a818d1abe0c7418a82290116363c6cb820900620b046c1827b0c960672015c001015600941f88dab154e147c11182751762061c04681891b06008c62b807718f20c2479040258156000427d8c151e7218fc0128153000600d40aa8d43029a05ec16c81b7191e0c7418a8d8f1b2e0b04045802b04f6192c0ce82931b0500ae0008c8f011607e40db83f11b5600ac0178bf1185a075c0628d5f18ae32e404083c309ba038c1948d831b5a0d7421e8db08117023c0458c57018a30b2024cdcb009103b6006827504a5012607680f701de0122080d02503523e2204dc0ab04ea409414c404980020dd4027804915920ec41e8831d00b203345538e1b0b6a026a07bc001097e03bc1e880f902f60334078c0ab1f2a1342077c3e9000103b6000804f20ad03ae055817b01f23e541158b3881d302ac0bd80f91f2a08ac66e40d181a2258a073c0ab122d0386147800081a302ac48b88ff000212fc068894f0b9e038421c8aca81c315ec14288b112ae2e8449240d180020f945d18439087e0b841e880d7014a0412067ca7d01962a840558a2115222eb44cc40cb954224d453e8999015600045108467088e0d8c16140c9826e232a060cf3b000502de47e8c0c816b08c411789768167110457340ab85ce0002050c1890005027e07690e2811b06240c3807310c9022655f89a9088226da03ec489130901c61e18abe80cb0b448a340638002018c1498c7919862ac2026c4ed1301003600085b3001a386c1ba84330b32160c2b685550aa610dc031804d097e08ac6e585a3082e039c465817b00de01947ca8b3719be16b4165866b078e3f4c140895a80cb08ac20b8065144e2afc1ea8b21166e387a032c22b082e17041c6844719be2d1424f87251932035c13f826d00c901be1158ce1033233ea006c00106ea168c21b8433082e16cc03184bf001a232c0bd806f0b36372c2a98321063a0ed405280e703da32844a7406f863a00042d9840306ea10dc02c8321019a0ed4400855700de01d46e485bd14ad01be00083930ab612fc006817b11960dd421b8433082e1704031912b1b96039c63f831b02020a4c42a8cc2801b000421b85c10b7a018c6ee800d009a0ebc0678df6801b00042d9859b0aa60c74006406589da25c2026c00d06ea10cc00e804d000217040318f3902f208440a9815501d6160c2c88dcb00b244247688ae51e0e030c66381f0809b0164000806303d5007625f8000801b000400684bf019e05e2006c80700b200041d885bd100e1704593806318e20982003c16f13fd0006000804d000e00340968b98801b001c006804d091e000411384330a4200741f182ed003e05d477881ab08aa14442da827108fa01641c481e31e124482000c00d182600040068007009a0bbc1db4001801a013400382ef092637dc000814502b60c1c1f38a85076a0dd40528237064501360268065060e02240d8816b023901960858306809b001c006804d00de0bbc032406f816a) (ReplayFast.packedGroup 6 0x79c0318cc7062a0c440a7805d03f10086001801100a6314c6c58d7f00e2361200cc043002e079c0f081fb00c6067c02b8003018a34f406181151392008400c81b10612362c4474043802e079c0f08ef903f60474031819f0422015c00881db03ba01dc844807b00aa031404e8d3d018630a4137801f00420c240218321063a36443ff83a31522068466040438022053c07f85b3157e069c7bb804280ab005c0f081e7023a076c0ee80771df207ec031819f00ae015418e830d020606fc2aa8f8880ab005c0eb81b500fa040c27481e103ce04740ed81dd00ee01ec008806300ae000c02c901d00a901f600b819f03c2079c77c85511f9901ee0be805880ef012c12b814503e20d8c7b9401780f6051403b8321002e01f4130848280fb051437a805880f701dc08584e900ae000c031801100f6015681b91b300a901ee03b831d002e074c02b800d07620ee42a985570ab60e440b1809680ef005c02b8cee802f005c081855100f60c4418c911b02aa01da03dc063002e053c02e830d02d2001419380070002040c2a885b102ca015c0018077033605540bc82cf024606bc23085e301e6069c6c3407782d2001419381030aa2053c2d8851080bb040c2a8814f0b62018c192911b22220554288401782160c540bc815902aa005c2d88145000a0c9c2884017821605e40aa831d06420c5400b86f500ba16f42e081e880bb0c8418a831d0906005a029c1a702fe01f200bc10b02f205540ac80071e7218fc11281b70002014c03b80750396026c061805d03be001400b832717da04245f58d7d1e8a314a02ec07700c616f48bc4053821605e40ac80530b7a018c002832714ad014e07b8553021605e40aa81571e72077c002832700ba2fb40298123021202846c340539f8203dc2a982dd0002001c08581b700221684061845b1a5a014c05284690512253a02bc057222601ec042813903b203dc156915c810b061c6e08ef080f707840f38cca80af444c1a0813903b203dc2d885b500ae072202ac09500aa05bc03d40558b42025402a807b8242034c4d840559da61aac243895c802300440318f3b0006043457d401180c62bec02a8077010a053c08181690b62154400884b7198e00141938612802302140a785b50b620044121807a810b01ec02a821300ee02146ac8d61030e0574011818b021600447c48309011a3ca40ce408580aa061c10a8ef1041101560c4807a802305ec07c80f0800b02840028f5300aa14ac7448da4800b00040318017014202ec0038085069e04d40b8800303e6001405182331b520dac074845b002204fc62e40a39b76369428085050a12028a002c00100c602ec0b8800303e600dc0258dbb1b4a142458b8d471b0e05440028c911a7a316c830813100d21fb20b8c171009608546dd417180c6062209ac00100c6005c05080bb026a05c400181890096084c6c341718992063408d8afb12ba41644da413580c6000409a83c302e2046c57d8285136905c6264800302bf018c0c4804b011a316a09ac27f0a46078c83b819c81d3000465e8cb700960dac78f818508b631cc658813f188606241e18715000502ee6ae8d6306d63d4c119818508b6001c6568d671ab204fc1018011189d0286031801700020ef455f80a1000e118455840a180c601542988189064203fa00bcd5b002e001c0318055064236740c880a0802f000400b84691969005e6ad808515da2ac40678819043602ec1a88449002e0df205dc94f019e2bb423389aa81670ef40f140018002018e089815e800300046d9804b023a08cc03180bb17c602cc0c58f6319d502ee1b58cba8167143c28985b10aa203da031cb6d0236033c073823d1b6a04b40858359024100060008abf01662bea000c223033e3584074823b047a36d411186150006067c6b0835b00c633ac0bf806906420c744568007000205e404281ab02ae35140b8813513ed018e11e8db504461854001810d01ee088c0cf8d6101d208f46da8439047e078c17d80bb00c6088205dc123033a3612031c5c106ee02ec4a281ad06ce018a11fc55308722db41e583c50882111c62c810b129e34f402182e106ee2a445318767111103a621c85b10b7a147428f850101ee03a40f18553088e0bc2111c439047e3f8c1118bb12111088e11e8db5021603a428f818b044603dc2a8850c844716d40c580e9044636040e4423f847a0c546da407b80f626ea11ec23d047e36dc26184c51b3243f4001423f89d2053c2d88dc100ca439a11ec07703ce06246b08191000508ee0328d98846f033c14289aa8027072c009423380963132118cd9f0b8a35fa0dfc123037d05c62da8123207a05c20dfc3f7034e06741288c868367051423e401b803e006c12d81b30a1900ae2b185650055042608481bf132908ae15d896281a3034442740ab828a11f405582a680fb02ac03e4069815601a2026c0ab009901be055806e817702ac05d422981563f2a113c0ab04c5089605582fe813302ac04c410981560b4a000c109000106be05581ae842f102400041c78156071a108c0ab1b2908362018000841302ac7ca41ffa20600020fdc0ab20e107e60558c6483e31d2400041ef815632620f6c0ab18bd07ae0558e5683cf02ac57241e5815640e20f1c0ab164107860558ed083b335e400041d581560cea0e9c0ab171907460558ddc839f))) (q (q (ReplayFast.packedGroup 6 0x32340278391027a01b403980270a6202c47788014804f005c0b6402381c2253c07089f902460e644b5804901de014c011805d01b2036c06e8aed088e009c6ea8cc51ba61cec33182bf08ea00b48568d4a80bb325464b90db088e0efc1e0867b0d8626b2011c00d01c2005c06b8d3d00462cd405283b907660c2c0c1405381c20b841e880d7014a008a024cdcb087201242bc8e530e76198c23a80a500b9011e0e381108047330c17b4017802a16cc2d885b503a22b24011801d000a005c0298145008e01d403b808903c20404049845b023a082c27081be80ef16cc2d885b503a22b24225885900b101d62d985b10b6a07445648023008e01d40e581e70202112c07a916100b101a655c806582de1624142803322ce05bc233866101fa3fbc1af866d025207dc04140098066148c4da813902b6044c0a685b10012125410b4057933202a44d040379de2147c13a81ad00ae41da019c523003600cc08584e90b4226c447f816f006e22b400a810f02f601a415a828d13320e840de40378b423bc401b8076806700cc00d852300ca43bc28e848f1e66066c0b0816511fe05dc52382b280cb01ec276806480f7006c4d8406580ca006c2d08077933201c6497899080cb005400d85231de200de3da80ef001a2b22019c111003700cc00d80e68067056c00d8033036e0a142608523043a02544a0810f18960654220844712ae253c8c090ef06c6340c10780aa8067006c2918033050a255c877848f1146066c32b890b175231d45e140338ac2121c0198037046a08b424e801b0a46242c4518275035a188c778851f00af022485e40378aee1684387866f038900ce14285250aee15140bf81c51a5e1c74339867102521c043458bb5054200dc16383c502961a8c17c401b803600cc0bf80568067006c25180330096006c117838500ca04bc00683b30762029416d87a1095d018e0dc8fd280bb03bc1e8403382fe006c02b805d0036121c11785650a4601c403185770b42093433786730bda1c3c3808743099a00bc2e583c9071a0e1c1dd8033025e31ac00083d080e313b400d4065870e00ba031c27f01c641dc0e3405d803608bc2b285a11faa14640b986670cc2390c37c866d0bce0d0c657838505b6131471c8693082e0e6c547812e8037018c090810b00c6148c28e805d21de066c7f286611d2e2f0c045801b036e05dc7994063850a122c02ec22f0a4a149c291817f00c60a1423381c5023e19bc33881290cc619e43458fd3054205940b3821f236e07bc02e882300ca27fa02ec52300b901963f68bc280c7130409080e321de0d5c0cd81c701161cb463a834a80bb3bac83b8657035a07ec2ac8fc080af08bc1428577049a19bc33191668003031c0004055819a0002029c1470001012e0828000808f02fc00040438412078c2bc844100760f4c1e6403b825e087446a403382a603bc548402582de222a010c0fd20b2421c2c48fef025200cc0234017800203bc006830d23a9005607780170d06013c2d181cd002a044407180cf01ce10640f2805e802b005c0e68015004223944d5894f02d63fbc5764021802e00540778683009e008445688dd0876312c47a4021802e00540778683009e008401289410876312c4b14025802e005401080ef0d06013c20c85a302d6017c7f78dc68043117c07780170d06013c08789a111fe10ec0b58dcb19be00740bd4017802e03442b2816b004200ec10e802502d60a947f78143112900ee0688565022204ac0608fe5084a168472181e50d2500860688017004204440678fe5028a199c37c816d003a046c79e81208043005c068816b0aca0084012c861137600ec4c84021802e0874068816b1fca3fbc333889503ea420c5394017907a237445688a301c603bc00688f508ce2eb421c81b311c9005610e8015039a239200ac0ef0d06013c0f1821d115a251c21d846711e900462d089411572268401788dd0a3213aa003c121111626c455c8bad15ed00060ad8000800b16d42d891130392081c73682288007050c1974001800205a4190800480030014190800100c600140a781030b6a155400a801105e60ef40128003000e0d94018814904661fdc09f8020800f001c031801701e602646b14025802a000400883bd0786057a008c1030aaa053c2da85b100c6005c00880250132010c0c481871762097c6e087b1009612e41188dc5009a3672021c0250006010c0c88d9c80870c440024025820615440a785b1000e018c0124015820615440a785b1000e018c00b8abf03c6359400a80259ab64444032850a802b001c03184c70986000c6e08d66800f005c087400580c6005c008810f000a05a4274810b02f6005400380551272336404c88cb195e1bcc700802502220de40734025843a3d444564015802e05ec087801503c63362003c1450872111c0124005800e014c00b810f0086042c00283271d99010e0298043002e05ec087801100aa24e46768cd9009608cc04c8189191101560f789b118960482029c017021e097c02983091cd20c54677405386e20dbc0e59111002e014c0858ecc80a7000400b801102f6045c44b81a30c160a142308d868087005c0bd8001021e11843058ce50166336200cc00d0765005e0318057002e07840f3819f03f63be4021801900a600847c48555047203dc08181f9021605e2029c043002e) (ReplayFast.packedGroup 6 0x11c4da857700663e4c1ab8972800b000400181650016001407d800712ae04844118a6b152a3f4c7f7908701fa416401084270cd2198c01684630d920242003c003001614848468047000e039c4ae8095050a00cc6b48baf0e7a150c11a86ff209e242c10080af0515001e023800c800b0014003813903fe011c0018165001604840f680fc800f000c0b280051fa6198433680070242003600181651fa61984336800702360d2c1ab8018800f08bc001816500160a142c48fef210e03f482c81c506be07dc10f812500fd001600580e712ae0a14023895d012a00cc5d78235059e242a001c001001a000c008818f206e056c106849d000e002c2d0800f011200c400980e7126a253c4a084e507a611044518005172d004e000800d000600440c7800f0062056c005816f002604bc067802f07a6110467c40138002000c0068011031e12740058065133226ac4d091b101510046276849d00160f3c4ae80650235003e000800d0006056c2b0849d000e002c2d0820d031e40dc009801502de336c679800f000a004401d80ad07a63eb200ac001002600340c7903702b6083424e8007001616840738935129e250427283d31146001405e4013831e002c10c81e703c2116c00980e711fe253c7bc8940802700340c7815b000e002c0b78ca319e633d423189ab1fde033a007ccdb03223342006c00d0272003c6f585b10331003e006813903fe002c4ab89b102423bec233400d800e002c799895713622bc411780330071001e003800d1e660482006c001000e000c006800b0b4204448b384ed0cd6046c0c79037094204b2003c007093a002c14291b10002000c0058285000e12741e7813903fe015c11b400780160a140074003800e000c006c0e720aa002a001c003000e00240ff85510272002c4ae80e712ae00cc0939145128d00260ff8139001615b44ae809500661cfc2654007800e0064003827f1e66000c0ff8555001a074c4098f89034a0024009815300b2047413081b2802700040a9813b00260e3c1b2836f22563c74192401382a6051412b836323490026022817d013e0394004400d8006015402d8ee71e66000c0ff85550272015400691131b82061c3d8801f0b7e45ca006c001021e07fc09c800d0196029c6108c1b031a309a006c025001a089c66a40079e66000c0ff85510272001c0e9801319ee0054690818d1ada079c0f0819f00f208147e64015a22637047e6401382a605140918089039609d402a8013036600fc6bd81c32109004e2de843501a9001e0ff85510272015402d8015000e005c0e58ccd071616f41b1850d0026135c03780b70049005e09181ff0aa2155409c8153028a252c0d98ccd028235ec0c08e790a2500560878cf71ada05bc0f74007821e048c133826504ee02dc05c883c8007000c003800f9e6626c2003c001000623fc81b800b0b42468c35540038002000c07d8007206e002c2d0857b1e66003c1428015126a255c49282df00d500560058467088201a2007c001206e002c2d080e70242005c35540078016253c4d580cf004205bc7998ae08007000400580031522253c4d580cf1112029c0134003801e001c000803500160054001888108ae2182001c00b00063fdc4d040078002003c01590370016168434486630de23ccc00391672361003e00588ff01ce213c5d689408017258c00089bb0016168c2d385a50a7a16a40078aa1141604dc16d82e30886225405281c2801f002c07585a50b4e26ec57b8a0b06f2147c0d6803715f60754297811d03f9002e000800f206e002c4dd8af702de212c7fa400f80022a840ff8139001626ec5628afb15ee0e1c42e400b800226ec0ad80410a42002c0a281ff02ea15440b281bb2232032c16d8fd30cd21b2456288950852003a005c9bb15da03040058023158a1b2c44a400b8082011c024802300162bb484681871376056c5628afb07a605fc01481931fa61984654866d053e0d2a014d08d030e2bec0bf815b0052341c50581e70112073c6018060809300040208aed211a011c0c3815b154226ec56283d31a6e05fc57d40478a4204e41a64041800226ec02088f502d6371c539800113763f4c335803d0195010681b8dc700be23d2016c081050a08bc337873b17fa38e47ce8f51024a07cc1af82d50b960d12013c28518f619843318e010cda1a247ce8f5117fa0a84151803306be07dc099808280470004550401d803a00ba00cc019008d007656288dd010e006e019805080333e644b44017825a145c0904015800200d401780e702221b2c095400d9dde07aa000c00101de015400c40018002005c2a980ef0299000602580150002005c076400986ca095a000c001001203bc22f8dcb00aa0f42004c0ef001a005c0b6801d0002048c004804f07a20ec405282db003606a40d3822b009a0e92004c5a3002e05b400e80010246006c0ce81a9034e04241c6857d0a2e08ac026816f0082128c48286f3016a38040048f3e803703bc0118cc2800300040e080e1011e005c00d814d0aa60c646d3401b8002070419080e08003000400b801d02da2afc01180e1155a267455a8a4b0ac2145c2c0801b14a20e9a011c3210059000609180170046009c077800d009200041dc83b3062e060a024c0ef005a0c3c7a98b34805b03bc0068017029a154c03340278632023c21980171ece)) (q (ReplayFast.packedGroup 4 0xcc0bf8285001900164b180051146000c005811901ce23fc00d895c800b000c002800a801b3e745d7873d0a861a72002c11906ae0012005c95712c6000449a85a1000613a4004895d125e2492004c1130005001e0858002800b258c115895d11fe02544858033046a2eba001c00711fe002c073828500060014006894f03fe002409c8010801b001c4a08001000e23fc00580e7050a24d40018005020e2492003c001000600140058007025e01944cc4007800e000c002800b0b4200344d581ff0272004403889b4801b000c002800b0b42019406781ff005e04e41c3885d0235001e0058003000a16840038065005e0e1c1e98fe70259001e0018005001626848d180a88007000400181650016001c0079037001a004c86e80c903ca3fbc84382db20b2078c1e58042802700040079037000e25440018165001616843498e431fa6039c4a38e1e801f000c0bd851d0002000c0bd81ff0aa2117c003895102ca002c25b82db003a003c01a9107070e004c00a894721ba387a00ac2e30041004e000803501ce0b8c095400f82a605148a8400d800e000c0b2800b046e033c4a7846f1a71001e00088ff00060594088800b115a087484d8973133216848d689911dae00f421388610cd609dc120822d01bd001600181650016001447f81111362) (ReplayFast.packedGroup 2 0x12000c000811b000a001c57880651369000e57d800180020034003800f0002000c274800b1361003e0008af6801b001c090400180020034097800f09da002c4cc400f80460036276800d13761684038400d800a121c276816f00c6128c0bf816f09da08bc1ce81968017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27666 : (runProg 6 (evenMask 217) (s27666,get4 s27666 0) p27666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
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
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [57] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h56 h64 h68 h76 h80 h84 h90 h91 h100 h102 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u66 := (R u100 (R u76 (R u68 Z182 68) 76) 100)
  have u72 := (R u100 (R u76 (R u68 Z185 68) 76) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27666 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4600 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z1148 7),Z5575,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2321,Z7047,Z2321,Z2321⟩,Z3385⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1554,(R (R Z5760 u107 107) u127 127),Z1554,Z1554⟩,⟨(R Z2505 u80 80),(R Z7322 u28 28),(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3608⟩,⟨⟨Z657,(R (R Z5325 u90 90) u91 91),Z657,Z657⟩,⟨Z1791,Z6114,Z1791,Z1791⟩,⟨(R u117 Z2748 117),(R Z7578 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3789⟩,⟨⟨Z943,(R Z5437 u91 91),Z943,Z943⟩,⟨(R u100 Z2061 100),Z6634,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3034 57),(R Z7735 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4272 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4672 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1206 u56 56),(R (R Z5614 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2360 62),Z7105,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3445⟩,⟨⟨(R u65 Z431 65),(R Z5201 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2567,(R (R Z7401 u28 28) u80 80),Z2567,Z2567⟩,Z3644⟩,⟨⟨Z705,(R (R Z5367 u90 90) u102 102),Z705,Z705⟩,⟨(R u100 (R u68 Z1863 68) 100),Z6271,(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R u126 Z2816 126),Z7603,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3863⟩,⟨⟨(R Z1047 u53 53),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2149,Z6889,Z2149,Z2149⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7754 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4937 u90 90) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5710 u102 102),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2407,Z7182,Z2407,Z2407⟩,Z3505⟩,⟨⟨Z519,Z5241,Z519,Z519⟩,⟨(R u1 Z1663 1),(R (R Z5810 u107 107) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z7456 u80 80),Z2613,Z2613⟩,Z3696⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1936,Z6382,Z1936,Z1936⟩,⟨(R u57 Z2945 57),(R Z7646 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3885⟩,⟨⟨Z1086,Z5511,Z1086,Z1086⟩,⟨Z2196,Z6921,Z2196,Z2196⟩,⟨(R u126 Z3209 126),Z7776,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1471 u30 30),(R Z5732 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2459,Z7259,Z2459,Z2459⟩,Z3563⟩,⟨⟨Z621,Z5292,Z621,Z621⟩,⟨(R Z1734 u36 36),(R (R Z5840 u56 56) u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2662,Z7520,Z2662,Z2662⟩,Z3741⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2007 71),(R Z6534 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7693 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4112 u56 56) u120 120)⟩,⟨⟨Z1121,Z5544,Z1121,Z1121⟩,⟨Z2280,(R Z6972 u28 28),Z2280,Z2280⟩,⟨Z3323,Z7828,Z3323,Z3323⟩,(R Z4532 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4624,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z1163 71),(R (R Z5584 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2336,Z7059,Z2336,Z2336⟩,Z3412⟩,⟨⟨(R u1 Z389 1),(R (R Z5039 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1571,Z5766,Z1571,Z1571⟩,⟨(R u57 Z2516 57),Z7337,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3615⟩,⟨⟨(R Z677 u30 30),(R Z5330 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6154,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u117 Z2761 117),(R Z7588 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3825⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5454 u91 91) u102 102),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u57 Z2089 57),Z6674,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3092 u64 64),(R Z7739 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4699 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R Z5629 u56 56) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R u62 Z2367 62),(R Z7128 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3451⟩,⟨⟨(R Z461 u12 12),(R (R Z5211 u91 91) u102 102),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1634,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1634,Z1634⟩,⟨Z2579,(R Z7419 u80 80),Z2579,Z2579⟩,Z3651⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5372 u90 90) u102 102) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1893,(R (R Z6310 u28 28) u80 80),Z1893,Z1893⟩,⟨(R (R Z2848 u53 53) u56 56),Z7614,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3873⟩,⟨⟨Z1054,(R Z5489 u91 91),Z1054,Z1054⟩,⟨Z2161,Z6893,Z2161,Z2161⟩,⟨(R u62 Z3182 62),(R Z7758 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4942 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1358,(R (R Z5716 u102 102) u127 127),Z1358,Z1358⟩,⟨Z2420,Z7220,Z2420,Z2420⟩,Z3519⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z5262 u102 102),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1680,Z5817,Z1680,Z1680⟩,⟨Z2632,(R Z7468 u80 80),Z2632,Z2632⟩,Z3713⟩,⟨⟨(R Z781 u12 12),(R (R (R Z5394 u56 56) u90 90) u120 120),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1950,Z6394,Z1950,Z1950⟩,⟨(R u121 Z2949 121),Z7654,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4064 u91 91)⟩,⟨⟨(R Z1098 u30 30),Z5516,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2204,Z6926,Z2204,Z2204⟩,⟨(R Z3233 u64 64),Z7781,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4436 u107 107)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4976 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1487,(R Z5738 u102 102),Z1487,Z1487⟩,⟨Z2472,Z7277,Z2472,Z2472⟩,Z3569⟩,⟨⟨Z631,(R (R Z5300 u56 56) u120 120),Z631,Z631⟩,⟨(R u100 Z1740 100),(R Z5846 u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2666,(R Z7526 u28 28),Z2666,Z2666⟩,Z3757⟩,⟨⟨(R u20 Z868 20),(R Z5421 u91 91),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u71 Z2016 71),(R Z6550 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7699,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4191 u90 90)⟩,⟨⟨Z1126,(R Z5550 u127 127),Z1126,Z1126⟩,⟨(R u76 Z2284 76),Z6990,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3333,Z7834,Z3333,Z3333⟩,(R Z4555 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4647 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1171 71),(R (R Z5599 u102 102) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2345 u125 125),(R Z7070 u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3422⟩,⟨⟨(R u1 Z402 1),(R Z5050 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1600 u91 91),(R (R Z5771 u56 56) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2541 121),(R Z7359 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3620⟩,⟨⟨Z695,(R (R Z5341 u90 90) u102 102),Z695,Z695⟩,⟨(R u100 (R u68 Z1851 68) 100),(R Z6194 u28 28),(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7592 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3837⟩,⟨⟨(R u20 Z977 20),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u121 Z2117 121),Z6694,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3106,(R Z7745 u28 28),Z3106,Z3106⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1242 57),(R (R Z5640 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2384 126),(R Z7136 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3469⟩,⟨⟨(R u76 Z470 76),(R (R Z5221 u91 91) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1650,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1650,Z1650⟩,⟨Z2585,(R (R Z7444 u28 28) u80 80),Z2585,Z2585⟩,Z3670⟩,⟨⟨(R u7 Z722 7),(R Z5376 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u117 Z1911 117),(R Z6334 u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7620,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3877⟩,⟨⟨(R u117 Z1064 117),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2183,Z6897,Z2183,Z2183⟩,⟨(R u126 Z3201 126),(R Z7762 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4348 u91 91)⟩⟩,⟨⟨⟨Z269,(R Z4950 u90 90),Z269,Z269⟩,⟨(R Z1366 u28 28),(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2431,Z7242,Z2431,Z2431⟩,Z3525⟩,⟨⟨(R u76 Z588 76),Z5271,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1700 65),(R (R Z5825 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2644,Z7492,Z2644,Z2644⟩,Z3725⟩,⟨⟨(R u1 Z823 1),(R Z5401 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1986 7),Z6418,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z7674,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4084⟩,⟨⟨Z1105,(R (R Z5533 u102 102) u107 107),Z1105,Z1105⟩,⟨Z2242,(R Z6934 u80 80),Z2242,Z2242⟩,⟨(R u126 Z3303 126),Z7787,(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z4990 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1498 u125 125),(R (R (R Z5750 u56 56) u102 102) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2482,(R Z7295 u80 80),Z2482,Z2482⟩,Z3575⟩,⟨⟨Z641,(R Z5306 u127 127),Z641,Z641⟩,⟨(R (R Z1763 u66 66) u102 102),(R (R Z5854 u56 56) u120 120),(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨(R u20 Z2681 20),(R Z7530 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3763⟩,⟨⟨(R u20 Z880 20),(R Z5426 u91 91),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u71 Z2022 71),(R Z6562 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),Z7712,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4223⟩,⟨⟨(R u7 Z1132 7),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6996 u28 28),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3372,Z7852,Z3372,Z3372⟩,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4661 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1182,(R (R Z5607 u102 102) u127 127),Z1182,Z1182⟩,⟨(R u62 Z2351 62),(R Z7080 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3428⟩,⟨⟨(R u65 Z422 65),(R Z5195 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5778 u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7377,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3635⟩,⟨⟨(R Z701 u80 80),(R (R Z5351 u90 90) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u100 (R u68 Z1857 68) 100),Z6218,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨(R u62 Z2790 62),(R Z7596 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3859⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R (R Z5470 u56 56) u91 91) u120 120),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z2136,Z6885,Z2136,Z2136⟩,⟨Z3118,(R Z7750 u28 28),Z3118,Z3118⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨Z194,Z4931,Z194,Z194⟩,⟨(R u121 Z1279 121),(R (R Z5650 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,Z7160,Z2401,Z2401⟩,Z3475⟩,⟨⟨Z493,Z5237,Z493,Z493⟩,⟨(R Z1656 u80 80),(R (R (R Z5804 u56 56) u107 107) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2608,(R (R Z7448 u28 28) u80 80),Z2608,Z2608⟩,Z3690⟩,⟨⟨(R u71 Z745 71),(R (R Z5381 u90 90) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1927,Z6359,Z1927,Z1927⟩,⟨(R u57 Z2941 57),Z7630,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3881⟩,⟨⟨Z1077,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1077,Z1077⟩,⟨Z2188,Z6911,Z2188,Z2188⟩,⟨(R u126 Z3205 126),(R Z7766 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4379 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),(R (R Z4955 u91 91) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨Z1461,(R Z5726 u102 102),Z1461,Z1461⟩,⟨(R Z2451 u127 127),(R Z7253 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3533⟩,⟨⟨Z609,(R Z5279 u107 107),Z609,Z609⟩,⟨Z1706,(R (R Z5835 u56 56) u120 120),Z1706,Z1706⟩,⟨Z2656,(R Z7512 u28 28),Z2656,Z2656⟩,Z3733⟩,⟨⟨(R u65 Z847 65),(R Z5406 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1993 7),Z6486,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z7688 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4096⟩,⟨⟨Z1115,(R (R (R Z5539 u56 56) u102 102) u120 120),Z1115,Z1115⟩,⟨Z2254,(R Z6944 u80 80),Z2254,Z2254⟩,⟨Z3319,Z7796,Z3319,Z3319⟩,(R Z4524 u102 102)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R Z5018 u56 56) u120 120),(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨(R u126 Z1541 126),(R Z5755 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2501,(R Z7305 u80 80),Z2501,Z2501⟩,Z3591⟩,⟨⟨Z651,(R (R Z5314 u90 90) u91 91),Z651,Z651⟩,⟨(R Z1787 u36 36),(R (R Z5866 u56 56) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2700 100),Z7561,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3780⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z5432 u91 91) u102 102),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R Z2052 u36 36),Z6602,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3030 57),Z7722,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4255 u90 90) u91 91)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5569 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2316,Z7016,Z2316,Z2316⟩,Z3378,(R Z4587 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1149 7),(R Z5576 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2323,Z7054,Z2323,Z2323⟩,Z3386⟩,⟨⟨(R u7 Z343 7),Z5030,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1557,Z5761,Z1557,Z1557⟩,⟨(R Z2506 u80 80),Z7326,(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3611⟩,⟨⟨Z663,(R (R (R Z5326 u90 90) u91 91) u127 127),Z663,Z663⟩,⟨(R u100 Z1792 100),Z6126,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u117 Z2755 117),Z7579,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3795⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z5438 u91 91),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),Z6638,(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨(R u121 Z3046 121),(R Z7736 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4681 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1210,(R Z5616 u127 127),Z1210,Z1210⟩,⟨(R u62 Z2362 62),Z7112,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3446⟩,⟨⟨Z436,(R (R (R Z5205 u56 56) u90 90) u120 120),Z436,Z436⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5788 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2570,(R Z7402 u80 80),Z2570,Z2570⟩,Z3645⟩,⟨⟨(R u7 Z707 7),(R (R Z5368 u90 90) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 (R u68 Z1864 68) 100),Z6286,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨Z2825,Z7604,Z2825,Z2825⟩,Z3864⟩,⟨⟨(R Z1049 u53 53),(R (R Z5479 u91 91) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2151,Z6890,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7755 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4335 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4938 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5711 u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2409,(R (R Z7192 u28 28) u80 80),Z2409,Z2409⟩,Z3512⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R (R Z5244 u56 56) u120 120),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R u1 Z1666 1),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,(R Z7457 u80 80),Z2619,Z2619⟩,Z3707⟩,⟨⟨Z774,(R (R Z5388 u90 90) u107 107),Z774,Z774⟩,⟨Z1937,Z6386,Z1937,Z1937⟩,⟨(R u57 Z2946 57),(R Z7647 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3886⟩,⟨⟨Z1088,Z5513,Z1088,Z1088⟩,⟨Z2198,(R Z6922 u28 28),Z2198,Z2198⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7778,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩,(R (R Z4412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4965 u91 91) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1472 u30 30),(R (R (R Z5735 u56 56) u102 102) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2461,Z7261,Z2461,Z2461⟩,Z3564⟩,⟨⟨Z625,Z5293,Z625,Z625⟩,⟨(R Z1735 u36 36),Z5841,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2663,(R Z7522 u28 28),Z2663,Z2663⟩,Z3752⟩,⟨⟨Z859,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z859,Z859⟩,⟨(R u71 Z2010 71),(R Z6538 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7694 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4116⟩,⟨⟨Z1123,Z5545,Z1123,Z1123⟩,⟨(R u76 Z2281 76),Z6976,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3324,Z7829,Z3324,Z3324⟩,(R (R (R Z4541 u56 56) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4627,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u71 Z1165 71),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2339,Z7062,Z2339,Z2339⟩,Z3413⟩,⟨⟨(R u1 Z392 1),(R (R Z5044 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1574,(R Z5767 u127 127),Z1574,Z1574⟩,⟨(R u57 Z2521 57),Z7347,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3616⟩,⟨⟨Z683,(R (R (R Z5337 u56 56) u90 90) u120 120),Z683,Z683⟩,⟨(R u100 Z1847 100),Z6162,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7589 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3830⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R (R Z5455 u91 91) u102 102) u107 107),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u57 Z2091 57),Z6678,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7740 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4700 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5635 u56 56) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u62 Z2368 62),(R Z7131 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3452⟩,⟨⟨(R Z462 u12 12),(R Z5216 u91 91),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1637,(R Z5794 u107 107),Z1637,Z1637⟩,⟨Z2581,(R Z7428 u80 80),Z2581,Z2581⟩,Z3661⟩,⟨⟨(R u7 Z716 7),(R (R Z5373 u90 90) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1894 u53 53),(R Z6318 u80 80),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2850 u56 56),Z7615,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3874⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2162,Z6894,Z2162,Z2162⟩,⟨(R u62 Z3191 62),(R Z7759 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4343 u91 91)⟩⟩,⟨⟨⟨Z247,(R Z4945 u90 90),Z247,Z247⟩,⟨(R Z1362 u28 28),(R (R Z5718 u102 102) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2423,Z7221,Z2423,Z2423⟩,Z3521⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R (R (R Z5265 u56 56) u102 102) u120 120),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R u65 Z1689 65),Z5818,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R Z7474 u80 80),Z2635,Z2635⟩,Z3715⟩,⟨⟨(R Z783 u12 12),(R (R Z5396 u90 90) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1977,(R Z6409 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z7661,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4071⟩,⟨⟨(R Z1101 u30 30),(R (R Z5518 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2207,Z6930,Z2207,Z2207⟩,⟨(R Z3234 u64 64),Z7782,(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4443⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4977,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1495 u125 125),(R (R (R Z5740 u56 56) u102 102) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2475 u64 64),Z7288,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3570⟩,⟨⟨Z632,Z5301,Z632,Z632⟩,⟨(R u100 Z1741 100),(R (R Z5850 u56 56) u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2668,(R Z7527 u28 28),Z2668,Z2668⟩,Z3759⟩,⟨⟨(R u20 Z875 20),(R Z5423 u91 91),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u71 Z2018 71),(R Z6554 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7701,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4195 u91 91)⟩,⟨⟨Z1127,(R Z5552 u107 107),Z1127,Z1127⟩,⟨(R u100 Z2285 100),(R Z6992 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3337,Z7837,Z3337,Z3337⟩,(R Z4556 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4648 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1172 71),(R Z5600 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2346 u125 125),(R (R Z7072 u28 28) u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3424⟩,⟨⟨(R u65 Z415 65),(R (R Z5054 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5773 u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u121 Z2542 121),Z7364,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3627⟩,⟨⟨Z696,(R Z5342 u90 90),Z696,Z696⟩,⟨(R u100 (R u68 Z1853 68) 100),Z6202,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7593 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3841⟩,⟨⟨(R u20 Z983 20),(R (R Z5462 u91 91) u102 102),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u121 Z2119 121),Z6702,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3115,(R Z7747 u28 28),Z3115,Z3115⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4732 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1244 57),(R Z5642 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2386 126),Z7139,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3470⟩,⟨⟨Z473,(R (R Z5232 u56 56) u120 120),Z473,Z473⟩,⟨(R Z1653 u80 80),(R Z5800 u107 107),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2586,(R (R Z7445 u28 28) u80 80),Z2586,Z2586⟩,Z3672⟩,⟨⟨(R u7 Z723 7),(R Z5377 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u117 Z1914 117),(R Z6338 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2938 57),Z7622,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3878⟩,⟨⟨(R u117 Z1067 117),(R (R Z5498 u91 91) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2185,Z6898,Z2185,Z2185⟩,⟨(R u126 Z3202 126),(R Z7763 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R (R Z4359 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨Z270,(R (R Z4951 u90 90) u127 127),Z270,Z270⟩,⟨(R u76 Z1439 76),(R (R Z5723 u102 102) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7248 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3528⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z5272,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R u65 Z1701 65),(R Z5827 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2646,Z7495,Z2646,Z2646⟩,Z3727⟩,⟨⟨(R u65 Z840 65),(R (R Z5402 u90 90) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1987 7),Z6434,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),Z7675,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4088 u107 107)⟩,⟨⟨Z1107,(R Z5534 u102 102),Z1107,Z1107⟩,⟨Z2243,(R (R Z6936 u28 28) u80 80),Z2243,Z2243⟩,⟨(R u126 Z3306 126),Z7788,(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4515 u102 102)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5006 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1530 126),(R (R (R (R Z5751 u56 56) u102 102) u120 120) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2485,(R (R Z7297 u28 28) u80 80),Z2485,Z2485⟩,Z3577⟩,⟨⟨Z644,(R (R Z5310 u56 56) u120 120),Z644,Z644⟩,⟨Z1765,(R Z5856 u127 127),Z1765,Z1765⟩,⟨(R (R Z2687 u36 36) u56 56),Z7535,(R (R Z2687 u36 36) u56 56),(R (R Z2687 u36 36) u56 56)⟩,Z3775⟩,⟨⟨Z882,(R (R (R Z5428 u56 56) u91 91) u120 120),Z882,Z882⟩,⟨(R u71 Z2023 71),Z6586,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),Z7718,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4227⟩,⟨⟨(R u7 Z1135 7),(R Z5557 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2295,(R Z6998 u28 28),Z2295,Z2295⟩,Z3373,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4663 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1187 20),(R Z5608 u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u62 Z2354 62),Z7093,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3430⟩,⟨⟨(R u65 Z424 65),(R (R Z5197 u90 90) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5780 u56 56) u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7383,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3637⟩,⟨⟨(R Z702 u80 80),(R (R Z5363 u90 90) u102 102),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u100 (R u68 Z1859 68) 100),Z6222,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R u62 Z2792 62),Z7598,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3860⟩,⟨⟨Z1023,(R (R Z5472 u91 91) u127 127),Z1023,Z1023⟩,⟨Z2141,(R Z6886 u80 80),Z2141,Z2141⟩,⟨Z3120,(R Z7751 u28 28),Z3120,Z3120⟩,(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4932,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2402,Z7161,Z2402,Z2402⟩,Z3500⟩,⟨⟨(R Z514 u12 12),(R Z5238 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1657 u80 80),(R Z5805 u107 107),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2610,(R (R Z7449 u28 28) u80 80),Z2610,Z2610⟩,Z3691⟩,⟨⟨(R u71 Z746 71),(R (R Z5382 u90 90) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1928,(R Z6362 u28 28),Z1928,Z1928⟩,⟨(R u57 Z2942 57),Z7631,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3882⟩,⟨⟨Z1079,(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),Z1079,Z1079⟩,⟨Z2191,Z6918,Z2191,Z2191⟩,⟨(R u126 Z3206 126),(R Z7767 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4383⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),(R Z4956 u91 91),(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z296 u66 66) u72 72) u102 102)⟩,⟨Z1464,(R (R (R Z5729 u56 56) u102 102) u120 120),Z1464,Z1464⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7254 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3545⟩,⟨⟨Z615,(R Z5280 u107 107),Z615,Z615⟩,⟨Z1712,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1712,Z1712⟩,⟨Z2658,Z7513,Z2658,Z2658⟩,Z3735⟩,⟨⟨(R u65 Z849 65),(R (R Z5407 u90 90) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1995 7),(R Z6494 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z7690 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4099⟩,⟨⟨Z1116,(R Z5540 u102 102),Z1116,Z1116⟩,⟨(R (R Z2264 u12 12) u36 36),Z6957,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3320,Z7806,Z3320,Z3320⟩,(R Z4527 u102 102)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5022 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1542 126),(R Z5756 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2502 u80 80),Z7308,(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3593⟩,⟨⟨Z652,(R (R (R Z5316 u90 90) u91 91) u102 102),Z652,Z652⟩,⟨(R Z1788 u36 36),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2706 100),Z7564,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3782⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R Z5433 u91 91),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6610,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u57 Z3031 57),Z7727,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4259 u90 90)⟩,⟨⟨(R u7 Z1143 7),Z5570,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2318,Z7022,Z2318,Z2318⟩,Z3380,(R Z4588 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4619 u107 107) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1158 71),(R (R Z5578 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2332,Z7056,Z2332,Z2332⟩,Z3388⟩,⟨⟨(R u7 Z344 7),(R (R Z5033 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1560,Z5762,Z1560,Z1560⟩,⟨Z2507,Z7332,Z2507,Z2507⟩,Z3613⟩,⟨⟨(R Z675 u30 30),(R Z5327 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u100 Z1794 100),(R Z6130 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u117 Z2757 117),Z7582,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3823⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5440 u56 56) u91 91) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2083,Z6642,Z2083,Z2083⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7737 u28 28),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z4683 u56 56) u120 120),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5618 u107 107),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u62 Z2364 62),Z7122,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3447⟩,⟨⟨Z440,(R Z5206 u90 90),Z440,Z440⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5790 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2572,(R (R Z7413 u28 28) u80 80),Z2572,Z2572⟩,Z3647⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1865 100),(R Z6294 u80 80),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2842,Z7606,Z2842,Z2842⟩,Z3866⟩,⟨⟨Z1051,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1051,Z1051⟩,⟨Z2157,(R Z6891 u28 28),Z2157,Z2157⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7756 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4336 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4939 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5714 u56 56) u102 102) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2412,(R Z7196 u80 80),Z2412,Z2412⟩,Z3515⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R (R Z5259 u102 102) u107 107),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R Z7458 u80 80),Z2620,Z2620⟩,Z3708⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5389 u90 90) u107 107) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1948,Z6389,Z1948,Z1948⟩,⟨(R u57 Z2947 57),(R Z7648 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4060 u90 90)⟩,⟨⟨Z1095,Z5514,Z1095,Z1095⟩,⟨Z2200,Z6923,Z2200,Z2200⟩,⟨Z3231,Z7779,Z3231,Z3231⟩,(R Z4427 u102 102)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4966,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1475,(R Z5736 u102 102),Z1475,Z1475⟩,⟨Z2463,Z7262,Z2463,Z2463⟩,Z3566⟩,⟨⟨Z628,(R (R Z5295 u56 56) u120 120),Z628,Z628⟩,⟨(R Z1736 u36 36),(R Z5842 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2664,(R Z7524 u28 28),Z2664,Z2664⟩,Z3754⟩,⟨⟨Z864,(R (R Z5417 u90 90) u127 127),Z864,Z864⟩,⟨(R u71 Z2012 71),(R Z6542 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7695 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4119 u127 127)⟩,⟨⟨Z1124,(R (R Z5548 u56 56) u120 120),Z1124,Z1124⟩,⟨(R u100 Z2282 100),Z6980,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3326,Z7830,Z3326,Z3326⟩,(R (R (R Z4543 u56 56) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4639 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1167 71),(R Z5586 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2342 u125 125),Z7066,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3415⟩,⟨⟨(R u1 Z396 1),(R Z5046 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1581,Z5768,Z1581,Z1581⟩,⟨(R u121 Z2535 121),(R Z7356 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3617⟩,⟨⟨Z686,(R Z5338 u90 90),Z686,Z686⟩,⟨(R u100 (R u68 Z1848 68) 100),(R Z6174 u80 80),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7590 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3833⟩,⟨⟨(R u20 Z971 20),(R (R Z5456 u91 91) u102 102),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u57 Z2095 57),Z6682,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7742 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4723 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1235,(R Z5637 u127 127),Z1235,Z1235⟩,⟨(R u126 Z2377 126),(R Z7132 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3456⟩,⟨⟨(R Z464 u12 12),(R (R (R Z5219 u56 56) u91 91) u120 120),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1641,(R Z5796 u107 107),Z1641,Z1641⟩,⟨Z2582,(R (R Z7434 u28 28) u80 80),Z2582,Z2582⟩,Z3663⟩,⟨⟨(R u7 Z719 7),(R Z5374 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1897 u53 53),(R Z6322 u80 80),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2863 117),Z7618,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3875⟩,⟨⟨(R u117 Z1058 117),(R (R Z5493 u91 91) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2164,Z6895,Z2164,Z2164⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7760 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨Z267,(R Z4946 u90 90),Z267,Z267⟩,⟨(R Z1363 u28 28),(R (R Z5719 u102 102) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2426,Z7232,Z2426,Z2426⟩,Z3522⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R (R Z5267 u102 102) u127 127),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R u65 Z1692 65),(R (R Z5820 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2637,(R Z7477 u80 80),Z2637,Z2637⟩,Z3716⟩,⟨⟨Z811,(R Z5397 u90 90),Z811,Z811⟩,⟨(R u7 Z1981 7),(R Z6410 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z7667,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4079 u102 102)⟩,⟨⟨(R Z1102 u30 30),Z5519,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2210,Z6931,Z2210,Z2210⟩,⟨(R Z3235 u64 64),Z7783,(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4444⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z4978 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1496 u125 125),(R (R Z5742 u102 102) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2477 u64 64),Z7289,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3572⟩,⟨⟨Z635,(R Z5302 u127 127),Z635,Z635⟩,⟨Z1746,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1746,Z1746⟩,⟨(R u20 Z2670 20),(R Z7528 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3760⟩,⟨⟨(R u20 Z877 20),(R Z5424 u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u71 Z2019 71),(R Z6555 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,Z7703,Z3018,Z3018⟩,(R Z4211 u102 102)⟩,⟨⟨Z1128,(R Z5553 u107 107),Z1128,Z1128⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6993 u28 28),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3339,Z7838,Z3339,Z3339⟩,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1174 71),(R Z5601 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2347 u125 125),(R Z7073 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3425⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5776 u56 56) u120 120),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7366,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3632⟩,⟨⟨(R Z699 u80 80),(R Z5346 u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u100 (R u68 Z1854 68) 100),Z6206,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨Z2772,(R Z7594 u28 28),Z2772,Z2772⟩,Z3854⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R (R Z5463 u91 91) u102 102) u127 127),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u121 Z2126 121),Z6710,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3116,(R Z7748 u28 28),Z3116,Z3116⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4921 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5644 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2390 126),Z7146,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3471⟩,⟨⟨(R u76 Z479 76),Z5233,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1654,(R (R Z5801 u107 107) u127 127),Z1654,Z1654⟩,⟨Z2602,(R (R Z7446 u28 28) u80 80),Z2602,Z2602⟩,Z3675⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1919 u102 102),(R Z6342 u80 80),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2939 57),Z7627,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3879⟩,⟨⟨Z1070,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1070,Z1070⟩,⟨Z2186,Z6899,Z2186,Z2186⟩,⟨(R u126 Z3203 126),(R Z7764 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R (R Z4360 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨Z271,(R Z4952 u91 91),Z271,Z271⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5724 u102 102) u107 107) u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2449 u107 107),(R Z7251 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3530⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5274 u56 56) u120 120),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u65 Z1703 65),(R (R Z5829 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,Z7499,Z2649,Z2649⟩,Z3729⟩,⟨⟨(R u65 Z843 65),(R Z5403 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),Z6438,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z7676,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4092⟩,⟨⟨Z1108,(R Z5535 u102 102),Z1108,Z1108⟩,⟨Z2245,(R Z6937 u80 80),Z2245,Z2245⟩,⟨(R (R Z3315 u120 120) u127 127),Z7791,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R Z4516 u102 102)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R (R Z5009 u56 56) u102 102) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1535 126),(R (R Z5752 u102 102) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2486,(R Z7298 u80 80),Z2486,Z2486⟩,Z3579⟩,⟨⟨Z646,(R (R (R Z5311 u56 56) u120 120) u127 127),Z646,Z646⟩,⟨Z1776,(R (R Z5860 u56 56) u120 120),Z1776,Z1776⟩,⟨Z2694,Z7536,Z2694,Z2694⟩,Z3776⟩,⟨⟨Z897,(R Z5429 u91 91),Z897,Z897⟩,⟨Z2030,Z6590,Z2030,Z2030⟩,⟨(R u57 Z3022 57),Z7719,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5563 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2310,Z7003,Z2310,Z2310⟩,Z3375,(R (R Z4579 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4664 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1193 20),Z5609,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u62 Z2356 62),(R Z7097 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3441⟩,⟨⟨(R u65 Z428 65),(R Z5198 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,(R Z5782 u127 127),Z1606,Z1606⟩,⟨Z2560,Z7384,Z2560,Z2560⟩,Z3641⟩,⟨⟨Z703,(R (R (R Z5364 u90 90) u102 102) u107 107),Z703,Z703⟩,⟨(R u100 (R u68 Z1860 68) 100),Z6226,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7599,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3861⟩,⟨⟨Z1044,(R (R Z5474 u91 91) u107 107),Z1044,Z1044⟩,⟨Z2145,Z6887,Z2145,Z2145⟩,⟨Z3121,(R Z7752 u28 28),Z3121,Z3121⟩,(R (R Z4327 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4934 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5652 u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2403,Z7162,Z2403,Z2403⟩,Z3501⟩,⟨⟨(R Z515 u12 12),Z5239,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1658 u80 80),(R (R Z5806 u107 107) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2611,(R (R Z7450 u28 28) u80 80),Z2611,Z2611⟩,Z3692⟩,⟨⟨(R u71 Z748 71),(R (R Z5383 u90 90) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1930,(R Z6363 u28 28),Z1930,Z1930⟩,⟨(R u57 Z2943 57),Z7637,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3883⟩,⟨⟨Z1082,(R (R Z5508 u91 91) u127 127),Z1082,Z1082⟩,⟨Z2194,Z6919,Z2194,Z2194⟩,⟨(R u126 Z3207 126),(R Z7768 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4958 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1469 u30 30),(R Z5730 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7256 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3546⟩,⟨⟨Z618,(R (R (R Z5282 u56 56) u107 107) u120 120),Z618,Z618⟩,⟨Z1717,(R Z5837 u127 127),Z1717,Z1717⟩,⟨Z2660,Z7518,Z2660,Z2660⟩,Z3737⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1996 7),Z6502,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7691 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4100⟩,⟨⟨Z1118,(R (R Z5541 u102 102) u127 127),Z1118,Z1118⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6961 u28 28),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3321,Z7819,Z3321,Z3321⟩,(R Z4528 u102 102)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5023 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1546 126),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2503 u80 80),Z7309,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3595⟩,⟨⟨Z653,(R (R Z5321 u90 90) u91 91),Z653,Z653⟩,⟨(R Z1789 u36 36),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7568 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3783⟩,⟨⟨(R u20 Z919 20),(R (R Z5434 u91 91) u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6614,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u57 Z3032 57),(R Z7733 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u7 Z1145 7),(R Z5571 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2319,Z7024,Z2319,Z2319⟩,Z3382,(R Z4592 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4620 u107 107) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1161 71),(R Z5580 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2334,(R Z7058 u28 28),Z2334,Z2334⟩,Z3390⟩,⟨⟨Z387,Z5036,Z387,Z387⟩,⟨Z1566,(R (R Z5765 u56 56) u120 120),Z1566,Z1566⟩,⟨(R u57 Z2509 57),(R Z7333 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3614⟩,⟨⟨(R Z676 u30 30),(R (R Z5329 u90 90) u102 102),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u100 Z1797 100),Z6142,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u117 Z2758 117),Z7584,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3824⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5441 u91 91),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u57 Z2086 57),Z6646,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,(R Z7738 u28 28),Z3071,Z3071⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4684 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u62 Z2365 62),Z7126,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3449⟩,⟨⟨Z459,(R (R Z5207 u90 90) u127 127),Z459,Z459⟩,⟨Z1633,(R Z5791 u107 107),Z1633,Z1633⟩,⟨Z2576,(R Z7417 u80 80),Z2576,Z2576⟩,Z3649⟩,⟨⟨(R u7 Z713 7),(R (R Z5371 u90 90) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1871,(R Z6302 u80 80),Z1871,Z1871⟩,⟨Z2843,Z7612,Z2843,Z2843⟩,Z3868⟩,⟨⟨(R u117 Z1053 117),(R Z5488 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2159,Z6892,Z2159,Z2159⟩,⟨(R u62 Z3181 62),(R Z7757 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4339 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4941 u90 90) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5715 u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2413,(R Z7217 u28 28),Z2413,Z2413⟩,Z3517⟩,⟨⟨(R u76 Z575 76),(R Z5261 u102 102),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u1 Z1674 1),(R (R Z5816 u107 107) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2623,(R Z7462 u80 80),Z2623,Z2623⟩,Z3710⟩,⟨⟨(R Z780 u12 12),(R Z5390 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1949,Z6390,Z1949,Z1949⟩,⟨(R u57 Z2948 57),(R Z7649 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4063 u91 91)⟩,⟨⟨(R Z1097 u30 30),Z5515,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2202,Z6925,Z2202,Z2202⟩,⟨(R Z3232 u64 64),Z7780,(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4431⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4973,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1476,(R (R Z5737 u102 102) u127 127),Z1476,Z1476⟩,⟨Z2469,Z7276,Z2469,Z2469⟩,Z3568⟩,⟨⟨Z629,(R Z5297 u127 127),Z629,Z629⟩,⟨(R Z1738 u36 36),(R (R Z5844 u56 56) u120 120),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2665,(R Z7525 u28 28),Z2665,Z2665⟩,Z3756⟩,⟨⟨(R u20 Z866 20),(R (R Z5420 u91 91) u102 102),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u71 Z2013 71),(R Z6546 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7696 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4120 u127 127)⟩,⟨⟨Z1125,Z5549,Z1125,Z1125⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6986,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3327,Z7831,Z3327,Z3327⟩,(R Z4553 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4640 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1169 71),(R Z5598 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2344 u125 125),(R Z7068 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3417⟩,⟨⟨(R u1 Z398 1),(R (R Z5048 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1582,Z5769,Z1582,Z1582⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7357 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3619⟩,⟨⟨Z687,(R (R Z5339 u90 90) u127 127),Z687,Z687⟩,⟨(R u100 Z1850 100),Z6178,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7591 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3835⟩,⟨⟨(R u20 Z974 20),(R (R Z5458 u91 91) u102 102),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u121 Z2115 121),Z6690,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7743 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4724 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1239 57),Z5638,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2380 126),(R Z7134 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3458⟩,⟨⟨(R u76 Z467 76),(R Z5220 u91 91),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1643,(R Z5797 u107 107),Z1643,Z1643⟩,⟨Z2584,(R Z7438 u80 80),Z2584,Z2584⟩,Z3665⟩,⟨⟨(R u7 Z720 7),(R Z5375 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u117 Z1909 117),(R Z6330 u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2864 117),Z7619,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3876⟩,⟨⟨(R u117 Z1062 117),(R Z5494 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2167,Z6896,Z2167,Z2167⟩,⟨(R u126 Z3200 126),(R Z7761 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4347 u91 91)⟩⟩,⟨⟨⟨Z268,(R (R (R Z4949 u56 56) u90 90) u120 120),Z268,Z268⟩,⟨(R Z1364 u28 28),(R (R Z5720 u102 102) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2429,(R Z7238 u28 28),Z2429,Z2429⟩,Z3524⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z5269,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R u65 Z1698 65),Z5821,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,(R Z7491 u28 28),Z2643,Z2643⟩,Z3722⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1984 7),(R Z6411 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),Z7673,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4080 u102 102)⟩,⟨⟨Z1103,(R Z5532 u102 102),Z1103,Z1103⟩,⟨Z2212,(R Z6932 u80 80),Z2212,Z2212⟩,⟨(R u126 Z3302 126),Z7785,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z4988 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1497 u125 125),(R (R (R Z5744 u56 56) u102 102) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2481,(R Z7293 u80 80),Z2481,Z2481⟩,Z3574⟩,⟨⟨Z637,(R (R Z5304 u56 56) u120 120),Z637,Z637⟩,⟨(R u100 Z1752 100),(R Z5852 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u20 Z2675 20),(R Z7529 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3762⟩,⟨⟨(R u20 Z879 20),(R Z5425 u91 91),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u71 Z2021 71),(R Z6558 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3019 57),Z7706,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4215⟩,⟨⟨Z1129,(R Z5554 u107 107),Z1129,Z1129⟩,⟨(R u76 Z2287 76),(R Z6995 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3341,Z7839,Z3341,Z3341⟩,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4652,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1175 71),(R (R (R Z5605 u56 56) u102 102) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2348,(R Z7076 u80 80),Z2348,Z2348⟩,Z3427⟩,⟨⟨(R u65 Z421 65),(R (R Z5193 u90 90) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1603 u127 127),Z5777,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2548 121),Z7367,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3633⟩,⟨⟨(R Z700 u80 80),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u100 Z1856 100),Z6214,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u62 Z2789 62),(R Z7595 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3858⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R Z5467 u91 91),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R u121 Z2128 121),Z6884,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3117,(R Z7749 u28 28),Z3117,Z3117⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4922 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1251 57),(R Z5646 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2393 126),Z7158,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3472⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R Z5236 u102 102),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R Z1655 u80 80),(R Z5802 u107 107),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2607,(R (R Z7447 u28 28) u80 80),Z2607,Z2607⟩,Z3689⟩,⟨⟨(R u71 Z742 71),(R Z5380 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1925,Z6357,Z1925,Z1925⟩,⟨(R u57 Z2940 57),Z7628,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3880⟩,⟨⟨Z1076,(R (R Z5502 u91 91) u127 127),Z1076,Z1076⟩,⟨Z2187,Z6900,Z2187,Z2187⟩,⟨(R u126 Z3204 126),(R Z7765 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4371⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R Z4953 u91 91),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1447,(R Z5725 u102 102),Z1447,Z1447⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7252 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3531⟩,⟨⟨Z599,(R Z5276 u127 127),Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z5831 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z7510,Z2651,Z2651⟩,Z3732⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1992 7),Z6442,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z7677,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4095⟩,⟨⟨Z1114,(R Z5536 u102 102),Z1114,Z1114⟩,⟨Z2248,(R Z6940 u80 80),Z2248,Z2248⟩,⟨Z3318,Z7792,Z3318,Z3318⟩,(R Z4523 u102 102)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5015,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1536 126),(R Z5754 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2488,(R Z7301 u80 80),Z2488,Z2488⟩,Z3589⟩,⟨⟨Z647,(R Z5312 u127 127),Z647,Z647⟩,⟨Z1777,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1777,Z1777⟩,⟨(R u100 Z2695 100),Z7537,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3778⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R Z5430 u91 91) u127 127),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z2032,Z6594,Z2032,Z2032⟩,⟨(R u57 Z3029 57),Z7720,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R u7 Z1139 7),Z5566,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2313,Z7010,Z2313,Z2313⟩,Z3376,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4671 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1199 20),Z5610,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u62 Z2358 62),Z7101,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3443⟩,⟨⟨(R u65 Z430 65),(R (R Z5199 u90 90) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1614,(R (R Z5786 u56 56) u120 120),Z1614,Z1614⟩,⟨Z2566,Z7386,Z2566,Z2566⟩,Z3642⟩,⟨⟨(R Z704 u80 80),(R (R Z5366 u90 90) u102 102),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u100 (R u68 Z1862 68) 100),Z6269,(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7601,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3862⟩,⟨⟨(R Z1046 u53 53),(R (R Z5475 u91 91) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2147,Z6888,Z2147,Z2147⟩,⟨Z3123,(R Z7753 u28 28),Z3123,Z3123⟩,(R Z4331 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4936 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5709 u102 102),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2404,(R Z7178 u28 28),Z2404,Z2404⟩,Z3503⟩,⟨⟨(R Z518 u12 12),Z5240,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1659,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1659,Z1659⟩,⟨Z2612,(R Z7455 u80 80),Z2612,Z2612⟩,Z3694⟩,⟨⟨(R u71 Z749 71),(R (R Z5384 u90 90) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1931,Z6374,Z1931,Z1931⟩,⟨(R u57 Z2944 57),Z7641,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3884⟩,⟨⟨Z1083,(R Z5510 u102 102),Z1083,Z1083⟩,⟨Z2195,Z6920,Z2195,Z2195⟩,⟨(R u126 Z3208 126),Z7770,(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4399⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4960 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1470 u30 30),(R (R Z5731 u102 102) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2454,Z7258,Z2454,Z2454⟩,Z3550⟩,⟨⟨Z620,(R (R Z5289 u56 56) u120 120),Z620,Z620⟩,⟨Z1729,Z5838,Z1729,Z1729⟩,⟨Z2661,Z7519,Z2661,Z2661⟩,Z3739⟩,⟨⟨(R u65 Z853 65),(R (R Z5411 u90 90) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),Z6518,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7692 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨Z1119,(R Z5542 u107 107),Z1119,Z1119⟩,⟨(R u100 Z2279 100),Z6965,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3322,Z7821,Z3322,Z3322⟩,(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5024 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1553,(R Z5759 u107 107),Z1553,Z1553⟩,⟨(R Z2504 u80 80),Z7314,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3596⟩,⟨⟨Z654,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z654,Z654⟩,⟨(R Z1790 u36 36),Z6030,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u117 Z2746 117),Z7572,(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3787⟩,⟨⟨(R u20 Z926 20),(R Z5436 u91 91),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z2056 u36 36) u56 56),Z6622,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u57 Z3033 57),(R Z7734 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4271 u90 90) u102 102)⟩,⟨⟨(R u7 Z1146 7),(R (R Z5574 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2320,Z7025,Z2320,Z2320⟩,Z3384,(R Z4596 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27666 ok27666)
