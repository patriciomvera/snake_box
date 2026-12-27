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
private def s26404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008926169741606923) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 900822185693216826) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 1130531062570352702) (lf 6375989319) (lf 6375989319)) (node (lf 9445854497302812360888) (lf 1071984267011932264) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 112710479093893) (lf 139651667968024) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 1035937872303784008) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 7453250294686092181516) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 10470203524) (lf 1035940074951065628) (lf 10470203524) (lf 10470203524)) (node (lf 12953575611) (lf 9150593986731289870426) (lf 12953575611) (lf 12953575611)) (node (lf 15369789603) (lf 8560036930209727168534) (lf 15369789603) (lf 15369789603)) (lf 3195211)) (node (node (lf 4228112411) (lf 119858310889558) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 1130507970409906202) (lf 1630279) (lf 1630279)) (node (lf 139654017630414) (lf 828759099465662500) (lf 139654017630414) (lf 139654017630414)) (lf 196615))) (node (node (node (lf 1335435) (lf 864776894657298456) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 8265123232001670463546) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510223433) (lf 1103509466014089296) (lf 6510223433) (lf 6510223433)) (node (lf 1153058959936684220) (lf 8781695128555888640080) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1433739) (lf 125359358738456) (lf 1433739) (lf 1433739)) (node (lf 12819308711) (lf 15302492244) (lf 12819308711) (lf 12819308711)) (node (lf 69825498701911) (lf 6125039689778361270292) (lf 69825498701911) (lf 69825498701911)) (lf 3490077)) (node (node (lf 85231410240267290920763402) (lf 8486484144393913319452) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 139653010145376) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273252903) (lf 972891878788300822) (lf 57731273252903) (lf 57731273252903)) (lf 3359067)) (node (node (lf 53328528793625) (lf 17047060606) (lf 53328528793625) (lf 53328528793625)) (node (lf 57729796874311) (lf 1130525562998865952) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657385142991847472) (lf 936849888703545382) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 102266124582923))) (node (node (node (lf 10000375941) (lf 123156845821976) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580074636) (lf 109964048269376) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5839167571) (lf 6272559594774731063308) (lf 5839167571) (lf 5839167571)) (lf 17249067201)) (node (node (lf 14026940557) (lf 94568469659676) (lf 14026940557) (lf 14026940557)) (node (lf 16711688377) (lf 126459139686502) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708908190) (lf 7674638249566820237332) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309867)) (node (node (lf 8043618172539877081226) (lf 11543412788) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7121298999747529801888) (lf 1130525561656688652) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 135805726941351) (lf 7674611231267590848538) (lf 135805726941351) (lf 135805726941351)) (lf 3457383)) (node (node (lf 123705863938193) (lf 126457528238132) (lf 123705863938193) (lf 123705863938193)) (node (lf 15638143177) (lf 1130534359494672422) (lf 15638143177) (lf 15638143177)) (node (lf 2056419) (lf 1044936280431722544) (lf 2056419) (lf 2056419)) (lf 139646432870411))) (node (node (node (lf 106507) (lf 981890277923356696) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 9371927879724791709760) (lf 11745452199) (lf 11745452199)) (node (lf 136354476007624) (lf 8559964867118130970636) (lf 136354476007624) (lf 136354476007624)) (lf 3178765)) (node (node (lf 12013723795) (lf 7379535384781250838556) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 139653278580820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025113761) (lf 8560226080294565445652) (lf 123710025113761) (lf 123710025113761)) (lf 3375425)) (node (node (lf 103914386186381) (lf 125357211877440) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161633475) (lf 1130534358286712852) (lf 14161633475) (lf 14161633475)) (node (lf 128108608659657) (lf 8781442900588476366880) (lf 128108608659657) (lf 128108608659657)) (lf 3187075)) (node (node (lf 12013838499) (lf 14630469684) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 1130525564072607792) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 1071964475802632260) (lf 16712130791) (lf 16712130791)) (lf 1144019866924613639)))) (node (node (node (node (lf 155659) (lf 1144034160575987723) (lf 155659) (lf 155659)) (node (lf 15503581351) (lf 981896881435787322) (lf 15503581351) (lf 15503581351)) (node (lf 14027448519) (lf 1130517868967493702) (lf 14027448519) (lf 14027448519)) (node (lf 2089211) (lf 972886384317087812) (lf 2089211) (lf 2089211))) (node (node (lf 7526974222789667537028) (lf 126450682986520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1532083) (lf 13422477384) (lf 1532083) (lf 1532083)) (node (lf 9224371956933029675162) (lf 8781541968785162420236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424537)) (node (node (lf 84023517438318590189256710) (lf 125354795237404) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 17114341567) (lf 1117018066544164954) (lf 17114341567) (lf 17114341567)) (node (lf 128108474425541) (lf 972874286601994262) (lf 128108474425541) (lf 128108474425541)) (lf 3178833)) (node (node (lf 6375858207) (lf 125358956707930) (lf 6375858207) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 138003206062106) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144045712428351662) (lf 1044936279626416164) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 94568469200907))) (node (node (node (lf 1597603) (lf 85767678558232) (lf 1597603) (lf 1597603)) (node (lf 837765199746654346) (lf 9150566947541339553850) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123709085573325) (lf 134705745428584) (lf 123709085573325) (lf 123709085573325)) (lf 1720444884563640382)) (node (node (lf 1695919) (lf 126459138850840) (lf 1695919) (lf 1695919)) (node (lf 16577405079) (lf 139651667968084) (lf 16577405079) (lf 16577405079)) (node (lf 69825364418639) (lf 7305631310497920057364) (lf 69825364418639) (lf 69825364418639)) (lf 3244321)) (node (node (lf 102815008792731) (lf 1026943870812553244) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926222913568) (lf 16644866168) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563847118798886) (lf 6272613645666841002010) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162463)) (node (node (lf 53328528777233) (lf 12482723892) (lf 53328528777233) (lf 53328528777233)) (node (lf 119311039013063) (lf 1130514568150859812) (lf 119311039013063) (lf 119311039013063)) (node (lf 811059) (lf 1071957877524906022) (lf 811059) (lf 811059)) (lf 123156845821963))) (node (node (node (lf 13221666949) (lf 136350985551896) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 125358017347648) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 7231790286609372577804) (lf 14698569923) (lf 14698569923)) (lf 1157564758855778496)) (node (node (lf 11879587985) (lf 1035922482765021212) (lf 11879587985) (lf 11879587985)) (node (lf 1414164371814629418) (lf 16644669560) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1144036915530023070) (lf 882806691967041556) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3506485)) (node (node (lf 15944730714125) (lf 126455380754484) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933327044768) (lf 1130496974890811412) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8781695141208057757862) (lf 1044936278955327514) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3482023)) (node (node (lf 1008894837821505680) (lf 119852807913524) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1486230763019452426) (lf 1130512369530224682) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1859763) (lf 8560181059691454447664) (lf 1859763) (lf 1859763)) (lf 102260353220619))) (node (node (node (lf 1155211) (lf 12885426200) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 9371954901322555981888) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007624) (lf 7231817308207136849932) (lf 136354476007624) (lf 136354476007624)) (lf 3293453)) (node (node (lf 7748434236364146507923) (lf 864776895999770652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 1008926169741606998) (lf 12953559213) (lf 12953559213)) (node (lf 123709622460577) (lf 1071975468502990868) (lf 123709622460577) (lf 123709622460577)) (lf 3522881)) (node (node (lf 6936696433977169445004) (lf 109962706190408) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 46734143692805) (lf 1130512368188047382) (lf 46734143692805) (lf 46734143692805)) (node (lf 136355080093924) (lf 1044936279357980704) (lf 136355080093924) (lf 136355080093924)) (lf 3383707)) (node (node (lf 15235080355) (lf 126459138850868) (lf 15235080355) (lf 15235080355)) (node (lf 936861435992506508) (lf 134704134553680) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023655) (lf 1071965575314260038) (lf 2023655) (lf 2023655)) (lf 1671179)))) (node (node (node (node (lf 548883) (lf 1144037459110920203) (lf 548883) (lf 548883)) (node (lf 7046832167) (lf 102260353433658) (lf 7046832167) (lf 7046832167)) (node (lf 14966972619) (lf 1130531063107223622) (lf 14966972619) (lf 14966972619)) (node (lf 2056413) (lf 972891882009526342) (lf 2056413) (lf 2056413))) (node (node (lf 385031) (lf 123151745466392) (lf 385031) (lf 385031)) (node (lf 12550824083) (lf 8486511190180933402696) (lf 12550824083) (lf 12550824083)) (node (lf 14832853197) (lf 7674521155976508391444) (lf 14832853197) (lf 14832853197)) (lf 3195163)) (node (node (lf 10604437650) (lf 1144000075715477532) (lf 10604437650) (lf 10604437650)) (node (lf 12819325087) (lf 136354072559706) (lf 12819325087) (lf 12819325087)) (node (lf 1099005867797004484) (lf 936849887629803542) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3375445)) (node (node (lf 14966595743) (lf 1035951071141085280) (lf 14966595743) (lf 14966595743)) (node (lf 113263121064130) (lf 1130494776672829472) (lf 113263121064130) (lf 113263121064130)) (node (lf 909361) (lf 828755801064947750) (lf 909361) (lf 909361)) (lf 112160655245323))) (node (node (node (lf 2483134469) (lf 1035913683047514136) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 15302344762) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 1130534363252768862) (lf 123709085556881) (lf 123709085556881)) (lf 141304358953151)) (node (node (lf 3288473613) (lf 1144040757645852696) (lf 3288473613) (lf 3288473613)) (node (lf 12819161239) (lf 139651667968086) (lf 12819161239) (lf 12819161239)) (node (lf 123710025195727) (lf 8781370836397368541204) (lf 123710025195727) (lf 123710025195727)) (lf 3260711)) (node (node (lf 120409073885339) (lf 15302098972) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691323553) (lf 1103463281961631756) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777095) (lf 7305631313796454940698) (lf 131407277777095) (lf 131407277777095)) (lf 3318163)) (node (node (lf 53330676293657) (lf 12885426228) (lf 53330676293657) (lf 53330676293657)) (node (lf 15638012103) (lf 1130500274633703462) (lf 15638012103) (lf 15638012103)) (node (lf 2056437) (lf 8560226090190170095654) (lf 2056437) (lf 2056437)) (lf 139649520484363))) (node (node (node (lf 581639) (lf 15301247000) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 12885590080) (lf 7449468971) (lf 7449468971)) (node (lf 186922681647124) (lf 972858892767887372) (lf 186922681647124) (lf 186922681647124)) (lf 3227907)) (node (node (lf 1543675923) (lf 112160655441948) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276715) (lf 125358956036180) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556818464) (lf 1044936278552674324) (lf 193520556818464) (lf 193520556818464)) (lf 3440955)) (node (node (lf 1279039888305635348) (lf 112162669690938) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 1130507970007253012) (lf 5033746499) (lf 5033746499)) (node (lf 1908841) (lf 6493992592248802672672) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 1335331) (lf 136347495596084) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 1130525563669954602) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007269) (lf 8560226095687728234544) (lf 2007269) (lf 2007269)) (lf 12482723847))) (node (node (node (lf 1155085) (lf 981894675969933336) (lf 1155085) (lf 1155085)) (node (lf 4362477615) (lf 126456722931776) (lf 4362477615) (lf 4362477615)) (node (lf 1558297154224275530) (lf 6272613637970259607564) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244303)) (node (node (lf 46732801155093) (lf 8486367050803601473564) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 15033172054) (lf 1564735) (lf 1564735)) (node (lf 8302034753247350751392) (lf 828747003898052630) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227973)) (node (node (lf 8117414155484147122316) (lf 119860459044954) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840344261) (lf 1130531059885998102) (lf 125907840344261) (lf 125907840344261)) (node (lf 1957999) (lf 8560226086891635212320) (lf 1957999) (lf 1957999)) (lf 3506559)) (node (node (lf 1351717) (lf 15435874356) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 134705074077790) (lf 1695823) (lf 1695823)) (node (lf 25233924214) (lf 999913478834339920) (lf 25233924214) (lf 25233924214)) (lf 688139)))) (node (node (node (node (lf 1204357) (lf 16643981323) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 12482936890) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 1130525565817438282) (lf 16040845519) (lf 16040845519)) (node (lf 2105533) (lf 1044953874362597450) (lf 2105533) (lf 2105533))) (node (node (lf 1302673) (lf 1008926169741606936) (lf 1302673) (lf 1302673)) (node (lf 169328347742228) (lf 126457259802696) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832738461) (lf 7305604288900155785236) (lf 14832738461) (lf 14832738461)) (lf 3326235)) (node (node (lf 153933775577108) (lf 10469687324) (lf 153933775577108) (lf 153933775577108)) (node (lf 17114325167) (lf 1144039664711090272) (lf 17114325167) (lf 17114325167)) (node (lf 1099005867796758692) (lf 972881983183503382) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3539285)) (node (node (lf 12819095703) (lf 1867948) (lf 12819095703) (lf 12819095703)) (node (lf 126457663250626) (lf 1130512368859136032) (lf 126457663250626) (lf 126457663250626)) (node (lf 860241) (lf 855785095410728998) (lf 860241) (lf 860241)) (lf 1008892084880637959))) (node (node (node (lf 1155205) (lf 11543150616) (lf 1155205) (lf 1155205)) (node (lf 846773498580123812) (lf 139650460008506) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1008921229322190992) (lf 5682263784414951669772) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 9445881521099734106302)) (node (node (lf 5436219409) (lf 837764099160358940) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287270038) (lf 1117012568046501978) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 140202833862815) (lf 7674593213570546450452) (lf 140202833862815) (lf 140202833862815)) (lf 3424553)) (node (node (lf 6862900449933387776138) (lf 136349911810076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557105825) (lf 1130496974353940492) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143526599) (lf 6494019610548032061466) (lf 131407143526599) (lf 131407143526599)) (lf 3490145)) (node (node (lf 87046201075363972919820304) (lf 1035937872303685684) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14564270277) (lf 1130512369261789222) (lf 14564270277) (lf 14564270277)) (node (lf 2056439) (lf 8781695107665167712298) (lf 2056439) (lf 2056439)) (lf 425991))) (node (node (node (lf 1638532) (lf 139646432870424) (lf 1638532) (lf 1638532)) (node (lf 11879702699) (lf 8265123235300205346880) (lf 11879702699) (lf 11879702699)) (node (lf 65426780905495) (lf 5903633720499123699724) (lf 65426780905495) (lf 65426780905495)) (lf 3449251)) (node (node (lf 10403094675) (lf 1035913683047710748) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 15033172052) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025212065) (lf 8560181044298291658772) (lf 123710025212065) (lf 123710025212065)) (lf 3244351)) (node (node (lf 88521223397517) (lf 12483657786) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 134704671129620) (lf 15235326147) (lf 15235326147)) (node (lf 8121032777) (lf 8560036935707285307424) (lf 8121032777) (lf 8121032777)) (lf 3449251)) (node (node (lf 3422871587) (lf 704564) (lf 3422871587) (lf 3422871587)) (node (lf 981896882577490058) (lf 1130512369932877872) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523800679) (lf 8781695110963702595632) (lf 8523800679) (lf 8523800679)) (lf 900825483422728203))) (node (node (node (lf 1206980094371930122) (lf 123158993305624) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 105564995961004) (lf 1035940077903855688) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765570287405265141786) (lf 7674566187574735667212) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227925)) (node (node (lf 85771907383428) (lf 900805693018800156) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823216705583) (lf 16643981398) (lf 69823216705583) (lf 69823216705583)) (node (lf 9445746396616225063072) (lf 828750302432985110) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3260743)) (node (node (lf 2214846487) (lf 126455380754516) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878649893058) (lf 1130494776270176282) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8523735119) (lf 1071975469308297248) (lf 8523735119) (lf 8523735119)) (lf 102258473893899)) (node (node (lf 94569074278532) (lf 864793388808405050) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 1130512370872401982) (lf 7449747535) (lf 7449747535)) (node (lf 141303956185273) (lf 127557845844072) (lf 141303956185273) (lf 141303956185273)) (lf 119852807929867))))) (node (node (node (node (node (lf 155653) (lf 125358956437594) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 8043681238323460374586) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731143) (lf 1130534361105285182) (lf 7449731143) (lf 7449731143)) (node (lf 9445854497302812229816) (lf 972891881472655422) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 112711552835717) (lf 119852807913496) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 13422461000) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 972874285930905612) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 1237015) (lf 1144026466008154140) (lf 1237015) (lf 1237015)) (node (lf 140200686117051) (lf 9371954915616207143002) (lf 140200686117051) (lf 140200686117051)) (node (lf 15504007363) (lf 6494019608349008805910) (lf 15504007363) (lf 15504007363)) (lf 3244363)) (node (node (lf 6375596059) (lf 15302230102) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 1130512368456482842) (lf 56630687899719) (lf 56630687899719)) (node (lf 139654017630382) (lf 7674638258362913259556) (lf 139654017630382) (lf 139654017630382)) (lf 196619))) (node (node (node (lf 1597579) (lf 900805692213133336) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 1026940574290886714) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436416017) (lf 1130534362313244752) (lf 5436416017) (lf 5436416017)) (node (lf 2089087) (lf 1044957173837004894) (lf 2089087) (lf 2089087))) (node (node (lf 1695883) (lf 1035951066443415576) (lf 1695883) (lf 1695883)) (node (lf 12819308695) (lf 126457528238164) (lf 12819308695) (lf 12819308695)) (node (lf 69825364451415) (lf 6493974571253223391252) (lf 69825364451415) (lf 69825364451415)) (lf 3522845)) (node (node (lf 85232590831888008332066826) (lf 119857237147676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 15436906598) (lf 175926223028272) (lf 175926223028272)) (node (lf 56631493189671) (lf 8560226081394077073430) (lf 56631493189671) (lf 56631493189671)) (lf 3391835)) (node (node (lf 53330676293663) (lf 900822184887795764) (lf 53330676293663) (lf 53330676293663)) (node (lf 57729796874309) (lf 1103509462792863776) (lf 57729796874309) (lf 57729796874309)) (node (lf 974931) (lf 118759605190694) (lf 974931) (lf 974931)) (lf 105564659515403))) (node (node (node (lf 11074117765) (lf 15302230040) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 112163071623232) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 6493920523659648335884) (lf 6107603027) (lf 6107603027)) (lf 17249018081)) (node (node (lf 1319057) (lf 94568469676060) (lf 1319057) (lf 1319057)) (node (lf 16644571321) (lf 1867980) (lf 16644571321) (lf 16644571321)) (node (lf 1144037465621479582) (lf 972874286467776532) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3375413)) (node (node (lf 1286173) (lf 11543429172) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545776) (lf 1130534357749841932) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 8560054946807259938842) (lf 131407143297191) (lf 131407143297191)) (lf 3285391)) (node (node (lf 123708011454621) (lf 1671220) (lf 123708011454621) (lf 123708011454621)) (node (lf 8560262142083443769540) (lf 1130500274902138922) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056403) (lf 1071957878195994672) (lf 2056403) (lf 2056403)) (lf 864793387331960843))) (node (node (node (lf 221195) (lf 1008911876090232856) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 1026943873228472384) (lf 12819226795) (lf 12819226795)) (node (lf 15034163400) (lf 6125012663782550487052) (lf 15034163400) (lf 15034163400)) (lf 3195149)) (node (node (lf 14161207443) (lf 8043618171436002656284) (lf 14161207443) (lf 14161207443)) (node (lf 12953559227) (lf 15435874388) (lf 12953559227) (lf 12953559227)) (node (lf 123709890961617) (lf 8781587009179482718228) (lf 123709890961617) (lf 123709890961617)) (lf 3408193)) (node (node (lf 121506572230797) (lf 1035933478955040832) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 1130488178931875862) (lf 15235375299) (lf 15235375299)) (node (lf 136904835915977) (lf 891813892027105312) (lf 136904835915977) (lf 136904835915977)) (lf 3219847)) (node (node (lf 15235063971) (lf 1117012562409111604) (lf 15235063971) (lf 15235063971)) (node (lf 121509793849485) (lf 1103509463866605616) (lf 121509793849485) (lf 121509793849485)) (node (lf 2040055) (lf 118760544862278) (lf 2040055) (lf 2040055)) (lf 1144019866924613643)))) (node (node (node (node (lf 286731) (lf 15033171979) (lf 286731) (lf 286731)) (node (lf 126455515504802) (lf 125358017298490) (lf 126455515504802) (lf 126455515504802)) (node (lf 14966989007) (lf 134704671539270) (lf 14966989007) (lf 14966989007)) (node (lf 2056411) (lf 972891881875308612) (lf 2056411) (lf 2056411))) (node (node (lf 7527046280383705464964) (lf 688152) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466531) (lf 8265123239698251857992) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029609626) (lf 1044953870201847820) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490073)) (node (node (lf 10256777027746147745798) (lf 1035913683047972892) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 140200686117039) (lf 1144039664308437082) (lf 140200686117039) (lf 140200686117039)) (node (lf 128108474425509) (lf 8560081966206000955414) (lf 128108474425509) (lf 128108474425509)) (lf 3211601)) (node (node (lf 10805829787) (lf 14631141466) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768226848774) (lf 1130525562596212762) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1144045712428351662) (lf 972886382169604132) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 85765396856843))) (node (node (node (lf 873787397950750852) (lf 981870486713761816) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 837764100167843978) (lf 9371927876426256826426) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085573321) (lf 138004280311912) (lf 123709085573321) (lf 123709085573321)) (lf 1720444884563509310)) (node (node (lf 927837191354318986) (lf 1867800) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819259559) (lf 119860458373206) (lf 12819259559) (lf 12819259559)) (node (lf 105784551419033653416149022) (lf 7674566191972782178324) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277089)) (node (node (lf 120407194837147) (lf 8486511165991677591580) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691421857) (lf 17047519358) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407277777123) (lf 828750302701420570) (lf 131407277777123) (lf 131407277777123)) (lf 3211615)) (node (node (lf 53330676293661) (lf 900825483422728244) (lf 53330676293661) (lf 53330676293661)) (node (lf 14027399367) (lf 1130517866685792292) (lf 14027399367) (lf 14027399367)) (node (lf 679987) (lf 7674737338654227218470) (lf 679987) (lf 679987)) (lf 1409031))) (node (node (node (lf 13221798021) (lf 139649520484376) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 1035940077366984768) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 7305577262904345001996) (lf 14698569875) (lf 14698569875)) (lf 3162371)) (node (node (lf 14027071633) (lf 11544002588) (lf 14027071633) (lf 14027071633)) (node (lf 1414164371814629402) (lf 15301525588) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 891813891221798932) (lf 1843297) (lf 1843297)) (lf 3522869)) (node (node (lf 18143888187405) (lf 1409076) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602263833815416992) (lf 1103478675661520916) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076843046387410583718) (lf 972891879056736282) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506545)) (node (node (lf 1008911880453079196) (lf 15301509172) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12175256455500754599946) (lf 1130514568553513002) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 972888581998198832) (lf 1728691) (lf 1728691)) (lf 981886979388424203))) (node (node (node (lf 1269899) (lf 1144019866924613656) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 1035953271506518080) (lf 16040583343) (lf 16040583343)) (node (lf 136354476007624) (lf 7305604284502109274124) (lf 136354476007624) (lf 136354476007624)) (lf 3326221)) (node (node (lf 1220629) (lf 864776896133988380) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 125358956036182) (lf 12953559197) (lf 12953559197)) (node (lf 141302345441441) (lf 8560289130689348747284) (lf 141302345441441) (lf 141302345441441)) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 1035937877001551944) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459205866317692932) (lf 134704671146006) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 128108541542600) (lf 1071957877122252832) (lf 128108541542600) (lf 128108541542600)) (lf 3408255)) (node (node (lf 12013887651) (lf 1867828) (lf 12013887651) (lf 12013887651)) (node (lf 990906280989769868) (lf 138002669437008) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2039929) (lf 936859785516154954) (lf 2039929) (lf 2039929)) (lf 139651667968007)))) (node (node (node (node (lf 548899) (lf 1867787) (lf 548899) (lf 548899)) (node (lf 7046832165) (lf 981886979388637242) (lf 7046832165) (lf 7046832165)) (node (lf 16040714443) (lf 1130534361642156102) (lf 16040714443) (lf 16040714443)) (node (lf 2056381) (lf 8560226107782356140102) (lf 2056381) (lf 2056381))) (node (node (lf 647215) (lf 15301525528) (lf 647215) (lf 647215)) (node (lf 169328347856932) (lf 123158724870216) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832853149) (lf 8559964871516177481748) (lf 14832853149) (lf 14832853149)) (lf 3244315)) (node (node (lf 18143619768341) (lf 981870486714236956) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114325179) (lf 139652607492186) (lf 17114325179) (lf 17114325179)) (node (lf 1099005867797004452) (lf 118759605059606) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3391829)) (node (node (lf 10671579287) (lf 15033794656) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177416278210) (lf 1130496975696117792) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 7449944145) (lf 828759099599880230) (lf 7449944145) (lf 7449944145)) (lf 85767544340491))) (node (node (node (lf 4630618117) (lf 10469212184) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 126456320278586) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085524113) (lf 1103512766159634536) (lf 123709085524113) (lf 123709085524113)) (lf 141304358756543)) (node (node (lf 5435957261) (lf 16643981336) (lf 5435957261) (lf 5435957261)) (node (lf 16577257623) (lf 1008926176989413466) (lf 16577257623) (lf 16577257623)) (node (lf 140202833862875) (lf 7674584206371291693076) (lf 140202833862875) (lf 140202833862875)) (lf 3309863)) (node (node (lf 102815008776339) (lf 1144039660147687452) (lf 102815008776339) (lf 102815008776339)) (node (lf 141300197744801) (lf 1130484879725854732) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777063) (lf 7674566195271317061658) (lf 131407277777063) (lf 131407277777063)) (lf 3375457)) (node (node (lf 53330676293649) (lf 112163608395828) (lf 53330676293649) (lf 53330676293649)) (node (lf 119311039013061) (lf 134702523793446) (lf 119311039013061) (lf 119311039013061)) (node (lf 2007267) (lf 8781587019075087368230) (lf 2007267) (lf 2007267)) (lf 105557411659787))) (node (node (node (lf 1179780) (lf 126450682724376) (lf 1179780) (lf 1179780)) (node (lf 4228243495) (lf 981890277923536960) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 8191020978444014092300) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260675)) (node (node (lf 1812111379) (lf 981870486713958428) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 1035947767908483156) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457250336) (lf 1071957876316946452) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506491)) (node (node (lf 1279039888305635340) (lf 102266124795962) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 1130514567077117972) (lf 13356277955) (lf 13356277955)) (node (lf 8121032807) (lf 8560027928508030550048) (lf 8121032807) (lf 8121032807)) (lf 3375481)) (node (node (lf 2617548835) (lf 139646433132596) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 1130534359763107882) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523817079) (lf 999917876343980080) (lf 8523817079) (lf 8523817079)) (lf 12482723851))) (node (node (node (lf 9887580933094851559428) (lf 13422362648) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 532529) (lf 136352327729216) (lf 532529) (lf 532529)) (node (lf 1558297154224275482) (lf 828750301761896460) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260687)) (node (node (lf 46732801187861) (lf 105563585773596) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956091) (lf 1867862) (lf 69823350956091) (lf 69823350956091)) (node (lf 9445746397716005191840) (lf 7010456384819777716246) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162439)) (node (node (lf 8117414157133615890572) (lf 1671340) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 112713432342661) (lf 1130534358420930582) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523735143) (lf 8781587015776552484896) (lf 8523735143) (lf 8523735143)) (lf 3539327)) (node (node (lf 3557072931) (lf 16643981364) (lf 3557072931) (lf 3557072931)) (node (lf 5436465227) (lf 134705745166440) (lf 5436465227) (lf 5436465227)) (node (lf 25233924200) (lf 1044949475108126800) (lf 25233924200) (lf 25233924200)) (lf 1138772)))) (node (node (node (node (lf 1335429) (lf 16644137080) (lf 1335429) (lf 1335429)) (node (lf 10994520702000933650442) (lf 1144016568389894202) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8781650092566125297862) (lf 1130534361910591562) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007261) (lf 1044953874765250640) (lf 2007261) (lf 2007261))) (node (node (lf 1433745) (lf 125358956036120) (lf 1433745) (lf 1433745)) (node (lf 12819308723) (lf 9371981927318366765128) (lf 12819308723) (lf 12819308723)) (node (lf 1826911) (lf 7674539170375017906196) (lf 1826911) (lf 1826911)) (lf 3375389)) (node (node (lf 1269787) (lf 1144000075715493916) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 126458870415456) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 8560145016600784257046) (lf 1892455) (lf 1892455)) (lf 3359063)) (node (node (lf 14966579351) (lf 136354744074360) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 1130514567882424352) (lf 1646665) (lf 1646665)) (node (lf 860209) (lf 882806693175001126) (lf 860209) (lf 860209)) (lf 10469212171))) (node (node (node (lf 1220741) (lf 105564659515416) (lf 1220741) (lf 1220741)) (node (lf 792728653582860428) (lf 900825484228100160) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322158224) (lf 5903624713299868942348) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 9445881521099733975230)) (node (node (lf 1187981) (lf 864785696924631068) (lf 1187981) (lf 1187981)) (node (lf 1107986675349635222) (lf 1035951073288568928) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 140202699612367) (lf 972868788909555732) (lf 140202699612367) (lf 140202699612367)) (lf 3457321)) (node (node (lf 8043492070650799079562) (lf 139648446742556) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288670369) (lf 1130500272888872972) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526567) (lf 828755800259641370) (lf 131407143526567) (lf 131407143526567)) (lf 3514795)) (node (node (lf 106113677910173) (lf 13422362676) (lf 106113677910173) (lf 106113677910173)) (node (lf 15638012101) (lf 1130514568285077542) (lf 15638012101) (lf 15638012101)) (node (lf 2023651) (lf 882806693846089776) (lf 2023651) (lf 2023651)) (lf 425995))) (node (node (node (lf 1638544) (lf 12482723864) (lf 1638544) (lf 1638544)) (node (lf 11879702695) (lf 1026940574693539904) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672326) (lf 6272568601973985820684) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3482023)) (node (node (lf 12013707411) (lf 10469408796) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 126459138850900) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025179345) (lf 8781541973183208931348) (lf 123710025179345) (lf 123710025179345)) (lf 3277119)) (node (node (lf 103914654638235) (lf 1144016571477246010) (lf 103914654638235) (lf 103914654638235)) (node (lf 13624729795) (lf 1130525562193559572) (lf 13624729795) (lf 13624729795)) (node (lf 991337) (lf 7674638256163890004000) (lf 991337) (lf 991337)) (lf 3473785)) (node (node (lf 6644097059) (lf 139646433148980) (lf 6644097059) (lf 6644097059)) (node (lf 981897982089117834) (lf 1130514568956166192) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523800663) (lf 936853188446388286) (lf 8523800663) (lf 8523800663)) (lf 105558753935371))) (node (node (node (lf 95118293082253) (lf 15302492184) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318457409680) (lf 13691846728) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610379350227) (lf 972865489837752332) (lf 122610379350227) (lf 122610379350227)) (lf 3162391)) (node (node (lf 10470203538) (lf 8486403079600620503068) (lf 10470203538) (lf 10470203538)) (node (lf 11732417495893935505438) (lf 17046683734) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1859683) (lf 7010483406417541988374) (lf 1859683) (lf 1859683)) (lf 3293511)) (node (node (lf 4228128799) (lf 1409108) (lf 4228128799) (lf 4228128799)) (node (lf 918844288368394372) (lf 1130496975293464602) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523735087) (lf 8781695102167609573408) (lf 8523735087) (lf 8523735087)) (lf 13690404875)) (node (node (lf 125355869642914) (lf 8043645209526441345082) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 1130514569895690302) (lf 5302214727) (lf 5302214727)) (node (lf 141303956054201) (lf 130856380727406) (lf 141303956054201) (lf 141303956054201)) (lf 123151745466379))))) (node (node (node (node (node (lf 286725) (lf 14630469643) (lf 286725) (lf 286725)) (node (lf 11745419427) (lf 8486403096093294919738) (lf 11745419427) (lf 11745419427)) (node (lf 7449862223) (lf 134704671522884) (lf 7449862223) (lf 7449862223)) (node (lf 9187586568371679461560) (lf 999917877283504190) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 112711552966797) (lf 123151745450008) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557187619) (lf 1117002666804412488) (lf 3557187619) (lf 3557187619)) (node (lf 120410684874907) (lf 936849886958714892) (lf 120410684874907) (lf 120410684874907)) (lf 3326231)) (node (node (lf 47830433718291) (lf 85767679016988) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953575599) (lf 1035953273251348570) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 8560054944608236683286) (lf 15504007331) (lf 15504007331)) (lf 3260747)) (node (node (lf 4228112407) (lf 1409110) (lf 4228112407) (lf 4228112407)) (node (lf 56630687883331) (lf 1130514567479771162) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407076245678) (lf 936849888569327652) (lf 131407076245678) (lf 131407076245678)) (lf 1138712))) (node (node (node (lf 1335443) (lf 112160655245336) (lf 1335443) (lf 1335443)) (node (lf 102816082649251) (lf 8486484160886587736122) (lf 102816082649251) (lf 102816082649251)) (node (lf 12396644407632502259728) (lf 134705074339934) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826438225983) (lf 1071984269159415912) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433759) (lf 15033171992) (lf 1433759) (lf 1433759)) (node (lf 12416508055) (lf 1671252) (lf 12416508055) (lf 12416508055)) (node (lf 69825364451407) (lf 828750302298767380) (lf 69825364451407) (lf 69825364451407)) (lf 3178785)) (node (node (lf 85232590957989897410068490) (lf 9150566931048665137180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 1117019166726881382) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 1044953870872936470) (lf 61029808136231) (lf 61029808136231)) (lf 3440987)) (node (node (lf 35736342732825) (lf 102260353220660) (lf 35736342732825) (lf 35736342732825)) (node (lf 119310502125765) (lf 1130534359092019232) (lf 119310502125765) (lf 119310502125765)) (node (lf 974899) (lf 999900283486847014) (lf 974899) (lf 974899)) (lf 11543412747))) (node (node (node (lf 13221601413) (lf 126455380754456) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 981896881838440512) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 828743704692031500) (lf 5704933443) (lf 5704933443)) (lf 17249018049)) (node (node (lf 1450129) (lf 1008900885000749084) (lf 1450129) (lf 1450129)) (node (lf 1531963) (lf 136354744336504) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161129118) (lf 8560081965106489327636) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391797)) (node (node (lf 18143888236565) (lf 119858310889524) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933595545760) (lf 1130488178797658132) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266394310) (lf 8781415875692177211418) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375473)) (node (node (lf 123708011454609) (lf 136353133035572) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663051) (lf 1130507971483648042) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 972881984928333872) (lf 2056371) (lf 2056371)) (lf 112162668757003))) (node (node (node (lf 352267) (lf 125357210992664) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 8486511185782886891584) (lf 16040452267) (lf 16040452267)) (node (lf 16644833497) (lf 6272586616372495335436) (lf 16644833497) (lf 16644833497)) (lf 3244301)) (node (node (lf 12013756563) (lf 1026922980091314204) (lf 12013756563) (lf 12013756563)) (node (lf 12685107373) (lf 16643981396) (lf 12685107373) (lf 12685107373)) (node (lf 123709890896033) (lf 999917874464931860) (lf 123709890896033) (lf 123709890896033)) (lf 3440961)) (node (node (lf 103914654638221) (lf 12886310976) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 1130496975025029142) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 936849888300892192) (lf 136904835899593) (lf 136904835899593)) (lf 3416479)) (node (node (lf 11476983971) (lf 125359358738484) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301325) (lf 1130534360165761072) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114783975) (lf 999907981276201030) (lf 17114783975) (lf 17114783975)) (lf 13690912779)))) (node (node (node (node (lf 548875) (lf 1117015860944044039) (lf 548875) (lf 548875)) (node (lf 3288653861) (lf 13691732026) (lf 3288653861) (lf 3288653861)) (node (lf 16040730831) (lf 1130525565549002822) (lf 16040730831) (lf 16040730831)) (node (lf 2056379) (lf 1044953873959944260) (lf 2056379) (lf 2056379))) (node (node (lf 385041) (lf 136347495596056) (lf 385041) (lf 385041)) (node (lf 1466515) (lf 8486484168583169130568) (lf 1466515) (lf 1466515)) (node (lf 9224362949183415074970) (lf 5903633724897170210836) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522841)) (node (node (lf 10256777031044682629126) (lf 10469670940) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140200686117023) (lf 126458467762266) (lf 140200686117023) (lf 140200686117023)) (node (lf 125909316706469) (lf 891813891356016662) (lf 125909316706469) (lf 125909316706469)) (lf 3244369)) (node (node (lf 10805829783) (lf 1117012565899018330) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 1130531060154433562) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909417) (lf 972891879727824932) (lf 909417) (lf 909417)) (lf 837755296490422283))) (node (node (node (lf 1089541) (lf 1008892084880637976) (lf 1089541) (lf 1089541)) (node (lf 837765199679471754) (lf 123157785346106) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085556937) (lf 134706148081774) (lf 123709085556937) (lf 123709085556937)) (lf 1720444884026638398)) (node (node (lf 1187857) (lf 139653278580760) (lf 1187857) (lf 1187857)) (node (lf 12819259543) (lf 15302492246) (lf 12819259543) (lf 12819259543)) (node (lf 105785658228184424664121374) (lf 972865490374623252) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211559)) (node (node (lf 102814874558611) (lf 9371954881531346681884) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389105) (lf 136354877866086) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643239) (lf 7010483408616565243930) (lf 128108608643239) (lf 128108608643239)) (lf 3244383)) (node (node (lf 35736342700049) (lf 981890277923356724) (lf 35736342700049) (lf 35736342700049)) (node (lf 128107668906183) (lf 1130534359360454692) (lf 128107668906183) (lf 128107668906183)) (node (lf 1666396739890462770) (lf 972886382303821862) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1409035))) (node (node (node (lf 188423) (lf 109955995041816) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 13691781184) (lf 3154468903) (lf 3154468903)) (node (lf 119860928987282) (lf 7453151215494289850380) (lf 119860928987282) (lf 119860928987282)) (lf 3187075)) (node (node (lf 14027202705) (lf 864776894657495068) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814563866) (lf 704596) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332689952801) (lf 936849887495585812) (lf 53332689952801) (lf 53332689952801)) (lf 3359035)) (node (node (lf 10477894764999764770828) (lf 136350985551924) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4765294659) (lf 134702523645972) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266164902) (lf 1044953871141371930) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359091)) (node (node (lf 1008911880453079184) (lf 126450682986548) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 113813212455107) (lf 1130517867088445482) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224480056518695862450) (lf 972891880533131312) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1008908577555300359))) (node (node (node (lf 1400971) (lf 112163608395800) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651750) (lf 15302393920) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1794139) (lf 7674539165976971395084) (lf 1794139) (lf 1794139)) (lf 3162383)) (node (node (lf 29139004497941) (lf 8043645193033766928412) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992669) (lf 14630469718) (lf 12684992669) (lf 12684992669)) (node (lf 141302345375905) (lf 5903651740395191353366) (lf 141302345375905) (lf 141302345375905)) (lf 3178821)) (node (node (lf 8117414157133615939732) (lf 13423181896) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907571876035) (lf 1130525562327777302) (lf 125907571876035) (lf 125907571876035)) (node (lf 136355080093896) (lf 8781541979780278698016) (lf 136355080093896) (lf 136355080093896)) (lf 3441023)) (node (node (lf 15235113123) (lf 136354743648308) (lf 15235113123) (lf 15235113123)) (node (lf 990904631520952460) (lf 16443441336) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307161192) (lf 1044946176573243466) (lf 206716307161192) (lf 206716307161192)) (lf 5772050443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15435874315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 162734700625958) (lf 125356808503354) (lf 162734700625958) (lf 162734700625958)) (node (lf 14966972615) (lf 1130517869235929162) (lf 14966972615) (lf 14966972615)) (node (lf 2105589) (lf 8781587036667273412678) (lf 2105589) (lf 2105589))) (node (node (lf 81605370723245044590002182) (lf 704536) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347856916) (lf 15302459464) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101305037) (lf 828747003763834900) (lf 15101305037) (lf 15101305037)) (lf 3277083)) (node (node (lf 1261025489527685140) (lf 1008892084881113116) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 140200551866543) (lf 1035953273654001760) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003056068993060733092) (lf 999900282413105174) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424597)) (node (node (lf 12819095707) (lf 1144037462198173792) (lf 12819095707) (lf 12819095707)) (node (lf 126457260597442) (lf 1130500274231050272) (lf 126457260597442) (lf 126457260597442)) (node (lf 7449944113) (lf 7674638259462424887334) (lf 7449944113) (lf 7449944113)) (lf 85771235803164))) (node (node (node (lf 4630683653) (lf 1116978477548142616) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 9371981919621785370682) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322191048) (lf 1130534363923857512) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 140203773386943)) (node (node (lf 3288604689) (lf 17046683672) (lf 3288604689) (lf 3288604689)) (node (lf 855785096216887446) (lf 125358956970074) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123710025195679) (lf 972867689397911572) (lf 123710025195679) (lf 123710025195679)) (lf 3375401)) (node (node (lf 120409073901723) (lf 126454307012636) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557171377) (lf 1130488178260787212) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805324288199) (lf 972865490777276442) (lf 135805324288199) (lf 135805324288199)) (lf 3408225)) (node (node (lf 87045020344130017658339344) (lf 109956800512052) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14027399365) (lf 138001058676774) (lf 14027399365) (lf 14027399365)) (node (lf 2007251) (lf 936849888971980842) (lf 2007251) (lf 2007251)) (lf 5637570571))) (node (node (node (lf 13422952580) (lf 426008) (lf 13422952580) (lf 13422952580)) (node (lf 7449468967) (lf 125357211172928) (lf 7449468967) (lf 7449468967)) (node (lf 186922681532436) (lf 8559955859918876213260) (lf 186922681532436) (lf 186922681532436)) (lf 3318163)) (node (node (lf 1812127763) (lf 1008892084880834588) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 14630469716) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556703776) (lf 8560172037099036901396) (lf 193520556703776) (lf 193520556703776)) (lf 3522875)) (node (node (lf 1279038238836817932) (lf 981886984891613242) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 1103496267847827476) (lf 13624713411) (lf 13624713411)) (node (lf 7047274569) (lf 6494001599448057430048) (lf 7047274569) (lf 7047274569)) (lf 3408249)) (node (node (lf 2885984291) (lf 119852807929908) (lf 2885984291) (lf 2885984291)) (node (lf 927853687049044106) (lf 134702523875376) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147495) (lf 1044953872617766960) (lf 8121147495) (lf 8121147495)) (lf 12483387450))) (node (node (node (lf 9887580933094851559428) (lf 13690896408) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 106114751783085) (lf 139650862661696) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558297154224209946) (lf 7231844329804901122060) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293455)) (node (node (lf 83417800140907063963435012) (lf 9371810766343270563868) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823350956079) (lf 139653278580822) (lf 69823350956079) (lf 69823350956079)) (node (lf 9445746397716005126304) (lf 8559982887014198624278) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211591)) (node (node (lf 1302559) (lf 119858310889556) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 1130491477735243802) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927759) (lf 999917875270238240) (lf 7449927759) (lf 7449927759)) (lf 85763786211339)) (node (node (lf 125905692565667) (lf 17046683700) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465223) (lf 134706147819630) (lf 5436465223) (lf 5436465223)) (node (lf 141303956300009) (lf 1071971072872398928) (lf 141303956300009) (lf 141303956300009)) (lf 136347495596043)))) (node (node (node (node (lf 1597573) (lf 17046683659) (lf 1597573) (lf 1597573)) (node (lf 1342097980609806346) (lf 981886979388653626) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1712209) (lf 134704671621200) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 1071975472529522768) (lf 2007229) (lf 2007229))) (node (node (lf 1695889) (lf 14630469656) (lf 1695889) (lf 1695889)) (node (lf 12416606375) (lf 136352864600136) (lf 12416606375) (lf 12416606375)) (node (lf 53332690034775) (lf 972862191839690772) (lf 53332690034775) (lf 53332690034775)) (lf 3391773)) (node (node (lf 50031738724379) (lf 8265123215508996046876) (lf 50031738724379) (lf 50031738724379)) (node (lf 9371810785588751483038) (lf 9371981940512506298464) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 61029942616135) (lf 8560181045397803286550) (lf 61029942616135) (lf 61029942616135)) (lf 3424599)) (node (node (lf 14966841503) (lf 139653278957694) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 1130517866417356832) (lf 44535120453701) (lf 44535120453701)) (node (lf 663601) (lf 891813892429758502) (lf 663601) (lf 663601)) (lf 1144000075715018763))) (node (node (node (lf 1351813) (lf 11543412760) (lf 1351813) (lf 1351813)) (node (lf 846773498580123788) (lf 8043681241621995257920) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1008921229187940496) (lf 6051198665889813790732) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17249067257)) (node (node (lf 10805715085) (lf 900814493943660572) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974287171734) (lf 1117015866581385312) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 140202699612319) (lf 828759098391920660) (lf 140202699612319) (lf 140202699612319)) (lf 3195179)) (node (node (lf 8043618172539944263818) (lf 105564659515444) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197695665) (lf 1130507969470382092) (lf 141300197695665) (lf 141300197695665)) (node (lf 127008828350631) (lf 7010528444612839030810) (lf 127008828350631) (lf 127008828350631)) (lf 3539297)) (node (node (lf 123705863954589) (lf 1144024264971190324) (lf 123705863954589) (lf 123705863954589)) (node (lf 14564335817) (lf 1130517866820010022) (lf 14564335817) (lf 14564335817)) (node (lf 2023635) (lf 936849889374634032) (lf 2023635) (lf 2023635)) (lf 1138740))) (node (node (node (lf 13422952580) (lf 105558753935384) (lf 13422952580) (lf 13422952580)) (node (lf 12819243183) (lf 119859653066816) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672278) (lf 6493929530858903093260) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3514795)) (node (node (lf 14161191059) (lf 1116978477548339228) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 1867860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345490649) (lf 972891878654083092) (lf 141302345490649) (lf 141302345490649)) (lf 3309887)) (node (node (lf 121506840682651) (lf 981890283426496576) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161600707) (lf 1103509461987557396) (lf 14161600707) (lf 14161600707)) (node (lf 860233) (lf 972874287273082912) (lf 860233) (lf 860233)) (lf 3506553)) (node (node (lf 11208532131) (lf 125358956036148) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082885) (lf 1130517867491098672) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798679) (lf 118760007991358) (lf 7986798679) (lf 7986798679)) (lf 981890277923356683))) (node (node (node (lf 112710479126669) (lf 126457528238104) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995960976) (lf 1117004871196672072) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610379350171) (lf 828753600296828940) (lf 122610379350171) (lf 122610379350171)) (lf 3211543)) (node (node (lf 10000416900) (lf 109961632350236) (lf 10000416900) (lf 10000416900)) (node (lf 11732696719620923834398) (lf 1026943874973302874) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15504023779) (lf 7305631311597431685142) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 6375612447) (lf 136350985551956) (lf 6375612447) (lf 6375612447)) (node (lf 1026930679425286276) (lf 1130500273828397082) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140203773452495) (lf 828753601907441700) (lf 140203773452495) (lf 140203773452495)) (lf 5637341195)) (node (node (lf 125355399856260) (lf 105565599039546) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 1130517868430622782) (lf 6375989323) (lf 6375989323)) (node (lf 136904835801273) (lf 1044957171689521246) (lf 136904835801273) (lf 136904835801273)) (lf 704523))))) (node (node (node (node (node (lf 548869) (lf 1117012562409111563) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 109963645616186) (lf 15503515811) (lf 15503515811)) (node (lf 14027448523) (lf 1130514570432561222) (lf 14027448523) (lf 14027448523)) (node (lf 9445854496202495295672) (lf 1044953873557291070) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6346382602072256233604) (lf 15301509144) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3557187603) (lf 1144024264971288648) (lf 3557187603) (lf 3557187603)) (node (lf 9224371956933029675210) (lf 1044936278015803404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408153)) (node (node (lf 10256524826167014998022) (lf 981870486714220572) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953575583) (lf 15302606938) (lf 12953575583) (lf 12953575583)) (node (lf 1035953273856082082) (lf 7305703369191469744150) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342667)) (node (node (lf 6375596055) (lf 1008926174841929818) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 1130517866014703642) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139654017433774) (lf 118759605174308) (lf 139654017433774) (lf 139654017433774)) (lf 136347495104523))) (node (node (node (lf 1597587) (lf 85767544340504) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 119859250413626) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912858317001) (lf 138003609223262) (lf 114912858317001) (lf 114912858317001)) (node (lf 1720444884563640414) (lf 8781695136252470034526) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1695903) (lf 1144037459110920216) (lf 1695903) (lf 1695903)) (node (lf 16577405095) (lf 136353133035604) (lf 16577405095) (lf 16577405095)) (node (lf 69825364451359) (lf 7231844334202947633172) (lf 69825364451359) (lf 69825364451359)) (lf 3211553)) (node (node (lf 87421711769747) (lf 9371927859933582409756) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187619047604256) (lf 1144040764491153510) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 108203214782563847118798918) (lf 8560289131788860375062) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539291)) (node (node (lf 53328528777241) (lf 981886979388424244) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490512069) (lf 1130507971080994852) (lf 13490512069) (lf 13490512069)) (node (lf 811091) (lf 1044936279760633894) (lf 811091) (lf 811091)) (lf 11543429131))) (node (node (node (lf 11074183301) (lf 1409048) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 1008918479602712640) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 7010429357724455305228) (lf 6107619411) (lf 6107619411)) (lf 17248821441)) (node (node (lf 1712273) (lf 125355869569052) (lf 1712273) (lf 1712273)) (node (lf 34638576050203) (lf 139653279219838) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621381278) (lf 8781442893991406600212) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3424565)) (node (node (lf 18143888236557) (lf 15302230068) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595480224) (lf 1130491477332590612) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266394278) (lf 936849887898239002) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457393)) (node (node (lf 864779649745649808) (lf 139651667968052) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12175256455500754599946) (lf 1130511270018580522) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859795) (lf 972886382974910512) (lf 1859795) (lf 1859795)) (lf 102260219002891))) (node (node (node (lf 614411) (lf 1035933474257109016) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 123158187999296) (lf 12819226791) (lf 12819226791)) (node (lf 16644776136) (lf 828747003226963980) (lf 16644776136) (lf 16644776136)) (lf 3260685)) (node (node (lf 14161240211) (lf 102265050841116) (lf 14161240211) (lf 14161240211)) (node (lf 12685107357) (lf 17046683732) (lf 12685107357) (lf 12685107357)) (node (lf 141302345441489) (lf 1044953870738718740) (lf 141302345441489) (lf 141302345441489)) (lf 3506497)) (node (node (lf 121506840682637) (lf 1144019870012129344) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734143692867) (lf 134702523662358) (lf 46734143692867) (lf 46734143692867)) (node (lf 1117020816129425608) (lf 118759605141536) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359103)) (node (node (lf 12013854883) (lf 15033172020) (lf 12013854883) (lf 12013854883)) (node (lf 990906280989769924) (lf 134703329247300) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2089207) (lf 1044943977549987910) (lf 2089207) (lf 2089207)) (lf 119860458774618)))) (node (node (node (node (lf 286739) (lf 1117015860944044043) (lf 286739) (lf 286739)) (node (lf 7046750245) (lf 1144026468021420090) (lf 7046750245) (lf 7046750245)) (node (lf 13893198023) (lf 1103509465343000646) (lf 13893198023) (lf 13893198023)) (node (lf 2105595) (lf 972888583474593862) (lf 2105595) (lf 2105595))) (node (node (lf 647185) (lf 139646433132568) (lf 647185) (lf 647185)) (node (lf 12550824099) (lf 119860189937736) (lf 12550824099) (lf 12550824099)) (node (lf 15101305051) (lf 6493929535256949604372) (lf 15101305051) (lf 15101305051)) (lf 3162395)) (node (node (lf 10671546515) (lf 1116978477548601372) (lf 10671546515) (lf 10671546515)) (node (lf 12819325103) (lf 9371981937213971415130) (lf 12819325103) (lf 12819325103)) (node (lf 128108474179749) (lf 909828289865531414) (lf 128108474179749) (lf 128108474179749)) (lf 3342673)) (node (node (lf 12819112095) (lf 125359359361120) (lf 12819112095) (lf 12819112095)) (node (lf 127007486189767) (lf 1130534358689366042) (lf 127007486189767) (lf 127007486189767)) (node (lf 909393) (lf 8560226089090658467876) (lf 909393) (lf 909393)) (lf 864776894657298443))) (node (node (node (lf 1409392645) (lf 125354794778648) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 9371954898024021098554) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724066449) (lf 138004682965102) (lf 114912724066449) (lf 114912724066449)) (lf 141304358953183)) (node (node (lf 2214731789) (lf 15435874328) (lf 2214731789) (lf 2214731789)) (node (lf 12013854871) (lf 1671254) (lf 12013854871) (lf 12013854871)) (node (lf 105785658228184424395685918) (lf 8560009907512451268628) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227943)) (node (node (lf 120407060603027) (lf 1035953269090598940) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389089) (lf 139654620758136) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726957799) (lf 7231844337501482516506) (lf 135805726957799) (lf 135805726957799)) (lf 3277151)) (node (node (lf 53328528744465) (lf 125357210992692) (lf 53328528744465) (lf 53328528744465)) (node (lf 14564270279) (lf 1130496976098770982) (lf 14564270279) (lf 14564270279)) (node (lf 2023669) (lf 8191291208715307974694) (lf 2023669) (lf 2023669)) (lf 1409163))) (node (node (node (lf 319495) (lf 119852807651352) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 1144026468424073280) (lf 4228243499) (lf 4228243499)) (node (lf 186922681647172) (lf 7674512144379207122956) (lf 186922681647172) (lf 186922681647172)) (lf 3219847)) (node (node (lf 1204243) (lf 900805692213329948) (lf 1204243) (lf 1204243)) (node (lf 1414162721943142426) (lf 139646433149012) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 193520556818512) (lf 999900282278887444) (lf 193520556818512) (lf 193520556818512)) (lf 3391803)) (node (node (lf 10477894764999764770828) (lf 864793394579767354) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033730115) (lf 138001058529300) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 6125057710773940551712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539315)) (node (node (lf 1008911880453062800) (lf 688180) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 120410416455883) (lf 138003206193194) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040053) (lf 8191291214212866113584) (lf 2040053) (lf 2040053)) (lf 125356808290311))) (node (node (node (lf 1663115) (lf 109956800512024) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 1144039662563606592) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 972862191302819852) (lf 52232909840411) (lf 52232909840411)) (lf 3211535)) (node (node (lf 46731190542357) (lf 1026926278626246684) (lf 46731190542357) (lf 46731190542357)) (node (lf 864795044787617948) (lf 125359358738518) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9445746397716005191888) (lf 6493947550754970746902) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3195205)) (node (node (lf 8117414157133615939724) (lf 13691617364) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907840311491) (lf 1103509462121775126) (lf 125907840311491) (lf 125907840311491)) (node (lf 136355080077512) (lf 972891879459389472) (lf 136355080077512) (lf 136355080077512)) (lf 3473791)) (node (node (lf 8338730055520019054755) (lf 139653278580788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 990906280989720716) (lf 16846094520) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 206716307161192) (lf 118761215950928) (lf 206716307161192) (lf 206716307161192)) (lf 119852807913483)))) (node (node (node (node (lf 1138821) (lf 16643981319) (lf 1138821) (lf 1138821)) (node (lf 162734700625956) (lf 1035930175722389562) (lf 162734700625956) (lf 162734700625956)) (node (lf 16040714439) (lf 138003206455370) (lf 16040714439) (lf 16040714439)) (node (lf 2105565) (lf 1044953874094161990) (lf 2105565) (lf 2105565))) (node (node (lf 1187979) (lf 139646433148952) (lf 1187979) (lf 1187979)) (node (lf 1387137825643986964) (lf 1117018065336205384) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101304989) (lf 7231817312605183361044) (lf 15101304989) (lf 15101304989)) (lf 3293467)) (node (node (lf 153933305790484) (lf 125354795253788) (lf 153933305790484) (lf 153933305790484)) (node (lf 140200551866527) (lf 15302656096) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099004218327990436) (lf 1044936278686892054) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490133)) (node (node (lf 14966579355) (lf 126459139424358) (lf 14966579355) (lf 14966579355)) (node (lf 126457663258823) (lf 1130507970812559392) (lf 126457663258823) (lf 126457663258823)) (node (lf 7449747505) (lf 972874287675736102) (lf 7449747505) (lf 7449747505)) (lf 981870486713761803))) (node (node (node (lf 4630814725) (lf 1144000075715018776) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 136351925076026) (lf 103915460010125) (lf 103915460010125)) (node (lf 941365585509941392) (lf 5534689831825006821388) (lf 941365585509941392) (lf 941365585509941392)) (lf 9445881521099734106334)) (node (node (lf 5436088337) (lf 94568469397532) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974287270054) (lf 1035947774753685594) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 140202833862863) (lf 828753600833699860) (lf 140202833862863) (lf 140202833862863)) (lf 3408169)) (node (node (lf 120409073868947) (lf 9371981903129110954012) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557171361) (lf 1130491476795719692) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608413863) (lf 828753601236353050) (lf 128108608413863) (lf 128108608413863)) (lf 3440993)) (node (node (lf 87046200935750735069642768) (lf 981894675969933364) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128107668906181) (lf 1130507971215212582) (lf 128107668906181) (lf 128107668906181)) (node (lf 2007219) (lf 1044953872215113770) (lf 2007219) (lf 2007219)) (lf 119852807651339))) (node (node (node (lf 13422952580) (lf 136347495333912) (lf 13422952580) (lf 13422952580)) (node (lf 7449600047) (lf 12885606464) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 8781316788803793485836) (lf 52232641372183) (lf 52232641372183)) (lf 3350935)) (node (node (lf 10134659219) (lf 125354794975260) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 1117012562409111636) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025212121) (lf 7674737328758622568468) (lf 123710025212121) (lf 123710025212121)) (lf 3211583)) (node (node (lf 1279039888305586188) (lf 125356809224250) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 1130517865612050452) (lf 14161584323) (lf 14161584323)) (node (lf 860263) (lf 828753601639006240) (lf 860263) (lf 860263)) (lf 3424633)) (node (node (lf 2886000675) (lf 15301525556) (lf 2886000675) (lf 2886000675)) (node (lf 981897982156300426) (lf 1130507971886301232) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8121147479) (lf 1071975470382039088) (lf 8121147479) (lf 8121147479)) (lf 1144016568389681163))) (node (node (node (lf 1206973497100812292) (lf 119860458373144) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 106114751766673) (lf 112163608494152) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558295504352788506) (lf 7305631306099873546252) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326223)) (node (node (lf 85771907383428) (lf 918844285615931420) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956063) (lf 15435874390) (lf 69823350956063) (lf 69823350956063)) (node (lf 9445746397715736690848) (lf 6272613643467817746454) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3227975)) (node (node (lf 2214846491) (lf 15302230100) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 1130493676758532122) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927727) (lf 1044953871544025120) (lf 7449927727) (lf 7449927727)) (lf 11542921227)) (node (node (lf 125905692565637) (lf 864793388674187322) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 138004682702958) (lf 6376005711) (lf 6376005711)) (node (lf 141303956185305) (lf 122060287705182) (lf 141303956185305) (lf 141303956185305)) (lf 139646433132555)))) (node (node (node (node (lf 1204363) (lf 94568469200920) (lf 1204363) (lf 1204363)) (node (lf 10994520702000933650442) (lf 125356808519738) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6510223439) (lf 1130525566220091472) (lf 6510223439) (lf 6510223439)) (node (lf 1810621) (lf 8560289163674697580624) (lf 1810621) (lf 1810621))) (node (node (lf 1302667) (lf 1144034160575987736) (lf 1302667) (lf 1302667)) (node (lf 12416606359) (lf 139651399532616) (lf 12416606359) (lf 12416606359)) (node (lf 69825498701915) (lf 6051252713483388846100) (lf 69825498701915) (lf 69825498701915)) (lf 3440925)) (node (node (lf 50031738740763) (lf 1026940572277620764) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 136354475212896) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 8560199059796312801302) (lf 61029942616103) (lf 61029942616103)) (lf 3490135)) (node (node (lf 1318945) (lf 16644407416) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 134704671227936) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047094321) (lf 909828290939273254) (lf 7047094321) (lf 7047094321)) (lf 11543150603))) (node (node (node (lf 1613957) (lf 119858310889496) (lf 1613957) (lf 1613957)) (node (lf 846771849111306380) (lf 8486403099391829803072) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 6124985642184786214924) (lf 1728595) (lf 1728595)) (lf 17249067233)) (node (node (lf 11879456909) (lf 112161730035740) (lf 11879456909) (lf 11879456909)) (node (lf 1107989973884518550) (lf 1144037464345657440) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1144037465621479630) (lf 7010555462912068419604) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3260715)) (node (node (lf 8043618171440365453450) (lf 109962706092084) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197630113) (lf 1130514566540247052) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726941383) (lf 7453250302382673575962) (lf 135805726941383) (lf 135805726941383)) (lf 3424615)) (node (node (lf 106113677893777) (lf 15302492212) (lf 106113677893777) (lf 106113677893777)) (node (lf 15638077641) (lf 1130525563401519142) (lf 15638077641) (lf 15638077641)) (node (lf 2023603) (lf 118759605272624) (lf 2023603) (lf 2023603)) (lf 136347495333899))) (node (node (node (lf 1138699) (lf 105558888153112) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 9150566950839874437184) (lf 16040468655) (lf 16040468655)) (node (lf 136904298930377) (lf 828744804203675660) (lf 136904298930377) (lf 136904298930377)) (lf 3383707)) (node (node (lf 10403111059) (lf 1144000075715215388) (lf 10403111059) (lf 10403111059)) (node (lf 9224218816401005428890) (lf 136354743648340) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025179297) (lf 8191291198819703324692) (lf 123710025179297) (lf 123710025179297)) (lf 3350935)) (node (node (lf 103914386186389) (lf 1008911881190768704) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235342531) (lf 1130531059751780372) (lf 15235342531) (lf 15235342531)) (node (lf 136904835916005) (lf 8560081971703559094304) (lf 136904835916005) (lf 136904835916005)) (lf 3539321)) (node (node (lf 11476967587) (lf 1035947767908483124) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 134704671359024) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114800375) (lf 118760410644548) (lf 17114800375) (lf 17114800375)) (lf 12885426187))) (node (node (node (lf 112711552868493) (lf 1671192) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995944592) (lf 981894675970031688) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610245066955) (lf 828755799320117260) (lf 122610245066955) (lf 122610245066955)) (lf 3227927)) (node (node (lf 85771907383428) (lf 981896879422521372) (lf 85771907383428) (lf 85771907383428)) (node (lf 11732696719070832476190) (lf 123159932829786) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15369789635) (lf 828753600967917590) (lf 15369789635) (lf 15369789635)) (lf 3162443)) (node (node (lf 2080595991) (lf 139649520484436) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878649892996) (lf 138001058578458) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 140203773452463) (lf 7674593222366639472676) (lf 140203773452463) (lf 140203773452463)) (lf 119852807421963)) (node (node (lf 125355869642884) (lf 9371810782835944980538) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 1130525565012131902) (lf 7449731147) (lf 7449731147)) (node (lf 9445854497302812360920) (lf 1071978769453793374) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 139646433148939))))))
set_option maxRecDepth 524288 in
private def p26404 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9cc19147578eb21d5a33ac67501293bbe7778efa8e3f1c7c39d87708e271d943894f4b85060a527a4c60d14613d1e2e285b9057d3d162ed84a10c553d0e14182929e832fec1ff8c029e7f01ac306822b045200940528eb482b3062c0ac4ed983263b6279ec40d0b0d1d9e3b487671d8d3cee2ad865e9e73182420c85869e6f10340554f3580763cc2785c0bb1e153cce3048586968f03647734b3783ba07e259acb37168e2ccc0a28b34968f052c0a38b44966f2d1c5ba8149166d3cc63048053013a161a0f4c28303d13cbe08380d501a22d1273ec03d1cf93cb61d5805a9e57019410e4f298c162f2c73d8bc89e4f075c29282029e4b1d443574f2383ae0872790c59717793c7e02681069e3b013404a865902193c6e05c809483d30a4c0f482ca8d9b1da43664f1989922f4278bcbbb0a4a301a331c7630cc53c566048f0f183d3c4e3b186bc9e23070c1a54f0f882a3be2786c177028e025403a866d0ec21982785c0690072021a784c60d14653c1e02a8f058c26184401c803b02e139a62038e688caf1bf404a86570ced3c0e33880949e03165c5e64eff8ea21bda5dcc04f00a22ee2734c0690c1639a277ec35108ae0e3277cc60b0c121322770c60b07fe100c5ed8e7b17b13b660358ed8985f39ec6064bf7807a393a5b0c03b00a51a56037867f880e02aa33dc7510cfd196633f87510ce1193e031806516f519363b0867a8c5b1d0c34a40738cb218b45d680731df22f041078c350072015c1e08c2e8c5b01cc0218ef900a505660ac8eea80e701cc04f8bf680e72d0c3168efb1dde2e9405780610c261844039823f17ee06740cc819518622dcc5c7816f028e19340898b608c9b03540268ee10c12041c33d867d0c9a193c3528691036e048c24f893a97ef18b477d825d0c1a18245fb4b6196c2011c73f4bf797ee0c72347c7630d2101ce5a1862d1df63bbc5d280af1dc20974030860d0c161824117822d175a009401480311dce2e3c0a380730cc219343478efd063a029c0ce819907b630c45b98c1b01aa11bc0914efd8c5a2fdc77dc6130c1a08f4120806d04c63bd277cc62d0c26183430480970132026c18e8277017608f477bc2411deb077c11646f38ec21bca779c0951de31a443b1866e9ddf063c306860904ba0cc418e4eed8d4a06da775c60d0c1604f6035813c9dd302ec0294ee7832a3ad2358c6810e861ac25fbc32d17ed07fe03681fe9cd30f7c1eb46b380de39a232ac6550d653b9601c80529dbf02fc13d4ed98c1a182c76f41ff84c608a20fdc1fb003607fa316ced90c593b8e1dc80589dc305d4306860b02ee05e45c78b7300d63b7e06f81409dbb182c20083fd1db7304c73d8c1a9db317042d88c2f1daa01641e083b90a213b5e133874783ba082a32dc65b0e8d3b562e085b1007a00fc28b4ed39c6217b2768c01d005207e2767c03f07693ad6306860b1c6701ac0a0465f8ba638ca32cc2a117ed18b675a860b131218244ce82f11d9e30c431687670eda197c32c87110e3a30bc26f8983108625dc5d285db088e117408984509d9f182c4c486091d9e267275ac60b131218244ce898f093e3ad46184ecf8946260a754c4210ab23a320f4cea90d99079e0f381e90b993a4e17584991d253b3622887170be2197632e875c9d97069c2684ec980fa0fba763c5d30c553b1614a8ec38eaa1b163b286c49d731d5c32c86e506453ad64c182f109363ae4184899d0bb618ac3b3865f0e22210c4bb8eb51d8311042284eb985e2263c24d89611d7206c44214ebf8bba0e0c22d4ebd8152131a75dc5e30b9e191416086029d73134475bc7390cba1b9c1924eb581e2251a759c1e100553ac60d884d09d5f134422087371d5b1c542284eab83620c92363c6c7064a19643724ea98ed21b0a753c57307063852752c69f0e2b1d6438a47218e421da434d4ea38c12177c31c468b8cba1a2a750c7111d3f1da4390471b8ed21c6a74ec60d05b60b7414782269d371d643634e99804a009c2834e97893201f40e0816e9d2b07b413282269d2706fc03e816e9d230bac3104e8f84c2089a3a2c7670ed21d12746c5ed1d17133c21ec7570eb21cda21ac435013a10f2744c63d0c013a1e220844e9d0b0064013837a9d070b6c73c806d03be098c1134e8186060b6a73fc0c500a539f61e080589cf701bc207835b07b50b7e30682e505bd39e630682de9cef026404e84c09ceb066c2604e738c121904738c2e90c4139be04e80a7039139b637c81e38e861a020f0c1e103c61732735c40f072139a620883da9ccf032c732c3bd00a9398e061818d038d398620c80aa9cbf03742264e5d892a0faa72dc191098139662f086049caf127c2694e55818606340e44e538186014a728c0c307720152394c7610e51073e24a83ee8397073c04c81ca9c9f0efc02b460788be181a726c5cf0c0d392e2e785df0c053926205843a9c8f18243068a389c8b031402b4e438776015a720c0c91c7f0cec13e44ed884a1bcc3b0870889cb097c2c444c389da139431044bf8986029c25f44c58322138420584c49c7b10241d58392876b031c1da80548b87170c2da8e3b89320bb43104e398b8616d41758e378932188271ac265045110ce24a8620885710ac21980aa9c6717bc3148e318ea638be3b487669c5b175c2f84e2b81ce04ea714c49d088e11c255ec4211579) (q (ReplayFast.packedGroup 6 0x2ac00f8110878f2f2c5b68bcd07e62ebc0278b8b0c9e106420b83c7012a40160598b391f8f00e477443c797962f241a88b7b17a211bc1f9864f078e19ba5c5cb8b049e09345db4b8b97162f12357c417177210641f8864f012a19c433987510e861abc36d90051f8e0274803c25f04f93f1e18f84171772401c7ca8fc716f1401e20b8bb9176e3f1e12f860903ae3f1c10150058cde1d8c3488bc517962dec5e88fb788de3eda801c4191eed40062648c189f4f0c840da4f919f223e9c5e14ffd97a614945d74b8b84a62eba5b6c40d1eed06260c2818916da3b645c54b0d976e300c30585c10b72153c5868bf89fe3182c2e085b90c120e04292854f161e18947f84fe38d1e1bd2617c60b185d3b867708be49f973f2c5e94fbf9fc63ffc7fe900114563efa800cbfd08122fe2515c60b0c121834163862514553ff67fe8c230812304a7ffcbcd08122f227fec40d082e30227fdc419081a307a7dfc60b0c1a3efc5e84ff98c1618243068a2b1442128450e4ff797a210545e440f9809203e27fac18103062ffa7f9c4cd15fd3fae6018bb70c1617042dc83811fd53fc660f8bd11fdf03347f647018ec61c027f6c06d04b202aa1ebc06f07ad3fae2a78b0d8a4a2c321e3c7630e020f1a7f4c09d0b8a16e40e68fe786760ada7dbc111030202a405180630c1a009406780d7045a049409182c71f6d196604a865902113f9630583db80de0f6a784c6090c1a3c242b98a389fc7102c20a8c089f9f096c0554bbd977a308a7ddc6bd0e023eea5dec3810b8216e43068fcf17793b761348edc9fc30c844fe4f778c123dda7eec6091fb9087e35e8063043d3f7e04e80a904f53eee0318fba9fbb09a42c34fcb9f962f327edc0a909913f6620584c89faf09241298bb09fab182c3048fd3883213227e8cbbf186217042dc860d181a3f3e2a7852514653de612c8f78980701cc6014fcd812a19b43b0866100ed3f2e2cb8bc29f57189416381831f553f2604e827c946b306c2e085b90c1218342a78f17146928be60a86110c12183c30684f5173613345174fc78a36160a7e2c26b0b0d3f0e306806d04ca08b4014860b08260f6a7e0c2650b0d2dce5b98fc118052da65b48bc917f23f0606a82c702493ca633787630e020f1c7944fbf858e289a7dec60b0c122f145c98bd117a6189425681a7113d19de33b80949db730c42378eda9f773ec41e44edb8c163b6a7dcc60b17f22ffc73d846f17f53ede5c9814516913ed604c80a504f52d6e5b68b5b168203540a481209f67182c304862508de249a76ec6091db93ec612782c7043f004c10f4faf858e27f27d6c0950ce61d0c36d82fa9f5719cc3a186db05fd3ea63368094929f0c84163894e9f4f3e441248bc4985f30bc60c4fa5812a19bc3b18fa38d7a087a7d0c35107953e7e3058609178a2f2c312846f161d3e7616382fe9f37066c15f4f99814a161a4fcc4a313f13e5e1a9837a81ef011c07b4f95858e0bea799c0a7014a3cca7c9c6110c1e0194030806717262ce45e58f291cd2115c27a8bcd099a1fea7c8c24f048a2f5a76ec5430b1510162028edc9f1f1d0c36d4f8d87fa02527c5c67b0d253e2612e82b68d831cc43604f878222066415b4ef580da3bd27c0cf81171d3e1638484249f07066c0884f81858e2f4a197c32f05853dd60c080631ee93dfe06b8f7a8de31d443784f7d83be08f27bdc18d02211bf636f86fc9ef301a4306823104513dde12f85869eeb0bec09086dd0e621a5a761c5ef1d863d0a7b9c0430466077c0fc4f718ec63dbe33780949de30b1c04a8ef102413db65e182c717ad2d8e0368b629ed71e041944f69858e086a7b2c447093a11ca7b0c49d16313d3e12e831c968b02945a24f4d80ca086a79aceb51e5f03640b94ec585e60c8a5c6c6130c1a090411f8b7d84b208b25b1c60d1ed11b3e3b286ce968b026413e41f396c62df40f98b450076014c04d80c71e6a2e1c2cb8b8e971300ec7294b7f8bde2dde1418ec496c707cc5a28785807639fa3c1c0c904f919ae38786df0cd519a602380fc85f31b043988668843b096c13e41f3843a2ddc0f980eb0c12183417c803d1dd2014c7298b3501360264479893b11ce0c741798b808f031d5c37241e985e607a210ec21d01d63d8417cc6130c2205c47828ee8843b07cc304860d135227d44d88b7f05e60b0c5c082a116f2083c5c685fd171107ce5bf81f310aa08745bb8f4f171a0be4062878085f3184c3078b7d041a1e0c5bc41f396fe03ac309860f03e603b410e8b7705f22df4106821316f22e343c1c2a1068e030c3c0cb890d030f0402d42f98c26184419d80c502da014c76a8930843b2dfc0758f4d1ec907ce306885b03e62de410e8b7703d20bc47b2421d841a22ac5be8ed51cfd07ce3c1860d10b61e143c08609116a2dfc07582a505422d8c5c081851e5e0be434087430d7e3d945bb81f3043a2dec7b4c1e504c208b27b2c6130c1e3d947298e7f068d3d9e2ad85ee9ecb03ac3098611008605c47b1cf6110aa273c07788da9ec33d8407680f112193d8644580f310653d7e11a827a8d771d2435d4f5d803200e40b9813e9eb71d0c3394f5981322d827abc4431d99197632e87169eab10f42684f5391ce03cc50c45ef8ba617ba7a8c76b0e471d943914f4f8b6217042a8851313d53d365a2832f16ea044c1518b629df7) (ReplayFast.packedGroup 6 0x3c3c7938bd892a3184c08f895100da09943068229045a077c120801b1dd127e61068ba892b7184430586090c1e18345ca8be1017611bc055840d09ea2f742668a5914420bcc58149518c1225444aac0a71f31253e4a78b9092a3047c7eb818100c62e2c5dd8bcb009e075c16389f9173a086e5e58bdb0c26184430586090c1a08f459f80b112aa086c4ad86bd0ec619bc04a84a5183213144a849f997960b1c5ed86130c161824307834717360c847e9860b0c1a27ec30489ff13f230625c5cb8b18262f1c7e38c34984f11bc01c8e670c1618242628c26986b0b1c08f86130c1a08f44ac4c2f858e182c30484c50c2618345f08bcf88de28d411c8954978f032c5e381c909d22f3a609cb8b081a182c30484c917992fe65e18b391726051c19088f28ce719cc04a4bcd8c1e184c08f83471f8e2cee30986110c1a08f40b78bcd058e2cec5fc846f129e2e825fcc60b0c1a255259dc60b0c1a2e5459d8be1028e11bc4714bcd8c162f0c59c8b9317a2051c190846f11d92e7601c8e5292a30fac4a84b8b823e3f545864b0f87e63c6a586cfc70c26184411e83eb161a0b1c3068950961b184c11e860b17a211bc4b84a35807a394a519c93717ba2e7460f80b51f1924de1f98095017202dc5ca46918c1e184427a860b17862e4c5e88bcd064211bc2668a58823f047c0f9421f831a0afa08fc11f0d2224dc10f441b88de28ac20d4937814e02642e085b900a6016c00e83b10a8e0e62348cf33023d087e08f821f17f616e45db80a71eee300c5fc85250b82153c30986110c1a2c34519846f023a2ffc49a81911eb205b210fc5b9023e171410f82bf014e3ddc60d8f170b7217042a786130c22182c304818d033630643128a35161e0b1c08e8bcb126e3de40b7421f8b72171415f811f014e3ddc052809f0c1a06340cd8691043e2e067cf8bd0945f033420480aa944b0334357c40b0155047e306811f00da096410fc22d018a062600d8052823f17042dc860d043e06240f981811fea2edc6018f0f0a9e2fe45868525023e28ca0c4c6af1702400c0c446afa0063fd21e3c03900ad087e2e285b9057e2e1c1e386af03e6087c5128f0f070203145c5860b145e2e5c7dc8b6d07563c1c7948923028e2cf25b6cbff172e1844305860f09ea3fcc5fe4a2f9e1e0e040f9864f058e2db46098bbb173630bc02784050c4a28bc7d583ab012a3ca40578b3e98270b1c78783810c1618341ff87d1144e11bc7dd8ba10ec619bc04a80af016e2d0478a83ab1e512db61638f0f07020314305860d174a3b6c20d83ab1e0e3ca447181471685106e61886110c1e106a512ca2516da301e5e38e6296db17142dc8fe6944b16e42e0854f018a18345128bb717f2300c7f585251466047449a8f0500a528963058609058e289460d8a350c4a4002512c60b0c121324348c2c70c1218343488a390c4a3f42348c5b90b82153c06286110c1e304c618846f144a2db420dc4f5186a308a10fcb87078e1abc1f8809d1716193c20d8f0f08162ee43488bfb1776301c72a8c1b058e149404a866f0ce21d8c3a8821f0dee0e2471fc39b00b51a462dc86af0b82193c1e3841b1e1e153c5dc840b09360fc404e8b8b0c1a38fc5db8bf90d22300c1a88525012a19c45868a330ea2047437b893507120e6c7834e3f858e38fc5de8f149c7f0b1c2dc85c10a9e2ee41f8860d1c7e3eec51987630cde025405b8b910a4a2e6271fc3f117822e940eb80b71f49106e20d8381081238fc5fd8c1918360b1c3128a2e9c7f183c30884f507e22e2c71f8bff177e2e8460f804f016e3dc47dd4e3f8c1611bc7df8c351fe62e5a61ac60b0c1a0b1c5158a21099a2e9220dc09d0b8216e42a7841b083a2db461a8bfb1832306c1638625146930d661a8bff058e3f4261ac5b90b82153c2378fbf161a2896305860d058e28ac5128bc10a4230d25b6c3bf0ad63b5402b46af96da1aba5e3cf051ca52e1e0888b758032394a5b6c0c904be17142dc8e3f056d1abe5b68b8b178e2e1c5ba80b70d5e3dda5e3cf7716da0f1c5c584190d5e1a4472a8bc7174202dc7fd4e55982a02dc5cd4bc7858e183c30884f508de3fe2348cbfd016e2e5a1e3cb8b0c9e182c3048bcb16f62ebc062804f078e2f4c1ff8691178e3c6404a8fbd018a2dec308860f17a23e7c729805b1e0a0eac1d784ef1ca93c6630586090ce61d0c3978f1917962f4c1ff8b7b178a18942378f9f095a132c72a8bcf075e3c1a5e3cbcb17a60ffc5d7804f1716182c3048bc7012a3edc7dec4c5200a2f327dbc0c5179618443078bd108de3e7c1c084091f7e02cc59c803900aa0ebc2778fe89f3f2f4c2e085b91792153c7fe8f9e978f2f4c1ff8baf009e03145e286710ce61d443a186f70e5e2f1c7fb83511ffa0e241cd8055003204425e3c3ff0c4a11bc25684cb1fd11a465e583c717a60ffc5d7804f018a2dec5c5864f17262f1c3488095015e3b9459c4f2980723912348c60b0c12132433987430e5e19bc3b1869117262f4c1ff8baf178a2f44312846f095a3ef426681231fe200447944bc797262f2c5e983ff175e013c5c585c10b722f1c04a80b7179a3ffc20584091ffa2f442a78f9e978f2f4c1ff8baf009e031433887510dee3edc5e88ff708160d447fe8bcd07120e6c1ce8bc700bb00fc02e4fb78cde1d8c3488fb717890f1e062825f078e))) (q (q (ReplayFast.packedGroup 6 0x30c5b186130c2228d40298239007600e4782803f16a209b459e421b80aa17142dc821b0456301c15c422b818618442d885b90c1e016c0298f050396071c161845f032217fc1df84ee8437015406183b5058e047c5b1822b1f22060432786130c1e183418f8343146a014c11c803b00723c1410d82a51f2a1b7436b87310ec61a5c2028b53167e052445c44058c16182420284c50d7a3eea202c2c703022d6c2378a2b16e5086e08f80550186183c11586130686014c76a80390076006c02d839b16c628d418f83b5058e3e440c0864f04d21f8410587cf0a360a9479c8f950db21b7436d87510e621d0c37b86970d7e2d6c2028ba903aa086a202c1811f620ff4237838916d10ed602a811f16c608ac06186130c2228d40298239007600e4782803f16922ce4136c3ed029222fa115c055023e087e5b18613019228d411580c904b609ea04ac18d0155015608f8b630c261f5402a8bfb012a087c063826d00ae00ec01e80391e0a08e459a88ca84db300c5eb83bf0809087e02a8bfb023e1f5413680958c1209a479e8fdd0832087a02ac60f0c261f541a3811f16c6183402a8bdb173628845e54055823e1f54337841b00aa0b1c33880c70b6217041da8057077e144404a43c783ba07f204ac2c71e910156063860f0c260d1c5b18f9117862f4c5c9832100aa0eac1e38b930c2618440b78b03167101565b18bc317260c843e68bd1016a0ffc0c0864f0c1618245e48051012a19b43b086a50fa201a402a84be8fa3184c308816f17f11f36305860908de28e235ec3f307fe308a20dc11f0faa183c309834716c619bc7e582c70ce2106c029860b0c121a4604c809d0991106e348841b058e2f845d083210fa119be08f860904d23cf433746718c1a00ec01c8f05166a239a337c11f0fc209a43ea860f0c260d1c0c08b631f22193c3048fdd01460274053841916761a443e6895b007228cc33786710ec61d4435e86f71f62160c5b187e10f9a146c29989370736015a49bc937071230242cf8c10926f0fec1f98c088f9f18343e747d58faa047a3e6c60f0c2213d43068051179230346048b99058e13343e647e1882e3b723eac6130452031412d8b6304f608ae772823e845300f473f41ad80da38d208fc1f3023e06b41148bb717ae28d41068ba6845306b408f8bfb00c62e5c0bb82291e821f545eb8b97016a2edc0278247012a19bc3b186bd04da031c1df87e100ae2f1400b822a8fc3091c79147d598062f5c202c595180108ae06386130c1a0efc5fb8057003600e4120822a84db300c5eb859717f908a611484190c123e6477c42298c1e184c1a38bff08de2f5c139860b14b9087e5ff846f16d906b608f8951035a087c11484050c161824262826d1e42182c30484c5146a2d0a136c26d032217042dc860d1eda030c3ea80ab1e1210542a74405880a2f9210fc1ad023e087c5dd8bdb146a27e210fc1ad0452087a202ca350fc108a6036860d018628d4029801b00722e34115421f823e06b44a88405043e08a45d78bbf161a30d46138a2a843f06b42e285b9043d08a608f8951035a10140d683ff045202f40348951023e09b4305860d015624dc1638b0d184e289a49bcb8108122c32114c04f023e06b411489511fae06040318f47186a2ce45c080b101862c342048f1901291016309860b0c1a3e045e78c3084532f0c6178b0c835b254408f8fd70c2617142dc860f068e08a40d68bbb17b62e6c0278321016a10147cd8c18835b08a42e285b91f3606b23f0cb0f178106b63078613023e0d1c4a88bcd0fc22ec45ca8ee117ca2f8402781ac8fa318344fe42298c1e184c08f834712a23f5c30586090fa22eec5ed8c1b1736013c19080b5126e101460c82291736184c3088b3f02de2c0a202cb9b1836060403186130c22182c304860d080a189404a8a6113fe19b408e876111ea1a94782816f037202ec2668c151cca305a49bcbdb17360c843078613068e18347d78bca8fa3047c4a887d1126e1f844a7860b0c122d042648bc108163c825a0c60b0c122d04114c4c900da1834054840b045208cc5a1c597041a2eaa5a0c60b0c122d042644055899602ec01c81b9028602242168054968301b430680a9045208cc587c20d17591f8608f89511f8e1f8251cc62514c11f863078613068e1844304816f113e026c5a08321161e28e402787e10c4a2efa5a0c6130c2205bc5d28ba11f662d8459a4b0f864228e41ff81ad16822c0e0a388f29473182c6188b4308de051c47649378c1e184c1a38fd70302018c305860917622e547708be5009e06b45f0894f007202ec264804f081610545ee8bd9126e0d4429286710ea21bdc02b839b0711253e30586091fb6227e03686130c1a3bdc11441ad9fae0604031860b0c1211bc3128a61113e06c40d684ad012a3d6c39747d1823e25447eb818100c609b43e88bcd129e01a405d80ab07e2102c20a8bb914720b1c5c58b0f0cde1d8c7dd4a399e022f4a4a7c11f12a2183c30983470fa21844306823d02de28e44a78bcd0c1618247ec811f12a2183c30983470fa218440b78a39179a182c30484c903ae013c1638fd70302018c20a8b030ec619bc49b8b8b977a3022581c2c700c63e8a51cc613047a2e4c59c8321028e22ea510c2c71fc11f467eb86090c1a2ec45e18f6d1dc22f943e88a390c4a3eec5f087630d5a) (ReplayFast.packedGroup 6 0x160a784c4fd1e112f86289851100962f8278bc2ed010a08f21bac36d06ea00aa78ac5e11e1f19143004f0d81de3b02784c5610a213a0e051809700de01a47414f07885a13e2780c069003e005c0358efd81fa05c277cc49907d532566528c95028e3112776c48f1dd93bde3628f4a9de30a54365875f0be13bae175806900d63baa776c06f00d612cc2454eeb892e070c0b74ee988861142772c4511dc30a5476ec6cb0e313b6e034801f002e01ac07e81689dab005c01081f89d2b190431d4e8f8a561732744cb8d047d3a0e21d83ea9d03127c239465d8cba1142636c14b028a31b2735c0a1012e09ea733c14918f5399613081e50415398e12d87469cc307ac0f685cc9cb3186430a860f051e17340f68e789cab17643144e53819239460c780aa9c9f0324725c1910155391627484629c87105c1cb4e35881210da3b3c7670ea538ae0258a38986b196c3ad4c319ea211ca617c46f07950be603a82f91e99309e03682630155308e0728e328cb3013432c4c1b809600aa60cc63f0c6d305e0618056982b17a42e64c13880614741c4427f81520274105801b00ad09e613f809b04f1304674d86e4981b0c0414482d898131264042817293db156c4f64c078e22300e7178626980312845ffcf4509a22ff639c877097f71c543b641018c8a188207dc101003203ea5fcc5e30bfd0dfe20c858886f30de400e837e97ef03040454be5808a0f845f0c35506f52f7624f84d088f3128c23c4bdb88821c4c2274bd985e60b325ebc5c70a261444025835706f51b463688e9b1e952f4e0e18344979f0bc416d4bcd8e2612845e4c735099d2f1e280802a88eb127c23a4bc580c6019c5d58bc388863ab43924bc18ba218825dfc1b109a92ef628084ff00552eee228844f01d60d940b983ef033e107426a4bb985ca18820dec1c1037a02aa5dbc0f302a92ec6366869a859f0a0c1674baf80c601840d581528eaf1d5c2f84bad882616125d5c44308ed2ea603480bd01552e9e00c81f8974b126474982eb015601a40b74ba1892212325cec353074a0e425cdc3d707b60d540e74b99808e07f25cbc6630de91abe0c880cb0d5d2e5602684570e8639b40864b93805e01340578b93020e19343304b93829601d25c8c24906420bea5c6c5d103f92e2e12483211f592e0624b817296fb00e40444b758326037c09c4b7389021b5a27bc09d0136161a278c4f70c2e13c25b6c0c516d300fc7214b5b816600cc03b4b53827204f4073848696a3010407e4b49877a016a29fc46d098114e620584c6855314e429f85cc853f0a7c1548b4386be0d742e6433f80ca093c7784339867e0ce43104b4188160ef421d4471888611c259ec0cd04f92cee1fb86fe89c313840e64335866a188259ac01900a52c3e198825d0f052c361638181024128ae0ce8a2a96070d341c3416b833205aa530c111004e0e42353c1b700ea198c3534a3986b20df2519c415073128ae1358e60944310541cb49ff804a03f2164c283059127f60638e4e93f310241c8495b846e18824a8c5fd08cd253e22b810c926f1bfc77648e78c6a132245cc03d00a51f8629087d5869a0e223e8c6e906490d661ac83570b991f3e0c186fe8f9b18f472547698e72133a3b2cf5902211d8e06b8110857b17f42b642b5856a16fc15e476180c23f323acc0af1e191d460328f688e9f126c7c9474d80ce3e823a4c0511e4d1d0e1fe8efc8e831834741410782f2041a39fc60d1d01181e2e786068243018c090407780c201da091c063024504960318124871301441c443c980ce0f221c3c051070d0e36028838c871701441c54203809e080a086c04d02190426026810882170134085407580c201d203cc06100f10f2e03383ca8e771d6439f471d8eb21c7235cc7590d711a263ac86888d3b1d9434e46518ea2194233cc7510cf11bfe3b08fa88c971d8432546eb8ec21bfa374c6eb0dd11b5637586d48d971bac36546a38dd61a8a346c6eb0d191ce639d87388e2f1cec38b46a18e761a82387c7490e81194e3b486528dbf1b7c387472f8e861cba355c7430d551bbe3b186ee8b5b1d3c2d646538e9a16b200ac6530029194632880148c97192c00a4731858e060412782fa8e0f01b474a46f780da3a3a36ec5cf1d111b6e2e78e5887a701bc1e9408b80d2022a289c5d10a250f5603783d487b301bc1ec422d80da08b2113c06d044d18e6304863885b7183416d46378c1218da31dc6090c7517fe2e785fe8913182c244448b8c16122a246c60b0919121e3058486811301a4044408780d2021a288c5d10a2114662e885188a2b174428a45178ba2145a300c5cf0c0118162e786048c07173c30142e18c1a0b8216ec60d05b90b6630682d88daf01ac715413b80d604ea09cc06b027104fe035813e843f01b410f46bd86b639aa338c03d1c8919be0638bf68cdb00fc728464f8c7e18820b5c26b1e6d05a60b5861f02d116c627481ca898b064426f81c88837137c0e544058cf61b621a4c4df06830644263421b8e621b720a0c3490c320d0208fc6df0e0d015602a806b0c16183408f818b16ea050208fc055080a086c309861100a63ba404c811e880b03647ac8eb4820f03440898106876b08fc136c0bf04f908ae03581971449087e3068b7c843700ec03586130c22182c3068f5c823f05cc775405583e6086c08f8055043e)) (q (ReplayFast.packedGroup 6 0x14642898377178d3bf6173849121560f3c098902d0912171c2e5874105b6145c1f0837702de3bf478d46898dca1a2408c50c188c617fa85fc0a5038d208e07888229dfb01f477e50bd8dee408285dc07102ad42e67708f90a16f1c643468118a16b067c19450b38bbe18da858ce8713b140b624982e720593d6e1b08f5aa15f0b8c144830105b542b607990738b4641ca855c44b026e1222854c5bf0e7d429e20383d4a14b0c4c2f3863aa14740a42294eaf89423aba850c03f07851f463e88772a13f406c11c509d81e62f125dcc60d1771426e0d581a5114142662a685f0a12f189c2c784cea12b0f6c20383eea07f40fc4775093804e0f6a848c4a115d51d5e2e98756a11f0ba4080508d8c7a40da7decfbd0a31422e12c822ca1130094013822d01520f6a83ec0a5014e41f27edcfdb06512f263918bc8a10f009c00e80fca10b0dc45c15083885e02aa840c5cf0c8618827b5cf6b0be13d5e0788f56a0ff03ac08d8170977712643aa875d0e261ce45dd4f238c7e3c8a0f6c1ed03be144a83ec22d00520f6a83dc5590bd941e61b88f08a0ef0ae483ac19301be04ea839c5f1205f1d543628713205d3b7676e84509d433a847605071819610ea7d9cfb30be541be1788628a0d7157c27e906aa0db40f42284c358abe30d27d1c5d91f4514a61068528a0d717842a24a718ae629c2834c57315c5419e07980f1106d15362a68754a0cb03cc0788820a0c73044194504d88824132830ce9f0e65417e00e81fca0bb16bc3104ecd88823b3282dc277048104062e78100a0b302940e6443d887a17ca82bc4d50b3a0ca282ac1df0a2d2ffe25082f303562ffa829c0f31d81414638b875d0bdd413e216845f09dd41360798ecca0970dc428b4ecd8bae3b32824c37307dd411e1bb81f70a2d39562b98e54a08b0ddc1f7482d81e203cc41650438aa615cc769504184b209f281fc1a710c940f676e8298a0770794130822ca073026c04c822d004a04e281bc5df0c7540d606c80fea05f1144814c5ab052940662508ed2a00b2e7c2668c249e7b125c79e40038492000a353c0af0d4d0cfe0c0833e9fa702bc7e94b95830e2e527cec24f1f393fce2e49018806300c403b4f6983063da27eac0b300e9394e12e8e5288f3111c23c4751849e1d423a6c3fb0e991d2612887488e8701443a14fc3892640ba7dcc3f320092e3e0cb8ff2970b00bc7ea4b8389323ee25bdc0df1eed041e02681068e7f0b8c39f46078c86181a5bcc0630c16019c5c28e7b170601945bd8b6316f23f0c5c785c10b7240a2819c60b0c1a04fc013813d014e0f6c0ca8054a03b190480e4005832e00120edc63d03b540c60cb8b729d4718f4751502f8262122a816c1310912172c73c42cf80c60194167502b8832099405550298a4a153c40a5027882a2e720aac15501e61fc2812cbab0fe1408e2af86010542151a810c289056d407e2eb85eca03b0c2417c501b804a00640fe501985b60b841728706a02f172c15d4b37807a2cda7a8c2650b09399e0eb8f509a6b18fc31d4c6f98de399c69a5015953e15cc54c50138bd213f42a25011818a09f2807ce79045e1d0254bc55d0ab62a5a002c0e7000940361de8f4c96fb02ec5be500b8b9a0d64804c50500553b4e2e98ed30c4d40161a783ca9ee314c47b846f783ca1bda801c0c30d01160e01b83a306d516062c080a90b05400612d820a9f173e2c0924fff818a1a027fec05b00b202747fdc01d07213fe62f584669fef110c2274e318c4e38c42f84fd3805e3f4a7fac4db0a7d3fce241813a89c7138c21d4ff183f2145a7f5c5d11ce13fa622685cc98df052c0a28c6e9fcf1ce426a4fe1865213547edc7390dcd3f662de85cb057d3f5e0c3845702113f460b2862089c7138c7e84fd5829602bc03a4fd382961a9a7e8c4e70c410cd619a8b3c986b13f4288433d986a168219ac33d06693f3636582988ecf1d9c2f741db8bbe17fa0ecc1db03b2194a7e5c6f91dfe078c781800902113efe27e85129f7b15bc2b68d3189fa145a3acc0630eb131de38086ac8a9b1b1414c45498a9a16ec2a44c6b98d634c40a48c7698d7052c0a28c6a9f77174c3134fb9810a0fba7dbc2f31d8d3ece3aa86c505252dde5bb85f28dbb177c36e4fb188823afa7d7cb9700e93c3e2f182c11e1d3eb63628fab8dc63ea61398328821b080c358810c9807300c3994fa58ed218aa7d1c5730c4d1da63b487709f430c8c7cfc6e90ee530261768c089f37124c3104f9981e23e447cacedd1e953e4e27e854a9f2303c47604e898c3a3a225c8c17b17213e3611682271f030a247bcc2e505b53dde0c981109e9b00e47a64ee3807e3b8a381c6f10e053dc620b83928d83029c04e81cc8d2f0d541e942f98bce18e2002c4811c65000e16380050242000c00782f8800b1a5c31686c10cce1d4400280749edb0b9c71b4f6988de049217cc24505f13d760bf80d502193d6e1b185cc9ea309341014f4d8176015a7a4c0470a2d3d1e38a86e49e83071421884f49e7b0bb40b78b8101b238ca79cc1bd1e4130361718c0c9397272c799cf33105e03c44844f3381da03cc44349cb90a2235c07789ca9e531c840a94f278c1a0b8c3104f238bca18da772c5d50bd939c63238e708b4b00ec02c45a38b4616947724f21892e13d274ac5e706123a5278dc18f184d3c66304807304d6) (ReplayFast.packedGroup 6 0x12328c7c5bd0b7e03a28c6c6930cf63d72045c0bb0115000e0588002a31717242dd82b8a31315042e6518785d6070c5c051858bd2152a8c1c50103ea144a82cc09b20b146060c58e32a2ff05cc0b7917d81b219a28bdc02b025a44028b9c28322e545e60c79159039945de30c8172a2db01bc8b65175833a0b6a8b9c2f3059544ee097913a9e6b188479a816ea2e3131c2454fd580663f528b7c1951c652e9e0128ba6968f05bc0b9806b1dce03645a3804900aa45b61aa802a87b30f6427f83550a2d04260688108a2d7098c1164ee7805200943058e331dce029c8b4cfe500a93e1e7c382ba8d8f1b1c149516784ce082a8b2c2f3064938161e883e69aeb35d470283211ba537766ee91639bee18946fd412b825612228b0c5bd21d1457e2f491570b99457615d915b81c617328acc09b01320c728abc28b051a00aa8aac2690415454e6db8e07058e3532718c5d31c6145460cc831c9df3021477c514f893a225a8a6c04901f9452e2f19142a293125c840514781b603742e6514581e23aba8a1c28d056d45060c7831ca27f12641f6513d85e6395279ec1bd015601ec79e513b8896122289cc44907a944de12f8638879b0f3472e4b9b87d60f365cd83cd0d6542868508052a26b36fc6f785971bf544ce16182baa263176c38f8626a25f3e7c31450558bc2415274bc2e702620b6c18783111d2d4156321845f1f87158c2ff4c318bb6128c2238c310c4d3c1e321845f1e0d3a5e173905503da04c474b80ab079e12c47e1431785ce0c5c09482da9cb30c5472c82d8886310c421480aaa013140c804512d82620b6a5e7c4a3179d1c7e38f845ca257110c5e7c7550ea61c8c7178bcf08e51d5e7a287570ed944a633584248dd71bac3305127a1da02aa892c5db088e128c618862aa24718f481b91170981448608d816c83db07b44cc4c039806134288fc68d0e793f9e0d88fe6a23b030c0b9511b84ca3a8a88ccc110529445e31e8ea3083240da4ffc01b13fd445620884c0a227104c7ad83daa107109c84150f7826243da888c0eb08a9443e061805aa21b12742684b5182da2d440b74ee181e23b82383c60d0e0d440e2b281daa04713f481150dd88321302855c11309a12f3620883d68e972f34743462f884229da112c4a11f4507b60f690ab044917de39c874a844b07b486e8224808b01140b842258bee04c417381ed092618bc144822521a51d061ba85108bef17dc3a089929fef1bdc77ec2a105b11d064b982e705121d0408d863120aa25ec4d0898b1d021c9477e87150a220d947fb50fda20612322fbc97303da09e487285f70bf225941398dbea1ab0094014844ca17303c485c42258896435400d8224a1bb0c4c86e50fb813a131a878c41107a943460788ee883db07b44b950458dda0daa28ac4fd0a29402e24d863a9e9306c41944e8b9d1617c21bdc01b00520dea3a0c62f0e82144a60ac5d109fa3052740c4431d013bf628084ff21f93a7624c8081208918c624c801d01020ddc84a462f8b92140486a422581fa43da0f6d0e509320b9c11281310c6207b431982db05ba172c2e4829100da1234317808106ee3d240b841ed85ce089409886311d3a126426380a3079e105420c8efd17420dbc1b883770b7a171c2e5844b005639e437b81ed0a9e15b274ec09f1d393bf62058e5f879e0f9a318cefd1f85089687284990ba21834112836f06e20ddc86890f11cbe3a0c14790fd0c6200940f6900b0ad943c6173849921f64344112837706de43f42f390f08c630b9c14790fd05b218c4878c025089a43c2884c28f05b14346884822506e20ddc1b782e7051242bc6069055025204b437b90d10bd243f42b681eca2131924872505580d6008486a4ff181963b22112d0551fe2439424c82e7212a442403480810b7e18c411282d8a213126484a910900d2020487890fca0ab3fc482a510b82220ad282ad0e50c92126484a806901023034112d055044a43f2884c2e70b8e172c2268517025a1d027f8c029003a13fc7f85107884226ca5e4cf65093a2f22882c411082642ca881c411098d43de17390f705b6063c0b645598ab226ea880c2db05ba01b414750ff80d601b416e50fd85ce0a3c015812d21a90a3e1478291005543ee035806902e142a685490f4a1f30c0c1a250f782da05c405e81cca12b42541f64e5984ca18e2317c13121ca0f443178e5900551c1e16c87070b9943d632083030c7543ce1aa83d4a1e31744306828f0a021732814d02908e543be2af86049f7712843b48fbaa1db06fc1a350eb9f4218a2868c30105124342874c54b0a8e439e20b83909d3b02940ce8e9ca1cb17447b650e383c207e286ec5e305120b9c86e50e185120c4c16d50df85120c4c16c50dd85b60b64094812d0dee4342805c5e5201542f660683012179436e2508ecaa16718f4859454d8a9a17ca86ccf4515d9435e0d38150a123127c84850d59cf20b6c13182269eab3d542f84ec785120c3c16c4bcf9d8e046c5e750d38b9e183414485e30b99415682a8226a1a3044415f4eb99d7217b2867ce8b0bdd433614482e0a16b09bc85a4ec989323b22865c0f108a1415628090549edb18347b650c989462bba863c0f120e521660778858a18b16bc2d985449dc33b8422a50c3841a30fa855c289181a0c042f182c10dee0ada816c4a10c4d3b762208edc978f)))) (q (q (ReplayFast.packedGroup 6 0x313a2c1c59518850436628923318aa2d247208c4e801f0d3c2c1400b830a01340048f031e3a3c94007820280130024005810c9ebb080c3588f5ca49b05e4926522da45a313a8adc0e122b5493661b817b0562311a925c59318a949261518c44a48f0314055524582f6092437f524380ca093c7814fef848e09346218fef1881306e1ac8c1a98270e24609851b0a42315c61f818922a949062cf8c54a18748f491d90c3188548fe1738b80a4773ffc62850c387e602dc028806723be430c629817d099a1bfc384923aa187430c0bc8177186e2dec61c50c3a3be014403383f3016e3dbc38086ff18a20f0473e8c3d2186312c91f84cb1dc6016c6248099013a14fc7dc50c3944214dc861523f87e61c247718c49073a10928efc243048a091c1258c41187e477c62b523d873a312401f839b00b148ee1fa8424a4730e242908c54a46f165c621523583ca077491a82e9047d48d60f281dd043a08ea919d00318a148c61df805aa45f165c6274b87831a2e1a720ce41245b167c6214e41988a48ac12f8e40a457164c62b5229854a311223fc41108fd489e1508c44a44b08441068c55187a165c3378c4e9d1f167c6274c95845230f2633c6d1059514be2978e8e916f0bb403d8172911f319c64a483d90b2223a41cc839107a230407888b6907b03b40778940907320f440f80f3107104ae249812aa4470d3460951af882e46ba910c5d1078d46be8d7854300520e62020c04101fd487e20b8398a43b19647e5906780220e1a46cc831121603c446c48df832e11f409e4859a0ce216446f521b81ca04e28d5c0c723553f6e0d88fdb09a1486617580fa80bb031402e4e118746384290bc0c500b52f865f0837885bb01bc036806b05ba0b8430f85cb0919326622180ef08a131be6378c98a42b0b0c15c521389363a52011c023003e11328b8c0a3013e01bc0359170a42316fc2e48544a2330a0c88c520f834a03b4651520d888e11ca741ce8306e2464a639c06d00d60a2416f4c6b98d631ca905c097002e014a904c06d00d60c4c86652078e020f2a8ecc0a3013e131a7f1c06d00d60b9416e47438e863f8c7b44ba1804e11245d091d9090d449e17691268c9f1824327520585ca48141119108a40b00ac09b910089630f3c2588486a4070b5c2e6512f85e644bc8b252018906396a085c0d1021547fe2e885cf0add449e13b9126921f070c27948dd921e03c446e51fd8bd20afa8fdce951c9e4072854c191031642a287cc303222e423475182e30c8243e28cec2d720621c1a87cd19d21f147e618d811088ff0d8423f83daa3ef451c015515d856e0aec0cc915d022147d611182dea04718f48118ea29c9f10647275175832e45d201bc5d1006d349e0bf81831a4d47ce26681b8a3e300a4010801b05ce44228f7c1dd17313a362eb849d1d191c7e2ed871f0c5547b62478497027547ae30f823ca3d30d3c1e487038e060daa045c03901153f168b4835500a934ae20c8fc498cf47a46958c66a3d3052c6334c63829605146314d4380ca018c6a151e782f602dc33b51e58b02161420c863a9b1309941164d8188120e5a697cd2f1b1237041068da69a5f34bc109820f1b2534be6c082111af931d6320830d0c7531a66348149028a31d2634cc69029634ba639cc731895329e4fc8c9d803a015a64ccc51193a051c6564c97992e051c6534c739952051c64c4c6798e605146334d2b829234aa592c55b1649438e01e90e2964b155c59251e384160a9c0f351e185d605ba8efc1e50a66082a675cceb08ae33628eec5eb0add33ce0bd8cf2a3b702640538436a3b3065c09c4c6580ca018c63251d7822631125a4c0c71691475601e851103f9474e4958831036223c28e8c0c3031a07328e7c0c7077e10ec7a68435080e0fb28e6c64309f1472e27e91c98abe144a10ec0c50439471e01d80fc881f030c0e6435b881e0d6c1cc4fa19caa09cc7d048eb8942217e42f81b1035620a242fc85f034e23aa534d1c714d221ac0d388f4a38f471c49681a5114d471e0d881ab106d471612f8fc909c946ce24784b3091107e610381f8a1e3178c30050518882414422843638b8e1224246836321e142de85b84548d1b1a3438c472b8956048c347872a9fa3190c22f85fe8cff46cc7b34167831601ac065867e806f059c7e84015869e00dc00a51c3818613e28e0c3fb06a20e1a8dfc0d302ee048a195c333065618824a7c187129d46e68dc86e29dbb3b747a5500b85e2402a8decf9f22c943de24990f6a3770b9c16d51b98d9e0b2a8dbc11d1ec90b2e14182caa36b15cc6ff46538506194a32ec65d0bd946ce5ed8754a36309947308f8ca35f150c8aa504f892a413a7cec1811f3904260898108a1f3190487c513f810a44fa783c4951e0d00c60588030a06f18f481b513b892644ea773c60d1dcd2e2e0bd8b8a9f9701347e550238bc2408a084c179021146b601e8eb2a0c7418c7a5427784ee09d4055519b8c7e123c8cd50378bbe18dc1359036a35700ec02b51a98bca15fc31c51a781e63d2a8d2c4b909e9468e31c82651cb20b74072813aa34307141864ef1850603b4778519f879e121a8cec3431c9f097c727430d861a0c2c055519b896613d287cc2e321f1446688c9164a33306ac2685197848208fc13a822ca0b701ec82d5195807e01628c9c06900de0fb28c8c06b00de) (q (ReplayFast.packedGroup 6 0x104c20c840d0cee31346298c4f0dfa0d4422b923d070d004e0748c4324be004a074c0e9015206346258121187e023c61b817f019e002c12c825d1882311c0eb82c71eba1d240098c5318a21ab4257868f189e3fd40924013831a312c201808f186e05fc0498063009a19dc37e86750caa048461f85250406489400981d318860e2461e839b0ce103a60c68c4b0806048461f8525011e046c61b817f00c6013404980cf003e002c14680e9087e0acc33a86771e3a195437e845708b248941018c531886004c0e981d9144a0e2435a8c4f0742085a159c18d1896023c61b80cf003e002c05684af0156313c205840718a62e546264121804a0484159925f2002310a159c6b105660984133825b1882311c2a18c428567048415946b1831a312c00f800b07e2100c1fa8c57189e09a4348c0c7015504869138120883718d43484121824212bc0f1ce3d189d04860f18c5518a204847ff8c428243311c0f18c550a66315c0c68c4b0806150c62086bf031a312c0478c3700c605fc06780931e3a314422b8c53009a19d410d8f6f0d1e2e2c17d812118760c7c0a1841a8a870634625808f186e018c0bf80cf01263c74628845718a6013433a821b1ede1a3c58682c70e62050c5c5831f083630ea0f1cc4702360634625808f003e002c2a886b104d2078c1f883f50a85078e047818d02361544358826907fe14ec61b817f00c6312c0268093019e009c00c801f00162ccc59886750ce6086c0f1894f18a61064382862324e61322382cf9d05fe310435fc2c520751ac68c792110a8a171c0744395813a0e420c6c027031a102420b8c4f18ae31443588395075a492a358c18d0812313c628841718ae0e3c622859312a231520c6c027031a0e422c5c6b11ccd023e04781a98032038604d8052811f023c9248c46811f037c61c80e1019e0094178808f0d7e18b42c58419082606a4629458b811e48a461f80e301c2007c5998b310b1614bc62a800b042249622c5c08f01be30e407086bf1f1e0bc401288e70b1631043118f9c835331347b482c703511afe04783ff01be30e40c09229187e013c03180e301c2024c5998b310ce61afc1fa83f318963134154835a8d7f023c06f8c390302018c0499229187e013c1ff8673003e002c1f885438a8602aa1ffc01f001602b425780ab081a313a047c0df18720604067801f0016315c1ff80ad095e02ac62784090816101c6258c53189a1894237808f0e0a1d320d4c8e71881023e2578c4f0816314c2038c4d08de023c316872f024612b40a184cb035239bc61d43ff98ae037c61c818105e248a461f804f01c200944738c4103ae0b1c3a880630126033c35f8f130c5a3dbc092840307fe11b46258e7b1899239e1168f79044d150e0638c4e85670094105409381260acc92a8c568567033c2a1840d082e10642098c4f1896314c626923d056630dc22b894f1cda4702159c09316662cc406f80e305660ac462391b124dd150e0498243004a150c1168c41049e304a2a1c01f0486024c0138019004a2ccc598828f0a861d0e10586938a7646222a1c027003e006414782c50126090c06780250016038c22580e7186e0f6c61c8c4d0d26146c2a18c4b1fde1d0c4738c529fdf3de437b82e08d27162c1898f8d2199024e121801f001630fc1238c43248e30fc1268c4104860094116825518ae104c626841718960d4420c8c531fde313c1268c41048e310c1298c470126033c16282d5187211bc7b486930d323bfc08f8fb918922db491e92389fdf095462b800b081a3fba939c44b22bd3d7612a84570a4a3d72938c25f015609f420c8e94a4df093c620526d87f2095c781526b80160442298c53106b549a620b800b04be482c92342bd8a36148462a83c105793cde12f8f369e570944795526784be16127e5cfcb070d49960058243049649669238c428fc3083c1088c3d0ce2310a37cc3af0d79002e0058c4b24b23142257c0b724b906361d78c508017002c9324189873a2c0a005ce3d189e0fd40058c37032630e40318175031230fc027818d187602dc0cc8c4704a63c0c77f838b18a1002e71e8c4f07ea062461f804f02ea31440868c3b016e002c22b8c53033a065c6238c3904a6018c7818eff24ca0e2e1cd83c1077231543f08c48801738f4627810d187602dc1fa8189187e013c0ba80990016311c0ca8c3900c6499c2578f031dfe38fc1c544afa4ce38f4627810d1876002c623819d18a613341fa8189187e05d40538255049a091c62b8c411886485c1cd838b0df21cbc25786231f81499e6288189187e0264933400b9c7a313c0868c3b07ea02dc6288189187e0264129800b24cf14843408c54a4cb026402d52639cc208b2930c3a91b01497e05a925d821a30ea92dcc4318a22d247475259814e02641d78ffb00ad06260c4809924b6496402d525b840e31541e18c43042630f401e81fd09fa47547678e8e831302640528189041549661e08c50a4af09ec621525584ae304a929c3a90d79494622b838a871b0034620838d0a363992915c22f04f5304e9138c4683cb07941e1c0c504b6082c029802d007e38f46248c55189e0e8c062805b07860ebc62583f5069a304c37a86ef8dde0daa1e1cc4f18aa0f0c2a1922a812b032404a524f855e17341ac80e3089948ce1a883889c7b2d246284c9d8756327471e4e418b26) (ReplayFast.packedGroup 6 0xf6c1f4468f8c8e3c9a33bc0c31e35195e2f2863a8cab0ff4617462d81b204ea2c5c49f180512d625a812a8807488c20186568b0700f402c4553834a03b4831454985da05b22a1c3ef07d60d541ed45378bae2bb2281c0ef01e22352276c4ed120e03b44e444ed81de03c446944af80de10447254459885a073a202c58f0b3a16646ec43ff832e44521e1c1971c650e362de85cb05710e2e32382eb17a50e262f1835f96f60ae2039cd2b00e50bf62a989f0857b111c5e742b3833a131a13fc5c90b760ada130cb7b2199080e1358e5083cf33c40a38c5e83c70bac1a3400787ee02cc23781230d3218b408f86670796001c03a41d98c2e45da0ebc3df17ee007485341d3816e2cea0d4c45719bd048626f838a821b077460d400d89b63922005c1e704150026005851b03ae00340048c42801b078c00692408017003462a81d30352312c0068c5503b230fc290925b001306a4625800918ae003462a920b021a30ec005801304be048462780ab189a12bc1fa83a108320d446298389099a13b20f2c03f00a507660048c57001a3154905800b04d245540eb80ab081a313c91a859f24ad075e0068c5503a70314063922c8353003462a800918ae49a462181a9018e3a3a0d4c00918ae49a46218417001a3154905800b015609a41088c3e8013003462a80090a3614746258e41018e3272004c1d3189e06a46258403001a31547678c49073e0d341c486fb0caa002461f80c7001a31547338211041e31046218c3d04b248aa004c009102a06a46258403001a31540e98c4f1d9e31241cf834d07121bf4028810d187639946208251249a19dc92f8c431cc6075a004c1a9001a15c490580090a92076401e81dd0056140c2f4854483b315c400681a90a9231540eb81e50b05075e0068c5503a6313c7678c3d0352312c2018c49073e0d341c486f51e2631040ea8f2a835306a42048c4f03a7003492541a9801a315490580090352310c1088213187e30f401e81dd00560d4c1af91d48353003462a920b24ca043461d800b018a3fb49238fcf1882097461f806503ae311c02787e102f60eac6278203095e3c94936400d8352315c0068c4b0762024e7b8808f803a0162006c1a918ae48ec62191df1c7a313c257810d1876023c61b8179009a0fd462883c1001a475c8ca8e7d189230f40e98f031dfe024c07482bd187d074e0328c41041a30fc2998e64801b06a462b8e3d189e043461d90c3189a104c0478c370012002c006845718a6074c0318c39171e120c260923f1c65074e0868c3b011e30dc71e8c4f095e48ec62191df18a20f041fa8179009a3c0c77f80931cfa30fc1068c3c801b043461d808f186e38f462784af2476310c8ef8c5107820fd40bc800d03a64872006d23b1886477c0478c371c7a313c1fa810d187605e42578c51078200347e581d3873a465462441a9a476310c71e922e831b0ec429b827f072d0486209825f248d03a61fa839d0fa9024e1fa805b1dc6016404d8c4900360e741a6820b0a360e22047c00924d5004e0668f368013009c0c68c4b002630e400483f108020fec17e8c528013098461f800918a60634625800b18a2023c257925f0242313c62180a909b6097c12c84c118ae31042928e6718ee0f0a047c08f186e024c0bc925c8127023c61b8c51009a024c0d481d318ae03a47818eff04c230fc0c68c4b003207620e9c261187e0634625808f186e0134049852505663c0c79292250406310c0e98c948567002462980131872009c0338c4d08220aca17ecc4d0567120c1ed42618012314c159826118820194049825b1886497c0478c37009a099c62381850cee047c1e18675043602a4005838d18760c840c284c90c460bf21e1c01318720634625846d09061d34626438d8566098462080650126096c621925f011e30dc0268267188e061433b811f015200246298013187206346258c5109be0e2c72d8c4d08da1d32159c2b307860e3462b43c3802630e407380e5004a2ccc5988742871b004c61c80e7004e006400f802516662cc4105915f0a5a0f0c91b438b88224802159c00918a6007c0058c4f08161a42090c01f001602b425780ab0816313a004c009187e0484133808f186e061c0c68c4b08ae004c61c8093019e0acc78e806518820b5481d42b3804a0aca090c009187e0094090925f1886096c159c2b30a36082a090cc470242063462580cf011e30dc4a7867b001230fc0c38457002630e4072804d01263c749218c4104c203a462b82b90bce18943ff4121831a312c067808f186e253c34286fd0cf6002461f818708ae013404981211e3a490c1c64121802630e40738b331662497c621825b23c6146c15940098242310c0c68c4b0716315c29283ff011e30dc0c384570126033c15980091e390ffe0c68c4b011e30dc06782591882162c4a7438b8242310c0478c37030e063462584570126033c12f83ff1e3a03a60098c39004e00940328067188203a46264121811e30dc0c3818d18960134049801924be043461d922518ae048433b86fd18a207661c58058824300940328c411b12004c61c818d1896023c61b80cf058a0b54623894f080a2e42074c413045a04dc1ed4013824230fc0098c43041a30f41088c511cfa3152009c01318ae007c005825f07fe491c0098c57011e30dc0bf8063031a312c026809307e2))) (q (q (ReplayFast.packedGroup 6 0x48c2bc857b1de5085e4dd803713ce108420c841508163a9c20289f083df00dc4ec84bf13ea07bc4f989cf088200dc4f38855042e133c39a87370e661c4c38e8e2f1d82116c112902d01d603bc1c089f10ae2236c2b18f0f242243dc3a84217806e279c30589c3092216744a58fdb211e26c20f7c03713ce38b43ae8739099e00dc4f38e2d0ea61c6c718857b0ae615e43ab87b90f76273c220867f1eaa116c8f386fd01d1053e01b89e70aa215942af89bb13e209cc2108fa30ae61d142d04073840e07ba01bc14f13e600dc4dd84e706ae3f4201bc32b00e6236c0a789f3006e126c42a865f136209cc0d283290dca1b8435c871d1c5e085c0f889eb239627c47d189f5096627644f084471d7d197e0a789f30c8600dc78782c11d76137c7ff8c2f0695139e0a785e313e50cae0a789f3187a053c4f985510aba3f444dd407380e618241954473858243e2039c14f13e601cc4f889f5092e190c2e780370936276423989b104e60cd44a58bb9135111ce59889ea880b41ac4f5438b85820e2a039c9f5080a125c0a789f3006e126c7d1876d0e3a01cc20e91cd08be273c4ec8fb1137501ce01b849b13ea3e8c3b7865b0ae6155c202814f13e6190c2d0832b04de09cc03981e3136110160a789f30bc6070402d814f13e6190c01b84df0bfe0d5e2b289ea867b0c240f143358bb60bcc7628f9f0c550cae24b814f13e6190c2e7862105da252a193c4950c9d08ae2f390e105120c4c83b414f929600dc0a789f5096627844ec84470bae18fc304849b0ab617b43aa872308e627ac4e185d1092a2ee471d89a9023a236a0a7c55b006e126c3b382f1029e26a417989b10c8e311c0e181e305d6070c24b80371806252c4e1860b04ea02145cd822b02dd053e01b849b1da615cc4f8876705e217bc3068289029e27ac4a58c1520623de20a7c28905ce0b6c098814f13c10af62218ee908e607ce0759120829f0af44ec40379386053c2cc859d0b1e10744a589eb006e18fc4fa864313e6174c32389b10c32185c30784cb0f721eec3de85f10cbe3b4c3af82f105e60bd41fb86e913520ca414480b723ce3de416c86df044610941cd81f309fa305482380e700560d5c1b083e683e716042b692170809053e4f580370c7e27d432189f30ba6191c4d8814f20f227c417e857304e60cf42f8414f929600dc31f89f50c8627cc2e989bb0ab2273c0a7907b11b61d543ad875f0e26196c37481f309ce13ac5c18c0906ca44420a7c0370c8627cc2ac89bb0c7e27d42e9907b0eb61d7c32d86e9029e07ce01b863f13ea190c4f985d30c8e26c430c86170c2a183c1398f6b0b423b14191819f0ae226a4178862509e2458c1448d7505b2096419a414f937600dc32189f30c7e27d42e9907b0eaa1c4c34e86471362185c2738855034a053a01bc9d91386252c4f5832713e62154195803713ea243c0f98c1f179f10b4842490f929627ac2e889c3092a2ee44d48c031c7626c45e788da8e2345fc120432797f226c401b89f5121e27642ed89cf08be173c42a832b13d6252c4e18495177226a41798c1f1c76236c0d280ef1d821c4438c8e2f0dd20c9a60fc5c10c16411c4f084a3183e031c02b4bf9921e117c4f58c031296270c2e086111e82411c02b490f97f226c44878c4783e6300e4f585d11296300c7384c438ab627ca61fc3651e11243e24b890e987b17842ab89f097f330f42a8855b17f227ca61ecc3f006e27d461e89f30ba617b43af86e922ca310a622c5d1086530f661e8c3f006e27d44f885730bb244bc621c9a913d6252c4e185d1188312545dc4c3f90aa067c0d284f3092e236a61ec5e10bfe30ee2af89ea9873156417e907913d530de1a38c2f85d2252a609c59106450c9e3148591064d0cae4e7841d0656300c27744559d822762195c85513860cac4ec414f81de11447748455087e27841b2848907de046c038814e8657107424a84f5033e00dc4fa8441185e236c07784510e321ba41958c1313e50cae4a581f30b9e423c5dc89b113520bcc1954c2f883a125427a894b0cda2e0a609c9f501de156c828403798061ef460989f3211a40dc01b89c3063610c201bcc1313e6423427a8c2f006e270a617c4f5185e304c4f989cf10aa40dc84687bd2342394c79c89b111b603ec0778273198130be60989f3139e276484682f110aa40dc3de841d09ea270c0cf803723423ce44d888db01de3b0438c86e90657167419340378b9e182404e910513d6063c19583eb006e071a609c9d910aa156c4e78609203e1d5438989eb1d82252c4e185d101de38ec46d4203881a080a601c49513852fde22089d897a703bc76641f391b61834305903303e626a408e89e0979f06947168b3b8f024592599c31905f12cc62af8f0e961b03cc22a4a2581e605424e6c5731659254624883d106de0fb24a7c40d087523a62f382b723f20aea46cc50504592356120823b05ca3622444c0c90399214e3718ec484cf0ae415d826700150d0e1a1863a8fc30c0c1a190f48fab1ba48b2440380a2100a3a8c9d9136226a43a4c2f31e891d0e22085d70cb91cc631a8d2a8e5f03b407888e88e0b179425b857d0c6d1bee1b88518868719041a283431c9e18e209fc139027e065c243439196860e4235fc09b217d1ad61fa833e8d63236435880ef01e6214a358c88901da2732356c3ef0922) (ReplayFast.packedGroup 6 0xd5401e81dd22da01bc91084131fba455c34b837116b52eee68e82a51bcd2e66070820a854f0a9c1dc8a351aed197e1b6806b06ea039c8af42a7808e0ee41d3839b007a48841538b9916c639945a3853b19ce041c34286fd1c2e146c0368bf70cbe0d548af847f1c452e661148b3707722e643a385e9008e00f45dd805297ef0fd45fb4bbb817608f430c82e90bfe0b0c6438b9319a12e6601e80e0854f3b3c1dc8e1a808f0ee45dd801f004e037401e922103ba014c6fc8c2b01362e643a382a7008d2eee01e8bbb00a52fde9198e18977700f40ee809717352e8660a81fc8ecb035c3b24b9b86ea07f25a3cb4716b52e2e01e81fc96b700f41e34b47a0260e9c78440479f7e13f402349bb967a02a44dd44ef8c7e34d4279820309dd03de07b80f90a2d2cee02181fc830b2cec0bf8179030a34b259dcb3b02ee060467d4b3b99e633b24fac02b0416112c60a46978826455434b844b0d2527ce2b0901293e32e5c5ad49e780da40aa3e7c0630f9d27960ca82d32435278604c80a7087527668648b1893a73e0c15f49d1809a013c68049cf807647da4e6cc150415270e13c8dbc9377033421d49b1939a2cba3e8c7d11ca926a60cb84111d6a009c7f24955810a42524a5c5e7096634d2487c3192351215e08d88568a8701fc30f854291bb065c09e48db9d9e473a46bc5611f7d216639a86e30362216475548839b0e36fc1068da290b3402c2684857a3720c9242ac06904751e0619287810bdd20f642c883d122203b44e9484f9dee1b8a023d147008d1d068c1874080070524001483589da220c079884e8fab054434f869b1d363a7c81447bd818e48c23ddcf951dd11ee63dc88dd01de03b44e847b9911a20d407988568edf06ac8b247578eae356c2ca8d728eaf167c2c98d608ea31724133474b8b920a343a0474585e63e8239fc5ff05851cde5a483ee8e67279446b81ab135d1c3e59d8f668e0b3d4c00846df845a08ea35cc253049e36420f4c1f103d119fe0a291648cf316fc2db85c50b96498a101c0cb0405197e20092508cbb176c81645d587a22e822d3c2eb21d913860c884e08aef0bac82d43ff8b8e0ffa1abc60d06ad000e0c080028aeb03344a7418987ea0622258c48f096115660a291be8a4f190c82744e78c7e1c1222ac3bd235511460308c64888b0c548d1443d85ce45ea20ec2e9232d105605a8b8a87ff11248b043578c262d1a17ec4911c0909c60fd81fd03be47aa0d9c48307fd011e0238eb283470e7c911414f8b7a405a082c495085a0dc41f340f5877e0eec5c14037887a3b2a008c9eb0022067c01b401181ea004201bc9eb139e252c5fb810513e600dc4f389cf029e0bf42f987550e2626c407a80110356236c22880eb1812270a07ac14f020a10f44f94011802227c401b89e709aa10844e190791375004617e89b1006e279c1ab80f5034609c40d9801084e300dc4f382fd136204144f9814f06ae270c0d588db1dca1d6c32d82710aee16844f5841d0842252c84289ba81eb00dc4f382fd136204144f989cf029e0d5c4e181ab11b63b943ae87390eb61c3c2ea841f0aea133c4a5840105da021429385a7177500463dc87bb1e061bc433c810513e6053c01b89e705fa26c44e78ee50eba1ce420a80111376108426a89c3129606ac46d82ed010a27642208bba802304144f9814f006e279c17e89b1139e17541cd8357036206ac22a836b0022111407a865c88ab04144f989cf029e3b943aa8713006a115220ac10513e6053c4e78ee50eaa1c4c8584357806e279c17e89b1020a27cc0a78ee50eba1ce426a85d50b3a3daa10bc1ab1fc1053e621810586ae18f44fa89eb020a26ec2b2821713e216042b9855709ce3802082c63d13ea0bf44d8803713ce10544f885810aaa15cc2ec89d9094204140a78e2689cf17ec2fc8e24882b00dc4f384210c7a27d461a836508290d5e1ab89c287e312847d2435793d60d5c2e783f10aca0dc428885c11c76252a1f8c35710aa26ec01b89e7084243944d485cf05fa26c40d8894b1c76182430589f513c2395c3ea873c86af0d5c1f8803705fa072c42a89b113ce236c0d589cf01f603bc656435790aa00dc4f382fd136227641ab842784e63f6a17ec03713ce276417e89f50942109c4f989c318723b4c239c58f219d109e160842718763c52213c9d9006e279c17e89f50bb6128408289f10b0246d21f8c03708c50bf64e182fd13e6173c3de865f0932124446d89e1139e0fc423989a887e3276401b89e7236e1c9438a8c9910a90cae2e585bd21ea120439f42fda03a276401b89e705fa26ec2ac8421138627ac74685d1129627842488e7285fb27642eb84e7084e0fc42be89f105fa3b943aa87130e46273c220865d1d0e00d44e1839b13b200dc4f389eb23d20cac71489e089cf0c2c12f89c3006e279c32089d909ce126c24e863b13c216bc248865f9ce6252a273c03713ce27642eb8f55033e30da213c2170b090d0e3208342882b273c3a589d8880b077c6c44357806e279c24e89e1093612844fa9037216627ac195c49120f20dc42c284271cbd085e4f59079138507be2cb83288247158c78a410583de26ec4ec803713ce041475489f2820b00dc23189bb006e279c2108855097e11b44fa87b90f76085c263809902ea06440cd819712aa39246b78d211a9638740d781a7020a)) (q (ReplayFast.packedGroup 6 0x43ea630c5eb08d12f6e5ed876a98bf0c3c18880aa98bb131c0cb848c98b30a24810835f1fdd2cee11c8b3b0479315e5bd8ff298ab06740554c539d2a106480e49f18832097c05542e18c7e0a2418990a5057e12e45bd811105c200947c6471f891e27c215bc4a3088e0adc15d82f102061c7a608cf4318223b12277c63f09dd31465bd82be989f10648934c4d8afe15f40554c4b81060fba2c6c5990b1a3eea59bc499166d13e624a84f898930bb4623c085093205ba621c6470386078a61ec2890336065c7f782be987741d415f4c3986060b8c2f38e95203a46746064c379e5211da617d1e50c7110562f2841489df13bc31b4c2b8bca40242e6455384e6154a60fc09d014e071a60cc25f068d300e8b78e33097234d237ac6f502e12fe671991e097ef0b9c1448313062e44b48914b8181d62e025ddc289062643845bd9214830b0c640c24ba18bbe13bc8594b81981242d429e49f585da27d21dac3b50471030679c81bd015603045c0482381de208a5cdc3030c8243d486e863897330b948704b9583563ea2426d03d1f2103be07980ef10992e4e0d2832897230b9c8a44b71896646cc89c848a96c703cc76e4b5b99d6324a5a9cb5309152d1e05391db1e712cde0428c09170644fc0b3817084330c8c10c826f1e2d098e1168d8904c618e24fac085047d27ce174834a93e312cc77684ef0fc312cc60c474d89663a5239fceb709a91bd68c081728ddf0b5409e46b58192410234bd15b02211a0e6f18da30a4a37ea33cc64705d63c42335c45f1d75197e28681c6870f0fd41c343d388da0f4a2a0c5e31fa114f61768085048114361769148808b0124022441585c60c0c87f87e087e7098c33c43c79cca40821cac3710a210dd628081dd0a250db624c83ee86af0d5c0a4814719550d5e004814518f10d5648e8915094624b216ccfbf06f90abe1a983a707290aae1cf8e10854f383470b839d1c35001e003858281d327c407441e785ca0b620dac6ef0cf901de1f984250cd601da0c6c2ab098106063058180830b18fc8d441818b9a05d622584490055011e6fd85971b7d001e01e805301361d1c00381dd008e14cc29d91d4808f05d40c6804682eb00f4029809b0e8e07744f981fc808f00f4029809b0e8e001c0ee853d23a9001e01e922103ba0eec1d3920b00a6026c3a385e9055e1054086836d06aa00f4029809b0e8e17a41dd920b2442077415783a7082a043406783591f8e28d40ba82a7008e0f1c15c850d202606d44fa8697083633e46788d0f18be34540f38177000d011e1dd8047241600f4029809b0e8e0a9c0ba83550bd248840ee82af074e08a420a810d019e02b47e38a3507720a840c2869301ce3e3468c818118b2323467e8ced19ee01441fa8149067d06062cf8c5d0302341c6778c8f1a06052c35a4355807a014c04d874703ba0d5c1dd803d00a6026c3a383a7008e077490582af0bd210541ba81750206488408680cf0a8a173434b844b06aa0ae41dc803d00a6106c28d8229074e167c6e38dcb172a374a1aac3b90776011c114803d00a6026c0ee920b055e1d1c2f483a7082a0d541ba81750542167c6e2441580a6026c2e08f310a890dd601e805301361d1c2f4920b24420774086836da28e0d5e27e81fc86ab00f40ee920b055e014c04d87470bd2027491082f11f8a04341aa914709fa47ba1aac03d03ba48841dd80472416014c04d809d0e8e17a415782f11f8a0d641aa810d07723f1c1148a3502ea0d5c1b680e71f190db6026920b2442457c34988d9058a0db40308375172610542c98cc686eb35e42cb8d5c86db002463d81070d06320c10d8b9086af0eec01e805301361d1c0ba8fc7146a0ee41d383f907ea0d5c34b8d6d19122e4c66d435787e60fd47074355807a014c178809b0e8e17a41dd920b03ba0abc1dc82291f8e040c15c8b37047a1864174873e855f0a345cd42ab899218fc31c41b58cbe18441ab9032830b077480981fc830301340288d0682eb05d490583b91d9e00f451a822900a63f1c0568181054e348415581851ade041c0898c6d0cf61aa40da8e0306423732155c3b91d9e0a846f742a7807a014c04e85e92442077415882af1f8a04340718ba083033b3c66e4175874e00f491081dd02ea0bc4029809b013a1d1c7e281810a76197c0fe4181a0262d6a0bad20b07723b3c0ba8e0303ba455429d854104d200f491082ab1e621734073810c82eb3b3c1dc83a703ba2d6c80991671c05011e76782a7008e348c76782a51be5011e01e81dd03fa2d1c13481dd22aa14ec28d854104520d541cd83a7008e0a9c5dd83f5007a48841b6837102ea01b45b1874b13ea197c9278c931a3e342c67a923301721bd4331818118c208cc0454181805e052403a417586da07745a391550a3608a41aa839b074e011c1538bbb07ea05d4035806901463f740c08c931a3e342c67a8c61246602e401781491f5d060601e801f03ba455428d9221054a0abc349844d08da37b41fa92330dea1c043a6417586da2d1c0ee91550a7608a41aa83a7054e2eec01e92210e960dd40ba82b101c601548af417586da455429d851b04d20fd4028839b16e2347c6858d0513ea197c03392330172091467a8eff1e0605d469381810832132431a8d1a968f00f40ee8b4717310d5634b835503ba00f45a3820b015207f41b883d48d2f) (ReplayFast.packedGroup 6 0x3afe304863d1c75010e043801900862f1a75bc5e30c86180238fc5e70e3e380c8cd4e19885a0dc478581ce97fb081c0ba43d185d6386217ec3d105f926be25084cf17fa3e8a428c9af03622142759c1a512290d7e144835f05b53aae24c8f349d533aa41054449926611244f74ea9a1aa002a595c36f06ee455a570c573165511260798ae085fb112417e84910a72121a753c93901e62b92752cf6520c24432182c3051dbd31a61748e188e8f3e1c76b874705720294088438d8bc6173c1c682b4851700941458c689d331a5c74c811087130a241808389215d31de62984c11d290c1e175830718ed2f6e5ed865c9d230a241728e59062630ba747c8d920764612746c0c707dd39ee11191f09c0731ec2f38e028b8b17142db8e3a86e7020c1b98458896312548c884b10155215603688549cef1b1436781f29cc302141768499181239840b74081893202048244e6f825a39e2217c42f1d9139b625d919e9ccf424c7194c97895e325a627c64105d60c0c18b8e5921ea313c31c4e6181b2453272fd087229a42522dcc5b920b93976014905e83e73d2c0f982ca94c7065c531426383be098a72dc8cb0bda25ea68ac4a112252b2e0798aca909b03c44264b378c7e46920f5c1eb1a2914161768b3680e71414039407b804a01ea663c097198d100e1cf8402874f0eec1d34c8d863e323261ccc39215d0fc62ed83f0906b050c41a474b85161d2a72bc693040938466298e950bce0ba46398c0d187a09dc1108e11048139568638adc9543469c5504e5384d60d1a728c06b00de122a649c2eb0b112f061768bc098a345b464945879cee279a102c28918a20b6a059c2050b0d01de05980769c97156c2f58e4988ce15b4720c2c31bf10f1e2f382e506260f1c86f46538882194a71ecaa50022431c43f47518b8e17043a84e278c82381674a8c531c0a1302711c57312753876389844f1549209655280110bda431c41240f7a28e03da039c28b00e5386e2e885130b8218821ecc3d900a933de8a18f8305692fe60e1849719ee2fe270cc3090687179c1a145ed81e6168c81785ec9c2f03141204e118c820c0c1a38e6f21522ea21dac61f0481081673282050769383e04d822c987730ec7bc4e0d9cca3bf263cc64718f1382e59e84851df1382684183ee87d33f1c3de83e88e6f3b8c39b4e058bce029418d8c2e8e6f187c7e387369c07136c21883191a6937b67e382290479379e23290a0985718246154dd986de3ef26eac6091cc2098a185c641061646a26e9c4430882244a4aac49912a917de2fb85a09b9710c472e4dc59d4a3c326dcc3590a2d35e600d80869aeb40dc2c24c97882618da634c5e705723e0c31d4bad98d2325c00441ff835a07fc31c4879831e18ea09ec13d032a065c31d412b897a04aa436c87910d90d661ac8fe8918b06c4462494b929631ec2598d21091e0c645d68b5282a306940a848c5834a231239fc1b10e7d2fee5fd8ee886931b041a44abda0d22b9a2c4c60b1f350aae04d809d0b110a9e15382ab1c160e847044a7d957a29f26b9c6430c0531e63058c789adf32344334b0b9ec22c2a6b6c9b11e31322e87e84888a6b37446d8820d1b1d0956308860b00aa3f1429a424d84aa09346dc40039baa35346db8e0719ce000c6454d61804e0df243cc42110f1356e6ad851f0a4237a26adcd9d0a3a36a229ac3ef07ad0e4629a83908393026c05281c89a97031c02d4b71891e2dc2696c55f1e2934ae73790709a4f447c08c4bc18c16124c5e04d2398f6179c2478d2309661f845a9841307aa2dc401381389a470c4c4a54d218bce1f8268fc12f005519fe8b9867f1e95347646580f312f5346e0368069047d346600e83da9a2b16fc6c482d10c71239e04d88e69a1f3d345b682409a1712cc7914d0786de0bf24afc1a712bd34162878b829a0714f435a89f49a0308fc845824099f7272c6524b4780b63d342d2911c8e5f4194397885c90472e0c8b68ef881df03bc41188ce94c702945a3482f905e426c81f8a6299e33bb46784133803e04ca61ec3111879336e05b8cfa978f0fcc5e349e58b7e2792377c1950ddd175624885d489c3032c2704c7b8c7e31ea1f9c4ff19b50b4616883f28e571cac782421f8c26090410f823e8e57006481986130c221834305803900761bd21c4c2c10711111605284448307060c3954cfd816a49120e9c17d03a533ee0be91f2802b019c00a4cf99fc64812417c8ef105e06c44944049803a020c024909493cb172c4f291b299ef070c24b918701b2478267ac2e702e533ce30c823899e312cc273863f1e4615fc79c49d98bca1c7a275d09113b104ce1728027003244248808221026602aa03dc2ed025a10f40b882df02da01ec27583330d823c6a4f2c4b313ca34d2677c5d1064d1ace359863699db307c2784ceb85da2f02519d21f146618da66dc36f0a21161e7328586846f17441b88327046e1162663c277038a0ba41a34c9d81c60ae21a9c4fd1f260d4c8744c998bce30bc31c8269057d325624b86471d21324e0ba84868b0f082c12d82388873026c0548438841308242c343a7874e001c7c94c8f86b60fa2646d1d3034a06ac4514c898b06465428c4c87893a2c7237bc5e721be1bdc1704c839d32451a63dc5e7063612e431d4c79891e18821c6c38d001527664ec8afc98ef06ec1a24c658132))))) (q (q (q (ReplayFast.packedGroup 6 0xce65af8b5d0c410b5e2f389d3211904a62af81288597174471b42c98b023802119c2830be62ddc7d982c90ebd087e3b5819f1ced07362fe8dc6808b011428b418d832207320bac5470a96105c7e041718a7a101478b41298bc6173c3058c3520f213f41bb8b2b0b9a06041ba83fe81fb17842ff40ef81de21bc47c80ed1369028e38e8d6e80bb309c4f3818c80af170482380a30a220dc47a6861300ae017404d80cb913e08f2051c611019603f42878233014503f630985c10a2e0dc468740cb8b82184c065851716da08e2065c6110a1e028c2e0904700ff01fc02940a38cde0fba04bc5d105da021404b80a31812311c06c80cb1eda38ec5e08eab22de3b9c05280a704aa08b464d40cb814630241768c4701b201ac04b8085019627d478b81f703ea3c644118b4512a22cf47638e328197032c30780a318120bb462380d900d602142e880fd1e320dbc4a8913f1eb60b5c83e8c2281fb028c60482ed188e036403580970a7a04a43188bbd0a2e0dbc015822301f904a629e825905da028c62380cb0c1e025c2e881311c16498a065c60f014630241768c4701b201ac2e885bd0b76411c0658bc70a2e17d41b8836f22be15b207ecb451c65032e06580a318120bb462380d900d6021478c836f12a244fc07e907d1c6503f60518c0905da311c06c806b1e320fcc2fa808512a207d406585bb208e16fc2de80970ba208840948f3701021924615856c819716ec82385bf014630241768c4701b201ac04b808513ea3c5c0fa8f19168a208c4a88b3d1dfa38ca051c08509320bb42e880a3019600a4013801d12a2208c261860d0595032e051808505da1744065842909863bbc8b440cb81463a745e781c100ad028e04b808509320bb42e88e830d82032c05186091c6e03f41ed821f1d3a0ce48c18edf02ea04bc89d812b02e218cc44481cd01b6239c78b43399706025c2878d02843f025c24c8e8309c244ec10f40fd812e009c00e836f1fe2073405280fd0a09028e04b86c10196126404282ed0ba2028c3248f6d1c762f047f28631004e0b2e07e86f48147025c36080cb06820fcc05140cb9df2032c16540a389323a0c19c80970d82028c1ed4341812e15948388d051a050ce604b821f9e32340a051c0970d820d0489d4097810a126417680970146087c0fb81f50a1e44fc5c18407067206fc0dd827701563c5c110841d02e2140401380fc8a030bb424c8085012e087c0fb81f50146143c89f8b83080e0ce40dd82771e2e06fc0558221083a05c40e185d11ce600ac4aa80dd1915107673389511a3d0ce610f82ed181245f462343338c1a41f475a421f8932021429e821f18120bb462380d9010a12647308e5f0a0204c4680421f85da174419c85c1043e3b9c28b8025229a05c2051c097010a1264176918307e63b7c3618019083a146470d843d0666398204bc06f012e028c77582ca8d870fcc1768edf146a302406c8c4685973be489f837108750b260f886e91701086616580eb1e961b0c36286cd0dc6086416442cb893202141768c0902e2067c42b41e985e602140f486e30d8a1b3c7a5907f059507a68b28ec5033e09bc623853d023607a2040d0830102208a62ad0831df10aae155805a9743117c5d044b18966125431f85b50c3a16bc24487e10c76065413584b1086201fc81c919b019208f23b4c4a10ed21972205c40b18a93d5623684be830711bc0c14f538026106427a47d5834e127c3ea4dd98bd6376471e4bb197622eda7a0c2eb0ba218243208e369e7317848774f378442088c318843110453cd68298a889e6307c47de4d338bc234ca795c1b12289216607888591e4f1b143898f2687a30b041e84f29a37a1d22793c2950b56432a16cc2891c1a08120fcc5e909fa0fcc288837721d207e416c4f2584e62582791c4e718f606140554b6981862da278ec6e90d961b5433f4f1983ee07d40154c8d8bc60b0a608c4a106692f6e13491e3053a1a4a378c6650de20d341b5416f82de05ca585c98f036225820b7c16f01b2471a11fc61f047e090412c901087770eec8ca471da3a632340d38a6489d70e9c784445b8c3209e45a28fed047d0fae034806f07d50e1658584eb15e906d61398c10820f11042ec84a10cba2f6c898876b0eda1dc4389871d0e723b0422d84d1006a041c1c281b49e271284220865d22621dac3b887130e7242ac760464d8c8e3112169c2d31845100632686f308ae10048338fd683c343540f04b0b89d62c2a6d6c273107506460c781912119362e6d6820d1b1528ce5a18a329e23217c4484f0b84e622ea782c0a91f9136067ad90a699db28841cb8d8119d93c0e02d87bd018647323c1c889014a1e0a6b0c0191ac13bf612e81e69c2f3f1c70b805a9def016c06391c29de71b048384e4384ba3a8a6b9c5e31ae507665108e430c6d062e30c861703b205c40c5840e9d9303347644ee98bce0c2467b8e949af736742008da49aeb3334664839d199535c641e85730d6134ce2af860099372cf478b47578eae35c46bd85971abd01ce111807298db0bc402a471185da1c42635c2ed010a3aaa5d6cd7521650d5e5d68c6b073a0d5c699835718da326a772d16722aa3a8a68ac49f1a293b7e8c1802b03ee2f1a76bc5651e1d140628081f50a2d11ce23990189d9b182c248908e9d7f173c75f4c9d993a1732765ce611705) (q (ReplayFast.packedGroup 6 0x2241ef8da1006232dc0208d9b026634dc031817702ce05b409080b100de000412180ab033a366435c82491b2608c46bc822682db00c465b80751aae04cc69b817700c60484058808907be36841f180411b3601bc0008b8302da0b9c0b38243015606746cc82570d7206b46d44167873a0fd41a68051016e00d437f90448267048404483e31b462ecc5da813302c2188426e81b2826702c4000806f0242065c0558483171e237400c808702660c54264412181120f7c6d080411b360e741fa80751aae02dc0188cb700663694090817d099a06dc21281450e1a34dc77f82af031102c604483df1b4201046cd839d07ea01d46ab80b7006232dc0198411079e3694090817d099a06dc2128143028a1c2469b840120ea33fa044c0751aae00cc0588da1016e02242088da5024205f426681b702862df2044c08900ea368c0188b7d0116059c26b854909062f320b3c08b16fa022403a80310366152424983d6811301d46ab80b11b4202dc01980011b4a05f42668121036e050c04441219b460f743528121006601046cd86a91dfe369403a8d571b4600c40c482af080201e603c8cfe824301046cd839b073a1af46ce40b186d6368a03ac0751b4600c465b80b11a6e052406fcb49005d02c603080411b36368c0188cb70066037c67f80d1024236940c383d502ce090c1f98d9d1af63f5c22b86850cb21bf40588b031b260e7c7ff8da687e7494c6d143d59b46037c67f81211b4a00c465b80d10082366c0198da107aa0f7637c8d9c87ab0e741fa83919fae115c34286fd160501066d18031196e010463e8391005e052c3368d5681bf037c7bd43918722368a020c3d51b462f941db83b31b42369c209804087ab0f84879402f9b463b8c6d08d9b005e0e741ee402f9b42366c0188cb7005e0f541eec2ad1b390f563788fd487230f741b54375806232dc08483f30cf90dae2038001077a10da044c089003a0f5205ac0b51f4d0abe22b8374855b368c0dcc001075e016a0a3c3af14c1050626b84dd12b500ce0198da102732d246d140e59e9a01de1de8da280673f1c01940418b2636a2019c001006607946cd4033800238fc63e80e5002e006401e81391b4e010469781d3006601dc6ab8381069a03a41b58d5b0dda393c3798da50312115c7bd8cfe8273000402d83c11b4503fe343811880ef000403b8cff02262d8465b40e58002014a03bcb7b000200c403b8da280f3000403bcb351dc6366c69b8cb7028a3e0c6d2804107360ef41d78da11af602dc26681b900eb3f1c63e40418002016a018cb610003140407f8da50186355c0638da1099a0fdc20280ad084a1c2c3318079008232dc0618d57000202640a18147006101060638da101fe36940618d57099a0fdc20280ad005e052c8948074800311b40a080e51a6e000463e814700ed0006000846d01ca34dc0a08143017a355c0a28cb701b60102072c1410286000404c80e5051204e20a0c077017631f40638da101fe36941fb8001080a02b4266817d028236641568cff0372366c15784ab0e5a19ec0848cb70722368a157c0ff1b4a027422b84291b3906e68948fd4828303fc6d280c71b42050466d83210a1d050607f8da502fa031c6d084cd07ee1a9439484ad0c46189427b8da881ff06e40618d57000202ec63e8141028e052c69b8cb701ca00ec07f41d39b460ebc6ce41b9828605060a08d9b0002030c6ab81d30b9216fc0638da1015a02645d98bb5018a02ec6c98c7d00663f5433386ab0b2e36a43988d99064209240dc841f0d2e10743b041418002030c6ab81d3080a031c6d080ad018a02ec01f8d9318fa01846d190270772367402883f5055e0e4465b802f00ea19840a086ff1b32092c3988da887230ee42d242af8286051c0a58d37206a32da0e9c17b02f236641568cfe800300046d140318c5a34da000c0010062367405d8c7d1dc6366c0638da1018a364c1578051018e36841fa83911b32074c20d43918186355c0628d9300c2031c6d08cfd0cc2167c1ff8da683a700cc0638da1069a0fd4028840508da074c69b84831b3e1c0c7dc41d38066030c6ab80c51b261d6412487311b310506178832119fa05043ec40318a1e00040638da1176a2ecc04e81d3075a0e445104001806200020e9c59f1b4d00c66d280c71b42133403b40019b4a00046ce80bb18fa01dc0308051018e36841fb8405015a00c40e98f848063105c0638da107ee03146c98249048a36646c885050e16198c05680311afa077c6c482d50a6201e21e4c70107910abe2cb8da88003369400082af1b3e130c2874531828e34da157c0c71b420fdc282870b0e02198c157850f818a364a157c0c71b4209241228d991b2202ec63e850f055e366a287cfb91faa11b423781430dde34da282c405018e3684056842480030004280c0bb18f9130e0638da10b2e167c6d485311b4d000600080778186355a000c061018e36846d283f7080a067c26181d30002140403b8d9e8a03031c35e835b075e0ec42788da70db6156c40644c3880a031c6d080ad1f0910a65ce8da2880b10146d1441d809a33fa202c0c71b42027420284291b4e0e8c20e4429880a0e6c0498417882e36a220ecb9d1b35105e0638da1018a165c6c944058736031c6d08d9d073a46546cd43ff806239f46be43f38cc62e121bacb7b19fd0d0644281ab104d) (ReplayFast.packedGroup 6 0x38220e9c5e705c107462d987508373394462841b7853a38320d6c099198d06a622f87cc834703b486b40238abe008a0ccd01b027506265a28f4e830717b456c417d858231a20bbc63d0bbe3a420b6c6dd059105ae18982890e0e2dcc87041678ba239ca0a3c2e30606179420a828902733fdc1024101a062480a066cf4d00b6465474640c9888241b2060cccd0bfa3372028c84d15b100d61d08ca8806303047b180310e9a040401a89d9019246cc233907900a200d43a682c3027103260a384b30c7e00c42ad85f30eaa1b140608eed02021c7c63d84e71a1615fc5d48f23019242942478b5313ca0334305848516ea40e460a8999096208ec29782a903e22d6c14c89d6828f040425981470c7e00c4685857f1dda195c8d981950862139c8cd80c30155053e66b81a91921051e01a803113b2051c0a784670273040422580311dda10b41b9919b1ef604e20a7c035133d051e01a874d0585040669180c1806a00c4685857f13b23bb467880c10b9612d408040c180623bb467889d91c06051c0188cf1019a342c2bf84b30c7e195c27385e51dda182c5b88d81032a1874060414780622764259803519e2342c2bf8eed0c7e195c247848b032a04062158466819b00c4685857f1dda31ec066842b020104e65fe814e820300d4018846713b103360188cf101f500d630580310bca342c27384b30c7e173c4ec845f1dda15fc63d80ab0192195c0668203175200d44f28d23025242942ea81390d5a28e47158100827300c477685e509ce033401a84b30c7e348c85285cf0e9a182c1778432819b00c46858c7b1dda15fc8cd84e70d21032606480cd233500c62f3813923361f8420680310b0a1f8209ccd210966179c776848f027200d4209848b02b6123c25984870b6a18fc2c4414190922534078897c827f40f42294139896618fc852894a82671cbc466412b8bce0b945dd41218dba18f414e82a1054a326208fc5df06260a240858ea318ae0afa085d0d306260a247ec80e305ad03f62af80fc82133ba414591548047177c7e886dd0b9e182427e9023004607e4084851506a63a1414e835882132e9c768844d17b643a2011d02309fa06142ef8fd10dba18fc2ff8c7b0b9e18248e48c3506a60a845ed908d00462f5c23f81411b95034e2ef863f214a0c4c1449209193212dc17c91e516f6026c13280d28203006c46a40e5851230ea06fc5d921d5034e62f90cc81a33d340b740838ba2124434790af181a0c0409b81350442020c67c836f05f9020e00e83770106411c76f8e0909fa15b2067c09705123a5a019cfdf006502c600880af9caa22aa048c55b0be501e62ad8078811b125484040898b06385a043c313040901e679d85ef0ebe1ba460940519e4a014413c82c31b8236fc03bc3c10add01462ad899a80830fe449b4035837a00c625987e104d634d2009c60b093219041758f410202324c71c91931cda04ac00981bf038602ac1858569164a00be2328c288027190424c9193002600bc71c8e6d05d600c424c919305d619042dc8ec90067190413d830d226d00c61848346805f19044fa853d227e2e0c2bb85c304b204ac34a40139e820bac320849903f6021489f85c30b8a16e41e7812b189e09dc131823c801f36c471085251c2500366d985211c2900066d181b9001a355c5c38d9d001a355c0008cff001e115c6d28da3098a050c7e380df18f9003e0208d9f1b3a0d441fd800f0025005616a916a802733fc0188cb70066042a007c3c90cf90036006800f005d00360e9839b0082367c1a8800d001e368426680b707fa109438680131dfe0e1a007cda3077a368c006817d006232dc0198035002a039463e8b851fa61994331849d0cf6003c0848d9d19fe10240c98146802b00d46d180411b3e3b3c6cd834f006232dc00683fd00a231f400a8d9d240e003a00ac04100022ecc5da801480a30d3c5c286eb079500564fc835d003a009c2048e3507ca138c30c81610029003e00780411b3e00341fe817d00ce01440448f6e806b01046cf8ecf1b360d3c0068031196e34dc23785590d32047c32a4015827e2ee4043400f8002003c03b8013194e3672009c00d00620abc22b80791b45003e03b800f19fe00c465b8013019e034c7bb8d368027003c67f80351b2619c46be8091011a3b3c6cd800d02fa01046cf8031196e00cc00080131b221ae412881d51b3236a400a816b0aea1aac03580690996318c0db4013801e33fc01a8d9304863b3c6cd8031196e01b40098da904ae36640cc8a2f1b3a368c8068c7d1ffe369c5c28b970345004e0208d9f001a0ff40188cb7002615d40c984cb1a6e05140c1403580020924122824b1b3236446d4806d02d5003e7678d9b001a0dd463e8f4d006232dc06880411b3e0ff4019839b07560e446ce400d9b463694007800d005f00bc01a400d9b4a003c000800c805f00c465b814b005d022605780359e9a31f2007c3b9077a0ab41e08d9b1b4236746d3800f1a6e065c90580010b3e164c6c989f11b51003e90580411b3e368405b8031196e00d41a883fb00a2019c00080d3028a00bc63e859f0b2602246c98da91afa097c515800f1b321bb419f864b1b2207441188226811300042cf85931b2636a412f8f5e80eb317425f4041808231f403a8d57006232dc0a58139005d01060208d9d0df2368a020c0751aae))) (q (q (ReplayFast.packedGroup 6 0x11fc2e7806300ca173414d8d3a82bf18f42ef81fe82b718f42ef80a903fe05640b080a90366441431e85cf00c20194846819518fe0a8c62d8e670b12057c0ad800918e2044c3bb4159815218f42ef806300ce01940ac81ff1a7d0566054815902c318f430485cf02c2058c31041598c7a177c033806100ca07fc64040a98fd2025c4094055859e1f0200ac3cf0a1a019c03080650c1a182c5bc80151672090c59f401596f23b9c305860d010a05641ee8015045a015405483d687bb2de476c806700ca2d945e5874f13522f421e7c64300ce018403283cf16f23cfc59c8bcb02b239a44d48f20879f452417387a50f3e1ddc07883cb0f410dd61ba88191d76117c1e783d585d6070c24b80d08487422412143cf86ea20641e7801107c60f541ef83dc87ab018c03087890eee0f543d343e3a0662de21efc495211d0f7603180610f221dec3f283d59b8a2eda1e7c8190f6a1df43c980ed07960f3a1e4c06300c20e465db801086eb0dd41c883c90f0e0e441ba83c9100e1efc3fa83cd81e22f121e4c3c9079a1ed41d587270daa0b3c1e7c3890f8d0f36008806700c62eac39386d50e4a1c545e286450b9e434407982cf0ef21dd47b6877a87930f243fc43cb8da20b3a1e4c77f0f6e1fbc7cc83890f950eae0318067175638a43f6439186ea203c40087fb088e018c033847700221c9c36a82cf071228b21bac81907120dd43d08ecd0f890dd632285cf0fe2324c008806300c20b3c36986a1176e0dd21c3c53322a90dd63c88ecd0f110dbe76087c886d706c45ee435180223d2c42d407b80f600421a7cf7d04810d1e58b88ab006e24c2147c02b051e47d219bcdd5062618e2197c1fd1a3505ae0b5863885a325ec863884684f739ec0f6427196522b2404b899e84d72d345a7862084af155c454424d87623ff2026c355094201320d3c98f1086069c4634247892a095c06642318b9e18242ef8a32838f03ec7e38b8902dd06a6120803d04e1059680d8668820f15cc1288106828b2bd450f82f314a902b62f382e521c20c4c86f90a5032e161c31c407b9e9628b2026c49d124d01062f38495085a0e6c31f8031099618241b581650b6e172434b80410c7618dc29384f500f62c3c14d826b164a15a46a48dc11a2e37cc6fe8ea9017201341fb8001084a091c3e7870880830594216863f008213e405685690352051404d829b185d051621684b7008218fc27c80ad006208c468c8052815b3f1c06181e5191e4282020c4b709be059422f863f092a10b42db836b0c12172434b8b250ad202b414d8041028a07160508c2e815b02b466841458b6e0b0c14d8e7300661cdc1a340ad865e3b2c4e540418b6e18fc01884cb0c12026c0568ea9185e16144e8807b05a2350c14d8d1719a237cc0008d491ad238040bf8113028a09340204165885a071413d8f070a4e071c01881650799071e13d81a9038a3c1c19b8495085a149c1b58031038e02f41e6427b892a10b40e2861d06d6182474c863f0062182464c827b06123aa489941c5838a0c9a197cd171ad233440898842838b0d3c21684950c7e071425b8b250ad218ec27a832f17e5071624a842d07d60d3c1a8836b06de026c31f8b250ad22fcc1618309038a491c1a3436f8c7e02ac592856917e60b0c74a8309203a137c60c436b8c7e12e443c8b3686a310b431f84f91f8e030c0f281ce869f1824046434d84e621921a0c27311dd0cfe13989648667360c6ca820f0a690c5612f8e42861b159436e42fd8322103a16acd5d1a12044c66142c985920b52170c2e105fa35541098d5885fb083c1068d5e85c335446a782111aa50b5640f883b03562102164c8c512be22ea157c34110b90ab615682af160e04745e4858f18610ab615782ad05a62ca45ff8a6d1d9a2662157c2ad055e0e6c16482d50ae608943b8873921b6041c44542d5a0f20b5432e87710e72436c45742d5a0f22ffc76b8a7085930ab4157907907360b4c5968573020e41e41698b2d044a1dc439c90db11190abe16984a1055e108412884cf0e6a1b141648011234e3d0c0f891cb15c50b263628011234e2b92157c2af05e60b4c25085db0c460b243b5862714822a74598901485930ab415782f305a61b1439191b70022469c51d8a7f150a3b344b442af9e8a1dc439c90db07e2108443942ad855e2ffc15642af85aa0abc16482e11582158c78742e185c21d2452442e18ee61ba43b78a48855f2a542508421099e1cd43628aa1137d0ab616a8143055e293415685e10abe132c32290c0855f0b5416482af1dae2ffc52542af85aa0bf41708f450ee21ce415742e185e63b5c52142d585a60b5417082c9165a2a9c17ec4a10bb60bf439a876b212d0bf63898c3f1d0d0b8616984a1099629f426787350d8a27148d38aa685ab2b14169c4a10b1a11ca164c39b0ae608943b88739020e0abe86d8874855b0ab41578a79044a1dac36289b3234e29da157c2ad0942108412884cf0e6a1b144e091a715450ab6480825111ed0aa62f08fc2853b117c32185650bfe3234726427b86323262131c49719d5096622f910284af15947838a350df5094621089ae80eb106403a424583623ca205ac17b0169090e3058332847b13ac46b41d18b760742118c3bb07d106b632381ac844f00c46014205892239b203dc19505a5007e00f807a840717446dc41d5a326) (ReplayFast.packedGroup 6 0x39320cac195032e42320f7c5fd1e06187c04441d7a4c6435411641d3a42e07360e68dc883830694489416385820c240b141bd80222bb456a889d1f32289a020c0fb0081048656890ad123d02064c58121010206ce0088e3d012e04b649190ad15a902be31f85d10c12033c71e85c90b7613fc08291130d650206589898b024202bc0088a95025a02020cec09b013a3cf2096c19d156a288c52d8ad115d62d8c096891e833b200c31f82e5156a0c9c21685b70b5e2b4472c8aeb209a247c7658ef9037a070464b4081952a02bc0088a5b156a2bac0ce82e5100638b43ae875f0e721ba40d9831321be0a245cc827b044202020d9cafd123e06ac82b419d94462b44856891f156a04b62ad8232815f0044057812d002206cc0ce88e3012e28220d9c011025a2a3c0d981f11e861b2c3af8090836719042e882e911ae033c2e385bb1baa08e413a8309185d06768568a1283330664857412d80ca19040564121962604245884081862e04b4040411f8ba201940f68c388213004408481b315aa227431e85df10b2074c28d811f15d63e6451181771311047e31e85df10b209642b28121023e067451641d38392096457f41c9960a415457e41b38212072408488610366117c75d825914b506ce0d981c914a506ce56a81b303930c2478782c10ac6058a0d9cf990c7a27ec056895c833b18f42ef88591f322ba2084c63d136e177c0848a7f10e221645458a95004604244db8a7f10e218f42ef885915162a247cc80d31405058e31e85df0c760a2c7728cf682132a5431e8a3d16620c2480e82c10211057e139895c82b310847a48fe70dcd05560788f2682a70d3c5c5414d8ad2412c2b6413789221882067d04b1c7902a60d88ad8810743d45cd82e322e9019663d901d06123a5462985e70c8e0b8c60682891cb2279c0d686f680c7070c24b864723c2298c5fc4061810a461a02fc21f225d01560e486ae809f013c10a4015802a0154409881d1ece1d5403087e880ab01543aa86cf00ca204c2e880550eaa1a7402f87ad05ca018c327880b175e1e6c04b87e880cf3b441ed405f802a017c04840638e46018c40284910fd1018e0318067204901863f8806700c61c8c5d588050d9e1a74030801100ca2edc067879a80bf017c3ef40658152004202fc0110eaa204c2e887230d9e0b3c032814d05c61eb402f880b18f204da02fc6230e4600542f5805f00c6019c23a87e9010620120a6c6cf01530b3c3e940659c8e1f4c2e8805f05c60a2460690af06022074320901d0bce3a5472c91e509fa1eb4627810080ab024400ac159002a1e7c0af801500c601843bb81a501da053435086e71f510056008801501522064032805506ea054c0aa80f3213a0f2c3e541558fde2b643ed83ab0e422eba00ac0650152206402a801500c6019c3cb879317561c9c36a82cf0f1a054e31e80ac8153018c03380a90d363a7c36690251032019431e85df00aa173c00a83e30f6e0b3c3e582e5088a08ac87090df214a074c8188bdb066d02a602a801500c601840a980a90f2e1edc5db87ee82a700541ba806300c21e3c0aa87b28153005403180610152054c1e481a50ef902a63c58793079a1dd2032c055002a018c033806100ca20243ce87f717561c9c351816280cb02a4032815f00aa2b64400806300ce01845d587270d460e42032c05500ca04de0318067100a11e43fe406590261c9c36a88190c8600541f1837500c601943ef8bd90fa60b9462287e8815300543cd837500aa018c0338061015220243f181ab186e111c3ff40a980aa018c03380a9175e1a6c74f8475100902a602a837500c6019c03087b30fba11d439386a302a9015600880a9026e0dd43f181b300aa20445d7869f0fee1c540798ec10ffd015602a80a90fae0b9440c801507c6056a09bc0551032173c00a83e30062177c31e819d145a0b9487090df06260a24852813709020404110833705ae14ec617419d836601541ba819d0f861f1c5d780f30d3e1c541b7419d903218f42e7819c8367015405488190b9e00543ce878d0c7a06761728bb902c3438423e90a480ab01540afc0150f3501560af806300c20154018801102c22b6202ac0a900c601843fb80550da61a840b1cbb70f810156054805482bf02a40af881900c601945d7869b0d9a0b3c16682f10f822ebc351873d211a126c8cc415f802a0dd4031806102be1e3a0b0cbb1059d057e3d982cf0da61a840aacbb70fb502a61ba80a9002a018c03080650f361f4c3ef8bd90da61a840aa8010815302a43f4415b891e42020acc3750fbd02a61ba87df1032124400a83e305ca420405481590f36202c0d58baf0d361a8c3508e2f0e7a1b9c31381ef09a505662ec88151032017c09488128153124440c801507c60b94840880b09421ff200ac81906ea005405440bd8c1a173416d8f5b01ce113205dc0f115b102a605d80a903d902ee05e80bb0152018c03281590f622f6436786e322ca1ea40d8877682b302a43d040bd81521e8a05dc0a90bbe18f40ac910502b602f4846903703fe0c6c02f80ab0176114205ec15b02b202a4031806502be11440b081631a5202f482c84ae82c701940318d3d00c6019413c8d3906421e8a0b0c06300ca056c054815902be11440eb8d410c6a35140ce91050bbe182402f84c1092605841b1807d015609742cb8d3882c3)) (q (ReplayFast.packedGroup 6 0x10e2338e40808300c411b80ae805f000c2f5812a80270a2472b400f82c63a540078f0f0a664072007c2c106120ad48a58f82801b00340074003802600bc00182e90c82179c184901d00e601ec6174013805e000c009816709b23a5201bc5eb1c7a05342894013805e004c32080ad1c09000e017897300aa000c086851280070194009802f12e63d0402a85e70c8200dc0ff813d0ab617ac27e8c53061240740208c2f24ce02bc050809b0ada010c233800280cb00bc4b98f4101f501560f88037005e25cc7a08300806f047c01740338c76106431c402f805e0bac00986410bce314c1848e95203a00dc77581c31886019463d807b04ee00cc71e4037805e0bac02a803700aa00bc74a807d037640740df89e71c9e3c5c71e407d80aa00bc80e8e950612314c17586411db601ec8938197189238f202ac0910eba1ce474a849b005e40741848c530bce0bac00986411c7a07b424c898f1e0201540f1807b006712641758fb500662e9403e8f2f078501560cf84d0805f00bc02a80418026389a017c055005e010471e40558612190402a86570972126c2ad834680ab1794320863913320ba401b8c4d0bca190431c857d0cae004c0d684c0805f4074887802f00aa0ba4320807b18a6161203dc25f1ca501568ee855b1d2a01ec04f80bf00aa31840d38d76817f023c54a91dd005e314c03d85eb0726465423482a6813f01ec009809f18ed01ee3208e3d092a3fe477b402f933200bc273830b05d20c2463d81ad015600de0108017065d00be2f291dd002617ac320831f06123a5480e849b005e02fc09e807b235e47f40f5803680f7190400991dd017e00bc74a830906160c7c03d40bf9d2a17940a38c3d0332384203dc49b0bca17ac09e8e8f006f11a42ad8e071a4a35348a98db701aa28b442d824f006e3dd2017ce9518a639d4009c013006217ac0178e3d092239cc23280fb1ec62d62017c07b1331004e17581391d2a12f425d802f0c82004c13b80bf037e02ac59981711c7902fe320833c8027190405f80130612169a009ce3d03ca004a05fc2eb027247ec17581391c7a004c24985e7006602fc7498173025e453209cc4931e0100be18182dd06560b8c01885eb0c8218242f383430c72156c606828905b2021c09c8223070e00bc34940e1815a15b203dc5d10c82324c01885eb08ca03ec07081f1006217443208609030205ec30f8f630ab602442f381611d2a339c3aa849b08f6142c36285cd00f60d441408037052e23420bdc1671072156c0b380e103e205ea0c0c0e103e217442488e730ab620e40bdc54d12821d0c4a140e1806217ac2ad8e3d1e8203ec070837108d605ec7b18ce682f703842848e3d021b17ac056814c81c338f432085170b8e16ec27e8205061218ec31c810d1f0600640708584821b145c27e85c90c823262026c04d06aa345448d40f78bba194a006c00d0a3e14746d540cf85ce420205ec21b05f502d60bd8249016a1aac16740ad9c7a01cc06781f90bd2061405685eb058617ac1038238815b0a4c85e40738bd213f4166818518e61744144807303020b9430685cd087e033c00880910ebe1ba43aa87130ab638f404b80ad0c9a0c9c24a8203063602f41788311061e0c5c36b843101ee39e41b28f73039d02f663982e50c1a0a242e680bd1ef2079c07280e71ee604341f6431b927617b45734203812e0a2430685d10b9a10fc048875f0dd21d54389855b0a2e080c1b280e71f020bc407b8317089e2b9a18bc76709462b542f68efb11d903de2278321120901ce0fa8072815b17ac230809705120b94048855b015a03dc18b831b064224144898d1522550c862f68acc8637060c48a4317923642b456740f7897e183404b80f70ab60c5c589831b107a339218dc49d06350c5e04b855b062e128418dc18300990c5e2eb860d0ba20a242e6843f01221d4c38d8e2f08ba18ac08182f1057e3de40738007040502b604b82e50c1a174414485cd0626438405680bd01ce1b5c30b835913c20f9a0f9c6c51e9603ac24c86cf05d619348c381c307c231b40f94185802238f40c28097062e02443aa86c51e8613f40f8851706ca1c4c4bd8e8713090c5e0c28e3d012e25620c2ce3d00220c5c3f9831b064228640c2897b066f125402b8fea830b06140488a510eaa1b143af86e90d9e19fc57343218636033c04883170ebe1ba456c8321140228442108b950bae0b4c74589f72426286a190c01101221d5418b86c506363d2c076888a8637243418bc4fd060207c428b837706ca033c6ec801101221d54389855b0bda0c5a0c2c03109ce33bc63d81851e460bbc2188542862f13f42e8844f1d0e10fc6e987950c16457a180c01101221d543628f430e0a0a62149c28906020b8c09c40cf8ac213f428883650022033c04887550d8a07c414985ab20f23872166d0471c7902de05b80148437086c1664255a2b2095207bc5d101ed005600a893685af005420142cf802a19ca166c0150ce90a2e00a865084f713f42b0851111ae17a41d342398bd213f411c424384e6259a11cc2890c1a17448ae4207800e1ebc2b7899f1c7a3ef41bb83650a5a376430682890bd247fc2e6843f040e154401580e7228e3d345b48169111e17cc3aa8713089e2302104c5e9230a08242a2405d896e0172119c05707b108ae2b283710a2216ec302421f8c2e) (ReplayFast.packedGroup 6 0xa6014804b077e0ef4046404b80ae173c232804a809b2b6441680108097015c0178571002e00fc5ef8b9f184a307405c83f7200a2b64008850301e61e6449680b51e7500fe07d8b588053015c017861b0ba2008c0258069184a30740329005180a2b64008803f1ac20df407c802916b206e4079804c80d3173c23540658ba2307480283a300c9015e30d861509ea2d24279404b818e253a010c5d10b6616bc2e785451649005e90b804b002e01b401080691d1239aa025c05700963ffc043833b17d9021e2e782c317d9015e30d861d00ae01ee7e3816e80af012c07d85d10b9e015c05887b880af03143408b588097012c03d80570096173c161832d0ab602443ad86bb012a044400c8e7e80af012c30d85d10c3a18545a2805700f6156c04380fb01a7272c19c409584de16bc2db8094810f02443ad86bb0ab62d14196826f0c3616bc2db861d010e2d440c98095857e080410a40878ab62e8c2e88e3d024e043c6248b6f010e210a03dc55b17e5015e05380a50b5e16dc03d404b8b5e16dc02580a5014e2d1402b807b86760cc404a82b880af012c03d80c500ae186c30e81c70ba2173c56f88b313da03c45ac805308ca0dcc069407b8b9e22cc30d861d0c2a2e8c0438b6f0326043c5a880fb0f720ce2025c5cf018a17444cd807b015609f40778c530096031430d86150b9e0e3c862840d1ea6379a077c5cf1166186c2e885af0b6e187430a833b06622fcc4f68adf01e209ac7bf82b880f7173c12d8275058601ea069c5d10b9e2b12025cb25009502362ad8c28810f186c30e861502261e1419c407b8b5e16dc7c440578ba2173c4cd404b8b9e16044d88c328047012c01183d501ee01ec4398a8900ae03bc7a586c90e2e04345408f0d11f501ee03d80230712021c0778873151203dc02b8a0511c22804786871901a63f32011c8731512008c08f808d01ee04a4069884c8253012c03d88f9013e2802011c08d0252008c07b80d3036904a607b808d10e6034c7a186c90e2e2a247c88a3a823f290407b808d10e603b40d280d31f5a0a62069c07b03e2472c54a409f892e027a011c07b009621cc07b80570046047c5408a9b01e200c40698a8d0f76281208fc04b00f6190c6998a94804701ec160804b10e603dc3218057004628fc54d8609152a034c502855311f6125c675896a80472a2454a807b009621cc07b91cb186a07c41b28023150e03c4220813e81ef01ec0258057137203dc4de8a95004700c401140f781ee26ac03d805713722cc454a40f7809603dc24a8a7a81ef09cc54489b510e603dc4678f0d1e8e2e4a07bc07b00962a2404f89a3066a128c4db860b02b60bb449f40a18942109a025ca950096015c03d80a1152226e45408a8d10e6434407887130f761cd4502896b02ee0e2454d836b147d028607b807a809701ec0258a950c7a028423180fc8143012c54a807b0c7a047c5e08057152226e454080a102ee23ec51f8a0501e606ac1399062823f012c231807b152a18f402b80fd12d5012e025810d80f62a5407bd1951869012e03d804b10e60b0402b8a9113722a0451f80af836201d60aa8faa809701ec54a808d186a472c2af84fd1a66012c30b917102520dec7cb8e8517ae2f8483580750371023654c805794f601ec54a808d0022021c47e896d05d2191405785cf00ae0cdc09b8a93151e2a0c24f80f317f63e8a046c087015e25b403d801111fa290403e8a070c1a0b9453d808d15263e845ca82f10dc63e0434e811b034621ca043c96d010e29ea057c0af153d03465c981550dc5033e3068b9103d902be0578a4100f6146c53d80cf0dc625b40bb8ebf10e609cc5c988cf11c20a0c54490b911f1033e4b68a7b00f6146c0bb801100f63afc36288fd140e469c54140bf8c12064432f818c815f01ec28d8162814318f42ef817d0612071204fc60d019d021e04b8a9480bf15cc2ec805e80fb44f478e877280bf0bcc02f913c80f72a744b68011152a29ec04887550e26025c47e8f351505019e31f8313214a31ec2f3816a806f0bb40f4402f80ce00bc01b8055a15a0042017c0910ebe1ba4017800314a200dc5ca8ad8806f0104008890d0082156c72d80410bce02443a9875500aa00dc17283c7036e021a01bc6c520e601ec0f8803709f61c1449a80f7123101ee7a1870480cf01044988011215a000c048875f0dd200bc56c8b9514a1019600881831251015605680b08083015405880971c7900be2f38609006218fc020849700aa0bb4675806518f6019c03d807d0b6e00bc0ce809f063202ac25b863708263154561409f85da125c63d86090c7e33ac2f38639006630bc64c826524ce427c088407d80aa1824020863f1c76125c6758ac280f731ec31f8031121e139c0178f3c80cf010402a8609092e18fc6758a95008201541cd8609092e18fc6758031005e019c1768d6106f2453404286f480cf010402a82ed00ca00c463d819d1e460e6c3048041092e18fc02a8ceb0bd6159c17680650006179c23381d909de0a9c27080d080cb125c780405585a20042020c0b100ce18fc00180410c1238f462282ef214a126c05680910ea61c6c2ad805500ca24fc4a48fb11285019e31f85e7000601043048e3d188a0bbc1898033006202bc033810480cb17b446488c31f6222f202ac97b0083000c2ad85eb016201cc41280411c91)))) (q (q (q (ReplayFast.packedGroup 6 0x5c8714091802e38ea046c0172359022600b9146810f005c7b64081802e2ee203fc0171ce101de00b8b4280e3005c3104069802e1732030c73521b624e2024c491000500562118014806b005c64a4021802e125c0e1864705d200fc0308e3b010a312463c80491dce07f4680400380060084038803500ee0bac322806905960e24160830700fe020401187e715660f44589825115550206001802100e200d403b8f0f0c8a0bac03482cb0abe2ada03fc67907162fe4286830480ef1cac02c4071804201a476b8035806a2972034c0350042296c575889b15a227747cc8389144500d601a80108097117c6b94035804200d4583804b048e25c2025c0350042000c286860d037900d60018b07006a012c04b8ab31626000c04b88770006025c56a8f2b1555012e5898987107e25d47958980806b008418f8109006a261c0af8159107d00d601081090736000c014c2ed01110086583898b03662ae40018b09012e2632001c89d000638f44918029009601a40108003006a008c0d2808d06e2024422c875500e21a740ab4003806a000c03b8023004215042b2898880fb15942a04003806a008c010807700060a7448f8003004200d4011905508be020403e89ad13be06942ec85730fa244bc17889a705ca178c6b981b701c901f60018021006a008c14e86430102132c0e48a5b00fa288c01f8ab480ef2c244c68021006a2ae4011842d06e2073c1b9807e806b01dc01a8003106a021c4d689e31392069429b802f17a617c458987550eba1c3c34e868b02a204540bf80d5231a0492043c077106a000c0438365012a14dc0178b131ece3bc43aa8713161a294450981a5005e2c4c7b3875f0dd20c9417887550d3a054408d8f8112e9025603b80350006297c56b807b834a01ea043c077106a00d4001808714be2b5c0d28064810f01dc41a8537006a42640f8839b010d02368638ad0810f156c2f68fbd15a101de01a88d3124a012c8398906806b01dc0438921000623b401a839b0042244c67683831bc6155413981d2810f01dc01a80210c8603f448f407b82aa1a1c076811880ef03ec01a80210c860e6c7a6805900b6443c77b8c6f003202648f64035805200843218003006a01dc03d81a514a23e644fd895d007e291203dc91f11fe091c010407780060704529406582aa03fa01ac00301f600a402580650bfa0e6c8878d4b1ffa32bc01a8caa80cb0e6c6528c1f0b6219b460b8ffb1ae900a64ea8003135a234c0d289c900521a347864029906a0462010c021000600a44d688ed13f629440798edd14a500a603b80210052234c4d389d5055a0192014c02100ee00a4471807b122609cc608407b804201dc0148077010209cc0ac882a805300a4032c081084209cc10b4029835601ec0148065145100a61799119010e1e0401440878ab62c4203dc1ab144e3ca414182f300fa446436380f303e22bac8e58ad280ef000c52c8021145a2474008855311310086491806915fe008403b8b13160e262c03d82f11622005c14481e704463de483a8c7305ca18342f180e5057206dc8e58c15186a039c60d407b83560c943708e2f21b101de00b85e706260084144860d00f62c04751908d00ee261a03dc02100d2248c0d58b11002e188c04084210bce0c4c144860d00063a8c846849b09a61cf4374832902be01de5cc81e701ca05dc29d810080d3000c52e40218006008457f8a5d0c460204048875d0e72108426a81ab1245008657f8b1305a62bb2001c0210006251201fc0171881000e034803f1622000c036c3371c7901a603489dc8007000c57f4069807e048458840038042000a032c2d31439008601f812d1621000e01f8b1100060084589405782aa1cd201fc03f01f6004478782c11d76118c0078565097e226c0258385199d00fe33580231e1e0b0401f889b10ee0cdc41f403f81f613b401f404b81da03c4483403f849a0eec3de8d74805303cc56b402185a6275200bc5d10b9e005c2b78017007e00a42e885b30b5e173c1e083b10ad2153c1528bec802f00a400b804b0042015c6164021877a00a40368029075e0082025c5cf08ce17442e78068807f17442e7803f00960194034ca97185101968ff804b805200fc616801717be01941df804a80cb00fc0148c2d002e015e5ef8595185100fe01f80290ba2173c02b8065218a01a4592802900db005c6198be30b2e3082034c0c709b62d02032c3c123fd015e2e783af08cd00fe01f8b4900ae00fc0638b6b184a3cb46148029185a302c862806c80af1ef401fc5d10b9e00fc02b807700d200a42e885cf075e303c8628b24807f00a41c08065218a00fc6168b6b184a30a4036c4570a3a2bda01fc5cf08ca0e0403483b90052019486286150c36174430e85cf09ea01b45c48b25007e034a036c029002e2fd45b38bf117d22fcc5f38bd50496061c05c82d680d3173c23340658ba2173c03b80578052005c6168bdf0097165c60e40298ba21874014803d03f62e340ef8dec807f173c7e39187058500a601480170ba218742e7899b1f8e0902014c0290186186c01f855b1f8e079471e83ef077e0ef4614403fa21e00a601785710052126c01f855b1da6012c41e403f807e186c0668e3c807f015c025803e80af0ef41e08057009603ea02bc0170c2a186c30e8b4b16aa167c19c40298052012e30d861d00f5) (ReplayFast.packedGroup 6 0x34c47d080c2811f0044018806d00c202dc05c80ad017a3c7438c8ec1011d01ce03180e1010602b403b80b10022110c03980e51d5a03de03080b70dca3bea072c07305ca0a2417882db0236023c018806d09463a8490640e181c202e4018806d00c202dc179807704320042070c0ad006201b403080b705e6047403f8010802b00540a040c3802a2cb205ec0151d4d02e600a8938816f005453940ad802a2b92053c0151035023e00a8af88107005451b406d802a2cba030c01500c601840368b1e80c3005403c806080db005403b83371651018649c8061146e00c40368b2e80ef00545644061802a004430680610006018c0188b2f215e046c45980831272023c58f80771591023e07687d48107005445990af02360b140318021163e00540308003063e00c4597881715f2023c7528c31035e06842bc857b0179018600a8b29002a2b2400a80630022025c030893880e7005404b8ea680c3005403182e901fa2c7c03990af023622cc00a814300622cbc0d1869d00c22be2039c01500c60ba40188a3700f224e407e80728063005403c80ad14e6029c51b80f9002a02c40568a7302ce029c51b85e705c600c4320828902c2020a053c015014d02c600a8b28815b005400880ad06260a240318f79023601e449c8031163e06ac5728a250d421b9c5ca4063802a267a018c015015a01e44cf831300c631ec31f80310512179c3048f79024a039436b80b9185d02b600a8a37014f004403c8ae51d4e3b7457c4079802a09c2039c015165e2c7c036c2ad15f1015689d8002809f2b8459140439e9a19c40a940419596245a017c27312c50056020802f002a2b6457382d31599010602080111ec641ca01ac09d0c1a095200ac02f002a268471e8015016200bc04b8ae700aa24ea00ac03512e600d405880151c3202c40538035002a156c0218959002234745bf4043806a02c430682e30c9a25ca01ac0b100da00542ad85ef0ebe1ba401a8a51121a09cc5c9888a806b02c400a80730ab6004401a85ed11e500d600890c7002a156c2f7875f0dd21d6c32d86bb099600bc13980791f52013c17b82f5215a24d448c8e232086168425480b6802b38f402180230162025c01a84970ab617bc3aa84cb0bd60054061895900223b0c0f98f30802b000c0a1855b0bde1d7c37487531c5e1d543918713002a0cfc4bd896506523edc0cf895905ce0af200ac003015a189425284a70ab617bc3af86e90eb6196c2e987ab067e00444bd89650b420ca47ab82f5002902b62ad85d3067e3ae44b240438162025c01a8003005e041483c83c50086128c4c240438ab617bc3aa87231c6211c455e4035806a02c41b88fc708b100d605885eb01c202c4305855b0bd6010c3268035243202c4017855b0bd602b4233856d0b0238946b88ce6817f22e47078dec814f02b47254093890e000a031c63f05f1008624b86471dd6008404b8bc10186024c7a680628127191c0108bc1012e125c0b38feb0cd6024c46b8e3d1ada08ca049c49703863f1c053408f965e449457c408b823e471a010c021158501fe0798c6680ef125403f406788be008c02e806706ce0da455888810aba03c43f590b902aa3e6414382850d0e1adc3718a0f07120a2c08c8117149e1b640bc827306460bfc129821480cf01744408077050603c402e90b700ce06945078389149d01de03b805d155101de02e8ee1138d019e02e8903013e283a02ec06708be3d34047809300ee137c07b802300ba02fc02c85a50032022c0b48357117d02fe033845f1ff9024e033807709ae12dc07b845f00623b8c02c8d1907cd01de033845f00ba190c03b85fd191203fa047cee300cd01de0478c7b206e42cc01885df0c121b7429581d1017e1d8c049850900ed024e04785c918f6019c22f85df057623a43b18d6100ed023e0338ee30c12177c033845f021a34d4018808f00ee0a6c03480590032113203bc06708be03dc01185df1a6a42cc03b805d0c861b746ba883920063c82047c06708be023a03bc5df0c12024c87386dd053601da086c089238d03fe421898315ba251c7cc90a512ad03de5a48066817f14cc07f40ab84d230ba033c1db00ba019c88785651331019e0ed87bd00cd022e01885df032a47b41138cf50275019e32184f9239a187c24b84f1015602fc02e808b01f6019c46f8c6e817f006402e88c704b20162055d1cd238e076c63d91ed092e017432184f9011602ac2b28c6f118d02ae8e6864309f231ec8f6849700ba022c2d28c6f1196017602e80310bbe182401e810d03fa09642c140a785da45fa02ec05d018a017418a80a71d7609f2053c05d017e187c26b8d1b216602ac05392708157187c68d83150bbe31d45a280aa817f0c5407b827c80bb00c42ef86090c863f1c11d83b5025201748599037024e103409084f521ea02fa093c8551f8e0ed42ef823b025201742778d351742049c78d8b371c0610da02ec03109720172094c09b1f8e0ed411d80310bbe182432180810241049e0558c27223504961728444802f415457b4013802e004a033c01700cd048600b81d6823f005c641410f802e2f6a086c01703c1042600b8c6a8203005c64e400b802e002a07fc0171d5103f600b8c7881f3005c61c40f7802e39ca077c017139d039e00b826681a7005c14f40c3802e1a3a05cc0170d2502d600b852e812b)) (q (ReplayFast.packedGroup 6 0x38e01882a3211903660078ce11e0a02da06ac00f039629a465540bd8062007c2a08017017a337c25080c31982023458b40c38166338205ec00f0c46338408e8c6504fa02de2cd8cc0802f003c670801f016633040468017099602dc6558a570362224a05bc00f01661e0c660401795de155c00b40b38422084c65c80071965005e00b80308163128c7b0401f803e00c2046c0c503ca22e428c4077812e2a92037c015121101ae00a882680d3003c1a44055851246ec08d8e81016d01360078a568097349c26a4049842235fa016c02d1b62084c022c785066500b6107820d0f0a374200fc0e101823382005c031001e011407e800b023600b42b18565069a007c6de805d0f9a065418a88a1076e09b44498bc9009221ea016cdf3001e00b46c28213041e36f410e8000805b00c407e802d0ac61b6c1d78007006203f42b1827b1cba406c2f0800b00d62fac2a585c7011900b601880fd005a0c34025402d806203f40168df30aca012e01885e31cba406c005806b17d61d1c2e5808c805b00c4005806b01fa2fac02285510c0e178c06c8b7b04ae01bc0e88395022e1d2c0344027801e02ca012c5e30061002e01880fd020a009406c800b0aca007e0078045115a0d344548dbd0ae647146fa400b803e00940138df300160b9416f8e65000208441078dbd201e3612013cdf32416011407e85c901861d0412b402580160a2401885e101fa158c300861720aa351c082806f008a030c00582c51ef20b7c00185c702ea0ac468880d502fe3e2c78f401f8062002c08280fd008a0a4400f85e120aa158c30080c300de185c7bc80b10007000c05e84110565007e018800b0522009c012810501fa2fac02285e3009601bc06180b101ce01a4283858101ae15946fa8ccd21e218146b88617003d002e018800f1a8e041402280fd17d6216c01685e300960a340058dbd024a01dc03780e30162047482c80e71be201546b280d711d6013466640e38062003c14680250bc6082c15d9151229501de01880fd0ac609ec6f9901b04263612005c00f0062178c1468beb168a3d3c6ed82b900ee452c16380e304b636d446c800a820b00c407e86dd07821f32016c0fd009601bc00780fd00960114061885b1a8e00b46b281051e2229a408f827305e636f40c48dda823f003c41082ad10c500b600780fd009645e40168dda8097012c018402d808a216c163802d1b69041617680ad16a100b6007804510b61ad46de812505e6295c0078045005a218c2c887688087010c0fd40fd9bde118c022802c81b30114061406f808a048408f40459bde00c4091812d01fa3b8c1e086dd00de0414666803b238e421c07d805301b202742178c65008a0152037c00f025a3f1c07e8d650eca2dec666816900de02ec0d88132824703f4091412d806203f4020845f0247169402c805b199a006404c8111020903f60188beb221e012c0078031221e2e247e381cb20b2103c8e8818b031e43c42b1838c808335cc018402d8062030c0208ccd005a35ca061c00f1b5a270a020c03101f6190c5f58263012221ea016c03108be132c7a6910f00b2016c6428d65003200b404c814b0d4e04440bc8d10803b265404b8abe802b222c007801114a2069407686891f51003e01882c1006203f4018812d01f6003c75d8463002a46545a4805b00b23324666809d003a008c1c98cca801f00c409180c3026a34b4008800f15ba010407b8b17019a282c5568f9910f501060188f15025a03ec060400f806200440618d2d001e04b400a8449008204dc0798ad9055a285209bc031025a34b449840418082004209ac03116923aea007c00f0061046605d8573023104c62ec85db15ed04b60188f0f025a06fc3408eba825f019456c412d806204b41758edb0c8a0d141a5825d1f6a3f7c923412d806204b478740fd9d760f0478740f9806217f47fe8b4901f2336407e8cd681f303e40118ce0819b1254066404587a60112096c0311d7619147ff89f2817702ec008412b9bc237d40118de8825302dc8dd406581e20192093c0310bc2157c1a98c34812700c41cc835d06b60ec410f8092824304848a788a68243128c090412584e621aa054ca5101520aba090c49f1121047e7aa8df0823b029475e41198bb6301c76041178b8e02c43a08bd6806714fc0198f54821b2cec0ee8cf282032bdc2518c8681870e24018404980920752037cc851a8e05246664045820237aa010c0ad016e0b9c0108055000601bc2e38361051e3c640224021816e02b406140159ec604340108014821b0bac24b866b168d041668881131ac904066f8846f1a8d008e1ce802281ff0e8401140fd8746008a07cc39f004503de210802281cb0e0c01140e18aba008a001c4890005030e2458002817b123400140b98902000a05bc131000502c62258002815b124c0014037893200da053c05d05f9023e31e8230810701745fb40358c1200d2030c2e700c1007e00c801e80f30b641af4077851a0402039c0f31d5d01b62f18b490bfd018e07d81cb105e272c6564061852239ba018c06300e6000c03080b7006201b40478077016201e43248491015a02041798082811f01e403b80730006123c053808f01060a2405880ad05e23e040f38135044210c46838cf906ee312a056c0ad00c202dc018806d01ee3a6c38a8011017a428c14c836503e2) (ReplayFast.packedGroup 6 0x370a001c5c7004a0aec13f82b716f6000a02fc0010766036a010c04115e20134010889713b606c403a8ace804304c457b804d004a000423180d503a2185c30c8021002201a40be805f10b60d7c1788fa080d315cc01287d1225e0bc462c885a80430004231813115ee013401281b1004202242b987d1225e0bc462c8a10804304c457b804d000215cc2c5912f134a16046b5812500d200840674089809a06c406a80f102aa1a1c3718115064a2abc08182f123160e52020caf301fa000406b849b00d2022402088ad163202b456e805713dd010607f82250ae61dac6b58713032a0104083888680833e4402040fd81fa04042508b16820322b458c80ad15ba02bc4f740ff95b2046445040fd807a00041e080d7007a03f46f28dfd0a3a16046ff40fd80020eb49308dfd01b7166400540d795ee27a458a80fd164e22a47958ada818b007c67d40c39e9216745df40c1a37604a408d8ea4812734346b18113199501ce21a9107001500e621a8038805b3f1c016818a80af015c7584047835601ca01ec463000100ae76a8ed1174e00f401d802a808715cc58d4041836204ea000c041000100e607b800a806b165c6dd402784e604e2000c027029205640608617000200d402388db001500d6013815901ba052406081a7018a19c47a681b68003000406281868003009c0ac853300020524060861901ba06846df8043041a361a013cbef02f6009c6fb8c65023a0224096913502f6319408e91d90a72102c0cd8192804f00e406181a7006a05ec0138af70202126c0c4809304ba378c6ee8457163a344c0bf8b271ace073426684390015030e0d3819d072e002c6f180ff004637e45b68dde8073009c01a80d71cca36fc0178007047633cc01c80c302a5035e6df80011106084401e8df9018727f489a403582f61602013c17b0b0237ec0618de30d0615cc01a8df902f6035c0bd8027004a030206bc0d501ca2bea013c6191cca26740138e630219030e01a8df90186069c204913481870ec41cb40358aa200d2044c11d06fd012614481348077006c02c4035804a030a00bc0151215003600685a5002d00b630b8619038d003601d8035002e00345c4878501f63f1c0b282e702de0ed424b802c807700d400b800d02ca3f1c3c28b61004a03ec8e380d701b60afc0ba805d005a0bb4120402d80161e140b2803b1712210c024802d039e02340698d5c8093002c6c780d31b1900ee2a88333005a012201ac017001a002c8f78b610f0a00ec9058fc7013600d407d91c7036a421c4ff80890542082c21e88d904762662054c1cf1085003e00780a880db003c099403180da00c2031c00f00c500d6007803480bb0174018407d80fa00c2017c00f005d074e0078f0a80cf019c01841d1a1e200c20e7c00f1615027e04f8030819f033c01840a3801e028a0e6c22b0061072e00785b0839307bc01841c5839a00c20e1c00f20b1029e00780a70061023e047803083830aa40184145801e05120dfc00f068105b60b68030837b003c121417782ee00c20ddc00f0591042e08580308373003c11f41b7801e116a0dac00f191906ce0079178835f003c77941ad801e1e0a0d3c00f1e09068e0078b4483433ce4018418b801e062a0cfc00f1e21067600789ba83333adc01841979a6600c20cac00f10a1064e1c680308107020c0184191801e45020c7c00f0e65063600786be8313003c8084187801e401a0c2c00f2389060e8e580308303003c534417f801e47420bec00f10bd05ee3e6803082f33f440184175801e45620b9c00f0d8105c688b803082d7440c0184167a11a00c20b1c00f14e1058636e803082bf076c018415b9d4600c20acc6db0061055e22f803082a7393401841518bfe00c20a7c5f90061053631e80308297190c01841498bc200c20a3c00f14c905060078a6c827f003c478413d801e23d209dc00f14a104e60078a46826f003c4774135801e0c72096c00f04f9049600781ca8247003c4104121801e21a208fc00f10d5045e0078a66820b003c43340fd801e29aa071c55f006103762b1803081b3003c13c40d58aca00c2069c5fd0061030e30280308183180c01840bf801e24f205ec00f12c102de00789668167003c41d40b1801e258a056c00f14dd01860078a74808b17ec018400d801a003c5b08fc7006a2d8404d91c713fe037406d89cc801b00c42b2800d005a35fc6c78211008900360068ba7238d003607d81f505da003430680be801b003c01880fb05da002c2b2850d00c2071c5b08f591bda323484380ad013a08f429f8f5107322eb400681011b9e387c1088dae80c30bb411a822f00160594018800f22923c145a287630f0645fc3348c8d015a037406d80610a7e305415f8bad1e9d005e01880c1002d02360078f24802f003c00b8ce104f202da00bcce1016e003c01880170c7a030c4879010803f003c4174017801e00c400f80c320aa036405e801719c22d5c00580b3198202345a284c719be02c466e85fb01aa02b417680708187003c67080c3016633045a2803101a6036400f8541098d030e018800f0186038c66040e78062003c071c3152021034e06c80bd19c22d5c00580e301ce02cc6718cc1011a03f40698cd70a3a2c9a069c0d3073103f600b801f029e0ebc66e40e38062005c005908d01c60a6c047814e81cf036467084e5016d))) (q (q (ReplayFast.packedGroup 6 0x26c1398039002632d201cc20d001e004c05e8cbb01c6082a019c58119d10006019800100fa3222000c005000222d401c8001108d00e60008011007200cc4458895114a011c419809710fd00e60008120806722ac000c001002203c456e80330002004407880771ec500ce000801101e225ea016c28901810006008802d029600940a88179006603848ca802901f6000466a4033805a00940bc8033191202f201ac28902522f0c02a402d806604ec01a802d02aa168c39a876b212e12840264035822e00ce01c8035006600b44c98af10bb601447cc815503e228b43b582e50076060c58b403b804a01e4021906e807300e401d8035130a027c7cc89588077052c01680390076021c01b8097146100ee01c8035155e3e6404f8a0c807303ec012817904e6038490b8cc4806b00cc56c802502f200d46448976806b00cc56c802502f200a4644806e806700b405780a1159900b6016800515cd00b601680050062052c012817902a20334033403182aa1cd437180c3164100b600280608047052c01f402185ca01e2000c0f9000100760e480008033053c000400f81a60002003c00701ba443a005c0151181001e000800f000e002c27480450396006404381c31c8a06b41d48e8f1e2e2662005c00b001e2662005c00b024a007414482ed02e600840ae8f810cee39e2010c001000e002c092801d05da01143068070803b0004003800b02e604940228005036600645c18fc5012100660078ac2802702fc07880b2801f001c005817309fa00140078013074a0822009cf09001f001c231800b829205e4887400984e604ea003c14902a2052c0168124800b00240038005029a07040af80e3121e004c0078fc7014e039c2c1803b045a08ec005816916f6023416a400b81ce00140a680070382017405385831f8e243c009803b045a08ec0078839037632b2004c007000a05340e0890f002600247e380e70b0600ec36f4009800a001c0af80e31085001e0538007000a057c1dd8fc70f7a0db44b9800501ce3f1c1768711005205ac0d440078022000400c82a3000a0174092800f0016039c0af87bd000e03b4006859d05a9001e00080190546001402e8125001e002c073815f0536001c04782d504e604fc02681bf01aa160c004400b80d60004073800502be3f1c00c829b011e0044009885b05060bc402e8125001e001c2a8801d105220c4091800b0882177413986e90b5a07142918d96803b01fc08d8c6e80330534012815b003209946174019800a057c00c80d5029a0094617809b00b500660a68025185e026c0ad8019003a3f1c45c823a803b0174092800f000e03640fd88390376328c650820d193d004e003800502be182401282890626042c0b8815b057e171c05a8f5104c1003e00285a502d605340e08609004a022a005cefb0245001e00082a1004a00140af815b0a66053405540059dc60004069800b000a07ec30480250a22171c04a400580020174069800b01b2001c041800500ba029c06c82e10a3202a2002c001014e3f1c9058609004a007415085c702ce00140b489ff210e03ba003c12501f606ec41c8caf1946001c1098c9e801705343048025001e05dc18990a5187a0b947c0815b001602e4009400f80ba008c01881f10042003c03480111ec60322010c0010062008c02e81250042034c019851103ee13f402980e7013602742c28756806700c40118229000203ec02e812501a6272c003ccaf1946001c1088ca08063000401180fb00ba049406985191396039c0188ca3193e084c657403180ba007a011c2ed1f8e029c0b781b9117237b404d8ef480430004069814d0061002e02e814d0015007600086090542043c0ad400981ca362a001c015000600240d283290dc61c4c76080d113ad002600e80d88007000c004801d90f601740a584950102216c1a886c510a622b2004c00301f600540d28ca3031a00240d283290dc61b1414c89ea801306940f883290dc61a7485d83b5194601740a58081065206443718cbf0e263b040a24003802a210c0d283290dc61c4c76089828003000c0b080090782000200cc1a724cd002e01981668013000c02e803c8007000c0cc800102ae00240758019049a3ffc73e8681003a3b8c5a4910f03060264010800b022214cc09580391086024c0118034807300040ab910f03321a0473e8fff1e9a03ac1da88b713950066001800102ae006402c40098006000401c800902ae1692004c00102ae06642b5851b1e9a09347718b490012332c66480e9001500e6001800102ae052c0cb801c804f00544884003800601240398f4d0002017c7ff8ee316921694005836d10da010465e8039004d01ce06e805f805a0742024c003009209ec02f4069809a067c0be8eb280bf03ec09280c48093000c000804900be11540638d2b0876103467d818f033a3ccc66985911979017e001800b009203dc58b40498306001c0934041817610d4039800b01e218ba010c0251f0e0a2404c817522150076012805b00b2026c04c801b0032082c0888f8700920ad2001c00300420074020801100be12847958abd1fb616743b4405f8276058c78940419116041c457401d916a000c0088ae7015e0182001c0410022000c453812f003a0602001c0210082000423180d503a2185c2c0804302da482c3a5805f0a3214440018e630b36) (ReplayFast.packedGroup 5 0x300450b82f100590036004800a800b00240018005164d002e00188a8800f0504001c0130003001c02e80030002038c0088009001604144588273001a21f4011809710b61ac4010400d80122112005c0030002038c004800f0276002c017800c801f000c00080e3001209cc0068979000600040718009002e025c551400d8002003c00880f10016036401e400b800e007400040078006000407180110012001c0a38ad9114601ec4958991012e2aea003c0030002038c008800901ee001c09d810501e2003402581af13c210d405180190161001e07b80030002038c0048273042e001c0058831012e21f2005c003002209cc00380f7000a00042a8801f1fb61cfc3128038800f03dc000800f01b2352c6e64003800a00ac0038003002205044cc82ed002a2b1c0058019010a02940d180ca802b2b0c00a8037146100864278ec48033006408440158032021a005c0190121000e000800f0006231c00e8062800700440a0806f005601ec0798273000e002c0d580031141002e008806f01e6000400780fb195900260058141001200540098028802b000400780150016001428d80ad0ae603ec09d8011026e03cc0194015800a0054008800b027603cc000800f0012004c28d80fb006615cc08f8065003a060200ac001001e004c005851b000a01b407d813d0ae60aac674400b802a00940058009004e0014499851b1f420bc4179802111c9009e28d8001005603d4561401580020024009801d00260044004800b002a000400780050a36007c2b9803a803f004c59081b100ca00a40134015800a005441b80971101005600c8fa105e6216c0408833093221fa005c011028600540798001001e03ec139800b0026485c661400b84e600140a180fb002a0044079851b0006049400f8ca3030a32c42b980311159002601f800b000a00242b980b6801700d400581d30002003c06c80fb1072330a005c0350016000400780d9002203cc07d8273198500fe01a800b0022231c07980bd011a036407d8843000604949074035800a00d4008800101b206f4007899d12fe212c00980f1007b169466140358ae6188c28d803f006a0004009800f007709cc01d4035807e00f4008804105e20bcc42180f112ae00d404f898e808315cc2ec80df0c521dac3b688430d8a1cec0788295053216a41098528807f02f42b986230013000400780130a36002401d403d807a25bc4a9801921ca25da01ec7450275006600c80008077485c1558dd6807309cc07b85f7177d00ae2b5800080370374000401381aa0002004c0090002004c2d2400980020024009c0d5011900260048001001e00ac02c805b0036)) (q (ReplayFast.packedGroup 2 0x6c00480010006003c008800b000a055c56d80f100f624bc4cb849705da071c2c0800c801f003c001805d1629003e001800f0022050405780010006002400d88a8801f000c0048adb00360002006c04f19d10016002800d15ee003c00980031629004e00184a10022015c0a0400f8276005c56c81b1048a) (ReplayFast.packedGroup 0 0x70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26404 : (runProg 6 (evenMask 217) (s26404,get4 s26404 0) p26404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h54 h56 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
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
  have u4 := (R u68 Z141 68)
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s26404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4623,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R Z5522 u106 106),Z917,Z917⟩,⟨(R u7 Z1995 7),Z6596,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3119,(R Z7768 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z291,(R (R Z4858 u38 38) u76 76),Z291,Z291⟩,⟨Z1235,(R Z5667 u106 106),Z1235,Z1235⟩,⟨Z2334,Z6976,Z2334,Z2334⟩,Z3427⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z5007 u38 38),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1580 91),Z5821,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2542 121),Z7225,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩,⟨⟨(R u7 Z719 7),(R (R Z5277 u22 22) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,Z6260,Z1765,Z1765⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z7512 u28 28),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,(R (R (R Z4033 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4738 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,Z5559,Z1051,Z1051⟩,⟨(R u56 Z2047 56),Z6682,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7848,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4883 u50 50) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1372 91),(R (R (R Z5711 u38 38) u50 50) u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2407,Z7069,Z2407,Z2407⟩,Z3456⟩,⟨⟨Z620,Z5031,Z620,Z620⟩,⟨Z1614,(R (R Z5849 u53 53) u117 117),Z1614,Z1614⟩,⟨Z2623,(R Z7283 u44 44),Z2623,Z2623⟩,Z3733⟩,⟨⟨Z765,(R (R (R Z5309 u22 22) u53 53) u117 117),Z765,Z765⟩,⟨Z1824,Z6340,Z1824,Z1824⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7592 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,(R Z4199 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4777 u22 22) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1128 u118 118),(R (R Z5594 u53 53) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2086 57),Z6889,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z364 71),(R (R Z4927 u22 22) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1427 91),(R (R Z5738 u38 38) u50 50),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2449 u107 107),Z7123,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3524⟩,⟨⟨Z651,(R (R (R Z5198 u22 22) u90 90) u106 106),Z651,Z651⟩,⟨Z1653,Z6092,Z1653,Z1653⟩,⟨Z2657,Z7338,Z2657,Z2657⟩,Z3789⟩,⟨⟨Z799,(R (R Z5368 u38 38) u90 90),Z799,Z799⟩,⟨(R u68 Z1864 68),Z6448,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2958 121),(R Z7695 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4830 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z5631,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6915,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3372⟩,⟨⟨(R u65 Z427 65),Z4967,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1499,(R (R Z5778 u50 50) u106 106),Z1499,Z1499⟩,⟨Z2489,Z7165,Z2489,Z2489⟩,Z3614⟩,⟨⟨Z686,(R (R Z5241 u22 22) u50 50),Z686,Z686⟩,⟨(R u65 Z1703 65),Z6168,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2695,Z7443,Z2695,Z2695⟩,Z3866⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,Z6524,Z1957,Z1957⟩,⟨(R u121 Z3046 121),(R Z7747 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z961 91),(R Z5534 u38 38),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u71 Z2010 71),Z6636,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7799 u44 44),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z295,(R (R Z4863 u76 76) u106 106),Z295,Z295⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5676 u53 53) u107 107) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2344,Z7021,Z2344,Z2344⟩,Z3434⟩,⟨⟨Z515,(R (R Z5015 u50 50) u106 106),Z515,Z515⟩,⟨(R u91 Z1586 91),(R Z5826 u50 50),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2589,(R Z7244 u44 44),Z2589,Z2589⟩,Z3689⟩,⟨⟨(R u7 Z725 7),(R (R Z5286 u22 22) u50 50),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1788,(R Z6280 u44 44),Z1788,Z1788⟩,⟨(R Z2876 u120 120),(R Z7529 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4055 u22 22)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4742 u76 76) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1073 u117 117),Z5564,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2058,(R Z6694 u44 44),Z2058,Z2058⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z332 71),(R (R Z4889 u50 50) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1377 91),(R (R Z5716 u38 38) u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2418,Z7075,Z2418,Z2418⟩,Z3471⟩,⟨⟨Z628,(R Z5036 u50 50),Z628,Z628⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5858 u50 50) u53 53) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2635,Z7295,Z2635,Z2635⟩,Z3750⟩,⟨⟨Z773,(R (R (R Z5336 u53 53) u90 90) u117 117),Z773,Z773⟩,⟨Z1849,Z6380,Z1849,Z1849⟩,⟨(R u57 Z2946 57),(R Z7596 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4782 u22 22) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R (R Z5602 u38 38) u50 50),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z6893,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u71 Z368 71),(R Z4932 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5748 u38 38) u53 53) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2453 u107 107),(R Z7129 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3569⟩,⟨⟨Z657,(R (R Z5203 u22 22) u90 90),Z657,Z657⟩,⟨Z1657,Z6124,Z1657,Z1657⟩,⟨Z2662,(R Z7360 u28 28),Z2662,Z2662⟩,Z3830⟩,⟨⟨(R Z806 u76 76),(R (R Z5374 u90 90) u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6468,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2962 121),Z7716,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4834 u53 53) u76 76) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5637,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6924,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3378⟩,⟨⟨Z436,(R Z4981 u106 106),Z436,Z436⟩,⟨(R u126 Z1541 126),(R Z5789 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2498,(R Z7169 u44 44),Z2498,Z2498⟩,Z3619⟩,⟨⟨Z699,(R (R Z5248 u22 22) u106 106),Z699,Z699⟩,⟨Z1727,Z6208,Z1727,Z1727⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7451 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3881⟩,⟨⟨(R u65 Z853 65),(R (R Z5403 u50 50) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1973 u118 118),(R Z6550 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7753 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R (R (R Z4539 u38 38) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4671,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z977 20),(R (R Z5542 u106 106) u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2018 71),Z6648,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3198 126),(R Z7823 u44 44),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4869 u76 76) u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1280 121),Z5688,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2382 126),Z7048,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3443⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z5020 u106 106),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u91 Z1591 91),(R (R Z5833 u53 53) u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2607 u118 118),(R Z7252 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3707⟩,⟨⟨(R u71 Z740 71),(R Z5293 u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6300,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z7568 u28 28),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R Z4079 u38 38)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4746 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R (R (R Z5573 u50 50) u53 53) u117 117),Z1105,Z1105⟩,⟨Z2071,Z6708,Z2071,Z2071⟩,Z3244⟩,⟨⟨(R u7 Z337 7),(R Z4897 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1384 91),(R (R Z5724 u38 38) u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2429,Z7081,Z2429,Z2429⟩,Z3503⟩,⟨⟨Z635,(R (R (R Z5043 u50 50) u53 53) u117 117),Z635,Z635⟩,⟨Z1640,Z6030,Z1640,Z1640⟩,⟨Z2645,Z7300,Z2645,Z2645⟩,Z3756⟩,⟨⟨Z777,(R (R (R Z5348 u53 53) u90 90) u117 117),Z777,Z777⟩,⟨(R u68 Z1854 68),Z6408,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2950 121),Z7625,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4251 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4793 u50 50) u76 76) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5613 u53 53) u106 106) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6897 u44 44),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3321⟩,⟨⟨(R u1 Z389 1),(R (R Z4941 u38 38) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1484,(R (R Z5762 u50 50) u106 106),Z1484,Z1484⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7135 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3593⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5224 u22 22) u38 38),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z6136,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2666,Z7400,Z2666,Z2666⟩,Z3854⟩,⟨⟨Z811,(R (R Z5380 u90 90) u106 106),Z811,Z811⟩,⟨Z1902,Z6484,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7725,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4405 u53 53) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z4841 u76 76),Z247,Z247⟩,⟨(R u56 Z1191 56),(R (R Z5643 u53 53) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6934,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3385⟩,⟨⟨Z456,Z4986,Z456,Z456⟩,⟨Z1553,(R (R (R Z5798 u53 53) u107 107) u117 117),Z1553,Z1553⟩,⟨Z2502,(R Z7178 u28 28),Z2502,Z2502⟩,Z3635⟩,⟨⟨Z703,(R (R Z5260 u22 22) u38 38),Z703,Z703⟩,⟨Z1750,Z6228,Z1750,Z1750⟩,⟨Z2825,Z7481,Z2825,Z2825⟩,Z3885⟩,⟨⟨Z864,(R (R (R Z5408 u53 53) u90 90) u117 117),Z864,Z864⟩,⟨Z1977,(R Z6558 u28 28),Z1977,Z1977⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7760 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R (R Z4575 u53 53) u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4715 u53 53) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R (R Z5547 u53 53) u106 106) u117 117),Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z6664,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3203 126),(R Z7838 u44 44),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4876 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5698 u53 53) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2394 126),Z7061,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3449⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z5025 u53 53) u107 107) u117 117),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R u91 Z1597 91),(R Z5842 u50 50),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2612 u118 118),(R Z7261 u44 44),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3715⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6324,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z7588 u28 28),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,Z4093⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4768 u22 22) u76 76) u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1124 u118 118),(R (R Z5583 u53 53) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2080 u120 120),Z6885,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3259⟩,⟨⟨(R u7 Z344 7),(R Z4923 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1390 91),(R Z5730 u38 38),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2437,Z7102,Z2437,Z2437⟩,Z3510⟩,⟨⟨Z646,(R (R Z5052 u53 53) u117 117),Z646,Z646⟩,⟨Z1646,Z6056,Z1646,Z1646⟩,⟨Z2651,Z7332,Z2651,Z2651⟩,Z3762⟩,⟨⟨Z782,(R Z5358 u90 90),Z782,Z782⟩,⟨(R u68 Z1859 68),Z6424,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2954 121),Z7687,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4297 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R Z4798 u76 76) u90 90),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1158 71),Z5625,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2209,Z6902,Z2209,Z2209⟩,Z3333⟩,⟨⟨(R u65 Z418 65),(R Z4947 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1495,(R (R (R Z5770 u53 53) u106 106) u117 117),Z1495,Z1495⟩,⟨Z2484,Z7156,Z2484,Z2484⟩,Z3609⟩,⟨⟨Z680,(R (R (R Z5231 u22 22) u53 53) u117 117),Z680,Z680⟩,⟨(R u65 Z1695 65),(R Z6154 u44 44),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2683 56),Z7421,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3861⟩,⟨⟨(R u1 Z825 1),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1922 u117 117),Z6508,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3029 57),Z7732,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4423⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4852 u38 38) u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5658 u38 38),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2321 u61 61),Z6941,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3415⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4992 u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1568,(R (R (R Z5812 u53 53) u107 107) u117 117),Z1568,Z1568⟩,⟨Z2506,(R Z7192 u28 28),Z2506,Z2506⟩,Z3647⟩,⟨⟨(R u7 Z710 7),(R (R Z5272 u22 22) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1759 u106 106),Z6244,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2833 56),(R Z7485 u44 44),(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R Z3995 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5512 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z6576,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3115,(R (R Z7764 u28 28) u44 44),Z3115,Z3115⟩,(R Z4591 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4628 u50 50),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z943 u27 27),Z5524,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1996 7),Z6600,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3120,(R Z7787 u44 44),Z3120,Z3120⟩⟩,⟨⟨Z292,(R (R Z4860 u76 76) u106 106),Z292,Z292⟩,⟨(R u57 Z1242 57),(R (R (R Z5668 u53 53) u106 106) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,(R Z6988 u44 44),Z2336,Z2336⟩,Z3428⟩,⟨⟨Z493,(R Z5011 u38 38),Z493,Z493⟩,⟨Z1583,Z5822,Z1583,Z1583⟩,⟨(R u121 Z2547 121),Z7227,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3665⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,Z6268,Z1773,Z1773⟩,⟨(R (R Z2873 u117 117) u120 120),Z7517,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,(R (R (R Z4035 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4739 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,(R Z5560 u50 50),Z1054,Z1054⟩,⟨(R u56 Z2049 56),Z6688,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3211,(R Z7849 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z326 71),(R Z4884 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1373 91),(R (R Z5712 u38 38) u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2413,Z7071,Z2413,Z2413⟩,Z3458⟩,⟨⟨Z621,(R (R Z5032 u53 53) u117 117),Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5853 u50 50) u53 53) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z7285,Z2629,Z2629⟩,Z3735⟩,⟨⟨Z768,(R Z5328 u90 90),Z768,Z768⟩,⟨Z1830,Z6342,Z1830,Z1830⟩,⟨(R u57 Z2940 57),(R (R Z7593 u28 28) u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4203 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4778 u22 22) u50 50) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,(R (R Z5598 u38 38) u106 106),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z6890,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4928 u22 22) u107 107),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2450 u107 107),(R Z7124 u44 44),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3563⟩,⟨⟨Z652,(R (R (R Z5199 u22 22) u90 90) u107 107),Z652,Z652⟩,⟨Z1654,Z6100,Z1654,Z1654⟩,⟨Z2658,Z7341,Z2658,Z2658⟩,Z3823⟩,⟨⟨Z800,(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),Z800,Z800⟩,⟨Z1865,Z6452,Z1865,Z1865⟩,⟨(R u121 Z2959 121),(R Z7696 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4371⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4831 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5632 u50 50),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6919,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3373⟩,⟨⟨(R u65 Z428 65),Z4971,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1530 126),(R (R (R Z5779 u53 53) u106 106) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2491,Z7166,Z2491,Z2491⟩,Z3615⟩,⟨⟨Z687,(R Z5242 u22 22),Z687,Z687⟩,⟨(R u65 Z1704 65),Z6172,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2700,(R Z7446 u28 28),Z2700,Z2700⟩,Z3868⟩,⟨⟨(R u65 Z847 65),(R Z5395 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1959,Z6526,Z1959,Z1959⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z7750 u28 28) u44 44),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4659 u53 53) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5536 u38 38) u50 50),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2012 71),(R Z6638 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7808 u44 44),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z296,(R (R (R (R Z4864 u53 53) u76 76) u106 106) u117 117),Z296,Z296⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5680,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2345,(R Z7032 u44 44),Z2345,Z2345⟩,Z3437⟩,⟨⟨(R Z517 u27 27),(R Z5016 u106 106),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1588,(R Z5827 u50 50),Z1588,Z1588⟩,⟨Z2590,Z7246,Z2590,Z2590⟩,Z3690⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1790,Z6284,Z1790,Z1790⟩,⟨(R Z2877 u117 117),(R Z7548 u44 44),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4743 u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1074 u117 117),Z5565,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2061,(R Z6696 u44 44),Z2061,Z2061⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u91 Z1378 91),(R (R Z5717 u38 38) u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2423,Z7077,Z2423,Z2423⟩,Z3472⟩,⟨⟨Z629,Z5037,Z629,Z629⟩,⟨Z1635,(R (R (R Z5859 u50 50) u53 53) u117 117),Z1635,Z1635⟩,⟨Z2640,(R Z7297 u28 28),Z2640,Z2640⟩,Z3752⟩,⟨⟨Z774,(R Z5340 u90 90),Z774,Z774⟩,⟨(R u68 Z1851 68),Z6384,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2947 57),Z7613,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4237 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4783 u22 22) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R Z5603 u38 38),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z6894,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3317⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5755 u50 50) u106 106) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2454,(R Z7130 u28 28),Z2454,Z2454⟩,Z3570⟩,⟨⟨Z663,(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),Z663,Z663⟩,⟨Z1658,Z6126,Z1658,Z1658⟩,⟨Z2663,(R Z7388 u44 44),Z2663,Z2663⟩,Z3831⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5376 u50 50) u90 90) u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1897 u53 53),Z6472,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2963 121),(R Z7719 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4391⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4837 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5638 u50 50),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6925,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3380⟩,⟨⟨Z440,(R Z4982 u107 107),Z440,Z440⟩,⟨(R u126 Z1542 126),(R (R Z5790 u50 50) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2499,Z7170,Z2499,Z2499⟩,Z3620⟩,⟨⟨Z700,(R Z5253 u22 22),Z700,Z700⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z6218 u44 44),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7452 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3882⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1974 u118 118),(R Z6552 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3071,(R Z7754 u28 28),Z3071,Z3071⟩,(R Z4549 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z983 20),(R Z5543 u106 106),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2019 71),Z6652,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3199 126),Z7825,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4870 u50 50) u76 76) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5689 u53 53) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2384 126),Z7051,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3445⟩,⟨⟨Z547,(R Z5021 u107 107),Z547,Z547⟩,⟨(R u91 Z1592 91),(R (R Z5834 u53 53) u117 117),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2608 u118 118),(R (R Z7253 u28 28) u44 44),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3708⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1814 u67 67),Z6304,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u56 Z2884 56),(R Z7578 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4747 u53 53) u76 76) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R (R Z5577 u53 53) u117 117),Z1108,Z1108⟩,⟨Z2074,Z6710,Z2074,Z2074⟩,Z3247⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4899 u53 53) u76 76) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1387 91),(R Z5725 u38 38),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2430,Z7090,Z2430,Z2430⟩,Z3505⟩,⟨⟨Z637,(R Z5046 u50 50),Z637,Z637⟩,⟨Z1642,Z6032,Z1642,Z1642⟩,⟨Z2646,Z7302,Z2646,Z2646⟩,Z3758⟩,⟨⟨Z778,(R (R Z5352 u38 38) u90 90),Z778,Z778⟩,⟨Z1855,(R Z6410 u28 28),Z1855,Z1855⟩,⟨(R u121 Z2951 121),Z7626,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R Z4794 u76 76) u90 90),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5617 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6898,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3323⟩,⟨⟨(R u1 Z392 1),(R Z4944 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,(R Z5763 u106 106),Z1485,Z1485⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7136 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3595⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5225 u22 22) u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z6148,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2671 56),Z7409,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3858⟩,⟨⟨(R u1 Z814 1),(R (R Z5381 u90 90) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,Z6492,Z1919,Z1919⟩,⟨(R u57 Z3019 57),(R Z7727 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4407 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R (R Z4845 u53 53) u76 76) u117 117),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5648 u53 53) u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6936 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3386⟩,⟨⟨Z459,(R (R Z4987 u53 53) u117 117),Z459,Z459⟩,⟨Z1557,(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),Z1557,Z1557⟩,⟨Z2503,Z7179,Z2503,Z2503⟩,Z3642⟩,⟨⟨Z704,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z704,Z704⟩,⟨Z1751,Z6232,Z1751,Z1751⟩,⟨(R u56 Z2830 56),Z7482,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3886⟩,⟨⟨(R u20 Z866 20),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u7 Z1981 7),(R Z6562 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7761 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R (R (R Z4576 u53 53) u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4716 u53 53) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1044 u22 22),(R Z5550 u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2024,Z6672,Z2024,Z2024⟩,⟨(R u126 Z3205 126),(R Z7844 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4877 u50 50) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1368 91),Z5701,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2401,Z7063,Z2401,Z2401⟩,Z3451⟩,⟨⟨Z599,(R Z5028 u107 107),Z599,Z599⟩,⟨(R u91 Z1598 91),(R (R Z5843 u53 53) u117 117),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2613,Z7263,Z2613,Z2613⟩,Z3716⟩,⟨⟨(R u71 Z749 71),(R (R Z5301 u22 22) u50 50),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,Z6328,Z1818,Z1818⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z7589 u28 28),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R (R Z4107 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4771 u22 22) u76 76),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1125 u118 118),(R Z5588 u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2081 u120 120),Z6886,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3260⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4924 u22 22),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u91 Z1391 91),(R Z5733 u38 38),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2441,(R Z7103 u44 44),Z2441,Z2441⟩,Z3512⟩,⟨⟨Z647,(R (R Z5053 u53 53) u117 117),Z647,Z647⟩,⟨Z1649,Z6060,Z1649,Z1649⟩,⟨Z2652,(R Z7333 u28 28),Z2652,Z2652⟩,Z3763⟩,⟨⟨Z787,(R (R (R Z5359 u53 53) u90 90) u117 117),Z787,Z787⟩,⟨(R u68 Z1860 68),Z6428,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2955 121),(R Z7689 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4299 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R Z4822 u53 53) u76 76) u117 117),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R Z5626 u50 50),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2210 u44 44),Z6905,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3335⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4948 u53 53) u90 90) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1496,(R (R Z5774 u50 50) u106 106),Z1496,Z1496⟩,⟨Z2485,Z7157,Z2485,Z2485⟩,Z3610⟩,⟨⟨Z681,(R Z5234 u22 22),Z681,Z681⟩,⟨(R u65 Z1698 65),Z6160,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7439,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3862⟩,⟨⟨(R u1 Z827 1),(R (R Z5389 u90 90) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1923 u117 117),Z6512,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3030 57),(R Z7736 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4431 u106 106)⟩⟩,⟨⟨⟨Z287,(R (R (R Z4853 u38 38) u50 50) u76 76),Z287,Z287⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5659 u38 38) u53 53) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2322,(R Z6942 u44 44),Z2322,Z2322⟩,Z3422⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4997,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1574 u27 27),(R (R (R Z5813 u53 53) u107 107) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2507,Z7193,Z2507,Z2507⟩,Z3649⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u106 106),Z6248,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2834 56),Z7488,(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R (R Z4007 u38 38) u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5513,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6580,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3116,(R (R Z7765 u28 28) u44 44),Z3116,Z3116⟩,(R Z4595 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4635 u53 53) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z954 91),Z5527,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u7 Z1997 7),(R Z6614 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3121,(R Z7791 u44 44),Z3121,Z3121⟩⟩,⟨⟨Z293,(R (R Z4861 u76 76) u106 106),Z293,Z293⟩,⟨(R u57 Z1244 57),(R Z5670 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2339,(R Z6996 u28 28),Z2339,Z2339⟩,Z3430⟩,⟨⟨Z497,(R (R Z5012 u106 106) u107 107),Z497,Z497⟩,⟨(R u91 Z1584 91),(R Z5823 u50 50),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2548 121),Z7236,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3666⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1779,Z6272,Z1779,Z1779⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7526 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R (R Z4036 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4740 u38 38) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1060,Z5561,Z1060,Z1060⟩,⟨(R Z2052 u38 38),(R Z6690 u44 44),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3231,(R Z7851 u44 44),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4885 u53 53) u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1375 91),(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2415,(R Z7072 u28 28),Z2415,Z2415⟩,Z3469⟩,⟨⟨Z625,Z5034,Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5855 u50 50),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z7288 u44 44),Z2632,Z2632⟩,Z3737⟩,⟨⟨Z770,(R (R Z5331 u90 90) u107 107),Z770,Z770⟩,⟨Z1846,Z6348,Z1846,Z1846⟩,⟨(R u57 Z2941 57),(R Z7594 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4215 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4779 u22 22) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R Z5600 u38 38),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),(R Z6891 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4930 u22 22),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1447,(R (R Z5741 u38 38) u50 50),Z1447,Z1447⟩,⟨Z2451,Z7126,Z2451,Z2451⟩,Z3564⟩,⟨⟨Z653,(R (R Z5200 u22 22) u90 90),Z653,Z653⟩,⟨Z1655,Z6108,Z1655,Z1655⟩,⟨Z2660,Z7342,Z2660,Z2660⟩,Z3826⟩,⟨⟨Z804,(R (R Z5371 u38 38) u90 90),Z804,Z804⟩,⟨Z1871,Z6460,Z1871,Z1871⟩,⟨(R u121 Z2960 121),(R Z7701 u44 44),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4379 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4832 u50 50) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z5633,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6920,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3375⟩,⟨⟨(R u65 Z430 65),(R Z4973 u50 50),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1535 126),(R (R (R Z5784 u53 53) u106 106) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2495,(R Z7167 u44 44),Z2495,Z2495⟩,Z3616⟩,⟨⟨Z692,(R (R (R Z5243 u22 22) u53 53) u117 117),Z692,Z692⟩,⟨Z1712,Z6188,Z1712,Z1712⟩,⟨Z2706,(R Z7448 u28 28),Z2706,Z2706⟩,Z3875⟩,⟨⟨(R u65 Z849 65),(R (R Z5397 u50 50) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1965,Z6532,Z1965,Z1965⟩,⟨(R u121 Z3055 121),(R Z7751 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4519 u38 38) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4665,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z971 20),(R (R (R Z5538 u38 38) u53 53) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2013 71),Z6644,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7813 u44 44),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4866 u76 76) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5682,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2346,Z7038,Z2346,Z2346⟩,Z3439⟩,⟨⟨(R Z519 u27 27),(R (R (R Z5017 u53 53) u106 106) u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1589,(R (R Z5828 u53 53) u117 117),Z1589,Z1589⟩,⟨Z2596,(R Z7250 u28 28),Z2596,Z2596⟩,Z3691⟩,⟨⟨(R u71 Z736 71),(R Z5290 u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,Z6288,Z1791,Z1791⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z7557 u44 44),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,Z4067⟩⟩,⟨⟨⟨Z35,(R Z4744 u76 76),Z35,Z35⟩,⟨(R Z1075 u117 117),(R (R Z5568 u53 53) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2067,(R Z6698 u44 44),Z2067,Z2067⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z334,(R (R Z4893 u50 50) u76 76),Z334,Z334⟩,⟨(R u91 Z1379 91),(R (R (R Z5719 u38 38) u50 50) u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2425,(R Z7078 u44 44),Z2425,Z2425⟩,Z3500⟩,⟨⟨Z631,Z5041,Z631,Z631⟩,⟨Z1637,(R (R Z5864 u53 53) u117 117),Z1637,Z1637⟩,⟨Z2643,Z7298,Z2643,Z2643⟩,Z3753⟩,⟨⟨Z775,(R Z5344 u90 90),Z775,Z775⟩,⟨Z1852,Z6400,Z1852,Z1852⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7614 u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4239 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4787 u76 76) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6895,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3318⟩,⟨⟨(R u71 Z370 71),(R Z4939 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2463,(R Z7132 u28 28),Z2463,Z2463⟩,Z3589⟩,⟨⟨(R Z673 u30 30),(R (R Z5206 u22 22) u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1663 1),(R Z6130 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2664,(R Z7393 u44 44),Z2664,Z2664⟩,Z3833⟩,⟨⟨(R Z809 u76 76),(R (R Z5377 u90 90) u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1898,Z6476,Z1898,Z1898⟩,⟨(R u121 Z2964 121),(R Z7723 u44 44),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4393⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4838 u38 38) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,(R (R (R Z5639 u50 50) u53 53) u117 117),Z1177,Z1177⟩,⟨Z2295,Z6927,Z2295,Z2295⟩,Z3382⟩,⟨⟨Z452,Z4983,Z452,Z452⟩,⟨(R u126 Z1546 126),(R (R (R Z5792 u53 53) u107 107) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2500,Z7173,Z2500,Z2500⟩,Z3632⟩,⟨⟨Z701,(R (R (R Z5254 u22 22) u53 53) u117 117),Z701,Z701⟩,⟨Z1741,Z6224,Z1741,Z1741⟩,⟨(R (R Z2717 u84 84) u120 120),Z7473,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3883⟩,⟨⟨(R u65 Z856 65),(R (R Z5406 u50 50) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1975 u118 118),(R (R Z6554 u28 28) u44 44),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7757 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R (R Z4555 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4695 u53 53) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R Z5545 u50 50) u106 106),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨(R u71 Z2021 71),Z6656,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3200 126),Z7826,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5694 u50 50) u53 53) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2388 126),(R Z7058 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3446⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5022 u107 107),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1594,(R Z5838 u50 50),Z1594,Z1594⟩,⟨Z2610,(R Z7254 u28 28),Z2610,Z2610⟩,Z3710⟩,⟨⟨(R u71 Z745 71),(R Z5297 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6308,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u56 Z2885 56),Z7583,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4749 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z5580,Z1114,Z1114⟩,⟨(R Z2077 u120 120),Z6712,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3257⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4900 u53 53) u76 76) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1388 91),(R (R Z5726 u38 38) u50 50),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2431,(R Z7091 u44 44),Z2431,Z2431⟩,Z3508⟩,⟨⟨Z641,(R (R Z5047 u53 53) u117 117),Z641,Z641⟩,⟨Z1643,Z6040,Z1643,Z1643⟩,⟨Z2647,(R Z7303 u44 44),Z2647,Z2647⟩,Z3759⟩,⟨⟨Z779,(R (R Z5353 u90 90) u106 106),Z779,Z779⟩,⟨(R u68 Z1857 68),(R Z6412 u28 28),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2952 121),(R Z7647 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R (R (R Z4795 u53 53) u76 76) u90 90) u117 117),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u7 Z1148 7),(R (R Z5619 u50 50) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6899,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3326⟩,⟨⟨(R u1 Z398 1),(R Z4945 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,(R (R (R Z5764 u53 53) u106 106) u117 117),Z1487,Z1487⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7150,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3596⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5227 u22 22),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6150,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2672 56),Z7412,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3859⟩,⟨⟨(R u1 Z817 1),(R (R Z5382 u90 90) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u117 117),(R Z6494 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3020 57),(R Z7728 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4408 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R Z4849 u38 38) u76 76) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1210,(R (R Z5649 u53 53) u117 117),Z1210,Z1210⟩,⟨(R (R Z2319 u46 46) u61 61),Z6938,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3388⟩,⟨⟨Z461,Z4990,Z461,Z461⟩,⟨Z1562,(R (R Z5806 u50 50) u107 107),Z1562,Z1562⟩,⟨Z2504,Z7186,Z2504,Z2504⟩,Z3644⟩,⟨⟨Z705,(R (R Z5269 u22 22) u106 106),Z705,Z705⟩,⟨Z1754,Z6236,Z1754,Z1754⟩,⟨(R u56 Z2831 56),(R Z7483 u44 44),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z3975 u76 76)⟩,⟨⟨Z897,(R (R (R Z5414 u53 53) u90 90) u117 117),Z897,Z897⟩,⟨(R u7 Z1984 7),(R Z6566 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3102,(R Z7762 u28 28),Z3102,Z3102⟩,(R Z4583 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4719 u53 53) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5551 u107 107),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2030,(R Z6674 u44 44),Z2030,Z2030⟩,⟨(R u126 Z3206 126),(R Z7845 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4879 u53 53) u76 76) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1369 91),(R (R Z5703 u53 53) u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2402,(R Z7064 u44 44),Z2402,Z2402⟩,Z3452⟩,⟨⟨Z609,Z5029,Z609,Z609⟩,⟨Z1603,Z5846,Z1603,Z1603⟩,⟨Z2619,Z7276,Z2619,Z2619⟩,Z3719⟩,⟨⟨(R u71 Z751 71),(R (R Z5302 u22 22) u50 50),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,Z6332,Z1819,Z1819⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z7590 u28 28),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,Z4119⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4774 u22 22) u76 76) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1126 u118 118),Z5590,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2082 u120 120),Z6887,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u71 Z362 71),(R Z4925 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1392 91),(R Z5736 u38 38),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2443,(R Z7118 u28 28),Z2443,Z2443⟩,Z3519⟩,⟨⟨Z649,(R (R Z5195 u22 22) u90 90),Z649,Z649⟩,⟨Z1650,Z6068,Z1650,Z1650⟩,⟨Z2655,Z7334,Z2655,Z2655⟩,Z3764⟩,⟨⟨Z788,(R Z5362 u90 90),Z788,Z788⟩,⟨(R u68 Z1862 68),Z6432,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2956 121),(R Z7692 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R (R Z4828 u76 76) u106 106),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z5628 u53 53) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2212 u44 44),Z6906,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3337⟩,⟨⟨(R u65 Z422 65),(R Z4950 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1497,(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),Z1497,Z1497⟩,⟨Z2486,(R Z7163 u44 44),Z2486,Z2486⟩,Z3611⟩,⟨⟨Z682,(R Z5239 u22 22),Z682,Z682⟩,⟨(R u65 Z1700 65),Z6162,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7440 u44 44),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3863⟩,⟨⟨(R u65 Z840 65),(R (R Z5391 u50 50) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1951,Z6516,Z1951,Z1951⟩,⟨(R u57 Z3032 57),(R (R Z7737 u28 28) u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4439⟩⟩,⟨⟨⟨Z288,(R (R Z4854 u38 38) u76 76),Z288,Z288⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5661 u38 38),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2325,(R Z6961 u28 28),Z2325,Z2325⟩,Z3424⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4998 u53 53) u117 117),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1578 u27 27),(R Z5817 u50 50),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u121 Z2535 121),Z7195,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R u7 Z714 7),(R (R Z5275 u22 22) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1762 u106 106),Z6252,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2868,(R Z7491 u28 28),Z2868,Z2868⟩,(R (R Z4011 u76 76) u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5517 u53 53) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z6584,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3117,(R Z7766 u28 28),Z3117,Z3117⟩,(R (R (R Z4607 u53 53) u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4643,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z958 91),(R (R Z5528 u53 53) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2007 71),Z6632,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3123,(R Z7792 u44 44),Z3123,Z3123⟩⟩,⟨⟨Z294,(R (R (R Z4862 u50 50) u76 76) u106 106),Z294,Z294⟩,⟨(R u57 Z1245 57),(R Z5671 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2342,(R Z6999 u28 28),Z2342,Z2342⟩,Z3433⟩,⟨⟨(R Z514 u27 27),(R Z5013 u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1585 91),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2556 u117 117),Z7241,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3670⟩,⟨⟨(R u7 Z723 7),(R Z5285 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,Z6276,Z1787,Z1787⟩,⟨(R (R Z2875 u117 117) u120 120),(R (R Z7527 u28 28) u44 44),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4741 u76 76) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),(R (R Z5562 u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2057,(R Z6692 u44 44),Z2057,Z2057⟩,⟨(R (R Z3232 u61 61) u64 64),Z7852,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4888 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1376 91),(R (R Z5715 u38 38) u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2417,Z7074,Z2417,Z2417⟩,Z3470⟩,⟨⟨Z626,Z5035,Z626,Z626⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5856 u50 50),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2634,Z7290,Z2634,Z2634⟩,Z3741⟩,⟨⟨Z771,(R Z5332 u90 90),Z771,Z771⟩,⟨(R u68 Z1848 68),Z6368,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2945 57),(R Z7595 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4219 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R Z5601 u38 38),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6892,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4931 u22 22) u50 50),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1461,(R (R Z5742 u38 38) u50 50),Z1461,Z1461⟩,⟨(R Z2452 u107 107),Z7127,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3566⟩,⟨⟨Z654,(R (R (R Z5202 u22 22) u50 50) u90 90),Z654,Z654⟩,⟨Z1656,Z6112,Z1656,Z1656⟩,⟨Z2661,(R Z7357 u28 28),Z2661,Z2661⟩,Z3829⟩,⟨⟨(R Z805 u76 76),(R (R Z5372 u38 38) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1893 u38 38),Z6464,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2961 121),(R Z7714 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4383 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4833 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5634 u53 53) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6922 u28 28),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3376⟩,⟨⟨(R u65 Z431 65),(R (R Z4975 u53 53) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1536 126),(R (R (R Z5785 u53 53) u106 106) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2497,(R Z7168 u44 44),Z2497,Z2497⟩,Z3618⟩,⟨⟨Z693,(R Z5246 u22 22),Z693,Z693⟩,⟨Z1714,(R Z6194 u28 28),Z1714,Z1714⟩,⟨(R Z2713 u120 120),(R (R Z7449 u28 28) u44 44),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3880⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5399 u53 53) u90 90) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1971 u118 118),(R Z6538 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7752 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,(R Z4524 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4667,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z974 20),(R Z5541 u38 38),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2016 71),Z6646,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3195 126),(R Z7819 u44 44),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4867 u76 76) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1279 121),(R (R Z5683 u53 53) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2377 126),Z7042,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3441⟩,⟨⟨(R u91 Z531 91),(R Z5019 u106 106),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1590 91),Z5831,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2602,(R Z7251 u28 28),Z2602,Z2602⟩,Z3696⟩,⟨⟨(R u71 Z739 71),(R (R Z5292 u22 22) u50 50),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1797,Z6292,Z1797,Z1797⟩,⟨(R u56 (R u54 Z2881 54) 56),Z7559,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4745 u50 50) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,Z5571,Z1103,Z1103⟩,⟨Z2069,(R Z6700 u44 44),Z2069,Z2069⟩,Z3243⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4894 u53 53) u76 76) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1381 91),(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2426,Z7080,Z2426,Z2426⟩,Z3501⟩,⟨⟨Z632,(R Z5042 u50 50),Z632,Z632⟩,⟨Z1638,(R (R Z5871 u53 53) u117 117),Z1638,Z1638⟩,⟨Z2644,Z7299,Z2644,Z2644⟩,Z3754⟩,⟨⟨Z776,(R (R Z5346 u50 50) u90 90),Z776,Z776⟩,⟨(R u68 Z1853 68),Z6404,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2949 121),Z7624,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4791 u76 76) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5607 u38 38),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6896,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3320⟩,⟨⟨Z387,(R Z4940 u90 90),Z387,Z387⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5760 u106 106) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7134 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3591⟩,⟨⟨(R Z674 u46 46),(R Z5222 u22 22),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u1 Z1666 1),(R Z6132 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,Z7398,Z2665,Z2665⟩,Z3841⟩,⟨⟨(R Z810 u76 76),(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1899,(R Z6480 u44 44),Z1899,Z1899⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7724,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4397 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4839 u76 76) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R Z5642 u50 50),Z1182,Z1182⟩,⟨Z2310,(R Z6928 u44 44),Z2310,Z2310⟩,Z3384⟩,⟨⟨Z453,(R Z4985 u50 50),Z453,Z453⟩,⟨(R Z1547 u90 90),(R (R Z5796 u50 50) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2501,Z7177,Z2501,Z2501⟩,Z3633⟩,⟨⟨Z702,(R (R (R Z5258 u22 22) u38 38) u106 106),Z702,Z702⟩,⟨Z1744,Z6226,Z1744,Z1744⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7479 u44 44),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3884⟩,⟨⟨Z859,(R (R Z5407 u50 50) u90 90),Z859,Z859⟩,⟨(R Z1976 u118 118),(R (R Z6556 u28 28) u44 44),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7759 u28 28) u44 44),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4559 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4713 u53 53) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z5546 u106 106),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R u71 Z2022 71),(R Z6660 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3202 126),(R Z7828 u44 44),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4875 u76 76) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5696 u50 50),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2390 126),Z7060,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3447⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R (R Z5023 u50 50) u107 107),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨Z1595,(R (R (R Z5839 u50 50) u53 53) u117 117),Z1595,Z1595⟩,⟨(R Z2611 u118 118),(R Z7255 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3713⟩,⟨⟨(R u71 Z746 71),(R (R Z5298 u22 22) u50 50),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6316,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u56 Z2888 56),(R Z7584 u44 44),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4091⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4750 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1119,(R (R Z5582 u53 53) u117 117),Z1119,Z1119⟩,⟨(R Z2079 u120 120),Z6884,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3258⟩,⟨⟨(R u7 Z343 7),(R (R Z4921 u22 22) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1389 91),(R Z5727 u38 38),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2435,(R Z7097 u28 28),Z2435,Z2435⟩,Z3509⟩,⟨⟨Z644,Z5050,Z644,Z644⟩,⟨Z1644,Z6044,Z1644,Z1644⟩,⟨Z2649,(R Z7322 u28 28),Z2649,Z2649⟩,Z3760⟩,⟨⟨Z780,(R Z5355 u90 90),Z780,Z780⟩,⟨Z1858,Z6416,Z1858,Z1858⟩,⟨(R u121 Z2953 121),(R Z7683 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z4797 u76 76) u90 90),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u7 Z1149 7),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z6900,Z2207,Z2207⟩,Z3328⟩,⟨⟨(R u65 Z415 65),(R (R Z4946 u50 50) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1490,(R Z5766 u106 106),Z1490,Z1490⟩,⟨Z2481,Z7153,Z2481,Z2481⟩,Z3608⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5229 u22 22) u50 50),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z6152,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7413 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3860⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5384 u50 50) u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u117 117),Z6500,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3021 57),(R Z7729 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4419⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4851 u38 38) u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1222,(R (R Z5653 u38 38) u106 106),Z1222,Z1222⟩,⟨(R (R Z2320 u46 46) u61 61),Z6939,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3390⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4991 u38 38),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1563,(R (R (R Z5807 u53 53) u107 107) u117 117),Z1563,Z1563⟩,⟨Z2505,Z7190,Z2505,Z2505⟩,Z3645⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5271 u22 22) u50 50) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,Z6240,Z1757,Z1757⟩,⟨(R u56 Z2832 56),(R Z7484 u44 44),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R (R Z3983 u22 22) u76 76)⟩,⟨⟨Z909,(R Z5511 u106 106),Z909,Z909⟩,⟨(R u7 Z1986 7),(R Z6568 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3114,(R (R Z7763 u28 28) u44 44),Z3114,Z3114⟩,(R Z4587 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4734 u22 22) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1049 u53 53),(R (R Z5553 u50 50) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u56 Z2038 56),Z6680,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3209 126),Z7846,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4882 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1370 91),(R (R Z5704 u53 53) u117 117),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2404,Z7068,Z2404,Z2404⟩,Z3454⟩,⟨⟨Z615,(R Z5030 u50 50),Z615,Z615⟩,⟨Z1606,(R (R Z5848 u53 53) u117 117),Z1606,Z1606⟩,⟨Z2620,Z7281,Z2620,Z2620⟩,Z3722⟩,⟨⟨Z758,(R (R (R Z5308 u22 22) u53 53) u117 117),Z758,Z758⟩,⟨Z1821,(R Z6334 u44 44),Z1821,Z1821⟩,⟨(R u56 Z2897 56),(R Z7591 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R Z4191 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4776 u22 22) u76 76),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1127 u118 118),Z5593,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2083,Z6888,Z2083,Z2083⟩,(R u126 Z3293 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z4926 u22 22) u38 38),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1393 91),(R Z5737 u38 38),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2448 u107 107),Z7119,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3522⟩,⟨⟨Z650,(R (R Z5196 u22 22) u90 90),Z650,Z650⟩,⟨Z1652,Z6080,Z1652,Z1652⟩,⟨Z2656,Z7337,Z2656,Z2656⟩,Z3787⟩,⟨⟨Z798,(R (R (R Z5367 u38 38) u50 50) u90 90),Z798,Z798⟩,⟨(R u68 Z1863 68),Z6440,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2957 121),(R (R Z7693 u28 28) u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨Z194,(R (R Z4829 u76 76) u107 107),Z194,Z194⟩,⟨(R u71 Z1165 71),Z5630,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2285,(R Z6907 u28 28),Z2285,Z2285⟩,Z3341⟩,⟨⟨(R u65 Z424 65),(R Z4951 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1498,(R (R Z5777 u50 50) u106 106),Z1498,Z1498⟩,⟨Z2487,Z7164,Z2487,Z2487⟩,Z3613⟩,⟨⟨Z684,(R Z5240 u22 22),Z684,Z684⟩,⟨(R u65 Z1701 65),Z6164,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2694,Z7442,Z2694,Z2694⟩,Z3864⟩,⟨⟨(R u65 Z843 65),(R Z5392 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,(R Z6518 u44 44),Z1954,Z1954⟩,⟨(R u121 Z3045 121),(R (R Z7744 u28 28) u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨Z289,(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117),Z289,Z289⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5664 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2332,(R Z6972 u28 28),Z2332,Z2332⟩,Z3425⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5004 u38 38),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1579 u27 27),(R (R Z5819 u53 53) u117 117),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2541 121),(R Z7217 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩,⟨⟨(R u7 Z716 7),(R (R Z5276 u22 22) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1764 u106 106),(R Z6256 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2869,Z7496,Z2869,Z2869⟩,(R Z4019 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5520,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z6592,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3118,(R Z7767 u28 28),Z3118,Z3118⟩,(R Z4619 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26404 ok26404)
