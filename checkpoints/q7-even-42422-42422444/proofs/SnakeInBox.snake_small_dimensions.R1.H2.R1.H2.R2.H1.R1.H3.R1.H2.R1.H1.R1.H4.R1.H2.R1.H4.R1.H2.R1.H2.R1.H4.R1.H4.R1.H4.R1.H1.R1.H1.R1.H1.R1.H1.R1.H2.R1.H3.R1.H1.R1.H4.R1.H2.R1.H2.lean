import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s31301 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 136350985551916) (lf 1351717) (lf 1351717)) (node (lf 14564335813) (lf 7305631303900850290696) (lf 14564335813) (lf 14564335813)) (node (lf 15638257893) (lf 8560289137286418513952) (lf 15638257893) (lf 15638257893))) (node (node (lf 352267) (lf 85770362912779) (lf 352267) (lf 352267)) (node (lf 8707709974640019669132) (lf 8043618180232095678508) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 7453178237092054122508) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 909831590682116158) (lf 2023651) (lf 2023651))) (node (node (lf 14026940553) (lf 1035930177937129530) (lf 14026940553) (lf 14026940553)) (node (lf 855785096216887446) (lf 9150449853951027707962) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 104576584825608357357961290) (lf 7969714097152671875092) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3449251)) (node (node (lf 51129505521685) (lf 126454307012636) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197695649) (lf 9150593986731289870426) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040483) (lf 8781650060673777647638) (lf 6913040483) (lf 6913040483)) (lf 3424565))) (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (node (lf 1324083581831888902) (lf 123157785346106) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1663051) (lf 8191147077034557440008) (lf 1663051) (lf 1663051)) (node (lf 130857051963562) (lf 999900283352629284) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 112711552868493) (lf 14630469643) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 8265123224305089069100) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502292496) (lf 7305658327697637818380) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798679) (lf 1071971072872398928) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 105561572507659) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 9150611983537613340730) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321741) (lf 7674755343157132083220) (lf 6510321741) (lf 6510321741)) (lf 3260687)) (node (node (lf 720662262378037388) (lf 1026906483658752028) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 765696607303057434) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 7674638252865355120666) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 11611234467) (lf 125358016593996) (lf 11611234467) (lf 11611234467)) (node (lf 59928820162635) (lf 8560262102494514708488) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449927727) (lf 999900283486847014) (lf 7449927727) (lf 7449927727))) (node (node (lf 385035) (lf 94561490010123) (lf 385035) (lf 385035)) (node (lf 864788446912544912) (lf 1026926274868150324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 8560081960708442816524) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315186392) (lf 8781650092559614853200) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1543675913) (lf 136348502523990) (lf 1543675913) (lf 1543675913)) (node (lf 69823350956091) (lf 1116998269160849472) (lf 69823350956091) (lf 69823350956091)) (node (lf 123160269373646) (lf 7674566193072293806102) (lf 123160269373646) (lf 123160269373646)) (lf 3375389)) (node (node (lf 4362346525) (lf 8043699236229295472668) (lf 4362346525) (lf 4362346525)) (node (lf 15369543875) (lf 999913474338046032) (lf 15369543875) (lf 15369543875)) (node (lf 61029808136231) (lf 6493992592248802672672) (lf 61029808136231) (lf 61029808136231)) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 10470088732) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532857727317475340) (lf 126458870415456) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062963875027697860) (lf 7674512144379207122956) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1657385143260479568) (lf 891813893100847152) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1140957193) (lf 119856096297012) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703188) (lf 1026940568519524404) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 103367511432038939215151126) (lf 5903633724897170210836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14093884496544902529118)) (node (node (lf 102814874558611) (lf 123154631475296) (lf 102814874558611) (lf 102814874558611)) (node (lf 1441187619047604256) (lf 1117004866230616140) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12986944728738600452128) (lf 7305703369191469744150) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3309863)) (node (node (lf 1335331) (lf 8486511165991677591580) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854511622) (lf 828744803935240200) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 135805726941383) (lf 936849888300892192) (lf 135805726941383) (lf 135805726941383)) (lf 3391835)))) (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (node (lf 55528894275589) (lf 13690830900) (lf 55528894275589) (lf 55528894275589)) (node (lf 14564237449) (lf 8560009900915381501960) (lf 14564237449) (lf 14564237449)) (node (lf 16040960227) (lf 8191102056431446442020) (lf 16040960227) (lf 16040960227))) (node (node (lf 1400971) (lf 1105972) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 8043645201829859950636) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 8781343810401557757964) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 1071964475802632260) (lf 1859763) (lf 1859763))) (node (node (lf 7674638256168252833928) (lf 102263037575179) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974287171734) (lf 8412634134196832010298) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 104576584825607806998102042) (lf 6272631656766815633428) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3178761)) (node (node (lf 10478164982626875817996) (lf 6862963500321660567580) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9445602264933595480224) (lf 1035947769519194202) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15369789635) (lf 828750302701420570) (lf 15369789635) (lf 15369789635)) (lf 3359035))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 12483280954) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175256455500754599946) (lf 972878683709308936) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 892973) (lf 8191327236412815376420) (lf 892973) (lf 892973))) (node (node (lf 112711552966797) (lf 15033524320) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 8412724198492798189612) (lf 12819226791) (lf 12819226791)) (node (lf 15101206733) (lf 828755799320117260) (lf 15101206733) (lf 15101206733)) (node (lf 2039929) (lf 1044957171689521246) (lf 2039929) (lf 2039929))) (node (node (lf 3556941843) (lf 981896878281670732) (lf 3556941843) (lf 3556941843)) (node (lf 855787295844221082) (lf 8412634137495366893632) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 8560289130689348747284) (lf 1826911) (lf 1826911)) (lf 3211543)) (node (node (lf 846764701413179532) (lf 7527109337371195686940) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15235375299) (lf 999887086058979360) (lf 15235375299) (lf 15235375299)) (node (lf 128108474179749) (lf 936849887898239002) (lf 128108474179749) (lf 128108474179749)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 3539325) (lf 2483200005) (lf 2483200005)) (node (lf 12550758563) (lf 14630469718) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 5534689831825006821388) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 7969930279830390702118) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723245044590002182) (lf 981879282806915083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995960976) (lf 981896874993221684) (lf 105564995960976) (lf 105564995960976)) (node (lf 14497235140) (lf 7453340366678639755276) (lf 14497235140) (lf 14497235140)) (lf 1153058409375531192)) (node (node (lf 5972877321) (lf 1008926169741606923) (lf 5972877321) (lf 5972877321)) (node (lf 11732417495893935505438) (lf 112158642454604) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690051161) (lf 8781370837496880168982) (lf 53332690051161) (lf 53332690051161)) (lf 3490077)) (node (node (lf 4362346513) (lf 918820094346887196) (lf 4362346513) (lf 4362346513)) (node (lf 1876165) (lf 5534689829625983565832) (lf 1876165) (lf 1876165)) (node (lf 131407277777123) (lf 828753601639006240) (lf 131407277777123) (lf 131407277777123)) (lf 3457357))) (node (node (node (lf 319495) (lf 837755296490422283) (lf 319495) (lf 319495)) (node (lf 130304007577771) (lf 136354743648356) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027648652) (lf 8781316788803793485836) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1657384043480219696) (lf 999900284157935664) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 2214731785) (lf 126452897726516) (lf 2214731785) (lf 2214731785)) (node (lf 12416606375) (lf 1026943867054456884) (lf 12416606375) (lf 12416606375)) (node (lf 6510288983) (lf 7969669061156398088212) (lf 6510288983) (lf 6510288983)) (lf 17249018049)) (node (node (lf 837755303000948874) (lf 126452897923174) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691421857) (lf 119855223881814) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025179297) (lf 936849887629803542) (lf 123710025179297) (lf 123710025179297)) (lf 3309867)) (node (node (lf 6644097059) (lf 1026906485403975708) (lf 6644097059) (lf 6644097059)) (node (lf 15503843527) (lf 8559964864919107715080) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266394310) (lf 7674728328156437577760) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539291)))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 15301640244) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638077577) (lf 7969732104954111623176) (lf 15638077577) (lf 15638077577)) (node (lf 16040878283) (lf 8560054952304818077732) (lf 16040878283) (lf 16040878283))) (node (node (lf 80999653353768227677749252) (lf 12482723851) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 8043699245025388494892) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 7674566187574735667212) (lf 16040714439) (lf 16040714439)) (node (lf 958565) (lf 999907981276201030) (lf 958565) (lf 958565))) (node (node (lf 1812127763) (lf 105558888153099) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 981886979388653626) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 828753600833699860) (lf 120410684874907) (lf 120410684874907)) (lf 3178765)) (node (node (lf 88521223397517) (lf 8412490002516081475612) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 1035951068054077536) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 7453223280784909303834) (lf 15504007331) (lf 15504007331)) (lf 3244351))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 123158187999296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980291) (lf 7674737322161552801800) (lf 13758980291) (lf 13758980291)) (node (lf 1941733) (lf 828759099599880230) (lf 1941733) (lf 1941733))) (node (node (lf 7527046286980976582794) (lf 15435874315) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 1116987274044571692) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 7969759128750899150860) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693419988130267224) (lf 8781650085962545086532) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10537312389) (lf 1117004867103031372) (lf 10537312389) (lf 10537312389)) (node (lf 12953559227) (lf 105561572687936) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701911) (lf 7305604289999667413014) (lf 69825498701911) (lf 69825498701911)) (lf 3326231)) (node (node (lf 6375612447) (lf 8486340029205837201436) (lf 6375612447) (lf 6375612447)) (node (lf 11953940561512599404548) (lf 936845487368699952) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1062975421309026468) (lf 8781541976481743814682) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3211591))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 16643981398) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939107644646129676) (lf 6124985642184786214924) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976913) (lf 8560081977201117233194) (lf 7449976913) (lf 7449976913))) (node (node (lf 1695889) (lf 94566456066059) (lf 1695889) (lf 1695889)) (node (lf 3557187603) (lf 1117004865827602484) (lf 3557187603) (lf 3557187603)) (node (lf 14497120404) (lf 8781541968785162420236) (lf 14497120404) (lf 14497120404)) (lf 1007725)) (node (node (lf 5972959241) (lf 1117012563684425818) (lf 5972959241) (lf 5972959241)) (node (lf 106115691405487) (lf 8412724216084984234060) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690018337) (lf 7969732112650693017622) (lf 53332690018337) (lf 53332690018337)) (lf 3326241)) (node (node (lf 123705863938193) (lf 1116978477548617756) (lf 123705863938193) (lf 123705863938193)) (node (lf 13758931077) (lf 7674512142180183867400) (lf 13758931077) (lf 13758931077)) (node (lf 131407277777095) (lf 828759099197227040) (lf 131407277777095) (lf 131407277777095)) (lf 3211601))) (node (node (node (lf 1368199) (lf 85770967367708) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 16644030584) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 7453160222693544607756) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 7969885249331675054128) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 9329164340) (lf 5436088337) (lf 5436088337)) (node (lf 12416508055) (lf 1035953265466703924) (lf 12416508055) (lf 12416508055)) (node (lf 16711950553) (lf 6272586620770541846548) (lf 16711950553) (lf 16711950553)) (lf 3187075)) (node (node (lf 981886983751221386) (lf 10469408796) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691323553) (lf 123153758814294) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709622460577) (lf 7674737329858134196246) (lf 123709622460577) (lf 123709622460577)) (lf 3457325)) (node (node (lf 12013838499) (lf 102266124582956) (lf 12013838499) (lf 12013838499)) (node (lf 15637995717) (lf 7305604282303086018568) (lf 15637995717) (lf 15637995717)) (node (lf 9076870068535266164902) (lf 7674755349754201849888) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 105565599039546) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044949476048404616) (lf 7453250292487068925960) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 130857723248842) (lf 8191147092427720228900) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 86321394720901) (lf 12886040640) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449600047) (lf 981879282807259180) (lf 7449600047) (lf 7449600047)) (node (lf 5436465229) (lf 7969732107153134878732) (lf 5436465229) (lf 5436465229)) (node (lf 8121147495) (lf 999910180299456586) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 1026926274868150283) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957843482) (lf 8486484160886587736122) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 120410617757850) (lf 8191147083631627206676) (lf 120410617757850) (lf 120410617757850)) (lf 3326221)) (node (node (lf 88521223348365) (lf 864776894657495068) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 1117019159881777254) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 7010528444612839030810) (lf 57731139018789) (lf 57731139018789)) (lf 3375425))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 10994520702001000833034) (lf 12885934144) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14698504387) (lf 8191291192222633558024) (lf 14698504387) (lf 14698504387)) (node (lf 15906676909) (lf 891813892429758502) (lf 15906676909) (lf 15906676909))) (node (node (lf 385041) (lf 16644137080) (lf 385041) (lf 385041)) (node (lf 4362477585) (lf 102263037575220) (lf 4362477585) (lf 4362477585)) (node (lf 1794259) (lf 828759097855049740) (lf 1794259) (lf 1794259)) (node (lf 141303956185305) (lf 8191327260602071187536) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5838725143) (lf 123151745466379) (lf 5838725143) (lf 5838725143)) (node (lf 12953559197) (lf 9150566950839874437184) (lf 12953559197) (lf 12953559197)) (node (lf 105785658228184424664121374) (lf 6051252714582900473878) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244315)) (node (node (lf 4228112407) (lf 8043645193033766928412) (lf 4228112407) (lf 4228112407)) (node (lf 1614019) (lf 122058139672670) (lf 1614019) (lf 1614019)) (node (lf 61029942616103) (lf 8191327230915257237530) (lf 61029942616103) (lf 61029942616103)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 85770966892555) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 126458467762266) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 7010429357724455305228) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449747505) (lf 972878685991010346) (lf 7449747505) (lf 7449747505))) (node (node (lf 1695879) (lf 9060401204) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 125351037157428) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 8781559983183671934988) (lf 48934106488855) (lf 48934106488855)) (lf 2105533)) (node (node (lf 50031738740763) (lf 1026943867054456843) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 9150611993433217990732) (lf 1581121) (lf 1581121)) (node (lf 53332555735073) (lf 7674593214670058078230) (lf 53332555735073) (lf 53332555735073)) (lf 3162407)) (node (node (lf 123156108116112) (lf 8486484144393913319452) (lf 123156108116112) (lf 123156108116112)) (node (lf 56630687883331) (lf 5682272789415183171592) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608413863) (lf 8560081971703559094304) (lf 128108608413863) (lf 128108608413863)) (lf 3359063))) (node (node (node (lf 79174032212100) (lf 1026906483658555399) (lf 79174032212100) (lf 79174032212100)) (node (lf 6936768500368374268044) (lf 1008900880973856812) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 6493947545257412608012) (lf 7449731147) (lf 7449731147)) (node (lf 1007667) (lf 8560262124484747264048) (lf 1007667) (lf 1007667))) (node (node (lf 11879456909) (lf 102263641784378) (lf 11879456909) (lf 11879456909)) (node (lf 12013854871) (lf 126452293746740) (lf 12013854871) (lf 12013854871)) (node (lf 52233044189259) (lf 6493974571253223391252) (lf 52233044189259) (lf 52233044189259)) (lf 3285391)) (node (node (lf 15944730714125) (lf 10469687324) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171361) (lf 126452293746774) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214564909216) (lf 8191327228716233981974) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3244337)) (node (node (lf 15235080355) (lf 119858310889516) (lf 15235080355) (lf 15235080355)) (node (lf 14027382921) (lf 8781343808202534502408) (lf 14027382921) (lf 14027382921)) (node (lf 66527500755045) (lf 8781587015776552484896) (lf 66527500755045) (lf 66527500755045)) (lf 3440993))))) (node (node (node (node (node (lf 90117) (lf 3424613) (lf 90117) (lf 90117)) (node (lf 29140078338083) (lf 11543756844) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638077637) (lf 7674566185375712411656) (lf 15638077637) (lf 15638077637)) (node (lf 16712016103) (lf 8781650066171335786528) (lf 16712016103) (lf 16712016103))) (node (node (lf 614411) (lf 11543830572) (lf 614411) (lf 614411)) (node (lf 8707709976289488437388) (lf 8412553061706957799468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 7969687071156861091852) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 891820490707484740) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 1116994971229945914) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974287270054) (lf 918836584336949306) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 104576584825608357357961242) (lf 8191075026037589147668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3482023)) (node (node (lf 51129505521677) (lf 136349911810076) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197630113) (lf 8486529214475047567450) (lf 141300197630113) (lf 141300197630113)) (node (lf 6778806339) (lf 6051252716781923729434) (lf 6778806339) (lf 6778806339)) (lf 3473717))) (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 125356808634426) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 8560081958509419560968) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 8191246171619522560036) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 14630871130) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 8412697176895033917484) (lf 11745452199) (lf 11745452199)) (node (lf 14027448525) (lf 7453232280287582666764) (lf 14027448525) (lf 14027448525)) (node (lf 16712130791) (lf 999917876880851032) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 112159246434380) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 1026922978078392378) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321693) (lf 7969930269934786052116) (lf 6510321693) (lf 6510321693)) (lf 3293455)) (node (node (lf 846764701413228692) (lf 1035913683047710748) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14161600707) (lf 909811795379175450) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304034852) (lf 855785094605422618) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 12550774955) (lf 126457528238156) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921869) (lf 8781623031379431981064) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735119) (lf 1044936279760633894) (lf 8523735119) (lf 8523735119))) (node (node (lf 385055) (lf 837764092583575563) (lf 385055) (lf 385055)) (node (lf 105564995961004) (lf 1116998268757737524) (lf 105564995961004) (lf 105564995961004)) (node (lf 14564352149) (lf 891813890684928012) (lf 14564352149) (lf 14564352149)) (node (lf 1153058410315186360) (lf 8560289168072744091736) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5972877333) (lf 9060728918) (lf 5972877333) (lf 5972877333)) (node (lf 69823350956063) (lf 1026932871938097228) (lf 69823350956063) (lf 69823350956063)) (node (lf 15034212558) (lf 7969714098252183502870) (lf 15034212558) (lf 15034212558)) (lf 3391773)) (node (node (lf 6509830173) (lf 8265060165114212745244) (lf 6509830173) (lf 6509830173)) (node (lf 1679557) (lf 5460866824533992112136) (lf 1679557) (lf 1679557)) (node (lf 65427854647335) (lf 7453223284083444187168) (lf 65427854647335) (lf 65427854647335)) (lf 3342667))) (node (node (node (lf 1105927) (lf 10470121500) (lf 1105927) (lf 1105927)) (node (lf 11068532859376786243596) (lf 136354475212896) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 936861435992506508) (lf 7969660049559096819724) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657385143260479536) (lf 909828291610361904) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 2214731789) (lf 123151745187847) (lf 2214731789) (lf 2214731789)) (node (lf 11363716796102272647188) (lf 1035947767908483124) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511432038389123694614) (lf 6493929535256949604372) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 14093884496544902529086)) (node (node (lf 120407060603027) (lf 125353386295396) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926222913568) (lf 1026940568519524438) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944727638820388896) (lf 7674638250666331865110) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3326247)) (node (node (lf 2617548835) (lf 9150593952646429409308) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 7674521149379438624776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 972878685319921696) (lf 135805726941351) (lf 135805726941351)) (lf 3440987)))) (node (node (node (node (lf 548871) (lf 3424615) (lf 548871) (lf 548871)) (node (lf 10773132750418740527108) (lf 704564) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15637979273) (lf 8781370829800298774536) (lf 15637979273) (lf 15637979273)) (node (lf 16040960203) (lf 828755800930730020) (lf 16040960203) (lf 16040960203))) (node (node (lf 1663115) (lf 425995) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 8412580083304722071596) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 6051252709085342334988) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 909835988728627270) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 918839882200645639) (lf 1204243) (lf 1204243)) (node (lf 1107989973884518550) (lf 8486421110491804434490) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122610245066955) (lf 6493992585651732906004) (lf 122610245066955) (lf 122610245066955)) (lf 3211529)) (node (node (lf 10478164980977407000588) (lf 7527046286976412385308) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9445602264933327044768) (lf 1117012562812010586) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15369789603) (lf 7305631313796454940698) (lf 15369789603) (lf 15369789603)) (lf 3391803))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 112163071557696) (lf 11745419427) (lf 11745419427)) (node (lf 120410416455883) (lf 999900281473581064) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693645) (lf 8560289139485441769508) (lf 7315693645) (lf 7315693645))) (node (node (lf 6346382602072256233604) (lf 15301927012) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 9150593961442522431532) (lf 16040452263) (lf 16040452263)) (node (lf 14027432081) (lf 7010528436916257636364) (lf 14027432081) (lf 14027432081)) (node (lf 13872496543863466164312) (lf 1071978769453793374) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3557007381) (lf 1008918473160097803) (lf 3557007381) (lf 3557007381)) (node (lf 855787295844155546) (lf 8486421113790339317824) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690034775) (lf 8781650059574266019860) (lf 53332690034775) (lf 53332690034775)) (lf 3227927)) (node (node (lf 2214846491) (lf 8043618171436002656284) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 792723702625468452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062977070778040516) (lf 999900282681540634) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3227973))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 15033172054) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132727140365) (lf 5682263784414951669772) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 8191327237512327004198) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187979) (lf 1008900880973791243) (lf 1187979) (lf 1187979)) (node (lf 105564995944592) (lf 1008918473160097844) (lf 105564995944592) (lf 105564995944592)) (node (lf 14497235092) (lf 7453367388276404027404) (lf 14497235092) (lf 14497235092)) (lf 1040507)) (node (node (lf 2214764553) (lf 1008926172627337306) (lf 2214764553) (lf 2214764553)) (node (lf 11732696719620923834398) (lf 8265123241897275113548) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332690051153) (lf 6272631657866327261206) (lf 53332690051153) (lf 53332690051153)) (lf 3522845)) (node (node (lf 6510092321) (lf 981870486714236956) (lf 6510092321) (lf 6510092321)) (node (lf 1613957) (lf 5903624711100845686792) (lf 1613957) (lf 1613957)) (node (lf 128108608643271) (lf 8191102054232423186464) (lf 128108608643271) (lf 128108608643271)) (lf 3490125))) (node (node (node (lf 581639) (lf 864776894657298443) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 15301853284) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 6051207673089068548108) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 1044936280431722544) (lf 958547) (lf 958547))) (node (node (lf 3288473609) (lf 136348502523956) (lf 3288473609) (lf 3288473609)) (node (lf 12819308711) (lf 1035951066443415604) (lf 12819308711) (lf 12819308711)) (node (lf 8120901719) (lf 8191029990041315360788) (lf 8120901719) (lf 8120901719)) (lf 17248821441)) (node (node (lf 981870491076804746) (lf 136348502573176) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691389105) (lf 1026943867054456918) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025113761) (lf 972878684648833046) (lf 123710025113761) (lf 123710025113761)) (lf 3375405)) (node (node (lf 3422904355) (lf 1035913684658733084) (lf 3422904355) (lf 3422904355)) (node (lf 1035941177349128326) (lf 8781325793804024987656) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 7674737335355692335136) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178845)))) (node (node (node (node (lf 286739) (lf 3309935) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 15435874356) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638143113) (lf 8191093033839028895752) (lf 15638143113) (lf 15638143113)) (node (lf 16040878251) (lf 828759099465662500) (lf 16040878251) (lf 16040878251))) (node (node (lf 81000833945388945089052676) (lf 12483387450) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 8265060173910305767468) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 7969714092754625363980) (lf 16040845519) (lf 16040845519)) (node (lf 958517) (lf 1044943977549987910) (lf 958517) (lf 958517))) (node (node (lf 10134659219) (lf 981890277923356683) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 1116994970223034426) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244874) (lf 6494019607249497178132) (lf 122060489244874) (lf 122060489244874)) (lf 3195149)) (node (node (lf 103914654638235) (lf 8486276978811053899804) (lf 103914654638235) (lf 103914654638235)) (node (lf 5033730115) (lf 1117015861346893920) (lf 5033730115) (lf 5033730115)) (node (lf 1859779) (lf 828753601236353050) (lf 1859779) (lf 1859779)) (lf 3277119))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 125357211287616) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 8191246156226359771144) (lf 14698520779) (lf 14698520779)) (node (lf 1941709) (lf 7674638259462424887334) (lf 1941709) (lf 1941709))) (node (node (lf 7527046286980775231620) (lf 15436177510) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 918836583665713204) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 8191120057635816423436) (lf 1728595) (lf 1728595)) (node (lf 141303956300009) (lf 7969930297422576746566) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 85771907383428) (lf 112159246762060) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107373) (lf 8265123235300205346880) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 7453178242589612261398) (lf 69825364451415) (lf 69825364451415)) (lf 3490073)) (node (node (lf 2080595991) (lf 9150422815860589019164) (lf 2080595991) (lf 2080595991)) (node (lf 1459221259480481796) (lf 936845487771353136) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1062977070777794724) (lf 7674755346455666966554) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3227975))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 1032278) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114897932) (lf 6272559594774731063308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976881) (lf 891813892698193962) (lf 7449976881) (lf 7449976881))) (node (node (lf 1433739) (lf 102258474123275) (lf 1433739) (lf 1433739)) (node (lf 1532083) (lf 112158642372660) (lf 1532083) (lf 1532083)) (node (lf 48934106587207) (lf 7969903243938975268876) (lf 48934106587207) (lf 48934106587207)) (lf 893021)) (node (node (lf 1261056276323008520) (lf 119855828156506) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 12953575599) (lf 9150593979034708475980) (lf 12953575599) (lf 12953575599)) (node (lf 53332689952801) (lf 8191093041535610290198) (lf 53332689952801) (lf 53332689952801)) (lf 3178789)) (node (node (lf 123708011454621) (lf 85770363387932) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311429) (lf 7969660047360073564168) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 7674638256163890004000) (lf 131407277777063) (lf 131407277777063)) (lf 3244369))) (node (node (node (lf 1630343) (lf 85767678558219) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 918828887084269612) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 7674521151578461880332) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 8191246178216592326704) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 864793387331960843) (lf 5436219409) (lf 5436219409)) (node (lf 16577405095) (lf 1117018059967332404) (lf 16577405095) (lf 16577405095)) (node (lf 2040025) (lf 7453178241490100633620) (lf 2040025) (lf 2040025)) (lf 3195139)) (node (node (lf 1286173) (lf 102265050841116) (lf 1286173) (lf 1286173)) (node (lf 141300197744817) (lf 1117018059967332438) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441441) (lf 8191246163922941165590) (lf 141302345441441) (lf 141302345441441)) (lf 3506477)) (node (node (lf 15235063971) (lf 105564659515436) (lf 15235063971) (lf 15235063971)) (node (lf 13356277897) (lf 7453178234893030866952) (lf 13356277897) (lf 13356277897)) (node (lf 9076870067985174806694) (lf 7969930276531855818784) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342687)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 112162668904506) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874094915720) (lf 828759097586614280) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 130857723248810) (lf 8560081973902582349860) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 95117487743109) (lf 13691314252) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702699) (lf 1008900880974135340) (lf 11879702699) (lf 11879702699)) (node (lf 6510223439) (lf 8560027917512914272268) (lf 6510223439) (lf 6510223439)) (node (lf 8121147479) (lf 1071967774337515594) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 1116998269764829248) (lf 10403111059) (lf 10403111059)) (node (lf 11585104749883086422042) (lf 9150566947541339553850) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321755) (lf 936849887495585812) (lf 6510321755) (lf 6510321755)) (lf 3162383)) (node (node (lf 103914654638229) (lf 918820090991247388) (lf 103914654638229) (lf 103914654638229)) (node (lf 13624713411) (lf 720650715424620552) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 7453250302382673575962) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408193))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 10994520702000933650442) (lf 13690912844) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8043708269824413548682) (lf 8560226073697495678984) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 909828290939273254) (lf 15906480301) (lf 15906480301))) (node (node (lf 647185) (lf 1106046) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 918839882200645684) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728707) (lf 7453277316283856453644) (lf 1728707) (lf 1728707)) (node (lf 141303956185273) (lf 8560262142076933308496) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10256777031044682629126) (lf 125353386082390) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12684992669) (lf 8412724209487914467392) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195727) (lf 6125039690877872898070) (lf 123710025195727) (lf 123710025195727)) (lf 3277083)) (node (node (lf 6375596055) (lf 8265006121918684200988) (lf 6375596055) (lf 6375596055)) (node (lf 15369543875) (lf 127555697860712) (lf 15369543875) (lf 15369543875)) (node (lf 57731273252903) (lf 8781650062872800903194) (lf 57731273252903) (lf 57731273252903)) (lf 3162443))) (node (node (node (lf 11074183301) (lf 1105931) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 136354072559706) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 7231790286609372577804) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726417) (lf 999900283755282474) (lf 7315726417) (lf 7315726417))) (node (node (lf 1695919) (lf 5771788299) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 136347495612468) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 7969930265536739541004) (lf 47834326425623) (lf 47834326425623)) (lf 1941693)) (node (node (lf 85231410240267290920763402) (lf 1117015860944044039) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 1026932873683042380) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 8191102048734865047574) (lf 53332287299617) (lf 53332287299617)) (lf 3211559)) (node (node (lf 123158188531868) (lf 9150566931048665137180) (lf 123158188531868) (lf 123158188531868)) (node (lf 12027664488512300269574) (lf 5903633718300100444168) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143526599) (lf 8781442900588476366880) (lf 131407143526599) (lf 131407143526599)) (lf 3424599))) (node (node (node (lf 1138699) (lf 1026906483658555403) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 1026915279751774252) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 828747003226963980) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 8781623053369664536624) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 102260353220619) (lf 14026940557) (lf 14026940557)) (node (lf 12819161239) (lf 136347898544180) (lf 12819161239) (lf 12819161239)) (node (lf 52233044189211) (lf 828750302298767380) (lf 52233044189211) (lf 52233044189211)) (lf 3318163)) (node (node (lf 51129237069845) (lf 119857237147676) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115557105825) (lf 136347898544214) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564843680) (lf 8560262110191096102934) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3260721)) (node (node (lf 12013887651) (lf 123156845821996) (lf 12013887651) (lf 12013887651)) (node (lf 15638143175) (lf 6051252706886319079432) (lf 15638143175) (lf 15638143175)) (node (lf 8121032807) (lf 8191327234213792120864) (lf 8121032807) (lf 8121032807)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 12482723892) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027366537) (lf 7969714090555602108424) (lf 14027366537) (lf 14027366537)) (node (lf 16712016101) (lf 8781695102167609573408) (lf 16712016101) (lf 16712016101))) (node (node (lf 1155211) (lf 11543085067) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 9150422824656682041388) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 8191048000041778364428) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 936856486981271620) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 1116994971498381370) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974287270038) (lf 8043699252721969889338) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 104576584825608357357895706) (lf 8560009907512451268628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3514795)) (node (node (lf 51129237020685) (lf 10470015004) (lf 51129237020685) (lf 51129237020685)) (node (lf 7121298999747529801888) (lf 9150612001129799385178) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504023779) (lf 6125039693076896153626) (lf 15504023779) (lf 15504023779)) (lf 3506485))) (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 1324114368157466630) (lf 126456320278586) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12175202411205714526218) (lf 891813890416492552) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 893029) (lf 7969930278730879074340) (lf 893029) (lf 893029))) (node (node (lf 112710479093893) (lf 15033491552) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226795) (lf 9150566939844758159404) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 8560036924712169029644) (lf 123709085573325) (lf 123709085573325)) (node (lf 2040055) (lf 1044953873154637912) (lf 2040055) (lf 2040055))) (node (node (lf 7748434236364146507923) (lf 112155958018059) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 1116994970625966138) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241755165) (lf 8191291198819703324692) (lf 6241755165) (lf 6241755165)) (lf 3326223)) (node (node (lf 846764701413228684) (lf 1116978477548339228) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15235342531) (lf 936836691275677728) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425509) (lf 891813891624452122) (lf 128108474425509) (lf 128108474425509)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (node (lf 11745452195) (lf 136353133035596) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 8560289124092278980616) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 1071957877524906022) (lf 8523735087) (lf 8523735087))) (node (node (lf 647199) (lf 864785690750451723) (lf 647199) (lf 647199)) (node (lf 97318457409680) (lf 105561572507700) (lf 97318457409680) (lf 97318457409680)) (node (lf 14161584277) (lf 936849886958714892) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410315055288) (lf 8781695132953935151192) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2214780937) (lf 8456421387) (lf 2214780937) (lf 2214780937)) (node (lf 69823216705583) (lf 1035940071327055948) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967062734) (lf 8191075027137100775446) (lf 14967062734) (lf 14967062734)) (lf 3440925)) (node (node (lf 53328528777233) (lf 8412634117704157593628) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369609413) (lf 6272523563778688778248) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798918) (lf 7969732118148251156512) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375437))) (node (node (node (lf 73735) (lf 774704900767711243) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 15033417824) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697804) (lf 8191020978444014092300) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1657385143260282928) (lf 936849889374634032) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 3288473613) (lf 123151745187851) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461588500) (lf 1117012562409111604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1777753) (lf 828744804740546580) (lf 1777753) (lf 1777753)) (lf 14093884496544902398014)) (node (node (lf 120409073885339) (lf 125352782102539) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691421881) (lf 1035947767908483158) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025179345) (lf 7969786155846221561878) (lf 123710025179345) (lf 123710025179345)) (lf 3162411)) (node (node (lf 2885984291) (lf 1008892086894460956) (lf 2885984291) (lf 2885984291)) (node (lf 13893165251) (lf 7969669054559328321544) (lf 13893165251) (lf 13893165251)) (node (lf 131407143297191) (lf 999900283084193824) (lf 131407143297191) (lf 131407143297191)) (lf 3473755)))) (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 14630469684) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638143185) (lf 6272631650169745866760) (lf 15638143185) (lf 15638143185)) (node (lf 16040960171) (lf 7453250307880231714852) (lf 16040960171) (lf 16040960171))) (node (node (lf 1155085) (lf 1138740) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 9150449846254446313516) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 6272613637970259607564) (lf 16040714443) (lf 16040714443)) (node (lf 135255098540210) (lf 936857586492899398) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1543675923) (lf 918839882200645643) (lf 1543675923) (lf 1543675923)) (node (lf 16711688377) (lf 9150503897146556252218) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 7305649324896429572116) (lf 122610245066907) (lf 122610245066907)) (lf 3227913)) (node (node (lf 10478164982626875768844) (lf 8043555121041219354652) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9445602263833815416992) (lf 9150612004428334268512) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892579) (lf 7453205266386399789082) (lf 1892579) (lf 1892579)) (lf 3506491))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 12885606464) (lf 15503515811) (lf 15503515811)) (node (lf 13893214411) (lf 1071957875511640072) (lf 13893214411) (lf 13893214411)) (node (lf 7315693613) (lf 8781650068370359042084) (lf 7315693613) (lf 7315693613))) (node (node (lf 7526974222789667537028) (lf 15301959780) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 9150611975841031946284) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 7305676342096147333132) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988264583272) (lf 1071984267011932264) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3556941829) (lf 1008918476045942860) (lf 3556941829) (lf 3556941829)) (node (lf 846779546229620890) (lf 9150503900445091135552) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825498701915) (lf 6125012669280108625942) (lf 69825498701915) (lf 69825498701915)) (lf 3277079)) (node (node (lf 2214846487) (lf 8264979100320919928860) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 1044925281758674980) (lf 1613893) (lf 1613893)) (node (lf 1062977070778040484) (lf 7674701303260138422298) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3342661))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 15301640278) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 5903624713299868942348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407076245678) (lf 8560289140584953397286) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 1008900883859898412) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 1026932871938015284) (lf 1466419) (lf 1466419)) (node (lf 118761350267028) (lf 7453376395475658784780) (lf 118761350267028) (lf 118761350267028)) (lf 1007707)) (node (node (lf 5972959253) (lf 1026940568519524363) (lf 5972959253) (lf 5972959253)) (node (lf 11732696719070832476190) (lf 8412697194487219961932) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332690051105) (lf 6493992586751244533782) (lf 53332690051105) (lf 53332690051105)) (lf 3178785)) (node (node (lf 87046201075363972919820304) (lf 1008892084881113116) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369543813) (lf 6493920521460625080328) (lf 15369543813) (lf 15369543813)) (node (lf 128108608643239) (lf 828755800662294560) (lf 128108608643239) (lf 128108608643239)) (lf 3539277))) (node (node (node (lf 1122439) (lf 918820094950866972) (lf 1122439) (lf 1122439)) (node (lf 130303739125901) (lf 136354877866086) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 6272568601973985820684) (lf 5436465227) (lf 5436465227)) (node (lf 958515) (lf 1071957878195994672) (lf 958515) (lf 958515))) (node (node (lf 5435957257) (lf 9060728884) (lf 5435957257) (lf 5435957257)) (node (lf 12819308695) (lf 1117015860944044084) (lf 12819308695) (lf 12819308695)) (node (lf 8120967257) (lf 8559964871516177481748) (lf 8120967257) (lf 8120967257)) (lf 141303889002688)) (node (node (lf 981886983818403978) (lf 136348771008632) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 106115691389089) (lf 1035951066443415638) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345490593) (lf 999900282413105174) (lf 141302345490593) (lf 141302345490593)) (lf 3391789)) (node (node (lf 11208532131) (lf 1116978477951549468) (lf 11208532131) (lf 11208532131)) (node (lf 14027382981) (lf 6125012661583527231496) (lf 14027382981) (lf 14027382981)) (node (lf 8781695141208057757862) (lf 7969885240535582031904) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162463)))) (node (node (node (node (lf 548899) (lf 3342703) (lf 548899) (lf 548899)) (node (lf 125355869642914) (lf 16643981364) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044953874766020804) (lf 828753600028393480) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16040681643) (lf 7674638258362913259556) (lf 16040681643) (lf 16040681643))) (node (node (lf 81000834017446539126980612) (lf 12886007872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 8412634126500250615852) (lf 4228243495) (lf 4228243495)) (node (lf 8781650092566125297862) (lf 6272631652368769122316) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 1071965575314260038) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 981890281211904064) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 102263037804602) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122060489244826) (lf 7453250299084138692628) (lf 122060489244826) (lf 122060489244826)) (lf 3244301)) (node (node (lf 86322065875085) (lf 9150359765465805717532) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570601027) (lf 9150621013826612281444) (lf 5570601027) (lf 5570601027)) (node (lf 1859747) (lf 8191102050933888303130) (lf 1859747) (lf 1859747)) (lf 3309887))) (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 126456722931776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198019) (lf 7674755336560062316552) (lf 13893198019) (lf 13893198019)) (node (lf 1941677) (lf 855785095410728998) (lf 1941677) (lf 1941677))) (node (node (lf 139275) (lf 16644104312) (lf 139275) (lf 139275)) (node (lf 4362477615) (lf 981886979388424244) (lf 4362477615) (lf 4362477615)) (node (lf 6107619411) (lf 8560054939110678544396) (lf 6107619411) (lf 6107619411)) (node (lf 141303956299961) (lf 8191327255104513048646) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1237015) (lf 112158642372619) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 8412697187890150195264) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451407) (lf 7969687076654419230742) (lf 69825364451407) (lf 69825364451407)) (lf 3162395)) (node (node (lf 4228112411) (lf 7527136358968959959068) (lf 4228112411) (lf 4228112411)) (node (lf 1459221259950268420) (lf 118759604789336) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 1892455) (lf 8560226083593100328986) (lf 1892455) (lf 1892455)) (lf 3260743))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 123159932829786) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 6493920523659648335884) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944145) (lf 909828291207708714) (lf 7449944145) (lf 7449944145))) (node (node (lf 1695883) (lf 105557411659787) (lf 1695883) (lf 1695883)) (node (lf 1466531) (lf 119852807929908) (lf 1466531) (lf 1466531)) (node (lf 52232775721031) (lf 8191264172823892541452) (lf 52232775721031) (lf 52232775721031)) (lf 1711434936395595868)) (node (node (lf 1269787) (lf 119855223881739) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 1008918475173527628) (lf 12819325103) (lf 12819325103)) (node (lf 53332555800657) (lf 828753600967917590) (lf 53332555800657) (lf 53332555800657)) (lf 3195173)) (node (node (lf 123708011454609) (lf 8265123215508996046876) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369543813) (lf 8191020976244990836744) (lf 15369543813) (lf 15369543813)) (node (lf 135805324288199) (lf 7969786161343779700768) (lf 135805324288199) (lf 135805324288199)) (lf 3260753))) (node (node (node (lf 1122313) (lf 981870486713761803) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 94563771777068) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 6125012663782550487052) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 7969930285327948841008) (lf 974899) (lf 974899))) (node (node (lf 9731940489) (lf 918836583665713163) (lf 9731940489) (lf 9731940489)) (node (lf 12819259559) (lf 125352782102580) (lf 12819259559) (lf 12819259559)) (node (lf 16711950553) (lf 7969687075554907602964) (lf 16711950553) (lf 16711950553)) (lf 3219847)) (node (node (lf 18143888236565) (lf 105563585773596) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197744801) (lf 125352782102614) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564909264) (lf 7969930271034297679894) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3522861)) (node (node (lf 11476983971) (lf 112161729380396) (lf 11476983971) (lf 11476983971)) (node (lf 14564335815) (lf 7674539163777948139528) (lf 14564335815) (lf 14564335815)) (node (lf 1908841) (lf 8191291205416773091360) (lf 1908841) (lf 1908841)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 12482953274) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044953874766020744) (lf 7674638242969750470664) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 130857723052202) (lf 891813892295540772) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 95118293082253) (lf 1106006) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 1116987273641639980) (lf 11879702695) (lf 11879702695)) (node (lf 6510223437) (lf 6272640659568023879692) (lf 6510223437) (lf 6510223437)) (node (lf 8523800679) (lf 972891881070067792) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 1116998270033264704) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 981886981804605498) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869901) (lf 972878684514615316) (lf 6241869901) (lf 6241869901)) (lf 3211535)) (node (node (lf 103914654638221) (lf 981870486713958428) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161584323) (lf 693631316280950796) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280612) (lf 7674611231267590848538) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 119860458373196) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 8781587002582412951560) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 936849888703545382) (lf 1957999) (lf 1957999))) (node (node (lf 90119) (lf 1032203) (lf 90119) (lf 90119)) (node (lf 106114751783085) (lf 981890277923356724) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728659) (lf 7674638245168773726220) (lf 1728659) (lf 1728659)) (node (lf 141303956054201) (lf 8781623070961850581072) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10134634630) (lf 125351037157387) (lf 10134634630) (lf 10134634630)) (node (lf 864795044787617948) (lf 9150593972437638709312) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123160269373646) (lf 6493974572352735019030) (lf 123160269373646) (lf 123160269373646)) (lf 3293467)) (node (node (lf 6375858207) (lf 8412580074508629049372) (lf 6375858207) (lf 6375858207)) (node (lf 13758931139) (lf 999907976779907142) (lf 13758931139) (lf 13758931139)) (node (lf 61029808365639) (lf 6125057710773940551712) (lf 61029808365639) (lf 61029808365639)) (lf 3195211))) (node (node (node (lf 13221666949) (lf 102263641554955) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786292772) (lf 14630764634) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323533) (lf 7305577262904345001996) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315529777) (lf 1044936280029069354) (lf 7315529777) (lf 7315529777))) (node (node (lf 927837190414745734) (lf 119855827861556) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 29140480991253) (lf 8456421428) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641372183) (lf 8781650055176219508748) (lf 52232641372183) (lf 52232641372183)) (lf 17181802684)) (node (node (lf 85232590831888008332066826) (lf 123154363039840) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 9150621000632472748108) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 6494019608349008805910) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227943)) (node (node (lf 1008911880453062800) (lf 981870489130188828) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027736546106338197510) (lf 6051207670890045292552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526567) (lf 891813892027105312) (lf 131407143526567) (lf 131407143526567)) (lf 3490135))) (node (node (node (lf 106507) (lf 1116978478555529244) (lf 106507) (lf 106507)) (node (lf 8707655931444491223180) (lf 1116987273641361452) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 7010456379322219577356) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 8560289146082511536176) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 981886979388424203) (lf 10805715081) (lf 10805715081)) (node (lf 16577454247) (lf 7527136375461634375738) (lf 16577454247) (lf 16577454247)) (node (lf 52232909905995) (lf 7010483405318030360596) (lf 52232909905995) (lf 52232909905995)) (lf 3326211)) (node (node (lf 51129237069837) (lf 123155772080156) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115288670369) (lf 8412724223781565628506) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214162190496) (lf 8781623039076013375510) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3375413)) (node (node (lf 15235113123) (lf 125355869110316) (lf 15235113123) (lf 15235113123)) (node (lf 14564253833) (lf 6493974564656153624584) (lf 14564253833) (lf 14564253833)) (node (lf 8121032805) (lf 8560262115688654241824) (lf 8121032805) (lf 8121032805)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 12885426228) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143173) (lf 8191075019440519381000) (lf 15638143173) (lf 15638143173)) (node (lf 136355080093924) (lf 828753601907441700) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1269899) (lf 11543863340) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 837764097147093036) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 8559982881516640485388) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 999906881764573252) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 102263642112058) (lf 14027202705) (lf 14027202705)) (node (lf 1107986675349635222) (lf 8265060181606887161914) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 104576584816600607743361050) (lf 6125057704176870785044) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3383707)) (node (node (lf 10478164982626875818004) (lf 774704901304713244) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 9445602264933595545760) (lf 1026940570264436826) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876195) (lf 6272613645666841002010) (lf 1876195) (lf 1876195)) (lf 3522869))) (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (node (lf 1324114368627269638) (lf 136351925076026) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12175256455500821782538) (lf 936849886690279432) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 893005) (lf 8191291207615796346916) (lf 893005) (lf 893005))) (node (node (lf 112711552835717) (lf 15033171979) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452267) (lf 981879285223211052) (lf 16040452267) (lf 16040452267)) (node (lf 15101206735) (lf 8781397853597086302220) (lf 15101206735) (lf 15101206735)) (node (lf 2023655) (lf 1071975470918910040) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 981896874993221643) (lf 1220629) (lf 1220629)) (node (lf 855787295844221098) (lf 918839882871832640) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12839366271999406604316) (lf 8191327227616722354196) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3162391)) (node (node (lf 846763051944411276) (lf 85770363109404) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161633475) (lf 972865488294707232) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 909828290133966874) (lf 130307766132901) (lf 130307766132901)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 12550791339) (lf 13691240524) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140421) (lf 8781650052977196253192) (lf 51132727140421) (lf 51132727140421)) (node (lf 13503584176538181550126) (lf 8191246172719034187814) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647215) (lf 918828887084204043) (lf 647215) (lf 647215)) (node (lf 864788446912544912) (lf 112155958018100) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564237461) (lf 999900281742016524) (lf 14564237461) (lf 14564237461)) (node (lf 1121531562716496056) (lf 8781695136252470034526) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5972959255) (lf 1008926169741606919) (lf 5972959255) (lf 5972959255)) (node (lf 69823216705567) (lf 1117004865827684428) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 8560009908611962896406) (lf 1843297) (lf 1843297)) (lf 3473693)) (node (node (lf 53330676293661) (lf 9150503880653881835548) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758931077) (lf 7453115184498247565320) (lf 13758931077) (lf 13758931077)) (node (lf 108203214782563847118798886) (lf 8191093047033168429088) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391821))) (node (node (node (lf 188423) (lf 85765396856843) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 126459138850916) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 8559955859918876213260) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657385142991847472) (lf 972878686393663536) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 5435957261) (lf 123154631229492) (lf 5435957261) (lf 5435957261)) (node (lf 12819308723) (lf 119855223881780) (lf 12819308723) (lf 12819308723)) (node (lf 66526963769431) (lf 7674521155976508391444) (lf 66526963769431) (lf 66526963769431)) (lf 17249018081)) (node (node (lf 120409073868947) (lf 1117019160485757030) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421873) (lf 1117012562409111638) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345490649) (lf 8191147084731138834454) (lf 141302345490649) (lf 141302345490649)) (lf 3195179)) (node (node (lf 2886000675) (lf 9150611967044938924060) (lf 2886000675) (lf 2886000675)) (node (lf 15503777987) (lf 8191029983444245594120) (lf 15503777987) (lf 15503777987)) (node (lf 135805189808295) (lf 1044936279357980704) (lf 135805189808295) (lf 135805189808295)) (lf 3490139)))) (node (node (node (node (lf 286731) (lf 3260783) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 15033172020) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564335753) (lf 6493992579054663139336) (lf 14564335753) (lf 14564335753)) (node (lf 15906463915) (lf 7969759141945038684196) (lf 15906463915) (lf 15906463915))) (node (node (lf 42334217805837) (lf 12483354682) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 918828887755554860) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 7453205258689818394636) (lf 14966972615) (lf 14966972615)) (node (lf 991349) (lf 972886383511928902) (lf 991349) (lf 991349))) (node (node (lf 1812111379) (lf 105562176667712) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 918836587021303866) (lf 16644571321) (lf 16644571321)) (node (lf 122610245001371) (lf 8781388850795878055956) (lf 122610245001371) (lf 122610245001371)) (lf 3326217)) (node (node (lf 88521223397525) (lf 8264916049926136627228) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 1026943868799320160) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 7969714100451206758426) (lf 15504007363) (lf 15504007363)) (lf 3522875))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 119859653066816) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 7674701293364533772296) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315497005) (lf 828755801064947750) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046280383705464964) (lf 15436144742) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 9150620983040286703660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206673) (lf 7453250294686092181516) (lf 15101206673) (lf 15101206673)) (node (lf 1693419988264583256) (lf 7969930296323065118788) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10537312403) (lf 1026932871938015243) (lf 10537312403) (lf 10537312403)) (node (lf 855786745484361882) (lf 981890277923536960) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690001999) (lf 6272586621870053474326) (lf 53332690001999) (lf 53332690001999)) (lf 3293463)) (node (node (lf 4228128799) (lf 8412553052910864777244) (lf 4228128799) (lf 4228128799)) (node (lf 1459208065340948484) (lf 909820591472197674) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1044961022799544484) (lf 8191246166121964421146) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3162439))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 15435874390) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 6051198665889813790732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976937) (lf 7969786166841337839658) (lf 7449976937) (lf 7449976937))) (node (node (lf 1433745) (lf 1026915279751708683) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 1035940071326974004) (lf 3959857203) (lf 3959857203)) (node (lf 14094467220) (lf 8560181039900245147660) (lf 14094467220) (lf 14094467220)) (lf 1007675)) (node (node (lf 5972860937) (lf 1035947770123173978) (lf 5972860937) (lf 5972860937)) (node (lf 12953575611) (lf 9150566957436944203852) (lf 12953575611) (lf 12953575611)) (node (lf 53332690018385) (lf 7674584207470803320854) (lf 53332690018385) (lf 53332690018385)) (lf 3277089)) (node (node (lf 106113677893777) (lf 1026906483659030556) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369609413) (lf 828743704423596040) (lf 15369609413) (lf 15369609413)) (node (lf 135805726957799) (lf 7453250305681208459296) (lf 135805726957799) (lf 135805726957799)) (lf 3178833))) (node (node (node (lf 1237127) (lf 918820090991050763) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 15436071014) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 6493929530858903093260) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 7674701315354766327856) (lf 1007735) (lf 1007735))) (node (node (lf 3288604689) (lf 8456142859) (lf 3288604689) (lf 3288604689)) (node (lf 16577454265) (lf 123153758814260) (lf 16577454265) (lf 16577454265)) (node (lf 1843417) (lf 5903651739295679725588) (lf 1843417) (lf 1843417)) (lf 3162371)) (node (node (lf 8043618171440365453450) (lf 94568469331996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197744825) (lf 1117015860944044118) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345441489) (lf 7674728322658879438870) (lf 141302345441489) (lf 141302345441489)) (lf 3440941)) (node (node (lf 11476967587) (lf 11543150636) (lf 11476967587) (lf 11476967587)) (node (lf 14564253893) (lf 6272586614173472079880) (lf 14564253893) (lf 14564253893)) (node (lf 9076843046387410583718) (lf 8191246169420499304480) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277151)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1032244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882010476680) (lf 7674593206973476683784) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15235375275) (lf 7969786163542802956324) (lf 15235375275) (lf 15235375275))) (node (node (lf 81000834017453136398098442) (lf 12885426187) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449468967) (lf 9150503889449974857772) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 7453223273088327909388) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 972888582535184458) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 1008911876090232843) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 8412697184591615311930) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122060489179290) (lf 828759098391920660) (lf 122060489179290) (lf 122060489179290)) (lf 3260685)) (node (node (lf 103914386186389) (lf 837755296490618908) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 1117018060370149476) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 828755800259641370) (lf 1876069) (lf 1876069)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994466657705893576714) (lf 136352327729216) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698537163) (lf 7969930263337716285448) (lf 14698537163) (lf 14698537163)) (node (lf 15906676941) (lf 882806693175001126) (lf 15906676941) (lf 15906676941))) (node (node (lf 253969) (lf 16643981323) (lf 253969) (lf 253969)) (node (lf 4362477613) (lf 1116994970222805044) (lf 4362477613) (lf 4362477613)) (node (lf 6107586627) (lf 8781415867995595816972) (lf 6107586627) (lf 6107586627)) (node (lf 136905775456441) (lf 7969930299621600002122) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838659603) (lf 119855827861590) (lf 5838659603) (lf 5838659603)) (node (lf 12953559213) (lf 8486484164185122619456) (lf 12953559213) (lf 12953559213)) (node (lf 105784551419033653416149022) (lf 8781343815899115896854) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195163)) (node (node (lf 6375596059) (lf 864776896133988380) (lf 6375596059) (lf 6375596059)) (node (lf 13758931139) (lf 118759604838488) (lf 13758931139) (lf 13758931139)) (node (lf 61029942616135) (lf 8781587012478017601562) (lf 61029942616135) (lf 61029942616135)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 125358956118106) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082829) (lf 828743704692031500) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944113) (lf 936849888971980842) (lf 7449944113) (lf 7449944113))) (node (node (lf 1433735) (lf 105562444922932) (lf 1433735) (lf 1433735)) (node (lf 1466515) (lf 123151745466420) (lf 1466515) (lf 1466515)) (node (lf 52232775720983) (lf 8560199054298754662412) (lf 52232775720983) (lf 52232775720983)) (lf 2105581)) (node (node (lf 50031738724379) (lf 119856096591962) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935583406) (lf 8486529206778466173004) (lf 105565935583406) (lf 105565935583406)) (node (lf 53332555800609) (lf 7305658333195195957270) (lf 53332555800609) (lf 53332555800609)) (lf 3227941)) (node (node (lf 105563922071696) (lf 8412697168098940895260) (lf 105563922071696) (lf 105563922071696)) (node (lf 1630279) (lf 8559955857719852957704) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 8191147090228696973344) (lf 135805324288167) (lf 135805324288167)) (lf 3342673))) (node (node (node (lf 1188959098322862084) (lf 1008892084880637963) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130303739076749) (lf 981879282806980652) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 6272586616372495335436) (lf 6375989323) (lf 6375989323)) (node (lf 1007715) (lf 8191327243009885143088) (lf 1007715) (lf 1007715))) (node (node (lf 10805715085) (lf 918836587893719098) (lf 10805715085) (lf 10805715085)) (node (lf 12819259543) (lf 1117019159478976564) (lf 12819259543) (lf 12819259543)) (node (lf 1794139) (lf 6272613642368306118676) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 18143888236557) (lf 112160655638556) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171377) (lf 1117019159478976598) (lf 106115557171377) (lf 106115557171377)) (node (lf 1013431976446263456) (lf 8191291199919214952470) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178801)) (node (node (lf 12013854883) (lf 11543429164) (lf 12013854883) (lf 12013854883)) (node (lf 15638077639) (lf 7969687068957837836296) (lf 15638077639) (lf 15638077639)) (node (lf 7047274597) (lf 8560226086891635212320) (lf 7047274597) (lf 7047274597)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (node (lf 1044953874766004360) (lf 7969786148149640167432) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 129757540335786) (lf 936849888569327652) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 112710479126669) (lf 1138774) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819243183) (lf 94566456410156) (lf 12819243183) (lf 12819243183)) (node (lf 5436448785) (lf 828753600296828940) (lf 5436448785) (lf 5436448785)) (node (lf 8523800663) (lf 1044949475108126800) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 105562176995392) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276715) (lf 9150593969139103825978) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869853) (lf 8191246162823429537812) (lf 6241869853) (lf 6241869853)) (lf 3244303)) (node (node (lf 103914386137229) (lf 1008892084880834588) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235326147) (lf 909804098797781004) (lf 15235326147) (lf 15235326147)) (node (lf 107598678058756990325784612) (lf 828759098794573850) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3473729))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431523) (lf 123158993305676) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 8191327221019652587528) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735143) (lf 972878685722574886) (lf 8523735143) (lf 8523735143))) (node (node (lf 253963) (lf 1138814) (lf 253963) (lf 253963)) (node (lf 106114751766673) (lf 1008911876090232884) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 7969786150348663422988) (lf 14698569923) (lf 14698569923)) (node (lf 136904835801273) (lf 8560289163674697580624) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214780949) (lf 126452897726550) (lf 2214780949) (lf 2214780949)) (node (lf 1564735) (lf 1026926276613275712) (lf 1564735) (lf 1564735)) (node (lf 15034212570) (lf 828750302432985110) (lf 15034212570) (lf 15034212570)) (lf 3326235)) (node (node (lf 1318945) (lf 9150449837458353291292) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 999910175803162698) (lf 125907840311491) (lf 125907840311491)) (node (lf 56631493189671) (lf 6272631663363885400096) (lf 56631493189671) (lf 56631493189671)) (lf 3244363))) (node (node (node (lf 13221798021) (lf 9060728843) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292748) (lf 125359358771296) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130305886822541) (lf 7453151215494289850380) (lf 130305886822541) (lf 130305886822541)) (node (lf 7047094321) (lf 882806693846089776) (lf 7047094321) (lf 7047094321))) (node (node (lf 1187857) (lf 119852807651339) (lf 1187857) (lf 1187857)) (node (lf 1387172460461703204) (lf 1008926169741606964) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 103367511432038939215151174) (lf 8781695091172493295628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 69826438225983)) (node (node (lf 85232590957989897410068490) (lf 123153758814219) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 1035940072937799756) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738600517664) (lf 828759098526138390) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260711)) (node (node (lf 123158188531856) (lf 8412724189696705167388) (lf 123158188531856) (lf 123158188531856)) (node (lf 12027736550504384708614) (lf 6493929528659879837704) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 127008828350631) (lf 909828290536620064) (lf 127008828350631) (lf 127008828350631)) (lf 3359067))) (node (node (node (lf 221195) (lf 85770967695388) (lf 221195) (lf 221195)) (node (lf 8707709976289488486540) (lf 94566456131628) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 7305604284502109274124) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 891817192172601406) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456905) (lf 1026922976333217803) (lf 11879456905) (lf 11879456905)) (node (lf 16577454231) (lf 8043645209526441345082) (lf 16577454231) (lf 16577454231)) (node (lf 52232909840411) (lf 7674566191972782178324) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 18143888187405) (lf 125354795368476) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197695665) (lf 8486511200076538052698) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 8560289131788860375062) (lf 1859683) (lf 1859683)) (lf 3391797)) (node (node (lf 8338730055520019054755) (lf 126455380754476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15637995657) (lf 828750301493461000) (lf 15637995657) (lf 15637995657)) (node (lf 136904835916005) (lf 8781623044573571514400) (lf 136904835916005) (lf 136904835916005)) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p31301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f8e2b481da87d701cc1f54f7b8ad2150a3cacf190a851e463f8879487170a5403481b51fc60e2c7bd475d852a06d41898f7b069a0e2e3ae88290f210e161c586d90709407e2988a988f871e5c3e1473590721cd280ec07d01ca09540228090a0370a0480cc0f90591405e08a8036a02b03442a2472180a23c9a064c72101913e06026806d1f01404e0288f02a023041c24180dca01f041c806c48501b901e6013801f00f11d663ac8094a0170a841644ee98dbe29ba27ec4fd09f23ba2804c0810e55401e3e087088df7019404186fb1fd5401641087a50f460d8a801c39708513e2e7c580c8a0030a3c7bd4fff820e3fea7fec7b10f7b20ec3de4ffb81120a6c06e471b80ca032438d88390e1201dc003821c9ff303e47fbc071053a03727f9c1b500fe3fca7fac0d101b60b127f9c1110e553fc601d80949fdf03441644fed81d611d437b4feb88da01941cb83dc9fd301941ee471f81921c7c38680768e4b1c9406446f780ca1bda7f3c71b0191087610e82228f5f1ebc41c87a7075d209642088250cfd3f9602d81329fc70c4c1a447798e1a1de27c5cf8b044d0d2e36f834a8f2720443c946f9802e032437c86f28ed31fc43b44fd7836a01fc7eb413d80de044c09e47ab90521eaa7f0c2191fbf07bc13f4fdd80de04f23dcc7970f713f6e1b582c8876b20a43d583b49fb306647914fd78692056c3ca87f10e791d663ac80c89fab015c1358fd383de084a38ec71d01913f467de83629f9f1c3438a4235862608d27e6c51b096a14ac2814fcb8a562e3a7e4c29f06ad3f1e04082349f671a3c7d94fc586820d723c5c8410f153dc6036804f1ee13c96036804f1e493f0e08182c89f831f5c3cb87189f7f0a741644fbd905e1e727ddc6ad1f731b544168841107d3ede1e785b09f6b3cac2af4fb38d2e1ab27d8c84f0fc321043f0482f906220ba391c72301911e6634982cf05c11e263cc87888dcb1a7c29886e49f5f0b3c16f4fad8bf23b927bcc0f71ef1212e426884b1ec13eae24380dc8dff03d437f4fa58d263e927d4c36d01fa075a7d2c2cf1f491d9e11b80c90df21d9a3b2c8390ec908a60f385c104513e9e414875c8e1b20a4386472b80ce0324395813a9f4b0b7c7a483169f4721343c44fa1820a15c40ef4f9f8d260b7c7af86ac8e2720ec3894ee98cfe1b5477488229f3b1c1c3724f9b9da61ffa7ccc75b1f2720ec3b34f8b9f161d727c4c0691f251d860d581770192024c3acc71b10721c4237fc085009a02aa37dc7b901921bfc39246f18eb21d8437886fb0e121edc7c447b38e3e032237bc0c90e361c7c37886f70e121ecc7c4cf8900ed3e5e41487b29f2b1d843f887b69f27079c1114f918332075a7c7c39709ba0f8a7c6c08b09020372395c72b1f1720a438f4f8980120f727bcc08503323de2393c8390e4d1cee408873a9f0f102c20984c89eff3dfc3ac4f8590721d6239bc83b0e6d1f0641c87ae8df320ec38e46f582ba1cdc39d86f50df21c743e080c90016108a7c1c37106ad05b6043816c9f0303d403c472d8e5a20443af4f7f90721c227bec6fb0ec108763b080c90df61c8a10ac215003e08720b8c08702e13dee0f3822082e3046c0b84777857603243bb88390e353de602a80aa903b01c415481ed04611c0e381881c953f1a6c54f4f779daa1aaa7bac021006a084a7b9c6e30e0f212c383883d907a1b527b8c0fd00f13dbe1e484c89edb021c0b84ed78d2e3b5a7a4cf490f113dae0fb81f90d193da62798f678c061b027b2c5230386157a04fc09f08d13d8e0ab81869ec31a5c7a54f419e821e227afc82d0eff21043bf4f5d89723d6e1e184c88e0320bc380879d06b93d66158835c9eaf12e42654f4d8daa15847a6883e9eab1a94374830d0d893d4e78680368f331c1c3cc4f5183960d7a7a7c0db0a853d3642087f69e971b2c37247818f020d7c380879c9e9321343be4f0f85c2209e36a8f0f0f011abe34786ae8fbf209c33f47338fbe21343a047058e0a1cca7a3c7e70ffa1e327a2c84d0fbd3d0e3ef8f41909a20aa79fc1d30af91f6642687d89e7b1d1479dc8310f013ce6152824a83930ae40e483629e6f18dc1e784609e6b13c437386c09e6718cc21984609e631b2c37086611096213440b4f2f8d563cb62ae8f2b905e20c43fc4f2983e207bc1964f2780da3c9607f80789def0e8477b4f23822604ca790c6e70d913c7e099803104313c76199832c9e370cdc36e4f1981a2076278bc7b51e2b204439645d58b9617543464f1381aa036401b4f118daa200c787c83110853c360f881f30d193c2e03986c10d460faa784c49301b9347e6938ceb09b2347a783c6a30d8d3c1629685609e0703f4780c06d00f11fb641c87ec9dff13d43644efd82063bee1be82c89df30a843264ef78116122421d4ef58dd61b7222ac08b07361154240843a9de71b541ae883f10821e6a778c63b1ddf0cec36e4eed86721b72775c5010daa1f7c774c84d10793b9e0fa824a9dcb1a3c356859d1dc720b4400c84110013b8636a8771103e211276fc63b0db93b7628d85029db7129c25780dc9db31a3c34b86cb0bde17cc2fa863d1daf1ab43718ed590563b4e426884a9da31a3c34d84eb0d5d3b3e091816a9d9b12ec25e80369d9718a415b86689d93146c366852b096a1402226c6270a42113212ec2b70c520972355c68f0d55) (ReplayFast.packedGroup 6 0x166a894c4ef099514262998508a24f12e4267431986820c62892c07d010243aa891c6270df944861e484d0a23f090c78e511d8a52145288dc0a108c944662c38618a22f074c1c351158866144a889c749107d44463fb855ca21f059428a510d8caa1b82885c52d0a09442641a86aea20f19f418d51058d2e1aba881c2a506ad44063d487d0a1ff1274313844ea1fb0eb42cd50fb8262133a87cc58b0b1200da866c523219943de25c8512a1eb0594879c4b90a2943c635790ef9f7a0d7a876c1d101b943ae15b825ea1d30ccc36e50e78f9a1dd413050e589de3dba871c33f06bd4386121861aa1bf1f9c28350dd8daa19bc35750db907a0b3c7d1831aa1b30cc436e50d79f721aaa86ac243064d1f963e487e4a1a70b3c18d50cf810601f486750d19f721aba867c49d089d433603f807d2197071c0c450c99f9a1f8c41786aea18f01a43db8f971efa1ecc0078222a18b021407b80dca187007410950c180b202b285fc05b043142f607680e101d632f285dc397200f0f7480380769e2f0414806483b80ce137441d8f17027542e602090b781d601da85ac58d0c3142ce145835b0e461e441a450b1809a02b2857c63b08cd42b62868ecea15703442c69042a153039c02384490129418e3189062a14f05a40b681230a253e463848076874b040c1d28f90a14b0dc40ef50a389ae04ea815c5952055428627b853ca13f12142a145e18bb61784346509d89ee151284dc4b90a310e967bc8273212d0e8e1d283a30d1942667bf8222a12f0e0c1bd86dca12b3c0c00e8fdca1273dfc1105091820e0b22847c4710f7542362b581dea11700c4099508986ee1b72843c6330c3d42163198eeca107007478050818b0e16aa83fc357066a41c283ec51b0df941ee15082c4a0f301bc06e50778b02168283ac37120e70a7c7e1415b862606d40ad507185a60cb2807c29f201d41be326906d8b1a187a835c55b094141a61c883daa0cf124c8215065891e0faa784c2ad1e11418e2c3861ea0c316342f7505f859e0c5282ec4490125416e66685bb19ad41662e883eaa0af14642a24277819e0d5a13ac27704ea1b721b7c36f061d41561b786dca0a71eec39287090f7201dc828c00907b5413e3d4843d07614136111875b20971ea41d9504989ba04ea823cf29042541160b98132a0870ab4326504187320faa81fc5251f3940f61888356a07716d41f5421b9e1a086a81ccf7f200140de3868076872b0e542cd50358b7640ce1c883dca023120c1f550038c6a09ea13ec49101b909e613e86db04f13fce10981f30c3d3fc631287fc9fdb0ab41ab4fe98c661b727f3cf110b41116e07d845b015d3e9631a827e9f3b1b541cfc7a306bd0e761cf839d0d193e5602b827708be02ba7c7c1b70f753e2e0278f009e3f20fc3fd855c9deb1f2c41f4edd849a204a184c05503323bd2180c3010d0a0c2276bcf9507b91bd604186f48eb301f43ac421d80d20872426c0691f1521263658f9c8ec3038c3b0484781063fb237dc4750df51bc603586f08ebb01a43ae4235810208d2422c0ed0941210e041900290830a547f9422980d608a241dc4771f1d20e63658ed69063016c78f482980e64042411c46f1fd1207e03e8ff0902b1b3c7d2481380b6084a03bc06500ed142636685088a0b1b3428245018d9a14022cfc6910b3d168634885a082b701fc0ad422180d2088204ac07d012908de040823682bb01fc0ae415f80fe057a1efc06b07bd0f7603583dc812301f40484425810610921edc06b07b50f8e03583e287c301ac1f0422580d20892111c0690445089e03482268277019c09d44238106108a213c083084d024e03e8092812f01f404b444d893a1132171c69305c50b8634982e085cb1a4c17242df8d260b7a11dc081047510a604184288d5b1a3c35646e18d961b8218ac6cf0629141e36685068a071b3428148118d9a3b7218dc6cf06350c663678318862f1b3c18b46b18d1e1ac2371c6cb0dc508e604082388b471a442d1459b8d22166a2cec6910b391f7e41887de901720c440547db90621f6a401c83110051ff642088228f8f21043e3476d90821db23a1c8410e851d5e41487568f7720e47f346ef90721bba3d2c8390f751e8e3d287a28f1f1e943c747878f4a1e1a3bac7a50ee91d2e3d2874a8ff71ff43fd47e78ffa1f9a3eec7fd0fb91f2e3fe87ca8e931ff43a4480d903e20323e4c81f0f91201640f88048cff213433f4809909a20223cbc79710291fce3cb87f28faf1e5c3eb47ad8f2e1eb23f8c7f110251fbe40887ee8e9f20443a746f390761bca3d4c83b0f511d5641d87548dab212436a483f908e1b52411c83f0da91fae42286d48dfb210c36a467f904619fa293c7eb0a4d005e37e80168de71bcc00b46ef8dde005a818c313036a0a441a4500180d240027d7c6931f5d3f363668fcc8dcb1b2c3724f698d463da279cc0891e7110ee045843a8167021405940af810a02ba118c0710461092e044824a9dcf022477340ad810a02b2055c085015502c604280b09d9f021c767416b810e05aa0b4c08702d105be043816ea05f18dc36e502d8b120eaa815c593006d1dc640f87709deb03dc04280ad0156075c77a863b066e09ea814c1d9204a075a77ac0f7010a02b405581d903ae18ec13a8ef4a04f0a2c077835b057540963759023866e3b7a810c63b08c1)) (q (ReplayFast.packedGroup 6 0x15da96bc0ff0591488e0919222a5ab01b407a8f08a5a7078c14a8220a16303d4858421783de085a7b1c51f1ec54b46346839d259f164401b4f778d2e3ddc37052cd872610fc21152cb824614447b652c9831e3b3a963c48b0a1e1502962c6330b2610c430c52c392de25fc1038970a583090c13d52bf8d021a1c7b592bd853a08c295dc2672203016405547af8892011c237839122021ebc83451018892011c07384e9075e440425052b983b23c6c0eb52b78c56166a903c6990b02481c35652b58c563b92959c4b1082d48c62e092308eaf1c543ab820ca563189433052af8dc23b5435752ad8eb60882955d089061d45d68ba8562a553159485052a78a1e05aa2b7c56f0db9320e0bf817519054a963fd87a0a547049c26852a18d061a2c185529f856e0d8a884c19d0db91f7634d84df0fba4422071c17f01c6024a94ec3ad224d4a6e34184caa53316ac1d2c687099d0c261d28f7904da0c2204ac25501294a5e2c285aaa52b1ef4212508986fe4222949c1e30441171631f85c4a5230cd40b5528f8f0e0b92946c69b0d5d4a2e3568f5f05c14a26316820705ca47242d14f89851e3e22943c2b711294a164258fb2a50712e42a2528182ca0b4c194527f81b215128e8d1d10f3149f633a82e08ec301fc3b0527b8f7a1d6a93cc5810b3517c63bf82e48bdb17c434085eca4ef03340ef5275835a3612939c6970dc149c62198618a4df18ec05484689ec30d047b0526d866a0d5a935c397084549a63bf82dea3ab475435852678f021e62803c015000e401a920c3352481499628d8848a4c71c243e083daa4c318948ee51e98d4a0c348f4525fa3920b7a92ec391075d496619f830aa4a74944929830d09e649640378d79113a2f9c06681df24b705146fd5259a4aa227292bc6a31ecd495627488a497cf01cc037806d187e2f9c26c8c32a4a713cc9288ea300e63a440378d6d09b22272928c0d90a85493e614814717c1493609f8be099f733ec0a2814b19c933ee67d81411a7d492e111872d027549260a28de4a48f01bc0368be7180e04fc5ea52458c7e1b82921c7a310ad456619d9158a48305940d1523f81ae0334164523d80e601c42c285eea477185430b85e8a4731bc4111523785a648d61998328a467078c918c297044540de25090370fa548be0108029005e00d476684cca45b03440ef522b8c9216342f45229854609a4162522788b248961cd843aa44714347b65221866a1b7290fc4ff02bd48760d981110275486e03381bb0e45486607b81910155485e1d4868ca42b0334065839b00ba00da909c4c7083948460dc813aa41f0f5402d85b0a41b3f74185515b8662456a905c8ab040e2222904c071046200b406e5207905a20042cd47338e660622902c6990d553c6e3758f1aa023106c808841ea40713cc7ad52018d2e1aaa8ffc6db034a068c02a80aea3fb10cc23351e18b0a47828fdc587047a186a8fccf3b100644ac17051f78a3614b428051f58a423bd422651f3867618ec054827ea3e30eec1e68036a0db022c044906ca3df0ac433148278d26209a8f6c803103547ae04580890bfa418c45651e98dd21b0a8f3c6fd1e760b7a8f2c3c90835426684c8076a3c71f6427051e18c0216aa4abc52912ae477e04580870a2d258683d838c92af25844a5853112ad2586295853312c147768ba855ea3b712a42be51d99da61b8a8ebc63d0dc54756416877f0f31474e17091d18f0e20dc35751cf810a022413f82790c7246ca8e6c4ef0991472e2ce91c9900a1e0a8e2c339010a021c8e24827904e3eba837d06f0c39471e06a808b010e150c28b4cf1905a1dfc7d74179811233c48e3817702f233da8e3ccf1010a02246298175191947160e981a492a325448e1c08b010e426a8e0c085010e06928dfc8550ff615828dec5c90d1946ee3f587030cc146e63f588050b3533c60428089010e31dc6c3817f19e146de13f91b581a6032c16450bb88ea42ea8d9c01b005a08628d8c7eb0e0619928d7c6cf0ff946b6313883ea3570b3c78751a981a6032c16251a790021ff433b859c992705e464951a5854607d411851a3853a466a8d0c059015d096e349877f0ffa096c17241fb83f607f4346519f8fc21fdc2af519d81020a1c391519b83da08c28ccc475072e0f8c7fecffd0851465e08384b0a32b01a40f186eea32711e41cb85c107c5464614a81bd0f65463e07c8267015d463634e86e2a317040c06e518985360b128c3c29b04ca46160f7824aa2a718948a9484b909620aa771c5fd0b463b8c3565183888610fc62d5181856e3bca8bfc66322fb1c0c419517b98c605246244fb19f62140a8bcc10501ee31828bbc4ff084545d63fd883ea2e7022415280dca2e33bdc8b7c6330c3545b60908f6ca2d71bcc385516980be00da8b3c58f0d4e1a328b2c28703ca093c11b516388fa16dc1ee5161867e457e1198326859709cc07c80ae85870b2c06782c2a2bb3cec3ce515b869e0b4c1935159815206a28abca1522ab17f4508500f871a403c2be51538b0216728a8c8090ffd453e3fd8854a29b1ba436e514b822a05a28a4c3c309a1451e312883ca28b1a1c2d55143848631da8a0c4b9099144fe2788f56a27b124c326513b81f612c289cc6390db944de19d91358c6a1b72899c6930fd544c63f587030cd144be07d80aea25b146c2af512b8cf6) (ReplayFast.packedGroup 6 0x2b7a9cac51b0a462672982c68f26094e4e34790d096631a5c5984b698d2e2da29c8c20713f12da634d8b68a71f146c4bd49bb9372146c4dd50d78d1e435a9c6c689064d3ed67da86ae93c314844f05305a6b21bf433a9304a7171a5c34c8b5ea397472c172538985a60d541935387a70e271c29089e2a70f14942918b5296ab2d54290852313894e16292897c96ab2d4429289de939327245aa852513c92726290852313914e0e5c7852116b54e069c08acb0a4a267a9c0c5210a46266a9bfcacd0a4a26829bec4b926f7017c02d84cea6f30b4c9bbc6a50d191c0638086aca4033cb4900537585a60cba9b9c62d0ff927ce10389f2a6a34d443554d0d8f0e34329b8c53316d5343e7648adc9a1b19d416f4d079a0e343c2e08d0ca6df03dc055536d89ca10728f3c69323cd4dae416812b0be14da629886e0901320244154fad8b021a647d64f59867e3d628e4d1c905c94d9e16986a7060d4d96288868ca6bb1a649ae5217874e485a947d28f0da94d8e19882d3069e0ca29b0c6830a294d7e02b80aca1970ac413d43618e961e8c0e383331e3a0c9c0aa833f21960d8404682b104fd2cc634d8b309ebf3d7c355535d8bf21ab29adc62b240d4d6634990d0a6af1054029841c873f0e7c42b507182d641c29aac6970d3a2e529a9c16b1e393c46788859ca6a320b43f08ec8a69f4c8c357534d8d3e14cc424514fa29e15725d1c08b006e04cc5d1501781161324265839b202d4d2e2988b62a6930f4487d514d866e45329a3c4cf268b045409953438d1e1a445795341878604cc26752cd8d364b32952d2a506c544463f09110a67f0554869532d8c4a4cb299ec12705c14cee25580dca6731b9c36e4fd19fa21aba8d5c6cf0d2646aa7a0c3411f663d0482f53378f323d7c7d953358bf64914984d30910a148162fd9204a6670f148f05331823605aa997c5fd0cc54bf636592fca65b17f47dc527d8ffa1bf44168f3b24fa1ab2995c1c703194ca6889818ca64f16042fb862523714a5e2ff9296a48b1a7492253259e760b92991c5f110592db62998b6ca64345741b1531f9e8a1fd298ec02104314c6e2fe8ee4a6330afc1414f2b9e561ac27a4d0d31e923eba425c84b0d5d4c5e34d8adca62b180c2f5531381ae00da988ced326054c3e02f8468a61b0f1c23443d387a64c2e10885b0a61320bc7d953059e760b82981c63f23194c0610082e4a5fb1ff44168fb2902b0d0440a52fb8c4a1b5297cc29b05914bd60e38186a5df10341fa85eca1b71b3c86d52d58d961a5c8684fb99f721ac2966c4e721a140de0769036a40f17e490345c58d3a17128c8c069232120ee0dd883a8df703b437d52c9810a4b52960c6352581429608190a4812b011404a521f836e487a851c1bb21454176073905ca57f0a7c8c54509896a1422885c51b2215433e31390ce846b0a4411a484388ea210a114c293045120e634788389e0b146c78252bb88da4b328fdc0f92575038e02180e29dfb0a8477e51538c6a47ea892c11b1fb944662fb9152903f038440f4eff8dce3bfa873c631223142b62e692be9dcf0a8c7734baf8a3614844934ba38736133a5d0c5c119252e7e0b2851692331454345832c918b01fc04090d28f9b124c3b9c2a701b9141624e855c889f222c46286cd089e222c48c88c517421b3c36586350a0a4bbc21e86db0dae020c03e80810a1e2e8c5d78b9f0ee602c43e680f701f20c8c1c4444f8c6218d4311807d010223244a6820721ce113a462c88b0d26188c77a87739116113e041807d0c464bbc227849708a20eb486792f50c6a1b5c03f808109de15f426884c91ef212e49648c810c1e31da282c6930c4601fc03e88c50a0a18d43b986d50e961dd48928865031307040c447738c464bbc28286350c6201fc041807d0d962e84856930108a20eb497c87730e9222040c588c3824e133a282c635118a14a497786930c4601fc041807d25f6449446187eb107a1f247a290cf08a2141497a83ad25d22322461c6310c461b343678ba11192059446152fb8a521a4c311807f01061dac3ba87711e8a1b5497f85050d962e844aa8ba382ca24225d0c07f010602045d1860f1741231634986230c6a18c4462877112421b2c3f549199232222a3e6c7cd0f921dd497e4919a5de1b5c311808300fa4c0c97d9304918b01f404088c525ee2462980c7cd0f921dd498053078d961b344aa5305889e125c9795303a5ea188c97790cf25f71f243e6877525f54c0634987eb25f31b2c97c52fd8c6a4bf297fc6930d9e1faa97ec6930c461fac367863111854bee34986230fd61b2c31a863125f301f404088d125ee2592461c07d010223fc46192f7840e098297ad2ef0c46020c03e80810c6a18c44658959040e09843b7876b0ee63cec7a287cb08a20eb497a84cf024e0b9297ac07f010612cc25c850712914bce2778574a5e320bc35652ef8c624bba770cee104bd4bbe9778633125d4bbe978863525dd4bc6311808100fa081c130876f1e761dd434982df0cf21b52977c633118d4bb61698302a5d71b5c26486830d894ba62779140a5cf132434186c0a5cb00c400e8218a5c710ec83152e18c4a166a112d00704494b7e2c386310b594b76334917d0d6148e60758c929b1f1a2c18343df87220f7a649d0072471320e6418c931b1d4b6e350869b0d3e2e6296cc1070206))) (q (q (ReplayFast.packedGroup 6 0xce40e981a8a92b1a9c2f754738d4e3b34a3954938a424b32a48c4b9097a3db2a3bd477006d523e2c5820f0b59523606781dea61300dc0b093e0a5b74b6c98453df8a523d2a926d3df155533ee67d8bff249a2f3aa45c2cf29094f4628d93d0a9131b3c55c4b1d8d9a1b3c58e5487878212ec2674e4f8466417a707c08701120cb265fc6d903512f960458be4993332647278cbf04a6385a64ccc99049e09546584c9999320944707548586820c5aa41d09f0a2d4fd60b193f4a9030a6c150861aa8d7161c2d6946b2187017c2d5505d808e4172674c03121852f961cd803697a72f946808bd3028a33a25f2cc0517ca052c6a14c05827e050460243a7874e10eaa3fcfdd060d2d9e9ce8b670a622e023c0c78105bd2bde96d8af6a8fb0aa4118547b9c06311c0a28d80a8f30d041af5477825e05849f254758d4e51cea34868ca8ab51545035471963e14c4589546f860e51b608f868ca8d7161c30f8fd30b5951a616a9468a89301c406b944888b7016422d546985ae00daa33cc451afe51960a28e00a8c70aac1184ed58d2e3b52957c697255d3ad675a85c11c9525764ae89530a56250aa30cecd006e04bc265545f8a5248f2a2ec0a908c9516e3458302a1b71a4c86d431586820c52a2cc5310a5a2922a2bc6a528a551567d78a18822f045c08c868ca8a70b5c181545183be0682678ccf11f653a1635f8e84a89f0d04981544d8dda09d2a25c51d26992ec65d89130a89301bc1ab8300a88f1a6c52953f5898214529e1c62721ad4e5e18793eea6131a645bc46b98d5a3ecc9fa40298676161c31a82430c3600a435c816506564946156907e8d734c2401485870c6a090c30d861f091a494421d83a7073616ac19d86dd0dda1ae42645309a4a218d42c382430c3e186c246843b07360e9c8e652518052161c31a82430c3e022c30d833b01520f4c8f9843105020a8410782c9019a040c01b8161034948f6984927292331bb487440298b0e18d4121861b0c3e022ca2289190052090c2c386350c3e186c246944327861a1404583d323e610c49ec8ef90c0248f2014c2430b0e18d430f861b091a510c9e1868b0676022c21d802907360d4419580dd057a4e5c13f435186a2037248cd4430676059448c832b24a23c22a22c6351e354f0e045833b1e3a0c9c0b2835101ba00a421d93c306e647caa21c33b013a0afc13f51cb840e472aa20c48f08394ede10393b6a87f059428c543d8d061322a1dce671d3a19647534b7789760ef42644af78d3a2dda557caaf040e2bda09ac69f026950e635385eaa81f503c41e5437a4861b8a7b3c6a30dce13d47b34fb18d3e14cc25a8fb10dc14b3e37384f523b54b3634792cca2c345841ae525fa4be167292cc58f259d04d63ec8ed3096a14cc2708f4b026a4962a1ac3bd099d168631685a0a86713dc9f5484b8d2e212a8f1d1e31055200e15b8ecb0ab20d8a2d0c691040e1bf44018f3b05ca0b7c093867b0b42133a864c4e721914fde0e58f9c9f833f04250532d8bfa4fda8ecc6912659205e8ec8816a86303243f78536a85f081c507542d947e147452a542b814a06a2a14c8032231509e1038a02a84b05540d1519f8a3613a48cf8ec8a84719cc4085175893a45d2a10c7fd283f1e6c94f45a1875a1682a0ec7a3253d407e296901ea64b081c99282609dc30adc7705005a00a19a2a0dd41506b947b68f68668a2bb4574170541987ca0eaa99dc4a3267509f6039827ca1c7072c871541782ca426a1d1c3a307d53b563578ed50dc55056381879ea1931a6c8645413820a077a96ac68f25a9504615b8a2ea223146c8888500a3630adc8d8540f9e8a140a8eec1cb23b950362989244a8174374a04c059034d501e1758326a80b4fb428c5403856e198aa00c9fb27ff0adc51853fd8ffa213c3705205a78a45f490253fb892e14a42ae53f98b0a16ba796cf2d0d5d43760d181a701ee02ba868d0dd0f0e0b7c33c867521a14fde15b8700a7eb1a6457c442b890a10ac2304023810e008c9f053f3a7b20c9a9f8c6ed27854fbe7ee8300a7db122c2a1514589921b5c8a253eba7d22b9c2958adca7d314c42968ad4a7cf13b42758ad6a7cb0cd49eb4fb98d1e3ee29f1c5210a362b229f0c329065602249ec53df89d22a729eec08701120caa9edc0cb03be47029ecc2d905b600da282c5210a093fd67fa83889e1f1a4c78753d78346069c07b81dea1bb20dc86e53d5893a148478f53d38d2e474a9e8c52b22223b229e7c53109ce453c93953cd8c7e3cc29e5c4e509a14cf6259867d267948361a782d324194f262999272a78f45fc7d95301824e4c029e2c63f0bf619828afc2d322bd4cce31b9332a78718dc91053c18a62139c7bb533da67a133a934d269109d4c96992876ea77f09743b8879f06b94ef63fe93ad8f360d8a0c6c1c7275a06329ddc5311ec94ee612a82e4a60b4c14337867923a54ede7d993b59dca20b433d9268a4bf19d492f53b380aa02aa9d8c12709ca4c8e99186b0a75f070c0c353ad8d261d143a58f3b0daa4eae33c82e0a5eb148c97a53a98c5a481a9a5c52d26952d36290851b16994e9e10389faa74b3b245bd53a38d4e164434653a1840e28029cfc05501f202aa9cec5330a5a2dba9cdd39b1702147c4f1539b8a36148c4ed53999596147456f530d814a4c329cbc195099d4e569ca899f0a3e) (ReplayFast.packedGroup 6 0x33aa1ecc14102963512168cf7d044504b6168812d01b2150c297806f00da35e461f81411a4d0b4616888a507b213a4096856287b30f6409680d90a861cf42b1c56312811cf6452807300de14c45f38d790282347a1ecc12d07b1158e929852f9eae25721ecc943114a01bc03684e917a606fc1ec896b251a20d43fd8f5712ba44b44a943d992862294a669252825b03642a188a5004a0064093812d11da250c349925502660f644b5925312ba12e48a090f721ea3d6c1d68421120e24cc36784e18c4e47d21ecc94301b2150c452806f0d3647449468907106a43d43fd895d12a62f9c6bc851b028a157a096c049114a04b44ae925307b223644a08697024e01c403784e1067e0c2c16988f909da4742270c4ed10950f66096895d01b2150c1ec925311690f660128019208a0f64012801902662294273806f1af22f9c0a2869f114a139c0388e4b00de35e409380cd1bf6077c0c783591b7206cc08884e102ba1cf4425879123a20a541a444e189ce1a7c28d8fb487b32f9c34f9253114a01bc47588dd09ce146c6bc81451f6904b606c854307b204b45f3925309721454452806f0a5e138443e9255031e496c6bc452f97ce139c25c851500de35e401280190266063c92d412da4a612e409388d91282138409682d1059e4f4a270c025003241121ecc0d90a8622940938025003214c446c9045097214c4289842122820eb409682cf05c21e0c7ad87c9089a248a024c6a5009222d4168c4ed1149043692194788093138402482d101b2150c929810d114a03340ef81cb061e3792168c6a50092532c452410d914a246c08692528093138402483d9114a04364878531123d01261ec895d07b2240434185290a2a055402488a5038e229429486950d5e20b43c594cd0d060b4418b812c80931a0c1ec8529114a240434a86af105a1d0c3c5885909c2043402442d18d06250c1a0812d90e2443c47c410d914a1a54086852f1139043645286af106e1e8c1b182b90a961b4c1af828b037a20b43bf807300e201bc03180c90e4a1c8c78a87930f723df4086879923a64d3c168834d25a614c4902921107c2355a086c063037a1eec38480c91e2a04b40de807300de01b403b927717b63004086904880931a5445286af106e1e8c1af8363051606f43418529105a1d0c3c58859106a1fec347806d00c6158c23880f30f761c2432e90d126b24c14024807724ee2e6a42cd0cd10b124061ec88a529a2236243fc5210ff9217e6b6924918550f661ec84e10d5201c4012884b067e4e5a1ecc94309c203340ef88a50d2a0364039807100de01b43538969123e150c476885f039635146e58def180e3f4409b85bb07b205040759195264521b619a832889c31a5445294cf11124f0c436887f1202250c4a9851b096a3b44864882d105620d40aa877f0fb21fec270855f027e4d8c3cc8906920321fc43693c311122294a678901255e1a9c31f893e92031a9c42592af05320d6434a89010c7e253a480ced1106a1fec7b2882b0fb220b43bf851b096a43242af84e1026e04fc3cc8fd690ff533c45284e725661a9c49f486d914a533c27680d90a864f0c44488a5299e1a0c43689431da220b441a877f0ff63d9443f910f12c521b636580d90a861a0c9e188a5299e1a3c34a80cd00de01b401280190d4e1abc957882d105620d431e877f0f163b4c3fd8901221e076409984cf0996101c9a0886d0aba1ff432d946692034f0c90592451201482e9b0815511121a0434187991f5e434c0938233099e0f24905861b0c6a220a9b0c0d90a864d82436c5230a4221b2a6ac3c3099d30ce0ab8fcc90bb01cc0368c330b82311a42cc859118a443c42e52b38d060364066807300da13947ad892325660eb41e494d3a6b624ea18bc2cf062d4f0e44e88a50a62533c27388890d064a34416877f2786258e48386cf0f32049c26783c3079224cc4b185210c564b329e1d4cf114a139c298895d0a52222434a8683004a0064887887f0a4604ac8e9867926821a9c49993c312d1534629888ec92bb22944ae85310a5a24daa67c8a5116a494c44e94cd8a6222eaa65c96b0a622502a64c02521b21b7419c8168a2fb45f435654c7828204fc60454c580e201bc3448681060d530e36782cf0cfd53063bf86cf059e4cf433f54bf982a17046125195807e46547c854bd880e133a8b5d16b00ed52ee039807100de1a9ca4a86890615435619990d4a97318e41d285b0a96f4384121938ca1c318d487054b587924782a59c5e528c552c605490ae87a718ec1e9548f8c6e3eda960c333258102560728094a3fb18cc8fe50cf8a42433a9dcc639291d2c763658b1ca6871a4c9a152618d224982859c1af21653b5e2e08ed724614eb60288f52a64309649dc425ba6421e6212cc6d104b2096c9d653b98ffa1bf43cd8f3b27720d8a9b9c69126e5469e34891a6a95f0afc15e80dca95b147437e4f63820a3eaa79ecf631e7a1e62877d0ef0d5952ae1d691cca9530b3c09591d2a78717ec9e154a78542462a8aed15d28f134760e385230abd30a668e8c29028235aa98cc09d2631529630d94a39dce17caa50c0850116119aa4fc2ef0d195146043808501965142a4ec6830d0a0492011c335010e0224069907f00454f8e07a80aea7334f8c9cc531381a64c4aa4dc14b027e2f7a57bc69715ed52662f1868ca92f)) (q (ReplayFast.packedGroup 6 0x10fc62f51eb892252cc2f2803507d508d67c98234a39f4a543e8518189220faa8aed1a523460a02890d1210396070c4ba5121946207044be503d8a82471c06e4d0b824205a24f9ca0713e628ca680c62f04c1157e0e592a50abd33d6290917482f347ac0bc4cef8c6e33ba0c3c1c1107e1d240c34c83990633d267ec085010e372a67bc12b260933be1e794a0925b13bc890492999de24b428d892899df1474290894a917f1aa41874179917205e406a802f117e0faa4a8c08501121b5c36c8280917f536c7b448ad84a6094468548a38662383a44cc51d12a1224e31a906c910f3d1c2834863805e0faa2d9c6850d1217a2160c62923010686167915c82f305e445c417d8592473a0bcd4e701a6032c04580850056006c04385f5113206842d982eb05ce223434988a3115a224c19a94e510c604cc0eb88bf0582221c0e0812b02f21b2c6808cef02fa4c82456d4e70342034c81e48a381a6383c1ab45b38d4a034c36183570db253a20d0d4e70bea021c044937511261b3c35280cb0056006c4468693059e0684093813305c2470c79a93db0f0e228c45481df0db61b6419d851b0d82221c36a85b30c5a22b20d0c899019602140438cf710c6068479a81de99ef032c044808702e6070409581d719de33dc1898cfca9cf17d48f445b3810a00b404381a129ce204c26385b2a9d30b4c70754e786764702a72c089010e0b4c78e54e3989e166462d54e18196006c78054df81aa150aa6ec089010e0cc419554db8dae41b2a6cc4f32291535e31b85aa874b0f3c1d2948ea9ab05a428c49bb9376148c28f8b32935b148429289aca9a3161c019824305b643848318f1d091a059c21d54cf8112022c831530b8c720f5498554cd84860ccc96094cb850203e405654a78b16083ca475437868250dca3c549b8a461ff2997c625265d519e156861aa8b7123482154238c5625729f1d3a714bd3b8e3128ee2a7a719ec16f53c382ca4d8a9dbc62512b93abe3168eaea76b074c2bc53978486456a9c9c46f09411e9e3e087a6a6cb18942c091b8a6c3040c141535983de247a9a7c6a706154d0631a92b38b1a186a93bc30728de3f728a5d14b0a313abe103895c9d0b3a1475742f58d1a0bd42f95273847e3c7292fc58524b718dc1e785aaa4ab18e42d6524f81fa0762924c3cf0991491e24994a6973f10cc5cf52398926122c85a436f8d7a0dba906c5530399482e36d81a4a40b00d40168027003e0cd49f951f583da42fa8e9c6970c5a4eda8e8c52d24e53cbe34d852b1e5d467602693e2a32b0174264517da6ca0cb28b8c6370b6544ee08a81190a2944b62fb910d8c7e1a7479850d1852a089a830c68328b52e8623e8ba0a093038403b50458a5a3b4c7a294230dc14036830864c9a0331546288c4b189a317462f8069200206ac07784751efa467267acc6319ea05dc6804ed798b6314462e847d03c60e4476b4fd7982229a42fb8a6c9ad729a49d08a14983f45f43344c118bfa17ec5334757808a09543ab80948ef707343a7877a97bf493c0a881451ad52f765ee8151028a35925eecc1117bd136e5ee815109b530460a38c1e97bb30440a38bdc9fa308c41798f6a9f7f00ec0484fb5822e04ca725cf0d217d391e088815c9bdf192c122861a9bdb405406e4dcb867206926dcc1fb049535e6245850f244935ce19190a69adb122c9124d5b872e13fc2144d3583ea174c1184bf789ee05aa3bcc05d02650aee3bc82ba97b32f645fb81451a69355e1cb847507b92f660a8814717b12f3632792ae90b32164a4d8bcc9aa313bc2be4d45810201fc63b4d43827e315a3bbc081050e093c3bb4d278f5a1c6268fc33b1a0718d499c4ceb8dce15f2671c0ff1f7d30fe07e81de980f12241d083ea9803431c1ee8be78022005410e49b78396070c4db4b9b85423fbc77c473d8c621cf24b4c47f0c8d258e219851892bb2574338925e92bb4ed435649538a5644b24a7c48b0875250e76684c892832034429493b8872144a49bc68f0a4a4bf2499c0f308e21dda48fc05f17c9246e22b913a921f1fdc427910d0ab9241e2e085b91d252406144923891f318cc91048ed832a05aa38fc0650e3d23a623d906891bb0404036900c91b30e848b8858d07d521f623a839707b507f612581fd0c3121c608d92a686d30dd41b486dc90bb06ec824485982960514671473d8b0e186a33fc49d1e99136e0a28d5087b301cc0378d4309ba37b2096c049114a01cc038806f025a1394a6783d9251a20ac76984db11da14c437292af067e18f418586890be6491447444db89b6012409694cf07b21394452928d10563b4c039807100de22ec29886e5255e0cfc31e830b0d1217cc45745bd879218e48f044db809204b4a6783d9114a03642a188bb09ca4a344158ed3105a1dfc34d868f00e601c403786cb0a621b94957833f0c7a0c2c16684db0b8221746b9814105c1136e039807100de391c6ad85bd09b619fa297c7ab07610f66a67812d09ca012446c83d9024e14bc4a1869700e200948e8920d11f1158e2c690e08a5f250c45284e500e201bc48793d3220a0b3441b830b0f46438a1ecc12d299e250c06c85430a5e229427283d9220a06fc41a87fb0abe146c2908937124612e4a6a452f92861a5c36588a509ca257425c84cf07860f24491893b0a4218ac9c943d980de491c1ec8d03028a) (ReplayFast.packedGroup 6 0xdac309946f05fe350c6245549852e31a42468c5f092231741cb849318ca0a3c629829518b2031c08583110646312c27f921f0e7e1f0c2144fff852e31a42438ffeaa1706f41768c58a39f06ec0db950a8c8f0194039854f08e2545c3dd87cf108a191c21e808b0742122477b84f707d6473c2e5801d28631304a3a51cf80ca153ca8b943109ae34867ee8c48872711cc24b8c5f1a42191c1c991ceaa8f00d41f58c072302317c634848f18ca11aca8f83fb07fe0fc46318bc318b6460c2a78393239e2112aa2c6071fae319a90ec29709ba170490e554388e60a643d9553d98b253c60dc8c49036a53c291cc151189941ce2da953c9f5717446034647aa2e125c62f8d2108da12822ebc4910542544c0bc83ff18cd0bd61508faa847308e40de81b118b2313411a90728473545c23e806b052602043dd870904720bd42e08c512346313c01f807685eb0204149847d2a2e1bda11cd5170b6a1bda0acc29d058a093431e90ad08de0f5c245953f18be3fac3d887b71f261ef43f895430bae48e4629829310861bec323823906220d1c0ac8c591896488c17a5239853a09342458c5f1fd61ec47c9954304d248e2aa1d1a50462314c0f09541852608daa9fc5b52a7e314414e82c9058a0cdc8ae86390c0e0c3462b553f8b6a170463484931df154f62e091a518a154ee142828d2a263152a9ccf7d1f11545e07680f12a2d40d6209840918ce40d462d5537881a318aa9ac61518a554ce2c686150bd554c630a8c5eaa5f0514626552b81de03aca8bcc4d0b5e2f0aa83c5d9046153f60a394fcaa070b1462a47318e621ee4a7954f587ea3182a79c4dd07c152ce13282c4a12b0fb462d506980e605e406e829f2099404e076871e9e0717948c0422582f2089477ed4eb18b11ea60fa94ed00710896145829918aa31a408384871fed01e62dd8224807303fc14e82311e021a9c62485af189a549c633803900a2014ca718c5705d6316477e8c5b18ce31842d78c4d01e2019c07f8f0307fa3174237839100f21ec47cb87a92a220ec4629923b1a413c0e6308c67082a1794a7a4efd8b5e3134207952a9a6b11b41c984248b5f16bc62e8efd1a6a319c8348c6329e631842028c5720263c0ca71801f05e2312426c90950462518c14e904d18d142569fc8a4c8b5f16bca768efc8b5f34d46338efd00da03f42d78c6502f2123c06e82ab212a31a22d7d5031dfa16bca59550398d23bf4a758c590dbe31248348c6309ae294aa7dc65518c142567fb904d8cae31521efd0010ec61ee426c83de9dfb34d463380fd1dfa31a48268c550e423c0462780530caa545c76b504d9a6a4c1277ecc511a6a319c77e8c55209a3174813c3f9204d413669a8c6720d2318ca798c61080a316c1c885bb051203f478090130072313ca7181e3209941a669a8c67081e53ec6304efd854203f4a8282c89a6b0ffc62e950318d23bf469a846f254934d62058c5b2a0e3144a818c691a6a425483487b71efa404c9498c4e9dfb315c77e8c54aa5b3134a95c14718c5004e0dc806724961ecc3958fa70026088a925c00d001e492aa94c285053a31440f3921d84461cb490e5527835a06bca92cc4905f63162a91d4f918c154860a28c48a8db0474a36551f8caa319a7bfcf7f00ed54760a28bc2aa37317c6038c5caa330bb462b50578c2a415aa8bc3f918c154562da864caa2701b407f80dcaa23020414887b2a37b11bc236847108e6317462f8c6518d2022c6039247237a31527ffc289051e31547ff8c52a2d30e748b4550fa9de315a03cc3dd22c616d42dd8c6918a201e4a31550d8cbe319aa85cc4929e344946254efb819e03443264d35850a0a1c144828d18a6314469a8c6899c7196462a4387807e53da0fbc1f503da09e4630846f00d609346338efb189a03c4671833705021b5c0d481f7046b0dac62b41f783ea314c04081f703c200c462c8327070e53c414881690e3a08d46254ce383ea07b467182788b5f07b462785af00f154266298c4f18aa09e412789fc8b5f07e40fa8c53040203fc62a8279049e0ffc1f98c670b5e538c4fe48dd88f623746325507aa0631a415585d30462007c78155038c7a4a9463480fd08160f5ca808c550e423c0c627801b2a06036c7e1950586fa315aa81cff71dad540632c8c68a9ff19646305095a9fe540484a8c48aa03136426e8c6318ca10242b491270a7953fe2498c6509aa53f62098c62a9f73beca7cc65f18a953de07680769df7315ca7a82a101fa3beaa7ac65518d153ce2fa83d7092e139420a80531e0553c60dc94ef85e23122a76c2f118ad53ae1758c56a9d30e5c1c98c5d07e6316aa73c0690e4a08743e180150851536e20893058cae319a952c41118c14a5607982971741237623a846f18be318404588dca1a331842da8289213205e403a82b10e3611bc239847118ba31a46328073237a31340848f0918b205148688c48a133000c0079098a1a30f9c0bc85db0b6a01cc8688f850e1201dc01c8fdd023e51d28dec5d118ce123c2a1856b204f197c6304de382f2195432b8c6118aa0a7c4144dcd8b820e4423e83e28ef7409c1ad81af0ef5173e2e791bc9a9b0cec04e81a89a7f156c2a78dc699c3154c6e64bff9bc62ffc0a48d3e98df05240a7815119c131ae6358253049e31ba635cc6b04a23532690d2951a42111463052958892)))) (q (q (q (ReplayFast.packedGroup 6 0xa6c629872d10b9179e0098c5918ae0dac7e141c582be315405d8c4903761cc462e84dd018e042c15081c507c61caa213d03518c5057ea9580bb189206ec3988c5d09ba031c0ad85c118d2057c1f1c081010654c4629415f8176312406381bb0e62317426e810b0e55056e8638be707c50496015880f18aa057c012952b0bce037405d873118ba3124092846f11ba109a092c07f024a314405d8c490366203c62a952b02b616d4063884c901f3f8c63480bb1892009401582a1038a203c2f3cfe318d202ec62481b300fe1cc462e8067018e11ac24684930e4a317c63287b9072e13741ed415b98aa057c3988c5d01763124012802b20ae31540ad8c592a563f8c63480bb189206cc03f873118ba031c085872b09ba17568338c6482b7057ca958fe318d2049462880bb189206cc03f873118ba019c06380250056175438e884102b61ef426e8c5318ca179c06e861518be0e5c21484f7202917563988c5d01763124012802b20ad109e8bc829882bf54ac7f18c69024a314405d8c4903661cc462e80c70216036c15682a718b2314c18985d502b6057c23d84f7084d3f8e7f18c552a5640c27f1cfe301b61cc462e812518a2170405d8c490366042c14d829f18a631640f395290626487426c822920623194631875b2a2e1cdc63092a902bd40c63988c5d08fa02ec62481b3018e01fc03387250f721c8c7be812518a217043c84fe38e62317423e812518a2170405d8c49036601fc03380c70bba20ee39187251efa1ee43c8c223002a0f722eec73118ba02ec624810b004a00ac06f951701ba3184242848118ca20ec62f412580621774092952b257a3152092c155024a1e4415182a9053a314c62c815b18a91e462ee8f82824b1cc462e80bb004a00ac235847d08f631a463282ab01ba0b5c09284c1202917762ee8c670b9a00cc00e8025005600c4a39415b8e62317405d8c4900fe06cc08580c70e56136463184dd18ca019c39187910e3a1cdc0ad8313206205cc85983591fc631322eec1550e62317405d8c49004a00ac2fa903b0556177482bc46b08de0afc06e45dd81761cc40aa85f520760aac0e285dd189206cc03f8c5d00ce031c0858033003a009401580c91e2a217463284932862151281dd49d0b6617a434381249fff120c630473181763124063810b0e6211ac2478489090612446328c5f18c231a40dd80832a2e1cac26b8c6307f6547a78ccd5b00ed3c0e85b8d5b800e0882398c0bb189200946ad8bc322f605141fa83fb189a318463391bd0e6253e26adc5af07fa54b2398c0bb1892019c06380331ab60a7414f829b18a2316462981b901021cc43d9951718c20fd41fc917b17851cb63968f889ab702ec62480250056203e06e951302060a62398cfa720763e222eac7391f4e079c11040bb8176175463482ab18a21cc439fc2a72002314a398c0bb0baa31a41558c510236312c1568c59054e314c18981e7018e1cfa2eac0bb0baa315414d829d18a63144398875b101e16d47c4480f8e621d6c05d85d518aa0a74628829b18a6079c407923118b9203e05d80db00660faa398c11b189602ec2ea8c55053e316414d8c5306260a7462881e7018e1cc22eac5d529da31422eac5d508e611f46308c5d0fe30fdc98245d5aa5617545e1871b8cae19649528c668bab175408d8c4b00fe031c05d80db00661c6c62e85c110991c6e1f585b50e35175605d80db019e046c625811f023a031c0198025005602dc0db81ab036a31946268c591e1216bc1548c69178631442ea8ba118b917568348c670baa0faa3f7cc5f0b6a301a05dc0bb2a3231622f3c46b0922124c2468c5d18ca356c62f40bba9da3144034811b189601fc06381b5017607142f3846b0922124c246872518ba319462f87c31ab5179e05d81c50236312c0da94ed18a201fc08f811d018e179c2da85e118ba1fbc62990570c2a319462f847b09fe539a3f7c0c703ce0c4c7c4873f8eb61cc67c9823a8bcf193405d41c5804a00ac06f951701ba121c63040bb8236312c0da94ed18a2031c0858025005631a42f380df2a2e03746308483090a317463285c10dbe02ec40789688177545c630848518ca120462f84ff01761cec3f7815d0a7205cc2a381c51e3231322f3cc690bce046c625807f018e06d4a768c5100d21cc439287c30e461fc439f8c651e0617042dc8c5d18ce301c1fb8c5f07e2318427f92bb18b53c0e36f80c712d11cfe398803320ca3174a768c510b82046c625807f018e06d4426473188fa11e4a8d45e78d4e047c08e858d0d19177e2ef85e70d190afe630917902020a66a8e8c4c818f0a646348f0318ba0afc063810b05ae3ffc2da86490e7e047c2608c490a8a3194398885c9fff0afc1428f83806208c214cc2991f063162781c2bf1dfa0afc01982991e0631a27c1d4eb057d3ce641d8c489a8708c439fc5dd2931109e2a28c64857f31441478c53052a316415f83231a860a5c634842718ca415c2608544884f31441478c53052e31a430a8c5f052a316415f832318960c441448c5500560a146a195131786009495f8c4d1ffe3184063810b09fe487c39f87c30852109c1cb918318ba0fbc0a88c62857f31441448c5500560a146a1829518b2009406e828f18a600c479c82bf2205350e628828f18a60a2462a829518b20a5c63482852a923e0c1ab82d7189a) (ReplayFast.packedGroup 6 0x31840fb865f2a0511e63978c67069b03fc080952286930a4c63485d718aa1cbc8138c6685271cbc63382930b6e31741fc94fa85270d241a68c61080a0a4c23c8ed7189d11e61a68c610692317423e840518b60e441ee87b71efa0a4c628810129b631541c58f8918a50e2e14d94b2852711e4458834918ba11f4397834d18c2101462d839107ba1ee4080806b0b5e31348d28c530526549c392952b18aa0a748d1823107164ee4162447986921cbc633863d02f201b400985ed08f201440f680370b1e1a9c2f444798c7a1cbc1a485ed18ce0d34630840527f20e2c3d4904c87171cbc633834d18c21014a718c4f0692317423e8c5b07220f743d88f930202314ca8481e5053a0b14126954086930d242418c61069b1cbca8f43498e5e319c0bc834918a21c6c62a80ff1fed0d263978c67209a0d24632834d18b21b7c3978c6702f254ec03680ff1ff6314c7c487630f2e25a21a6c72f18ce05e432b8c55053e544a1a4c72f18ce16bc6268349035e378c62c43498e5e319c826872f18ce05e4a9d806d01fe3feca898c53053e31647c4875f0f261d6c3de801306920e2c3ae847906990e2e1ac8f890eb63e4c0f383410b990d26009838b069211e662583111eda13dc2878c5f08f253a4214472f8b5e313409294fd18911cb624682a12a251cae23790328bbb3174628828900d6545c235865918d212342498c5f18ca020c1cb91cf18021c8c3dd87b30b763df43848f9718ce0f6c26a85dd18c51ca6634848d18be124c632808300d6545c23581ed03ea313c62982870bce1c8c3b491648bcf06ec0de95248a7b14f42488c692a3e1596aa395068a7b109c90444559fee109e0818c4d18ae0bc4a9043e385121c347d38f0287c3125c144952b00ca16d484c87bb21a211cc63385d118d10d2e2c385b0838b319c0e2953685eb137469041c598ce10445e181c52471089e15585d3241107162068c630b5e2f0c00984e51fba45ea0afcc5906b20d2a0add505189904ee5e180c7024b004c7ee40c781d23134a958c552a2e318462b837d1f4245ea05dc39708f21f041ee85c118a216d403587a50eca020c00980bb18a6210c27b80c718aa0a7411881e104760c441898f6d1895031e009952b0f7606e469040bb872e11e43e0907307b900e608382f4802700cc3988c5d024a312c009846b08f611d42378c6518be3184287843b09524b1a009c01302b63132009c73118ba00e4628802b004a04ec634815f18ca491c62a85af178624042da80bb1892031c0338227002607141f190530372419c62c415b802604ec63483e302be31940e2803918a21cc462e80bb1892019c06381ad028a1ecc5e181471f2e109a09dc0bb1892007409d8c5502b631340a28f271785056e009815f18ca04ec62a82270176312401c8c51038a031c3988c5d0b82179a09dc73118ba00e462885c102be319400981c5044e02ec62480c7004a00ac0ad81ad189a16bc78b8bc3252a3182009c227007231443988c5d0176312406383e1027614f463485c10026316414f82a518aa314c32c8f8918c21d8c3dc91931b9a317c22a8c5a8277089c01c8c510e62317405d8c49021602dca958c5505420a6c09d8c6918a61cbc2e095388a7b089c05d8c49018e042c15682a718b2314c0dc900887c3089c0af8c65024a312c05d8c49018e042c2878c5f01060f8429e8c69055a31640dc872a8a7b0494625815f18ca143c62f84f7044e00e4628873118ba17048cc43e1844e057c63280bb1892042c05b813b0e521ef41f04227807231440af8c650e62317405d8c4909b2318c11395172a5607146308c5501b61594150829b0a7a31a462985c11f1249ec1f042278e62317405d8c4909b2318c01c8c5102be3194012802b044e06b40dc8c4d18b216bc2b4880f178631a43968f1718c24a5462a918b06e248b2396c0db1ef517367e3824d0585089e0af8c65044e173463483e30926545439645dd9e321772396c0bb1892031c03387b31f4e3e5c01c8c510e621e4462e45dd88262f0a2e6c227007231443988c5d0176312403380c70b8220ec0af8c65024a312c012802b0106317c245850f1bd9089e0af8c65024a312c06d82270106317c2878544844f00e462880bb1892019c06387b31f4e089c39f8c68844f1cc462e80c70b82089a01cc15f18ca00e41518c530102031c14e8c552a5602ec6248067055231640dc87250f860f8406d854487c30494625873118ba13dc287884318bd00e601c873118ba02ec624810b1f0616d41f087b51e2a484477e40398bba057c632812518961cc462e80bb1892031c01884d918c604e42e68c6900722f0c0a28c4d0ad24b1c62f872d0df517360928c4b024604840188d42807304946258123017600cc00e8025005600c411894750b9a00e4671480f89263dea2eec15f18ca02ec62480250056318478b8485189a0374080951c838b009401580df2a2e03742428c6082bf057c62881c5055202ec62481bb0e62317426e81251896048c09080c70216177439580810106314c62f861705fa1a322eec0310bb907160af8c5100620714a958c55053a17762ee872d8b6a08c20e2cc590e62317408580bb189206ec26e80c70e560f8c63486df1289057e0af8c550e6231740e28c690b821cb405d8c4903761374063810b0bba492c395472d8e62317405d8c490216)) (q (ReplayFast.packedGroup 6 0x3e1438490b922f6100462d40c787ae01e405d8c51051207dc5e1952b252a17742378c69192616d40638c5301120a9c06e806f189204ec42d815980ca1ecc38f8fa71ab504ee0dc815918b1031e05d8c5103ee2f0c03c828908de54ac64985b5252a31a4009813b18b2031c690815983761752063c0bb18a2079c040846f03ee2f0c03c82892a560194063413b817631440f3808108de07dc5e18079051254ac03294f1018f1ecc7d38220817701e406382ab18d253fc06380790546314c04082a918b20aac63482852a5607dc5e1865718ce0fdc2018c5d18b611f402080770e3e1c240de81b5035e02ec6328c4b189a317c2b592c6818f01c40638c611f1a317c0ac813b18b905660638c6100e2120c06e817907ee319a09dc0c718c201c409d8c65090a03740bc81c48277031c6308071038a01e40fb8bc302f203742438c690b6e0a348e78846818f01e415880c729f2319a063c079018e174ca8040c7818e317403c82b119c608c43949208818f17642b2407983ee2f0c62a807918ce04ec0ac8c61018e314414e85d90a79031e0ac8c612a2e315409d8073018e315c0af8ffb02b611ac24784890922313c6328c5f18d2078c0419233052e3df4113821c82bf315c0ac8c612a2e315409d8073018e01e463381f7178601946298081051e3e247d38f7d044a057c06e846b091e1c8c6328227aa16486c624415f8116057c459422598a60204a8b81f717860194150829f18d23164a9e954282bf172c2e8862082b70e2c62a415982b6315209dc079038a056462e80c718c2057c62f822718a602247fd8ff718a208d40378c4903ee2f0c09d86fb052a089209dc1ad037204ea113cc5d018e07dc5e18c6102be317c7f587b71efa089c7c48c50844f08cc0af815900f2319c85682270c41057e62e8c6108de07dc5e1951702b201940458ff718a2057c11a8c530592402c14f8c6918b254f4a888fa7045108d691f8ffa82bf05640458ff718a23174063815f18d254d423781f71786545c0328c5706d63164a9e95111f4e3e220afc29702bd089611a8c5882bf07dc5e19517174105660638c5d03ee2f0c0ad8c6102b241ec805848d18be3fac3dc870f29ee00fc627827102bd05662358c5d03ee2f0c063815b18c2545c378900701b631a49188c5102b2317c2458c650472314c91482c902bf422462b415988d6317406381f71786056c6309517200e1bc4634923118a201e4633842102b212520adc079038904ee1498c58818f031c628813b201631a42e08c5d00f2319c09d900b18d20fdc1fd83f118b6318c2da8c0718c20e4c2a3855b03be313209dc0c718a204ec83d8c690b82317403c8c6703ee2f0c1fd8c6302a2056a09dc0c718a216d403c8c67057a0714630813b18ba01cc0af8c5301020a3c1128c65091e218c06e422587e2316c1fd8c6303ee2f0c8e7864682bf01e463383f100e607dc00982651ff601841f295471e2504ee03c80c718a207146309517049a319c0fb8bc300261704237953f18d2319409d8c530c2a099462f8c4f007e01dc38487c105ea21f209dcc652a2e07dc5e1806501020a3c0f3823518b206f43b340e98c7a439a063c5b500f2319c14e91a3234a031c6309091058a0cdc14086392a8a10347aa40c78b6a01e463391a518a6031c634829d241203a462e81f7178608e4a9f8c64818f0a7483d82c9066e18d48ae407983ee2f0c0bc80790b6a031c6288455234611e4627803f01d231742db8c6900ee1234249870918be31943e0887d18ae1374a7740e9853a07dc5e1853d1ffd031e03c81790b7216ec6348c5d054209f203cc079115e315c03c80c701ae3f6a063c5f5297501e603c8c6903ee2f0c063813b18a1031e17c807918d205e42fa8ff708d60d2462e85b3069a31842408485044a317c63281f717860e5c8b187b50f26020c14e85e70dee03a40638c4d05f6057c7e1434d83ee2f0c0bc80132a2e0d3462781ed0d4e45a462d872b0082163e3dc870f29ed0d2614e817906910be60bc81f717860be46288455053a468c6278479069a3174414853d18c111e60fb8bc329da031a1efcf6b04610d360fb8bc3007e11ac85d807718be1c2424587c118ca53cca8742f980f231a40fb8bc302770a5c17c8ffb18a604ec7c48f850e120d3462e847d19250d360fb8bc300ee01040928c5b07de45ea17cc29702f207dc5e180db08d60be46498c5d069320a4a7d42f983ee04ea03cc17903ee2f0c01c82a118c20374a8b846b0922123462e8c5f1fd61edc7be82f9217600fc62791a300f2314217cc179007231840fb8bc3091a317c2488c5d1fd61ee438787b71efa124c632846b2a2e01e462885e329ee07dc5e18013000a010401f8c5b189e07b48b482f91e7101e60fb807917850a4e1b88c4c83ef07dc2da84790526163c62a429388f207dc2da834918ba0a4c634872f18ce05e40368013069a3184243840501ba316c15582a707be31421a6c72f2a1907de3978c67069a0d2462e872f18ce07dc62885bb052631a40bc806d0026163c62a865f18c2121c20280dd18b60a9c1efcc53081e318c1ef8d208b1f0d2462e829318d21cbc63381790b5e3134036803905421cb463080dd18be545c2378493072e31941ee85531f2e1f4c250918300a7014c78041f7869231741498c690e5e319c0bc806d0556518c23c80dd090e) (ReplayFast.packedGroup 6 0xce480782be8d57478c35549618a3e055ca074941a2fe1ab2476c1272849237634792fc8df3194c1ae41398c7643a209bc139026e1be2459c6290df9086e25c937d0435218e0f985a5217d217690383ad26ba20b4a60882a909b0cd40b290dc908f160492289410b89210e30f861910830a9c3264817902e198241dc19b06f2076a3b3c0810ecd1d763ae8c6b18d920a608181de8fff09240ff42e3859e0b8a3f8d1c922310aa6182830705520f7a3f7cdc91aaa051460a47c3a6221ffa3dac52921e51e5e3478fba869718c41a543af808e0ebc69380928f231a4c3f586d5100a1e1c3c847938c5a081c400877f0f234f4c2ce45cf8afe19c48eb861a8a9b0d0496a9105109620dc2a687a328f114360ac85ea871b139c94642e786821b92156c50d0f220ab43c987970672124c1a792230a861bac83386a721561a34173838d020e3542286c4930a86419c3cb86eb055a1e4c19c80cd299218d44b082ad0f261ed424985450a1a0b9c2e747b5a0ce01cc03882ad09261ea6353900c8f2f0ab43c9849306ae05942a24793834a372c9364791855a124c7849173010e372c83f4765897210cc8a584ce8ebb02346358d4b04aa357239fc0cf03ad02c607b80b08e631bac86c472f890210ea396c47722ed1ca6a7b846f24c51c9e0d2805503451c6e02d8057034d077606581dc8cef1bf433b859a8def090ca68802926a51bc631a914c8cc737c42228c908c8f04540b545e781ee015405645e38c3e0a042469226858f18d416345dd96ce2e4a2ecc63324e1175e01a824b054e4b122eac5fd1071173631a824306660a022e5c49d0cc116ce3498ef28b5f0f4426745658cee3b9229ec1c1207d11e629286d488ab0cec0d144278a4a448a1f1d41b0cc50f869488326872700cc010813287172aac24e8a96849f14ac8cf40c5818a330464d824f19690dae2548468869b2d942988b7e86930b4c8b642fb98520bec672814f17c10bee0a48143179d0be6a31861a85eb360462381411a550afe3758339222d0af63528299a24a0c1214bcbdf17fd0a4e31c85b084fb1a0c7b7426596fa094e31894b4847318f439e42358c6209248f89080845318d49a0827b0c7a47ba113d10f27da50fa112c63d0842439a10ec6350486187a0fbc433210d03ee07d80aa838b02941e8846682bf18eca2e415b96ce1b820acc6890d020c0a09dc471037a1eea092c2ad01b9042608a88ec818f0ce41c440c5818a39441298e1a818b09541288e10817703c484740798c9a123430f401381f2099c8c4400d8c6642d2003c125189207dc5e1952f00f2040c62a80070516316414494eb18a1001e0928c4900f207dc5e1821d000e056424b8079019a07dc8de8108800f001c62894eb0019001e0038c4f03c6424c0038c4f03ee2f0c01f8224800f04946248079019a07dc5e18013028a31348bc80bb0e12057c62d80070ec63e9c3dc80c50102020c629935918bd03160fb8bc300f204946248145189a45e40af8c5b22f6037c03287b302b60fbc62e905129ed001e03c8125189207dc5e18145189a45e405d8709044207dc5e1800729ed02ee00681f7178604946248c57028a31341b6807901be01947c280bb0f7606cc8008c4b18a60c8c13b40bb801e0882006c1251892316403c81f7178602ec62880c7038a316c09d808318be01e403f8c4b001a000c0928c4903ee2f0c24b80c5021245ec11387090e4e0fbc62e885d18ca15a4963422783ee2f0c112c07901be01da0e2c125189201e40fb8bc3038a315410ec1032a5d0716063808118a60494624807903ee2f0c09d821d0f8254340fa8079019e4694a8381c4843b07dc5e187092171031e0928c49037201e406f81f7178601943dd870902b2031c0af8c5a838b31742da872a82b3049462482bf00f104ee8bc952e818f049462481b903ee2f0c03c80df019a032c0098c5705d20bcc0638c4f007e1c7a063c1ed22d1031603c81f7084e2f0a05dc125189231640dc807901be07dc5e18145189a040c62a81590006003c84990b680f302ec09d8c61018e31740398079024a31240dc81b3037631646258c65010e3c24a8040bb818a031c62e80790176314414481f7178654ac0e28c5b00821c7c84c80830fdd071610e8c53011203140638c5d00e601e405d8c51051207dc5e1952b00ca07143d9808318be122406e82a718d208942da9098844b031c62e80bb18a20fc445885b918cd087606280790176314414481f7178654ac03280810f6607160fb8bc300f202ec1f18c5082bf0104a7b413b818a031c62e807300f202ec628828903ee2f0ca958065090604ec0e2817901ba0a9c629808102be1ecc38690b92129057e09d80c718ba01cc24181c502f20374156953c827731a40638c5d0fe201e2062c1f7178604948bd80c718ba0fbc62d94f503ee2f0c02080c5018e317403c80bb18a211b4a7b8c5f0e120f8460340c78026031c062813a82b7004c09c8d20818f02ec62880c718c2056c0fb8bc300f20a24a958c9282773f7409d415b8b76071209dc0c718c201e405d8c51051207dc5e1952b189204ec2da815b18d2121c649847b18ca0a642b5854282b707dc5e1807901763144144952b174104ee03c80bb18a20a24a95813b18d2170423e88b1109904ee0638c6100f202ec628828903ee2f0c0e285bb108e317c30a8c531f12))) (q (q (ReplayFast.packedGroup 6 0x1bc03682970afa0b141bb9089092e44e431188ab0bfa4b74275889c8093018c02488b5127e01cc036841b075a04b4254889b079222ac9ad88af21b252ea031c049081a018c2fa812d116a009c19c86eb03a6324c1c48529067e4a1445d40638092009400c813308061342024c88900e601b4024893f0839012645a8883004e018c3d486390d32378c416877f21fe223c6998f1b009143fe7d78ed98402216e1e4834a80c722d444188ab0bea216c126807100de189430386a71a66223c86c934f0d1222ec03880730be618f4013835900c63ecc76c93c7247a20cc1a283470e0624cc33050d98d4e01cc038833f1176163476c4883910624fc86c50f18bfa3aba86cc07300da105c20e85f51d5e0f244554ef18c562f7a6f1c07300da1ab435785f526d937562948c929acb10fc2804d33804e01c403782d3069e0c2a641c6350c35315e19b913491d71b343cb48bf97fa34f40a48dd4914b3cd4278929a912b0cd494048178222205a430c4f70875205e27b815c87b3020c03f8d32804f04b445f802709ea22d2013c3d9004e22bc45f860311691ea630088ae87b30f6406b807300e217b406c87a887b322bc013cd651156009c1ec881701ae16d406c864d019a1a9445d8f350c7e17dc0ef8e04902f035c06682c9004e2254039806f00da22ec5ee841d0d3a18fc2fb862506b6205a1ecc8bf1169009e45f88b50bea35944758895019a1aec455858118ae220c0138ef103ae218496781c1114a494c44e84e907b1315e31280d7019a0b2444a807300de01b49438c5717ba40143cd84971002105c1d692e0804f225406b80cd0592359447586bb00de01b40128019004e222410c92c1226e05a40eb8861015a04cc0958de31905359645f8d650c0a22d26b2c07300da479262bc89500de01b415b8bdd253d22fe45f88ea97bf1b34a56496b867602a431d828292cf13746b249238c561e5a481c569248123ae86c889500de01b449188eb12d624fc17d8bdf024e0684481807100de0c049b3833f073e259a491c06f00da248c14b893f89de04b2491c0cd00de077c27781bf00e20c046249449067e13247ad9367075a0f2462b90f109d624fca698922a1e343c444a50d980e201bc62494c526f25122868d2e122a21712863c51f235d42ee2c085f70b3542de124832ca1670174a0450ad85a6447a855c691264d36e625c8ece864b1a341928db8a133186430f82a71b71425631b83cf2531424e30283c909e645143604f6f8d0613cc7b7508f822e1314626507f8b123dd41e085b0a013110c40f49e5a7c6283a4e6c9d5139a14cc4f24e7b8caa197c73d47a7a7d6402456f43b18892011c1c8872b0f4e0ec2640c50f0691142e03e808319010f86285848b074d0d261a483e11ed936ae6f28cc702ee36aa83dc08100fa020c657507389de1342834cecd099d39ce26c84d71ce5415e26084bf006d414e31d836aa0a3195c732504d94020adc51b43c58c0a0f12824c5871b9a210a81fc6cd0a3a4d9281dc21d091a438281ac05704312c7e767868c85c72bb41718b1ea06714849c250318d961b3c592502783ce0a3c11b4c3b81a2150a611d0271846196461d50278caa195c60e4d3ba04e06ac0d98d3aa04f49d4696500f8c6a1654120861a9bff05246ff500d8666090c7d243e187c20cba3e6c0890f993e3e03f8f8ea0170c84685500995de14cc56b4fffa6e22e3a7fccf3327f644527f1c331064d3ab6a138a16920f3ab44838e42915b22b40034ebd9d7a195c73a4b99973217dc5cb4fdba8d2527a7e3c081050e1eca656c08100fa32b27dfc2430e793ef697a852322250e7e1cf93029f77119488084609f0718ac4fa4817892e205a7afc43300193d4e25e81329e8f4924343948e9e730cec4c14f2b848216540ff4f198d9a1b3c55a4f178d2218948d74f039e8e442a77ed48121213bce7af87989dcb12743344ed78d1e49f21e2c3c518cd39461a08df89c37123421d4bc9828e2f22708c08504f137e61af8fbd1f6537c6313862516b537be01581329bdb08cc9a041f383e608626f1c1c118de2f2a6edc6250c4e2c226e6c64b2169363e1a086cb107a21247d1867529092c1e58385231351361e0e394789a0b3414a638d469b0336046e986571bf1360632f86551bb5357634482a89a5f18945204bef9b0e34bc0a28bee9ab7185c3464291852a0a447174d4b82ea51e26a2c1552239350e25a853309bd34ae5b38b8a9a4f18a4a0148478bee211a690c69f26d13396312912c91b3122446c4ce386724c6223ac47524d5330621f8d3499271bac9da4c91810a3fe2635c5911bdd246e01d904891d3120448d402f89aa23a2011c02f0045315e3548c568bcf06642f34c69831e191a633c6312101319603e8d4498c701b49d6454189161502630c3352611317e31491b098bb1a8c98a4c5b8c5a4bda62cc62d264930160a18c048047006c0114c578d2e4b6a62ac52121fd314e16a93a28ee7186430f84910ee5314619893e0989f1a3c3498ae4989b016c7a94c4b826601748a0437384a23efa1b3c36706e61b72624c6831b1d311e27886e70ae930a6098812f24b130062768f2b1ec92ffe15884970cd12f9e31f91ba97c318fc40b4bcf883e410420e4bc389e63d722e5c6270b952e8611681fe96cb0adc555c69f06823f149218f4a92d313c426542bf8dd6) (ReplayFast.packedGroup 6 0x1bb49105281980e105a93fc647065949f64b58063116949ee1d2948f24eb04c409790f897cb0e94a478131025e33bc87c415fa4de2f940af4bff97fe25aa92cd25913810a7e14e829ea0d71a4ca614d438d3e350a1b9c0e106e5159633785649e5f139c79740f181e241aa906c0f124193cfe3758f3e8093164402450bb8c4a42ea455c33311554236082908c8a1701fc2855271897650d2936c693298104de03381368bc71a4c990430d8bc6186a15ec30d057919de3488676a2d701948b543618a460d82840c62526351b4631b9080846b022411a45658da2159205dc1b101751dee077877aa4d718d4a66506b88de41aa906c1b12419209e3678826a4cf18c4a35510fa7ba443a932d29f14e5498e28f8ac880c302940304ebd8a36148c4eb4e7b9cf63af2929cf09064d2d6e5ad852513d12586504851d14191eb636b86d904f50ece25a853312c1005e00b87ad0765492e925925312ed496628d89c2a4a714744bd524b8a4a147c51e524992fe14945205247878611a2921c5ed25de17ac1f6943ca4830f2c02d84d09fff04cc01b83b920d12db69a58ffe869b0d342968b6ca06740cc51f852312ed26064c085251485278629289e086eb0cec0b08c61034e3c740d1809d0ae60dd49168edaa43b487413d51cfa39e3d5a2bdd0150af548fe34b86e288b73cfc22d9496957f2afc2908abaa4730f048535227a34a489a919c05700b606a232dc5230cb51c1e29087071a413bb63758eeca4633dc42be84af1f1548a6a6b909505531a043448687027a0aa2913c231053a09ea911c0cf01b612c2096c12d243f17d482ac3c918cd0d961b2905485f3469417c521da6be09fa908c3d521f148262958b90885710ac2a151f1853a3f428f7c341269947961dc90a6a3c718ac43f51d7a3ae29aa7ffcfff16f9475e2fc8a6e83fb07f430e51cf8972452a8e4c531149946f69c88a0ca32b12e434650fb95a61484577508f973e444a844c3cb083e013c268503586aa03727fdccf71ff53b563438c29099534ce13d903504fd33de8ca84ca98971a5c28d852d1e5904b62fe812c982334cc84780dc82df04540b74bcd8a663d82286c6cf26e50afe1e590fa825b3044526812d0d5225fc53584eb057e295c28f853322ae2f3467b42bf9daa1a9c15f429f8d4e0a7a15fc4ef1eae312c2c68116853f0a7c150850c825b1aa40968fd6845f189c5ef412d94d629343538ed50bea04b437581d309d613bc15f8c930afa14a4257884b255e0cfc31e80c70b1a42242f58635045e0b12096ca33149a13ac8de8a2305a61a9c354830f025a0cfc14c886ca37b0d040964ed59daa297a8d8d1250615467e1169494a33312e426783cb0772464e2c691129dab304452684ed14d60e3441a87fb1daa14c48c18a570a0a18f47af8a408cb714c4347865a9dab146c34b852d255e19547964cf58c4e33d2096d105106e1e8c0968ed4a3171b3428d92cc921f0a2c09d465b921e196c3fe4f738d963dca8c4c113060d196e32d864f279d460e29884e7255d45fe3fd8f64a2f70ccca5b464b83a61bac34b864b0afa0cfc24b80c70562307a8bcc2430655220e44190f4a2ef10e430c51738a5a499222ac15508a9031e37581d3018d375611985ce857f074c8e282bf1925192e6ea92848c93192432580dca2d309fc7869034a2bb4cc418551518d2246e242ec5810d321a3c42e47338e66141a8a6c3ad024e4f2a8a2cb9f099544ee89d8c4aa25b009418045c98ba6172493b4dc581a2075a69ccf57099612f489144db89b644b46e281491a7144b626d8bfaa2473db40d3511d8a563d325ffcbff24dd3cbe28d8f2e916b0cec45a501ba03609ea88bc1c324c1423e0ea857c803300648475069803241a23e6c0190f99415e00c9056989b00646264c51803231427edc0191fb51dce00c87729853006461442bf80320afa11ac01904693e3600c8f8c923f006448f4039803200e2092c0190249444e00c9474a1f3006487c503d803240f24a1c0191285443e00c93f2a1db0064a574f6380323d8a86cc019248d318600c8c60a18b0064a3b4be580322f921a8c01906a1429e00c9460a0cf0064a34502b80324cea80bc01927b13fee00c9016974700645d14ff780324b42784c0191ff53bae00c918a9db700648b94ecd803243126f1c01921d935ce00c8f0881bb006406e4d3380323b6a01bc019006d2e7e00c8ecc927f08e4870493b838204ac9334903a14e145a45dc58d294922d631d80a9050122be31290da9157090c9c6821c913b185c196489b87aa483c267488f80aa133a444c8890646258a444c633086607dc30e858d20cd106e88a8b9f0d0e106a441c9031ead1ea640c8d26883710cc0fb8d730a2d0dde00c9057127600da1aec2390d1909f616d813284730064815412d8cae0d7206cc63521d1035e94f94151a4d0336119823880e7183436e40718d9a3baa037c18f03ad01b6191816c80c7040c97c4049845a50e2013c1071fed0096a368fdc803324fc031812d0092009c00c802500da04cc0e98ceb0806450493f8c9280db04b449f84d11eae012403180d9080615146234063809224fc01386e90d821a8c341812d004a0064265813303a6324c6758529092e09f445788bb19ca22aa024c12d0092009c038806f00c60df41b8830080c713bc01386eb116a012415880d7019a)) (q (ReplayFast.packedGroup 6 0x271431a8eef12a23c447d9882d0efe20bc3478a3f14421e6442e822f024e29848cc8a549613192c4e286351dde25445aa8f111f6620ac769882d0efe1a5c36583cd10b6376c5848b510f32049c6718797169a2d0ca06919916ad338e42d86d309da338a6edc6970d96376c29094149bb73c4442d8a5e99c72d0c34b8531230619447964b55938a192c583c635258217346718085014645541a8903b0d1208e40b0911e938b0f3442d8f11160e4c4434b8b5511ba4f3c27686271bb652a44e24bfda4d64fec5fe801d0042449c98b868902d6447a583cf110c962c1c988c62526214c5e10e903b08754c4681988dc960f1a5c365885b16aa1e5c42d93cf27f62ff4893934b250a2c1c91e43cd879a285a8abd3170f2d2bc63038418879b216c354915714123c441e68af0a2ab22ac8bd848d21d90f3631583cd141d3c46a22864a960f0cfc31e917a95e3216c8aa864b10b63ecc41688330f8e1c0c566944515d20cdc31a86271dca12742e582b1278a18f41418af1216a02342108c548c974c443258b07025a3abc5014b078c96285a43fc5651e221e5a325d311025a192c8e989f510b621fc09691d3160e27ea43fc12d10fe2a54a1e487fa3a627d48e9862b126e25ba325d31113de192c316812d1f6620b4365868f10fd29ce0968fb326e620b2325d31113de18b4096864b262227bc0968a091f6620b43658a72a6e71b2c9b9531190b64c44535543d825a192aa1cc58d23294c46096885b28724c4442d8a950c9713bc325543990b604b434b86cb152a49243cb487f90fe283a988ca5f14822c1e2908b0694e74c444b84987930e1494539486d867e21b2a1ad1c30972444a8d8c2d323620ca291ad235244d1216242857c9363268ca4589b0954f1b3455354319f060c2aa16c025060949d606d8356a4ab1a1c93a84ce9abb1a1c6ae42938526101c92a5123803a04c48914ba185aa2e82a14d45327dd50961158ec4a6bb101c9ae541b91ba285a43fc87f14110f3629088dc87770f341dd8c6086eb405c8538037098e0dd2a0ac6270f2d502612490c4a4734c2c91c54078806101c2ba444d90661c0c41687c7089950163138ee4a7fb1b3c51449038866176410e88430926240a186c33304860c329fdd26b00b217329fcca4717be2972978c66f25e14fce21985d910863bec2438fba889b113411285caa46b4694115901aa2bb457491a4f83a34a501a4bac52512e92c1e34b86cb1f661e5c4168b0726e63e0a9f5c5f525bd4eee27493ba960f27f43178a40935b26b458346ab8d361aaa0bec0cb01a605f20ffc1ff0d194936815841c83ff07fc5cf4a9b95364932813d223212140068008f999f32409a9f0d3ad14a213a453153dd885a03729eccc07230218729e7c62716a128f651e942c9a5f189c69753cba796276c28e89c6a797149428f8b4ea77318a431289fc979f2f3c97953b58d0e186254dc4ed09d62a6a9d6c4ed09d6292a51ec51b0a4228f29d1c6cd0d9e2a029c8c5f518cd3af63148627152d277e75e89dea71b18a431389f4a70b3db4a054aa98c4a2aa293fc24324fd3f9ea1486fc979f51045e74d3d8d223f9a67cc3cb224d2ff693580550b99216642c8cf917fa050469e4d09915a342287ec57f21f94c269848328a2ef35ec044823922ee00da9b8c12d1f714d9e8e193669e2319c4788536d8926210a940d28108c12a0e312862915052aa63148aa8a6d318a43128a8aa6cb072c0e089e2967b2cf49b281cb13c52e2e36586cd17154d9e11c9194a6cb2cf44df531580ba01549a94bd7814e00da556c6290c4a2ab22c2c585262a2f5a9aec4030af94d660eb857c8c13165411c8609011235ea763c165097e10e428c45d78b26175c69546098472184c30480d31d8d2e4636593fc869b0d345c843a187420f9442151d7a99609ea75dc633210e3aec30c4b99a3ae2e629a9c4a9269f18cc2344b3d8386070459e533b8c4e18945ac49b789d226da993c6e70d894c962918b4a9e231a44788531980664c62990c5d30c353f2e1f58416970f3f2c5c3531b84963b1298cc43929a93c4e244862097c31a745f04ec78b2635ec789864c9a5710c4843448b89161872682c60f06592e26a02851496f30e0c6e54a958c52189c3128a94869b0d345c4852b16f12e461a68b9096cf3b1c2eecb670bba34ac2958b7a99db10c483145859a0a052c0a28cec855316141545315a98e2fa2988c52526e54c268928300a60b18cc2334e7b9cf60e1297ece3f02923552662d0130e3e038466252f9a5f216e42dd8e94a5f338e42db8e449d8b01e430d4ebb854e092a6fecd7b1df201e42c98f129af7186c30e808b047131066fe8c41028a35ea73dc0cf03b1121624285789cf339ec7628e790cb23aea97bc10509614bd615b89f49013202435652dba02a15da968c5210a3a14944ea52999bc61c9a931d2990a4a498a967d2cf0a4a14744c652cf9316147c54852bfa57e149428e89aaa57f2c1428f89a89387147c28e89c2a57b25f428f8a54a1af1a6c27390d69a97522c6a58798a257450409383ad22564a2a957cc0708c14a9695294b88cef1ab4416882f100219da8dbc089010a46da94ec12725394aa61d283cf294e4a961089068a537022404282809253470c49449df96fa147c4ef5299933614744ce4d459a3a351497a52958c724a463768eeea50f) (q (ReplayFast.packedGroup 6 0x4b445a64bad8d962eb457d8207156134fe69f8e269a8b12e45c4406187a201824e4c633222a10cc4e44d2b972614845b04d0591ce146c4704ccf85a60d3c8ad936302c24fbc8d286a70b1a50b2652c4331e6647f475d801f01f52d365a689c326492d6e21681fc824b35ec30f848d02492d5612089ae96a308fc9024b3f8146448a1e3c0a7078e414a553c34f25d92a7e0448e10928747944a14a939eb63d4c8a44a8fa72e2c724f5c3350c664c344f588aa950f1b649eb49eb8c660ef4218846093d31dfc3c588ec93c30294987436b87860daa4e7c2411169272e0b0832c93934db430c49bd886200da4dac63325210ebe07083ae936302a419d863324fa22d44b59159034a08f41209091022a0b24232921508d126be9fa83768bd717cc1fd85ea87cf18cc216848708c10e861f383a0935b04c4a1549a9973e0d724d1d15520192686962916f049200da4cdc63322de186412393dc932700d498e4991a8860d42476c79911da0c5a455c8ab18c1220e44181651d8e505c09890171a09263e201840d0991262610a83cc930f10cc8e74975994a1704667442b9eba13bc215493782561e62475c5cd0e86029c80b48ab8492443a43cc6330866373400686492056446a3dac23306351e769ca86910ffa469c78c82072745106e219821d11561a1c20d442b886618cc1e1842b21ed1c8e95e8523271d1c06380851b0a3e263a380caa10a462632325c4b90bb3176488a863d28bd127e29889ca89331b3452e445384860d82225c20304024eda11dc2012845080e42d84531482114c42d88eb16b61ed442d845311d64dfc0968525139e1a6c35688370f4620cc381882d0eda21e443d86270f3a0c443258991056e3b2c693929f0e02112c24f84990c8a06bc13190eb0e46080c3b4823a91d7216c229812d0c4e23744758af502562e82475c12d11ba27a23ffc2d90ffd1ed609683cd10b6114c4de8627126e2cfa3cec82b1da620b43c589a1139e26bca458bcd1ec205543da89d68cef20b441b877f0f161e8c6a5464b85a61d0a229c12d08a6192c3ce8eaf130e23ac5fe89751526148c3388ba1075a049c89386768f3b261c47583cd08a6192c0968abb13364e0456581c70f3a2ff4932479d8d1e1e6c3ce92f10ff9261e475885b130d23ae229864b0c4a04b44c488eb0d9e40cc54f48eb935a23ac4c5c671253a2e824c4cab327022b2c36792cd158d23ae95f8a9f0d9a2c12325c4530c96291a33bca8f0d3623aa325c12d0d2e114c312864b17fa28242778b548c970f3409684530c9626247d988370f4620b43c5877f0cee352c50d498995762bf409593368c9704b47d9882b1da620b44008697079a26d44cd897517fa18d44d489b10c964b824c3cbfd152925d64c5899a8e8743547ac92c08cef2acc0e08e5088a7114c169862b025a19dc292851d0e863abc4ba920705a62ff44c689930d4e50e24bac12d1d5e14742928521075a2ff44c692e9131d1d0e292862b025a269c9c092631f6612e441688012956481c2cd89a30afe1a9c8ca467788a604b41e68677025a18ac5fe8671075a2e8409391271d5e23745538a868cef18ac46e89a7158a19c41d691570d9a19bc57386ad09724504893882d106a473427281270e861fec6a28aee88a725d4096862b0cee261c22985250a3a262442e8d2b13d627245a889e09a5727744ec8b519e820d0411988390c7a4d024f5c62b13122174292812d238612e45a884ef225233dc0939337232627aa4d8cf41068237524c4c52512e5114e315812d11ba19c45d083ad024e449c58e845292eb261c33b862b025a25d44c4852524c6269c25c8fb3068220b44198837250a20e43c587030f4614a431e8fc50a2a19640aa93c5136237b418c49898c5604b4a0d49879312261a54fc671174245347dc4989825a18ac75789890d9e2a1c292896e950f3abc46e8a9f0f2d26264c48937150d261e33b862b025a25d450b862b0d2e23741a0932d130d25d64cb8937157119de1e68a190d9e04b44ba862b0ce23ee41d684e5140e4a8c5d0431584660c52338c68f0cee19c433791b891d73abc96788eb1521338e169919493173abc4c54acd8c4a2b3264dd0b12182105a5aacfb3105a20045aa912b1ead268e567852513452e8676b866f0cf24a2a5c7c207011e326a566c62715992d567d988dd105a4b3c3c992628fff16543ff4b5189724c625a6d2d124b11f2e31887ca968716445d049c38a36270a591c5931a552c267b79092938b0f3c914465b8d3e196a4a8c62727a9172635385c891131a4481f47338a3e1cca12cc6d304b1116e375845a86ef477c1bb441b9112106a3e5c0db20911f1e89d8f56879b04b41e645638c92158a325c3ad24d9114ea238796879b1f1c52387c712a20f34788864b138a0cdc312868f16121b3c5328521235a4bfc3e5870308a52c263e3864b138a2c1c51449c59e2225443e389c90c4a271451486cf14ca435c52949c597fa192a4a8c7c70c96216c7888b8f270637c44a88b230d9e435c5ba4951960e2ff23e3cb551e2227147d988330e0620b43e3877f0d2e1b2c1e6864b066e18d47778951161218945a1845314361e6442e87971486049c8cc8a3c88a718d477789511dca14842e5849d056218f4141900f011a028c62a8453173e10841d68619099e04bc11c4b43879a2d5458486250c96) (ReplayFast.packedGroup 6 0x161c31883890d064e5c1f44331a2b609240398013057a0cc431886dd05a6455c9cb9363079a33a40b5834f06620b4c423838126110e2619882d322ae0d3c79e8aa6857b004c9cb8215079a0af40398607025a0cc48ad824905a6455c12388a326c60d3c7f4838906020c2c95083810d020eec00e81151c0a16121ddc9c902d64d244d08f1113d50e26892936280270cc48ad824905a601cc8ab88a3272e0d3c15e88591e7a1a0c34080130dba1cc41c08389278614fc2ee8649108e0eec2d84847a466084a324cfd70c0e08546b58e2a871319247eb8607042a0e249f9853f0bba38049008e2a8c93216c1f4c89b04250e269c38ebd1fae181c10a934316e62eb43244013869e01cc198915b04920b4c8ab88591e7a1a0c9b1824711464e5c15e86d70c621834307863307d2004c42385130f2a3fd42a140138c0e3f5c4d685130a7603740ea83890026266a4d6c6472251266e10a898314d2280450a8b8f14890fa61a782bd27860fa4423c2150c0e3f5c5ca853f0bba2d9c7268e2b155e3ab42e0884690b30d3c19882d3261101ce9cb86a70b1a01cc42c8ce322b6092416988a326c60d3c198868d0246266c10a83cd1fd20a641c0816b0c662e7ca1580a5098a119a4cdd3970d4e0d3c19890e724ce174c8d8407399c61634353915b04920b4c45193630d1a01cc767857b82622e7a039d36305a61a9c03988590dae42d437582bd19c62e2c9cb834f0af64cc49cd830b0ba6499c9a18aad0c931ff43fb903e8af70b4c2c686a70d1a216436b90b522b6092445183310c92073c0d48099173d01ce9b18ce30b1a1a9c1698b1f069e4e5c671915b048e01cc1f4c0c703a60b14083857a80e70cc48ad807310b2338c2c686a722b6091c12482d311460cc4346853f173e0f2c09884d107d203740e7809903510fa61f4922b081a125242cd15b0662183c36e8ce30b1a1a9c9b182d30d1a048c0b5936305a61634353868d0246456c12488a3242e00dc37592c7048e4e5c4d682c50c2a338c19882bd13363e346678131004a0e0465f9233233a0f342ee88591bea30e40a28d7690b3216432c82f4935b338c2c686a705a6228c9b1834f066203443469217074e3b3c45581cf1359338e2c686a719c537b63138dec9a1b1b54686879699db161c1e983330836090c870821d19da443c80b945b223e3b3c8c9528f8c72161c014824306960c340fb93fa821b04341734f3d866217522fcc12b03863cf22eac2d31f0646c21a3c5f90c4a4cd431f86610baa0d1c9e35285867e3b2a93fc993262d49f609691d28f531e4c3d449fd93fa28ca69cc60324fa12ec25c86870d063cd491681db09e61b0426886d70db234e4a6c843b0c3e0f2ca04527d9ece032c0ef526d83360cf26a5c7a30f0e1e3c6a5526b8666090c83852658422083c01b52598d4a0c3a738cbd31ce148be51b8a27068229c2914c2892525485636b8468a42327940e589f2a4034b0c0e189e4a3cb3d5c26584d1097a4e125c3ca091d5e27d25bad349232524062e0890096db2e1c5b68b749813051c0a48c08a3c7139c9a84fe78c4a3f9a6f8cdf12489173e88f868904390c5633d83150b9d477e42b82e68f97418c3e59184a0ef081c83b51d78402209a8e7c693251d39de27791489ce7009414b40e581ca3f1a6b0d1a5284a0be2637c46d087e2112602c32122d92e1e5b68b8697b739dc5e9ce731ace13546b04bcb9df6077a5e4cbd318de2f24602814d17b52f266378bc9179546e620b8575091e0e8a138c271058546b64fb82b714593fbe06d8feea34f20a40d440d78c7e035a8ccd21708754656352932688ff11fc23e8e90a3130e4c0999067231144ae61f8cbe80c304c40304f11890e1932750c65f1d412f3e2778bce9c0b2e7c8348409099537de3418f109bb7130c26284169bb352f42654d819c7211ec7204839825a20e20f3c06903cd27f615b89fc972f36046fb8e050cb237625cad12b172d2dce5c68b95172e2dcc5568dda8c03162c8aa91cc851f180460383a12302439a0f3c1e7051e1d9a031c28100c60a0a2d5c3c924aa16aa8c1c4f31ea9455e8d2947d064d127e296849e8b1718e42c5820f0b614556343930b173d45361c9922ea2771b2c86b93c109ce19449004dd59e1a3752798c5291e614476366911ca2572e349aa8b5916e64cec5ca849d0a624f32252c4a925e612942a251238c623bb22a5d3c50a96491288dc6cd0a56254288ac53112a12ece3148a009763161c762477397662ec2244c4890ee543de9089254a12707b417c429985a60a6419450538b1a3b9c99050498d2628426fed4811bf940fe5318a7113064eec5284fbb8d22478a708c3c324de52c424b8e10903b51fc40e8fdd06093c4e34582d505ae33dc26589430265344e36593fc915b001c45682551a2517ce2c6864901ba3c4c2f949958256265215ec2d3069e0af49b14fb9872649c27cdc4e912a13dbe097835c9ea704c485984ce9e8310d41dc94189e5b515c9f74b89a24a2e221a3c345068e24ca252c63301a210b42528fba99f304c467c4f198d4a3c46343868b24ed1f0e3e190ba9dcb10c4a584ed796ee429c1e8813109a13b2e16990d497cf1b2c5f34ddb8d4218fc6ed4e2780ae03ea708c42127a137c67cd90ba9bdb1b2c31f87069bb714c45c84dd583f6475a6e6c33324fd2d9e29f8b66969b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2421e84431c760e6c6b683e909ee364c0bb81ab01920574085811101c73f746aa40c988de01ac2ad873b0e6a03243a682b5039900265b98e3d08de03f46e480f5193e001471f806701e21f4c3e88f970f7a1c4c0718d1101ca00241ed84d9171d039607a8c9f01fa37240718d1101be024c072817302ee13dc10bc6471b2501b607e8dc901ea327c5b98e3d0892011c07887d30f564972002c06700da38e46a68c9f042e08dc71b8b731c7a112400242378812085a002c0fd1b922dcc71e846f01be30ec80a854709ee12843e887370f7a1c4c072847501c6001471d8d110a1e333c09e8d931a76057210bc06701a2085c7bd8dc8842f06fc5c540e581be038c049847519c501b65b98e3d07f6390c0368c9f01f2197c718406d81a20fec72183ef1c6e2dcc71e844901ca38c408180ff182a085c32a8e451df238dc5b98e3d0892023403380df0bc201b471d846d0942151c61d42179b921f4438987f3154d01b69a783e080cf2dcc71e8e4100ce154c2a78dc91c7e040c718806d1c7203961fd8b731c7a197c721406d96e638f4720849d00da38ec06780d116e638f42a98dc91d9a327c0818e3101ca094441140e5819e03445b98e3d0aa637247668c9f01fa305440f872d0e2901b65b98e3d0aa6372406780d11d9a327c07e8c1508e20e5c5b98e3d0886109439687be80cf39040338e3900da327c2118dc901fa03944ad8e3a81cb03f460a81031c62085c5b98e3d08e2037c07284a10fa21c4c5d6881e81cb040c71880fd182a01f40358b731c7a11c406f84490c2a38dc717828701ca3e4c3b4871d243606dc5ae40e584a20a1c035823722ca0784703891f0e5a03940db81bb1b26046c6aa472d8e1a246a211c07d00d62dcc71e847101be108c05d87cf0df6128460a844901fe38dc718865f0816390a211c21716e638f423886fb182a03fc718828b050e38d47178b670fa61f447cb87bd0c2a38ec1cb844310fa1cb421184dd1b2613dc6aa832302e12d9e5b98e3d01be12842218b558c2a38ea37dc075037e2d9a10bce45042e38c407f8103171514de27b9224842f2dcc32c8e3c80db019c71c8e4116e638f407c8e310a6e01b432c8e4480db38ec07a8c1516e638f4720821700da38da10bcc6f0fa21ef4660406d9c7603dc6e481b101f238c407a8c1516e638f410b8e2f050e01b437d421780b238ec07a8c1516e638f45aa838704d6085c2d49266870f30541c38e0696ab2dcc71e87090f8201b47f548238cb22d5229bc0f71b9206c407c8e3100d62dcc71e847101be197c32c8e431c8a18547178fc710463e5c29b482381ee372407a8c150722054471b84071c7d14de5b98e3d01f238c432c8e4501ea3054411806d8b6a3bea033ce410a6e01b471d8067182a03fc718828d050e2d565ca8e4480cf01b471d80671c62040c6e487f3029634423f9c0751c0901b65b98e3d08e21fcc3e987d10e1a1ef4389806d1c6203e408180ff193e372422180e316a9381609e87ee80db2dcc71e828b050e38d47178d4d193e01b471b891b07e63052036d2bb20ba13dc27f817300da364a6a6c0f501ee2e2a3f9cb731c7a037c2508443087e327c71b80f91c0a38c229bcb731c7a39040058c9f01ea03e407b8c151c6214dc32f80671c8638ec1f88c6f1c6d14de60a806516e638f423880df0f9e3e3c70887ee80cf2dcc71e86590cbe39147d58e4280172dcc71e8e4108e2037c03e800b1aaa019c0dd87bb0e4a1f3c3f984a1087a11242218e371c763bdc27b853709ae0fbc71f400b96e638f4720847101be002c6e480fd182a01946a68e2b9f1e38468928d929c0b197c1f88e429a9b00ec06f8f9092b7305401d8b731c7a11c42219036801701f45b98e3d1c8211c40df8d4d0f4a02ec005895b1c76110c212495b80ca30545b98c0707fa0ffc2bb8e431e0e04b44ad4d4d96e638f406f87cf0942112471b83ef1c7e0fcc0a88c149a13019c6aa4ce39a2238ec667c17302ee364c08a92a6975b09445cac6151c5d2e3e09e8d5496e7040460a810516e52e2e60a8b739b922d9e3f7814b163d2d766c991251aa92d563f78b1f827a3442557c4c71a212a9e0718d1093d71a448a349e98bee1ea24e7c1a704664cfa4e4c84f037e27a24d6c1630982258a4cdc63506760a0c80180a316a9253e3cd881910050f4e35186c0877f22b409783bf0b0e0f4ca679265139e00da1dfc3bf1dc922b6a6792a8913700a4676485982aa48da423d48124391fe61878df68feb059485647318dae0cec04e93611a991bc60df88ec82bf18ec815930d02bd1b9634991ae801b297c5268531001a25fc3988f650ff21fd44178ed30dca28cc3788ed114d11cc652f84e91499003652f8a4d09d2297c526800d0ff21fd44178ed30dca28cc378928d14d1003652f8a4d0a621a7c398850514d229044238d21281a18f4533800d084210cc52b84b5222219548f1484794d2293452f8851105e0e32398ca5f149a14c43988a4109d21412398ca5f0e622932372cd210dca0b9c31e833f22f6288a398cbc314ae13a470846498a62453c69043e98a1e253a1ddc8ad1a110e2600f908a869f4b241564331a1f2535a15ec4f70a7d073e5ae924516c101ce0e780dc8027004c8ad824900e64e5c15e858707121a0c19889c9079a4df41094331857a18c42c383311f6e456c1248073057a) (ReplayFast.packedGroup 6 0x425c71a8e310516404a036c05900023e5422f8e0723420b2c13680539c621ddc7174045800a002c6e481991a22010c60a814f1c7e03b40c88d93033a002471c846f00d600042b485731c821b740db80451c6e01647ca845f059602bc1c38e3104da1c347e38e2e808b00140058dc90322364c0cc8d11008630540a78e3f0ad239040db8547007a0024087807f1c720e44076846f0e3e40dc8b58285087e401c7668e3b091a190472240439f020012004c0051f02002200ac0551fb10026002800b1b92002468885e71ef218ec0cc80012571002660a8141029e355471f8fdd00660fec721800923020112004cc15028235540a78e3f01e20fec7218df70bc20112002c043000a355400a8e3700123052021c0151c6e00040294005800a010c60a40458caa3912021c0970016372409e8d11193e01b47ee802b008a005471b8001029e38fc2038e43025a010c71d809525f217b45368eff214a3cb2021c4430085025e09e8d11002a38dc1f783f31c7e053c60a40958542123483c406d80da05cc64f8001002a38dc0298c15007638c404a8e07203a3f3ca7b409580da05cc64f8001002a38dc0298c15007638c4073805f12361c2c3898373012238bc1268fd280db005471b8e310cbe390c203800100a6305471f92fd029e34440898778808700eca7b870b0e26039c049903702e6025200acc9f08920eb424b800b1b920054021809701a641d40368fc2812f002c6e48045182a01942249075012e093485487190fae21142a38829001637241bd8383049a42a43888e35008a02ec14882690db902ee71a80e700fa1eec0dc81b516b9025e0058dc920ea38d40228c1500ca039c03e8001012e05cc82e87110f4a0b14142829b0f7604ec0dc81b51c8233046aa8d931c76046c64040978016372483a8e35008a3054032844901ce01f400080970fa21f3c3de82c5050a1eec09d81b9036a39046608d551b2621c471d4097908a02562a381d880db38d40438089011653746c98e2f08c60c4c47b4043802a30547188c9f0086112438a87bf103e19641288e451c5e185469a8e3a80871cb460a4015993e1124023804300360144703806d1c86166404b8e31012a1d5c38a80150a5d025e22480470016372402283b50892039c0058dc90e2a1f4c82e84a102e6151c927406d88260ffc71f87af1c71011623984711c8a4364720400b80021bec60a800b1aaa04fc7c58d108087000478040178e42463c7038e2f009616640f2801680171bec60a80058002420c7ee400181960014342806d1b92000464f80f5182a002c0b9814b1a2201548c4400b8002039464f4001819239040368dc916e638f42a9847101be01f407b84a10fa21f3c3ea87130e9e002c90680930002011401d80bb1c0e30543908e310566025a005c0431a2201b46e4800b02e605dc10b40f796e638f422480fd1c6d010e5b98e3d019239040368dc90aa611c406f804302fe03dc71b80fd1f82024a07ec00b16e638f4068843d0886489471d406d80da344407e8c15000a05040788d5480db002c0648e4118d2364c0db800500da07c406780d11d9a327c03e80fd182a00ec0818e3116e638f40648e4108e2246c662870b05160a3414387131c6a3914717831f0496185412690091c7501b606780d11d9a327c03e80fd182a00ec0818e3116e638f40648e4108e2381c48d8cc504aa1c2c14682870e263914717900916a9002e06484f721e6002c0b9800502420b4c0b4400b96e638f40648e41000a037c0728c9f00fa002c6e480fd020630547188065007603fc0788d550356391c6c9806d023a024471a890f0e2106ae3968738823b03f460a80052016063c0a08d1081ff03247208005037606f411b400b81ca327c5b98e3d01923904238800501be06fc2a9800b1c6a0bdc6aa80f71c6e1fbc0a381ae81ef11247e0905c801703247208b731c7a06fc0728c9f000a002c906835b1c6203fc3f780f1823a3f72005c0c91c8206c45b98e3d0aa601f423880df0e9a1d443f687d70a72128436f84431c8a38ec30a829100161eec0358e3881cb2dcc71e80c91c8211c400280df01ea03e407b8c151c62372403280e505ee38d41ad828b241a38ac3a640e581ee03d43f740c981ca06ac0648dc9000a03d464f80f102ee05fc6c98d111a16013c13e40f181e238dc5b98e3d01ea327c0d58005019237240d6905d0e221cd40e682f7201640546aa88171b2507360028685285106ae0788e37000a03246e481ad16e638f406f81730356364c07280ff01ea38c464f920b008e112482e809f0e2e1d3c32c8e45069e38d41c2835b0516242c0e687610ab611bc71f83fd1c7106ae072817301e238dc00280c91b9206b4344868516e638f406f80ff01ea38c464f80470892417403687170e9e1964722834f1c6a0d6c14581cd09360094684875881e303c460a81ab035f102471f41ad835e06b411bce3505ee35520d5c0c91b9200143448685028e00946aa40f180ea03960648b8a8013002497e40c9819e03445b98e3d01fa30540658eeb1c6200143448685004a4bf432c880f1c8901b600286890d0a1a2c067824d04a20c94717400982822aba002c009182a0014033ce3f25fa053c58f400996e638f40048e3901fe38c432f83ff1c85002607a8c9f00fa03f46e480ff1c62001471f806716e638f406f806d1c6e)) (q (ReplayFast.packedGroup 6 0x4b47d9421ba5ca05aa10bc157110e0c620f5d0351d95079631a929083b315ec0d341cd8d5a20b441981858eda1c0c066c25d019a349a09ac1350026061209ac2530d5229e4574862d026a00220c2caeb025a1ae441688330e0618943548185075a0734510868f03b2267c863876515bd07667d682010d5206141d681cd025a2ffc2cb89e4839b2bb40968ad70d361ab44178acb0c561a3c09a81cd17be2b7a0e6c24d002628841ac812d11c6239457781d915d6163432581cc83b304b47d988330e060d1a0e6c4b90b2e314c1e6937d043104d65768597025a04d40e68aeb0d4e1634577821b0c960f320e6cae915da27947d641bb8972449c8fe8765032a258a09acaed002604d45758aef0f4e4cd209acadf025a239c353858d15de3ecc46e882b27324e5476985d716ea1a2c56b93c90c7a45bc77393e702690616312920715d9060e31293ce83031b3436a878f1b1e521418c853503d61d9a0bfc1810c5a081c15b82630d26060c172817f030a50820c1c7870efe1b543cd8183253d0606103862d0d261dbc3ba87711e761e7c17282df253e19e40c086d4837302bc94741b78c521dca05dc3c30952473427780bb242a12e49d98f7925b506d68a093b1224d06c615b8a38835f40d492941079fde041c8488f092711031ea47830f055100e631f85fb278d009e0d78cfd1daa150c2a28f3f018e450401380390806490a0d7c1d30a8506b64ba8cde835714842d0419d9e7e324c24b8f3082ef17fc1e9413b832e258a090d4812031047e1e4892d09de016c00b411d8d061a2c25e881c821f430c2d640ff85a6457207ec69d0d422dea07bc5890b6103c6292862f0df903b67ba8fd325c5039e5428ab106822a32072d2f9120d038e7568a6a81c30d447f140c996822e4c0e389ec8187496c1e78cef24a902ee2778f5d094902de2888ece815f161c10e820f0422534421c8036813f12e44d6864b269208e204bc4ef262a452204ac4ad013d024e34d83cf27223cbc8f1849708423cda036c055022a0654099406794e228dca1b8a2680a70cec05489cf1169013634c88090b8d012e16887b6808b028c13f4043a97e30b200ac3411071002e09e8fdd023e1332004c2c3042a002c0218015008a012c7578009056e281a025c00b00860054312804512ba27ba022c04b001627cc02282b7002a1894021934300ce014c1e189f3008a0adc0058015228227dc8de84eb0099014e4f7805313e9019e356869b13ed014e416882f10022f7c8de91411eae3ab41d681270d2e4adc33d928a8097012c27789e4809b002c02186b1105e012c4f280150c4a4d0c5ef8b8709de0f0c73b8f5b061e4d4c34186871f023de4739404b93e6011415b80150c4a010c00589f70096462c8de404b856e27bc312842b13ea14844c54045808a0054005804314163abc4fb404580160b0c022800b00860054312869b183e250423982c3061e39ac3038413080e0fec2da8c1b1cbe398401f83910b1e0f72022c30f09d6399a00ac2c313fa005402286070b6a0854187804b183605240a7804c8097102c20883ff0095013668b813d1abd012e7098e5f1cca398402583b10e560e4465c87b1209e4672022c9fd00860b0c022401593fa010c16180150c0e01161878e6a802b27f40218015058616d41878e6b1cce101c1fd840d1cbe3984732804b07221cac82587b0802b27f410a8014808704b4005401585860022005c2c3042a41346b58009861e384a002d0391235000600a8c1500ce001471e800b1b9200042b881d9000a38f42008e3707ea38e41c8840d1c8605cc0058dc90ae2002464f8015182a246c0048c9f002a305401d80e1000a38f400087090e161f0438991630126391421e8487096100560028e3d081e002c6e480151ee2344200bc1330232132200ac0051c7a10149514009800a38f40058dc9002a066400b8009182a103c8a44009800a38f400b84571c76117421e80090016372400a81911b260664688810f02e605040a78d551c7e3e8404b809506d2425c7208e351c6211dc27f828b01d61bd200bc00b1b9200540cc8d11002e30540a08d55029e38fc00480051c7a3e8404a8e4107ea02142068e43008600e41b88e4525f24bbc7748e348087001471e800b1b9200540cc8d11002e30540a78e3f07ea38e42008e370722103472181411aaa002404a8d810322364c04b803d00fe043c0428e3101d645ac38f9007050a3d8c97c40178012002c6e480150322364c03f81991a22043c0028e3d00020134202841107f238dc7218e3900d60e4400b8e310962121c32b8e448013002c6e48015033234440028e3d0ae238fc0a78008802b001471e800b1b9200047c08c1503b215c471f92fd029e005468840099f023052002c043000a002c6e4800100da305402980010086002c6e4804503ae002405b80c30dd60d64002806d049a4ae413a82731c620aec1c34009808600140058dc9000201b460a800900a73de49b78d11003a050407140098002002c6e48005008601140368c1501da1bac1ac80091c7211bc03582752572381c136827300a501b685890290dfd01160058dc900020764021c0091c7211bc0358005001637240008199032234446c98043182a050401e8d55008a077c04b806d1bee133a04bc1b71c8202567ee811f171214fa036c359182a03b403f806d06d2) (ReplayFast.packedGroup 6 0x1aa40f242378b2e1aa400441bb82aa10842e741358676266c91989ae813f08dc04f862d049a04b4286854900263abc09a854b075a162428d81bb15cd152e0968eaf11e2093431693a90ce22be428d8ae709724d246298ed709ca1ac441688010b3615fc2eb94348a9304b4757809f141e2b149f381cb0d62507441b450d825a027c2b48eaf134d08de2b8809f046e0e3452942378bfa20cc381882d0ae2027c75790fb15a61434a028ab9056e004c562409f8a92027c1e6824d0b2e085204fc549046e20b4400812d0c5a027c25c8013037643f42ec409f8a9249f404f8237105a04b4316824d00261e7204fc12d0d2e1b2c3168797013e152493e824d026a004c11b882b1da620cc381812d0c5a146c68285d70c66152c57186a716ea12cc9f484ed15aa48f43ee863d07ae22ea04fc12d238e027a2a4c5490a9a04b493e859114e6283c46b851b013e2af22c8d27d025a153434b86cb0c5a2afc3cb454d8bfa1a5c35688370f4620cc381862d0d961e5c8e98803141d15262c886970d9615a4316812d24fa08dc3cb882b1da6266450789970a9a15247b045918d2e1b2c2b4862d0b2204b493e8237106620dc38187a31332283c40187968b2317f431691d3141e13b411386a925aa4e643199286844f12e4113447581b62d6a234c63308c211a405284748b1f405c1ae4571a1e2283a2b4c12d0c5a3abc2b885690ce20eb409682010ad205cc1018a0f0b13162450686cd21ae282a2c4c4b92282139435888350ff63fe22b8c12d1d5e18b443f85698a46283a1a9c3531cf5006e00d8dee8ab70d4c06e45538c5229ea1d8c3b1141d14e6044808b01a603548374535894a0862297d0ed0961139e7f0896a88cb04c4097806d09621192266d16904f512c67ef8282805700b40158464894b00d431a8595094912b60448472894b090423944a1806e405c939449b825a2cf223bd37b04310dbe913836f061507769ed81dc88eb022c4de44738c36386c30f446d85be283a232c03727b604ca1e9cc4118120f4a231cf0f059e289a028c05f00a2105a22fc99514f911761a687a70fe22db21d0c9cd0a620e82211c4d1009e005a1ddc3bb1932050c3ae4413891e41943018f0a87f33e047b8949103490f4e5f481511a8d00360068a6a876b496479a43b38d2241221d8c79914410e8629589dc870f10145e443858bfa29b21c1d121172d0c6e4fa82b714550c466058dff1a910a8e36a8d3d0f0e4f4a12fcfaf1441092e29886cb04963e6c0e1854704be092c84f849d02e61e545d2425f849610f424e825f0c8618fc2a385310a462f040e18ba90ac24bdc3fb848309021f845de8bbf18660e5c7fe8d5684bf148c274864884970e1c125842b0705092e12583b10c061a8c1c3863320da16341d0852302e60c4436582a3086621e47af81f71dce329431e82330bde0fbc1f68d210d82119442786e9011a1db41b99369151627f412f42a38762180c35183870b1a0e8429185310d96151c29f838502ae30cc7d887e30fd23d1431e87db0f1e45bc62e85e904660a8c1eb831b1a8619b4272883d0d821944329864f0dd239f48488ebe870b13a430185310d96148c8f4911716690e0e1c283830742148c36587e106e630cc5c143b1870e0e8421583850552148c36587e106e630cc5c243a196120e1c99982a9070629b218bc127115905d618b81750f310e1e1d883a107060e1c29185310d9613a40e1926116ae180c8f443878a461b2c1d982e7070e2ca21d9c5230d96213c42b83730f46361c59443b196120e8615483a10706094c53643a18552148c3658b59070f0dcc1c2c7f727750aa629185310d960aa489d4383a81a21543fd93ba86f7161c6418bb11df6211a1b9c6911fe10dc627a86e70c0a1b0492c86c886d3067c817413b89e21b9c7f4913f097204ec4c343518cea0d1e09686ac802f005c26843158d2616cc41386d5056208043c78e4f04f506763738f69062a0d1c278924b12c21b4c5218a470d3a2c24520863f0bee067451587a91a3e27d21a3c3150a3a297492589610da6292434f8f6714b20d1c5848a56868f347c4fc84f10c7e17dc4f4819d145d0c5627886e722820eb418a834706a21f1c2948f691be226021a8d13f025e470c27884b919ee1a947899366868f0c541a38b0924910d1e8e186e7068e488419a8882868f13c489f81270dce0d3c1a3835114450d1e27884b919ee45048e183c1068e429a1a8ca11149a28cc3cc869f068206843be81bf1da64f7c2bc434f89e23d521a3d13f09e21b9c09e8d1f025e48c425c8cf70c62448c36e926d052e496416a9366862b285c5238525130a0c54192cb0914d50c5668f84f122820eb489f8127284e280c17292890f0617d44028f35062a1a8c537431f8a3a12d42998ce5248a213c40087e11aca42ea031c6d700c632fa086c1cb021906e6a6781b881c3228c07040458676011218ac62d20ed0c4e1e48600861b12ec7a042f786762cfa168c5fd25610b2e3408d5c858b16448cf40fd8d3203f215dc63512050ad63758c108567497c4e242a989ce196a148c6cd07650a36365870685170ba47c142878c6a0c32142c62921d509f62c983a084eb163430442578b164a9212ac52304aa095c0c642738256148c9d742698e7a08cc12e426386820c52057c2d3015e1bda128c68f1a19092e0e3810c846f))) (q (q (ReplayFast.packedGroup 6 0x494007824905a61a9403d857b02623dba007c12505a61a940af800f066a01f4040832d064e02fc17582ed01320424634907b18da32340a38cb10d7a1afc47c91991dee48ac0d64099801e057c04c8f75042a18c42c383c508e50266092833505a60c9c007815f017e0bac19681610d4a01ec04c823903fd0266092833505a60c9c007815f017e0bb41759389065a01f40408099000e31b406e8c3f02822f1206ec07d000e020409f8c8c81331a9403d8083010206447c080a500b202641a580dd0be622c407a8d151b9e052c60c40f580423bdc397848d01ea2ebc22786dd0d7a1aec9ab40f5810227946068dbf0296341a05fc2d3066a0cb4352808300fa020472a8ca9242e15040c88e5b02c6382c05f80a500b21cbc1a580f512b250bc46540bf8102020c72a807d195202fc07a88a682c702040418e5500fa32a402b80bf01ea257c136894882bf089c092c89700fe020444888bd06320d043c5879b1ea2229a07acce11cad03066dd8d950b8236ba05fc457225d02d603d80dd00fe02046328d971d9a03d41768bee801f067c05a819500fa020c0408caf02be003c66482771db5003e041819500fa02d40078cd9017e057c0b1818119a9003e05a807d010606540af850b1fda33240cf80bf02e231c40b18cd5024a137426b8ccd19a60fbc66580c1001e2db431c9296818301f40418081108232ba007c07d01060204657800f018216d42f285d11946335c2cc8223192e3e148c38709197642e41fe8bc6833f02fc0af80b5032a058c03e808301b6142c0b88c7119aa0d5c664819f09220c24666419f810601f466a818119b106560af80bf033e036c246835704ce06548b692cb0c2e4dda0cfc16302be02fc05a819f04ce0cec632827500fa02047f68cab06d60a848f9436b810201f4632817118da32cc77b8cad0613137409242a19eda00cc08a8fc322b210ea13ac2a11f49099e05a815f0676099c7e48fa484cf01f405a8081196e058c659815f017e0604655419f8d4a057c05f8615220606548b692cb1ab506560b1815f017e02d403f807d190a322463e81818dbe04944af852b12a9058e05f853e82bf02d403f807d0102450c0b188f9016a01f4040815f064647cc654882905da1af46468c6d028e32c20afcb5102c6057c12391f3054245ea0afc16300f605840af41638302058c05f80b5033e090c6328c05032a1a948cc4195816a0cec0ca419f816a02fc0c085cd005245ec308927e832b48b40d44181816a01f40418081048632ba0b1c0bf016a17342528029217d04964888945068223ea05fc0b500f612e46a28163017e144c21c8437024a12e405f8513226e18d419d8d4502c6033c0c084cf234e1cc4258891e830312e428984390c6a0cec098837704ea09041408ec50d463132092c6350676077c06e81a90262119413a9480817f18d419d8d4502c630ec2a1849303be403c0d4813122ed02f647988c511a902d6054824d016a02f405f80c100fe020c0408267032a04940cf89171256252451086270a3a0c640c0878d0cd6437a0cfc07f010601f40408baf05361f1462a8309121906564af819f126904960ca812484db14cc49c4125813a028c19d807b223e18d4121868905b604941954267832a0dac1f480a900fe02043fa83a904ce09b46ce91031b5909b603f8081093a24d447a83190f1e215c173892484cf02a4133849d126a0d0447a4267867601fc04180811b66367413682670c2a1b746d08db70cae36a435d8db487d323a4a4143a980fe020448688f30a42189c86d88d486d7065405187f512be426c48b807b00fe0204510831906821e3c42b944f116210e42c6836b20ae444a1b5c63500fe02041208c6b06ae3662184c8f5124e3c0c18c429b80fe02047d1829b1226255418c88fc85373e8c7a2807f010602048858507220e24220e8c2750439067e03f808300fa25544a28c550fca3f320cac195015201ec2a484f30995065e04e80a301521fd40b082432582158c25282751bf9064e68f856900fe01f404084f506d6064c0cb8ceb03a2067c27a8ceb03a21b9c2ba84d10db601ec041807d0102502c8d08d79195e1b6ca0584f523ca0f2c1dc83231155065e0c9836b0dce12bc0cb856b053641cca0388a4853701fc03e8081033f01bc1848c770c1e142a0cbc4af09ea1b9c2bc91ff032e06540cf8411080a4b9a0cfc19f0a1e0fa41d483e1022a4de47b6419f810601f46698c8f02a22f1a0cbc4f50db616b40d4419386d63d9c27a86e72672166c25381930af2067c0cb91251792104436085450d02143c421419f89ea0cd47b3829b033e16b68ce912f003a16867ee8bc8853722c403f807d010231dc2858ee70c2a31d464485c10b7231fc1fb8c868327129c03d93390dce01fc03e80810ad644240c98de3190a31dc28582a50536185463e8c7919121b7c46882b71241166e99c833511621b9c03f807d010233ac2ba81d12212064c63b850b0f9a3b9c644859198ea17046038c7e86d718cc37384f523b644241b54589863223ba2b8c635048626422b4d183116d06b6458807d010206b42b88c9d194218542db8ca6835b22c42b4807d010232d430a81ac8ae301f42dc85bb19a218546564569810601f482d8ca28a9b148c290886e8a97174ca3145498d0e12f425c84bb094a4c5c17b8036837743240dd8ec88a1b) (ReplayFast.packedGroup 6 0x10cc003833524423b5c2348131014a01842b7912a800f1f843b6807f010601f4040800680231dfc1e8933d0c661f843b6807f010601f404081c5260a015489380078022316c464800710c9004603f8083129a21ec003c51f0a0d000e319800309762ddc2188593077a0eac1fa8460800701ec3bf80bd001e062c0c0876d100201f404081930cf602d41248003074a41a41d6812d0022001c16e859f02bd004603d80b5049241a45cf807f0106016422c8cf305ba3642001c07b031602d41248037173e01fc041812f022a044c4b181951ef203ec05586ff273e03440018d8d07b205145f9400382260454008800300fe185430b81170d4e151460388b1035a03040d3819f1b6e34dc6d88bf909ba1ca20d6c0bd00fe0bcc17e8d891b460d6c6cf41a780fe34b45f681451b09067e2e08bf11b160514698419580f6092401b811500fe01f42858c7b0c2a185c644908f022e22c41798590816b19ec03d819f034e02d46328115032a00da0d3c07b00fe020c0408d9b210e045411c40b580f610b40ca8037025e0454055832f019e02d20cfc67b00f6067c0d38459032a41a20d3c0830102383416e8d14833f01f40408c9505ba001a0cac00f025a01ec01887ff0b2a2d0c4d0821f116218f40264193830202f4007877f06b21aa41708127074a002202cc07b049200dc22c8059048e18cc18e832302c2046c880919303261a04a18419381a2193430c4059817a01fc0418da724320c8c0b091fb00b1062e34582cd05c2049c93885af202d060605e88370f461dfc03d824303162c8c475841b017a060410082e505be049c166911f21aa0cfc1af81bf22b2086a0c5c77f001e06044158ed300f6062c3fa820304024df416f867b059a19d488f90d502ce0cfc49f863d247e04b44b292b51269062e05e88370f461dfc0c582010e861a2c166868905c20a1c461418b8efe003c0c087e105be19ec33e86752102062603f8083125e04944a64181a51e080417282df024e0b34456817783721bda0b8c6d30a0d058e3b680bd00fa02040afc285119d04ee03e80811a01049628e8506817b003c05e8109868e003c34b869b128903d637193030c7a4d0445840dd8486226c1bd40bd912e222c41680130f162314448400f8ad2225c00780bd1109003e007807d01020adc14287710f3e07041b140998f123f12007c00f10ce003c440800f013221d403e856910d602f44328081050a1dac7a2813a8133003c03e856910d602f44328081050a1dac7d188c510d2026445b84b9227e049c9bc8c590b0e21ea04cc00f1102037443a8877116e02645e1854c81331b2c007856910d61a4c05e809910c903762b4800f10d621dc05e88650a36037205ec0bd001e22042b4892101ea255403f808300fa251425a8170817b049407a807f010602f44a481090e823d1428489388213049405e81090ad2245c03f807d01ea252428f8188817b042407a8569017a058c489851f0ad203d448988b70dce01fc0af84f11f6205dc31f88b082c722dc084807f010601f404081930a3e06040b18319042e1e3425987490316049c4b44163916e1b9c0b1419381ea228205ec0f5114202f4084416382c644d20c0c07f010612d403e817183821cca05ec635116e15a403f808302e24ce419980bd12221e343f3850882e3147c03f807d02e21fa43a5818882e301fc04180810a1205c40b188db115e24f20b8cd03116d058e19988fa82bf15a44884109801e049443b80f5001e21d409d87e7021104ee03f80830a1221ca084c8b70c6a1b9c3c690e90211049607a800f0ad201fc041812510d6220443a910b0fd21e8c3c7810905a6438c86a41258ad203d403f808300fa04944aa8921038e1ccc25a8944824b03d403f80830ad2049486687411e8a442c46f852305361d2c07a93070d261b54007807b027633b409f894c827701ec4938bfd0c5602bc4a6412581ea15a403f808311aa244c88587e90e9609ca07ac8bd001e15a4092813b10d603d420d88f30496244207ac13b0ad20494007886b0a461b2c48690cf0c4e1f2407a413b80fe0204092813b219a1d047d183190e8e1f243a585230d96003c041807d18aa04fc0af841b11fe161c99982ba82bf23d40dc892e827f1a4497d413b824a1b2c007808300fa04ec20d81b90a9a21bc43d86910c563bd462a413b801e0494434810910e61e3c8ef41258c6a22dc007856900fe01f4092886b122e1b9c87488f311aa23143c68749227e04ec093890d0a4a062a092c6350d9622dc00781250666106c0dc93391256256431588770a4a1a4403f808300fa1fac36a87c90e96114494e818a824b22dc007812510d2288446986930d9601fc03e813b11ea189c292883f0e92062c093913e824b01fc04083190f1e215ca2788b1116e3d9c4534109801e15a403f808110d20c6443540bd8ad202f207ad13311a9037603e8081050a03747a2876a81bb1b3403f8083013219ac28340bf89de250a04cc07d01020262007c8b70ad2064c00740998c523b8202cce811bbe0d6c731400f824a003c12482d30d4a01ec02c90c5006626a202cc099001e1a94092833500b2069c05f832326f20a642c685d480b3049404c800f05a61a940af8335014a016426893e5224a0c8c18286bd0dba28f422740bf824a026400786a5066a06a40d38d3906460a6435285d48133)) (q (ReplayFast.packedGroup 6 0x3c4349817b021e26ec291817f16122df2087c0f10d961a4c0bd810f022d05ee59c807d1701045e31486930ffa1e6c0788117253e04e65848b34821f03c40bf8a2e81eb0044417882d01e21aa4096868f14ba1bb4365810f01ea04e41a4817b13761c040bf89de82f70dcc4598aa2827304b407886a9002220b43768a5d0d96043c07a883705a604e404b862301e20dcc59a845316f904e609c8b4c81eb26744eb8eaf01ea04e44c6410f81e21aa4376810f066644e2087ca5d021e2a844c682a91531043e52e8011106e1e8c419870301e204b40bd89b913aa200c087417b82f61b2c008882d0d1e18a4a4d417b8b2e00444198703025a2ccc31480ef04c903c68c18a5b00222974416877f03ee05ec0cf80f1154249f45be8285a1fe004c51040f1833e05ec8c18a5b14ba1b2c008882f025a313c1428203040233c40098b05135603c4540428582f602ea0cfc17b03ee460c52d801114ba1b2c4178c4f133a283c53b80f101762b220bdd44502f609340fb918314b600444198703105a1dfc52e86cb105e313c1ac8a0f13aa251c2138b4b050a06f436f801314420ec41a28127115a2df4168819f265d0a16008882b1da620b43c58a5d247e4c0c31e8b7f2682004c119828482f718d48c18a5b025a297491e863d03ee004441686cb266a05ec1b98f1b04cb09945bf417b8c6a004c0fb918314b60044416878b0efe3c6c50789d514420ec45bf82cf02f61ed49a0434994ee027c57041f78026151c391918314b60d240968a5d06be33c41008203266e049c3658011105a0dcc1d281f713ad0d7e8c18a5b14ba26ac1adc2a916210d268c18a5b14ba0d244ce43518c52189c548434985522b520fbc2a916c502ee05d8e7682d716540188249050e07dc0b5434788fa240218ec49120b10c662fb8384831306f423d8189005d040e08181d683131ee40c4430986823e72182c63b015210bc1db846685fb3fbc41485431bf50b760aa886c81bb14e4199802901b903be31f940280f718fc34e807a809b160431f86d3231a0e7c1f18be1109e214442980ef009a1564400880b0ec649e42e287d7088e4e4a03dc34100f6513a16cc09d01463b2c1699035223e40ec0b08238857739440df834111d90a86313847881031a4c31391d701010a6e2b8858d207506b6008882d0efe06b47d78a82850f0b6485b4285a0be28820bbc89b02ed09de313867e84eb1b34a07426d93ca097a134c6270325099e1d089cd093e274a12fc25f141d089e5098faf1449088e1da8efe843f3e647c441258f26253c092421b8d4a181479a4217899e521c1ba41c5825a064a0cac6cd20f9013634e863f0bee1604402880d223248a42e340398c7e17dc2c086250022013499a80391f5a20e44199229101a1c0c7d385c5278a11bc0798194824b081c09240f7878203da0dac4bb205906b63128552834f0cd40b2871b1099043e3148097802220b4096868f0ffa237424c4011825a3ecca238346800f04b410081a70ede206c066824d1eea33a4003824d0c5208040088631025a064c7e98fd500b6017c08781b5012e492a087ceed035a0cd436e81a90ae61342008cf7519d2161c318812d0402064c0038fd3021e016c02f937d09a21c8c0088a3c800f08040e2812d000d07162c3863108e64ccc2c3863108e61cf48318201025a1aa46b0945b06924dd40d681b1079e4f847ee93232542230a0d8d123023d06b60968a3919e228620d3cf3b105e0d4416f419384a219bc33c8f9e826f064c9564003800604da0cfc0031265065600191908327000c379418b80061bba0c4c0030e49060600187b282e306c45014163a62608c20afcbdd117d04ee290849d0c52317c3f580810c7a1dc41008268824b18b43c841178386070459940c7818e0e92084c5fd276d03ee313949281eb17f422540c38b0e319c92d9224817b2e0c7b38b7c816b50444fc40ab837e125c6754095a60224b203ec629038e01f2047c08f1d4239b2047c65520a1020ea47860681031274313834b25be0eb42fa84e1044a46ea03fc12700a501f6a4d941e80f72724a1b406195a226940478a7c80b30c440a3815117d5003e90594a08007003c001882d0211000e0018109001d000e02c8061000620ac7698243001e236c477869b250a03d2030c0030f1602f403f80810b12234a02cc0030eda02f403e8081050a2302003c3c90369000e3c588c511221f843bf876d00fe020c03e80810302000c003805904020b9416f81270cfa449c030813b04c205c4493406180fe020c46381251191016600380030302003c41787e10efe1db4347807d0102216c101933d00b2062462d88c71de2232202cc33500f6449c0b28ec7026204bc80b90b7006d001e0018181001e20bc3b6868f00fa02041d6800710b6080c19a816318b6231c315935b17be22c4464858d02ca3b1c8599434800f0eb43b6820100b20f240034059801e1dfc16f867b100204b42cf4007919e04ec49740038302000c00383cf0429001e3bf800304020b9409382df0cfa0604893800711421f843b6807f010601f404085070da6147c1308864800f133c34384d124e218cc91082150186001c008c40d13c1001e00383350c6602f41ac800f0d5201ec4559035012a1bb2003c633085a0f9c30c40038c66060405e877f06b201ec001801f003a0f441a5933d0022) (ReplayFast.packedGroup 6 0x3ddc416877f0fc24c8c68783b0830f177499187a682fb0c74603841f0986464a0bdc3c30c66118421894d9240613cc3438ddb02f645ba046c027078618cc2308431248e3e04a50808d1eb6133c02a9193025210640be8d7b0c36044c18782ca82fb10c41e186332942133c02a9193239a1844041821510260e243768368811b009c1e1863308c210c49238f810d0e45bc04684c302f90236319924707865284046805720d207b43fc408d8d0e523c0044027804e02341e184cf0d065364268863308c2185c30a92471f02004c7ea8ee7291e17ac0948af0811b0f0c26794d90c665284923808d20d2002402b83a4811b07d43fc4027878618cc23086172942491c2188f8100aa009c7ad9203232604a420c8fd50105009e31992471ef201541e184610c2e185411994a1085a10847c0808d000e12cc25e84c3173e2684940824503de07d41298c5d1bee061c18782b506ca009c0c58a0f04da4f8c5108aa90f0605dc7a4877109f6098454d8e288317001c0c5819f8a5a14ac529418b8a3614043f1882f002235ac69f8e28830f015400b417d9bb605ee18e841e82ef001c3be87871e8a20dc28080110bb9027e53a809f15b104fe345888f20cd04e656d812b13a104a61e183f5255d003e042800e823f04f47ee84bd099d045e31a94e51d96090c0f58d730915043e20d8006821308449328133290d03b600382670f4e147c12840cd839a280a05ac6a50d85013620d81b8800f01345179183000d013650680cd0b2e0134126800706b203b42a38a5d0396081c10a80b505863704916854509e6516408740ed819a295400384f1009a081c2cb824d06b21a9479a85f5042a02d416187931c2e1e6c1b181bf02a233ac2088c0e80a70b642e6404d821203b452a804d01da0d64029833b27b603340e58a5d0d961a4ca2c8a490c4a13a48ee82fd147a02a431d84b11dad043e71484e91491014e076805314ba2a8c550853f1532407c2748109237a0854714410989e6001a076c0ed13f103fe1d68df081db03b400340f186820c52076cd1f0099033652b80539612001e0298a57009a001c0148a5b002220b43bf885b040228347d78a1e800f27e4003800914b600444198703105a1db409680ed10b6080406640ed800e28ba029c0070b2e00240038053009a08044d8833b0c6a12940be8eef0a921bb405fc2bf017d014e506810914b5001e52d800714ba014c4fc927d1419014e00386250026511450f8a5b002220b43c5812d14ba013450680ed266e1b94100812700a628f2003ca0d01e2295c52d800710b503c652b89f914b601341df885b040218e452e80292246487c7d988330e0603c46788b051442172c226863f075a478458c40f190661c0c31c804d077e29745078ac9093a113431393c5075a478457140ed94b629745068cf1143d02f616c85490b9a4dec29a40218b0e18c48318473073610d401080ed069502ee365868f105a20ac41b87fd1da61e8c37c923e8157487c134404d809a02ac05e80bb0406080408f89d715c203669b58010817b013405d80bd015604b452e8b690d96498c4918ac8817b02ac096804d017a02ec101823b138102f60558011105a1dfc026812b05ca080410180bb825202ea055c10f017a04e406c80f1017a2af409580ab151201340878f67166e081c3f840bd817a189406c81c10156013408780f10d4a3cd48de80b50bea0d8c3cd88010efe16749e98a0c817b297406c81c10156043c0268547017a035e3528f34817b17d430280bd01ae2a8a06cc0ab021e263452e804d1ece276407889b9133a18fc4f4821b13ad02ae026810f1ece13d452e80f106e203fc4eb89b913b218942fb869d0c7e03644d58341286e02ac5f040d981b2043a07fc0f1009a3d9c27a8a5d022e2af457181c10d3a18fc1cf9437067e2ad419986a5232a0a2c07f413981e204e208bc12b14ba036408b81c10342287a08bc0f1145d036602686e701b1043e026810f022e04a61e384ef1525045e08780bb0099043e5728a5d01e22ce44ed812b0382068458d8c4f0d964f2c5a782a10c4e1e8c29e8187253e0cfc42c8aa481eb1abc41686e51de6149c094818a809b297452a80f501e2013457f89b904962cba07aca55009a03d44ce8ab515aa092c52e40f5809a29544bd810f14ba071c29186930d9601f407a813f022e0c2209fc35b1635045e31382cf068219dc0d087810402045c9f58df9154a0c5c5a7411780222e1207ac0f50c4e045c1a0893a822f2c5c1e28b0481eb1a4c36581c70a4603d2087c1c70a461a4c3128a5d163a03d61848a1e809b25ec52e86cb01e203d4169810f009a24544dd8a891d960cfc88f817724d63b3c59a801d00660dcc8c9884f26062cda026c0f5021e04fc5508ecb027e05ec5be862501ea043c550894b022e1a4c52e82d3067e447c9358ecf003a00cc8c98b7f0d3a17dc31f804d1ee505ee07a810f027e2a844a582d302ed04fe08b869301ea043c52e82d3027e05eca72817682f72a940e385230d9605ec1b1879b0ffa0f141a8417b81e202d209fc9f929ca0ccc0e3852314ba1b2c1698ecb223e090c31a833f06c241c41cf8ecf027e007401991931705045e07a810f14ba1b2c07882d311c2283c53b8abd272a05dc121863515c20d8409f410f94ba1b2c078810f15ca283c55e807d0d222c24570410f8d96)))) (q (q (q (ReplayFast.packedGroup 6 0x8540ed8007058618cc98282f91fd20cf481a853f25424494052832f0c2a025a04fc083011a009c00492030d0e003ca6c83890d4a13cc1e192eb0d8e3c6430182f881070234041400f811a003c041cb09061e020a007c017011a12a425581df004e005c254808d078612ac00494d9240613cc29f81311e02049c10a8007092e027c05284db224a003c5cf80ed023a304c0a88e28823b00240038b6d0f4e1a443f882e50c4a0d343c18f3b0c06012438181950c7a500433240ed9b8e360c27f8dc2814b0b0c07189e5242214b46fd8dd709d246b204fc027002e12a404683c309560024a6c920302623c042598215000e125c210809f01c6279490891f7263e3c1204fc4f30016136a04bc45d182638647048e23068e38b2046c027002e12a425584970786460c04b80a5099245247ae808d00260ce41fc8007024e085429f809f1ad617746098e29029204f46a9409f825a0044416877f04da3cbc276809f1896475458a408d800e049c9d9872301da04b4008882d0fc2023407189e5258614b4600408d800e1324259808d0a02108498240ed8a7e1c8c00386cd042a2ab46b585dd239e38a450784e915b502962158007002e139404b9183004e12a424b8013014a2ab455481ad1896038a052c0070d9a4d0c052851b26e2001c28d86cd0bba3c7a052c26d0f0e20dc0088a62812f005c1e180a5012e490420686d0814b0f0c7a3840d22e1025e00b84ab094633bc2ad80270786084c67481ed06621034264800b2541020e999801707860acc20684c9023a3d1a013c3c3002e12a4013808309ca13cc1fa840d136a18eca50830f12320acc05282c501da04a40538457173e41a48a5809682531a9c18782b3215e48ec13c8831224e025e391809681db0a7c84840a583b60c3c7eb91211bcd025e00386cd03b614fc04b8de509363aa2041c027078618eca50801722923d7478980831b9a0f0c31d80171eba45240138083152613243438efd00aa016c14186d9260a108490784a903b6001c09386830966125c052830f1ed21b042fa80ed0e4614043f187e11e761fdc1d8855d136e1582076c00716da1e9c133834d0d22147c3128be7235628a2052d149152601541e1930508421324343920f08463d7400386cd024e1a0c259801709521b1439181770a7e0292041c4c90d0e18eca5080a906763b5c77e84b0804f0f0c31d94a1066e004c04184c91dbe009c0548ed7096252445bc4027866e0f0c009808309923b7c31d8f5d151e005c254853f2292049c25980272306108c54988310e460154141930506fe425c2108177014b0ec404985dd09da025a049cea3185605446f24083802e103c2728027066e18ec8c184a9092e020c05480a505ee024c2ee8b6d025a189496e82b109cd029605483370c760f0ca5084a3224e0c1467c812f0a5e00da049c0a9066e18ec29f82f71dbe139c1bf909716f2449442f4083802e139401391830952024c2158723151e025c0b78082812f02942ee40838786005c2549183004e103c20683370c763b7c041843d000e1c8c29f80ed215e0a0c210837f212e025c6638dab18563a1c25b83ae81db024c26183890786005c8c18027081e103419b863b29423ee476f80a71ffe044c07691931fad03b67548c451afe0e04a3240938786005c2549183004e139420783f5081a18eca5084a3092e449c26780070e462a3c2598687097a024c2ee80970842119c0538fff058a210a049c53f025a004441a87fb012602968ec8b6c812734a4622855d02821aac5254083840220c489384cf0a7e12cc3438083025a02347548c451a520e040a58e0081071c8c003863b0bba025c210846704d6421a013c0170c760f0ca50858b22aa3d6c2068c66802f0f0c013863b24de52849238f81014e005c940812909e613bc20c8fb9027e181c2c588ad1ffe01b40898083066e4d8c81180a506ca024c149868106dd024e303863b255622b409380a720421084937820104d6218c7da82f31e66024a063c77d0f0a3b4c3fd86e11eca27b2049c00717620abc31e80932736031c1718b6f096a05da063d39b000e031c25a824f02ee070c17289a4818f2b6c4e885f91625024e008882d10561dfc76983b1012647441728adc814b18ec165948f04d609bc1a98bb08107009c00b863b0786491c7c0928109e604a420c860709de513406340178106001c99980270c76491c05080a70786408421094a124de3ee400b813f09e613bc391842d0b1a464c0f5908f096608b47958201012e1774096808c812f1b3428087e31e8a20bc00889eb13ce2bcc5c685f91641023600386cd0bba2db431280ec81070f0c799402787863ccc00383c30c66528492384611f021084218813f004e05ec0ad8e77099e12cc341868722de020c84a8419042a4d0c60385e503fe029439193b9012e17740384083804e0f0c0ad84cf0d0e45bc25e8633248e3e040bd808d002652842308431027e020c829817d0b91020e1e1815b004e133c31992471f0205ec04684bd0d0e18cc041811d212605f61b28fdd2541056e31992471f02009c0bd83c308c2056c39e92b311b22bc20adc633248e3e041e194a108c210c402a817d082e13bc308813f1bb61a3434a84190bea464c272863d024e009c0bd808d0026108400380830402061c0c58a1505ca1df47698f4502b64e945c9418b8022) (ReplayFast.packedGroup 6 0x5e013800314d6005c001802714460044416877f1f5e08044158ed3002a00141e68a4d05ce28ca013c017002a151c002885b0402487c9d686b1105a1dfc7d78a1b0a4202aa00bc00514122814367801501f6282a00ac027002a0044416877f002e049c01c80a5000a0252052c027002220b43bf8017024e005401c882f0d1e28143678427000a282200bc017004e0044416877f10b60804496825e807305bc4b84027800a004c0138017002a0044417868f040602544468a071412109c365866f015e00e453f4095802a080c10080d8804f005c00a8011105a1dfc4b8897d000a02541014017802a000c508897f002e009c0098a22804f0044416877f126d005e00a800312fe284400888371466005c5118d4b14d5005e0018a33002e00544bf86a9001229ac013851f021d009e00892850175005e00a8003142204b41019249040234bc0c94015802220b43c5877f105e04b400186a90d1e005450880271466002419d8017148208bc0038a6b05761fd45114017802220dc3d1882d0f161dfc00180170152288c8068f591d95009e00a80270dd651148428988802b009c89180150676009c31c91b7062500561298005271a216c052885b04020044416877f044e0054a2a40a5802220cc381882f025a1a3c05e8165014902f619a871b208d029600393f917be27d451580ef1485009e008882d0efe000c3548a5f014a009c9f88ed904bd009e01389fb0006297c5078011105a1dfc42d8a3f040218bc12f82e5038a049c0d38a3c804f22a40018a5f141e0044416877f10b60804107821104be0b940938026814b000c52f8a0f002220b43bf82848073487c42d820103990056008882b1da620cc381812d002a513c31f8d2713e1005634c812d0199000e3478003002220bc00a84b90071018e25c84bb0d0e18d4256854880a718d413d8121050100e67788006802b00e4354830f000a005410180531bb204b40088003099e0eb40a5913726b6132c01c882f0c561aa434780a517be001c19d8635049a018c91a80a30002087c72e8241135e159c37640a5800a080c0968011105a200400184cf075a4adc2bf814b067618d494d913700721a9c629868d00c60b5c05183b9006d014e0a58015000a080c19d8635253600e409680030b2e1aa4098830f00a60eb4263935b017a3a940528606817b13ac52780a598a6250a029d1cd029600540028203067618d494d8053002220b43bf8127025a000c31583b10a422e840524039800a0f3400ac0030c5604b4008882d100208042d183ad239a167433d85650efe3eec23640038006052c00a8011105a1dfc31280050c6a004c29c85490072314c1e682011f5a05da01cc0150296001400186350a7215242cb8477079900562fe8005040608049db800500060044416814b0026511455993811e2d000e2fe8625000a000c101820112ba21fc00a84b924c5005631285fd000a000c1018201002220b440085a3075a16742bf80bd10fe25747d6937b099e0044416877f040608040bb9263072650d2001c14b226e001405e811d0d1600444168801105605cc35486ed0a8e000c27b8039143600444198703105a1e2c3bf8625000a0054569818b02f900e600280bd0c4a17f44858b2715762cc407a8afc80070014515814b0c6a14e408e80bd05ee419c1c780070d1644dc35486ed000a0b3400888370f4620ac76988330e0620b43c5877f067617f401c818b031a2c0c55993c90a6612d49db8209040a13ac0e486430c8a000c355418d979a0aec563418b829644dc19d86250bfa00145698b0f276e1e6410081270452132c119857308aa434a01ccb1d000e00444158ed3105a1a3c9c5818b0b0200e441284b51691062e5af8b0b179a2d1208ec01110563b4c05e80050296062c01c86350a72152408e84f705ee04d45858b45179a2caa09ad16723250476008818b031a001405e85470d2e20b4400882b02e618942fe8007026a00544858b27157603d69db8209040a047427580f4831b14340a5418b82961aa40f285fd017a052c002833b15a64edc100818b0196034c94d82c7153d062e0a5800515a60044416877f161e15243cc81272251061e8938006817b00140c38b490d2e02f20c3c69b017b052c31a8539000a165c169911f030e1fd405e4187800a080c6dc820126f63b8c1d6934682fb21745af417b82f6283a09ac005143500560a58635002220dc3d1882b1da620b43c58801025a00147b094791f8a00541318529037e0ac431e859d201e080409a820282f70b9c563417796163ebc567416f8f3225ca0adc6591cd1052e11b8597000a262209fc513000d04a68798006823b160c1ca906a81db3b4c13140a58d1e1ff446e9488813f188c42140998132178c0c640998da6096499587450e923cec3d082e504aa0d8a04bc6cb0a3614b48b9883d0ce63d14408408d8d2620f2041c099291501fe19993892035009e8aa8639042e488200bcfaf0f32080403f400f871a3d0c0dd4005804e0234041800517860022002c083004e005c04684a909560f0c003800f03b6002410a94d909e61a949d98423013e025c92b86030dae119c29f80a509b60bc4a9991211b7e36f45fd80051915025e04f83c3001e005c041808d004e00242798423240653641c4801b09564ecc0938fb90952128c80886bb1f720fac211868b0d0e)) (q (ReplayFast.packedGroup 6 0x5114011808d02c200a400b83210c6a02741aa82d1201a3f0c16481a9246608e449f8ec5055a04d426192d880530114a22808d00520cd41218327240a1a2c23b809d8c6a008c0cb85cc811b0cd48bc8045288a008c19a808d1ea6025c011824324a224fa04bc031017d02363458045288a008c19a8f1d047e07640518b9e808b01140b283350486173c89b832b01160b9c2b886ec808b42b40c5804d0a3601140aa86cb005202a410e809722f618f40464097805202a410e804502aa000c348833f012d0236822808c808b011404e801103ef0bdc9f68006808b1b3404e8029000602a40a5862b045e011419a86350486447c19582cd067e0a6c131804d02de080486585b2813b02a4022802902ca090c2c68635058e40ec30f809d10c2264c2e640458052000c054814b0c5618d4122811d03ee0a645cc80451032200488c82011dde2c1c37640458486098431a8661280a18f41588045127d02a61218635015223e48f986ed06ce0a82136d0f722aa09b214cc49d023909460b282f884533c7408a8bf68363050c42d81b10285075606880d50911050e0a19025048a000c059804d04521fc20a1d4450166000c1228581043a3f5c00180952396013209cc1a7043e0bf403e8061265102ce09c9445016504e609391290d0e1a0c83984ef079604e40ea80251e020bea09cd129097a13bc83986eb0afa10147ee8cfa8167049c89484bd09de41cc37580b30afa3f741c340b3800a049c83984ef056a0f2c059834f2252004436681a70d0e1a0c4968003075a0874375837906fa04e436e802504a218341dd82010532013209cc34f03a6069c1b681270dd604e418b84e502861344265800507960ee449683ad09661a0c34380111b72087400193430d9a3144162869f0a6627ac85580710fb20914210831509c50c5e0e9834f024e04e40d3836d0dd6001483983cb077224b4894821d075a000c9a184b30d061a1c0088db90d9a3144162869f0a6627ac85580710fb2091421084df062b18841eb8c5729450b16077812b0179035e1e580d707da10040bc85f5062a0b148a2431581ae0ee40bc84c523250a8e312800285331a4415140d781ae0f247eb40d781ae17d42798f55062a1a442fb8625000a1a9451a8a6f1486298436086cb0a42072c36c8f9d06120cfc14c8a24862b035c1e48a67000a297c6978a4114d60ecc31f828d14990c4609381458022132a02cc059062235f40a28c4281af0f242fa80d71fad0c3e2408860840b081408e852b02410c3628d851d035905a61798ebb05ee00c40b44305802204fa17ec6cb01dd05b627b816c800f145400342f98a2e001a17bc519000d0bce219800685cf10dc00342e38a22001a16dc439000d0b6629d800682cf059c003416582ca001a16bc4bf000d0626260800680d701ac0c4429b91260a6a0d7c2d3035d0a3e2c3828e85a3021416c42c79126158a15dc63308e90ad6a22845a836b0f040da42b38b260c32130c33504c10a662ea8298855f146c88e41af9c1e06ba147c631051d0aa63488fe6854353744d1429fa99e226a149c5330399037631c80dc850b12740e1426f8316148412f426da47213220d3c005034e149405d426b92fe284452f85f9144509a6786847684cf070c10381c484cb4d7c5fe4263a3ce03ba130c2db1395097e00280ba84b343d40034099838e0262001c00314d1031e00180c68273000c09c40618006018212ac00328e10946001845e849f000c231424b80062cf2073c00301cd019e00180668193000c0644245800629b211dc0031ad508de001922e839f000c0e7423580062eca117c0031a5508a600193a0844f000c9b2421f80063af210ec0032675086e0019030842f000c826421180063ce2107c003071508260018898840b000c9ce4203800624c20ffc003123907de001896c83d7000c58941df80062dba0e6c00315b507260018b00838b000c54b41c380062b420ddc003168d06e60018b2c835b000c5a941a78006260a0d0c003138d065600189e28327000c561418d80062ada0c5c00314c506160018a7082fb000c45c417780062ac20b7c0031681052e0018b60825b000c592412180062dea08ec0031725043e0018b0c81f7000c54240f580062412077c00315f5036600189be819b000c4d940c38006289a05ec00313d902ee0018a44815f000c54e40ab80062942052c00314f902560018a0080fb000c4d2404d8006285201cc003146d009e00189d080431a4c03e40178646440a00ad3f5000d004625c8006801f1a3481d821d074e0ccc10e824322f9000e00780211406000c42d8201002e04b40088013105a20cc0c28a38801f005c00a8003009a001c0078a530043000c00b8021009a000c0108017002a001c29685871f7e40ec10e863d247a17d40614021800a000c42d8039002e00540108971012a001c296933504a6284a010c00310b633a41008017002a151c0138095004228f49c682350bea064a013c039000600542a3903312de25dc3178026812b059405e4039802a00e431482a913ed00e600180150a46009e90f88dc8007000c00980168007000c5358697004e25fc00a80051482148400b8a33038e04b446e90ef250a2a52013c00314d6005400191c90072001c013801710960cfc44a4039804e441441a87fb0006001452080150a5a1412013c4ed0029) (ReplayFast.packedGroup 6 0x511404a808101621bac8428061017502c603086cd010202cc0d38013000a087c12781c280c3020421e851d0c5e1b34059801301c206fc0e980b102da093c09c818d00fa01840ab8b9c81c3020437584ef0225037604e81a6818f511404040c19442148408740818026020431880810c6a031c04080c10006086c0c940c78c660202060c0050022188c18686350181020600280812686086c05580bb030a062c9f09114818308ec0844081a96a016a039c0112226021ca6f812880b7016c08d83c9051e319a02dc11b01c20134a2283c90b16001419b905500e6533c8aa885b01ba080410d8dd90992049c272808124ca06d416d830d239e081402d82e50efa1e1476987fb0a0a073a040c04d0792162ca6791550992139409380dd0436216c100863d000a18e412280fd025e04540d3837b0c2a473c17282f700b608140634073823603841e494cf04ae046c82a80e1288a046c02680050b0e4384873821b01020c3415e820510b61cf47ea823304020f242c594cf22aa4c2c31c909322a609147c380c1025e499415980731b9605548928f4928f618fc09640c1824e2e8c08a91cf0c4e03040b081570341020642d82010792162ca679155000a061c16d84c9024e4994272812f022a069c09491cf05ca14a402d81610f0a45fc04041238532052a070c11b07920014070863d0c62161c42d873d21ce3dd47e981ef241e061c43080db00264c6a070c1b10236048c42d8f75040218c477d83c9000a04d41098fd31fe607c424681a301c2061c10d812704de05ae10f91cf009904d6002811b10b63dd42c386310792483c0c381a300261f2a091c11b0246216c7ea873c8247048c08d813510b5050e25d84c8826b046c2d285a71eea0f24002873d21ce3f4c907892d030e081415e830f1d823ac466e844904bd048e82a811b830a050c9a182450156062c6f6825e8213013441380c2820f08fc0088f0c8197288424e810e816f0d0436586d506121e1c3c786f08143028451040ad85e6439c2c3861f054e16c41238467230a005471340a789762e7c0d486db050d02860e380cc81370adc33c929f200a1e6c2fa877f05be080410392df0005017e0aa85290251016e31381ac80af13fc6d240539a6607b43d64029949e14cc904401d83b60e0a007c02905a6447c00e85cd001e045402d8056801f0074806824306664e242e68ecb05a6447c31a80530052003c1778fef20de02dc134400f803a4034121833327124b5c026800f1f8633ea007c01d0b9a080480682d3223e0ccc765863500a6000c01481a702360bfc5fb805700be041c123821d001e16343038fd717761e4200ec029003a029c04d8264803b00a400e82d3223e090c19993890c6a14e402b8123023604d41658ec480af0b4c88f824306664e2431a85390472074476280b702690076169911f1d96090c31a853900520bbc00e8115045201541ae82e303a10076169911f04860ccc9c486350a7200a402b801d0066059c05080ad01a2032a050c6350a72015c01982d3223e048c00e8ecb04860ccc9c480530052028481a8117085a187424384910c6a14e48c9913520421bb41768003021215cc7d48607249904262bb8409080e0c642c24057848600a4199805702d62c8c5eb405785a6090c76582ef0c6a003c11c805700fd014e31c8029066614e4121829f29a20424029424785e6118211fc03117ee3ca2104c0050b0e216c9078fd31eea418c0d1873c840730d427f8c38806f4a6c6ea803683b3082410141b9873a45320d5c9fd13e627940e5825b144506560e281c3021e06b40dc81cb056e096a0c9c04d012a02ec0d5818a8103065404081a080a7161c02941618c4e043a07bc285141d02a60e68a2d015e0adc2d9409d802a18c40464015811a027410080f7005214e42c385b107aa49ec00a83350152437409781a88153023404e82010a72161c2d883d524f603dc0b08014813b02a43148013011a00540548335000a064c28e81b902960b4c04e81d902aa1fa442b81bb0a1214cc34f842101d21b820c9c0150d9a02a419a819301de05bc34986d505a607620c9d221011a00a429c86ed002a0cd41238193047d05860b081a883271a4c0c9808d005214e4335813104a241fc80b4251802a02a419a809d02aa07643f482930a05076615b87a30eea0762123d2210dda005436680a9066a1b543ba8247024e473c0c982c104ba0cfc8af4247a442005404680290a720cd411fd487047e43740b08587035108fe00e83d521ee13442d88573246508be01880350b2a06a2046c0130119022e04582f68227044c2bc41d9a2c209720d4c037049235ec0d2c61f0347123443041898c5a1a44103826728960732089c4852139032e430906e815300a404a409d856e0cb41948233067e4efa00ac165002a022c06580d301aa008c1288eed2079005619a86dd002a02a4143809d02261a2c0c48329065a00dc152929882270cd40cb809d050e00a400382f70ace15b417981a503461c9c8ce8c61006e044c7ed8296832f1a1c344889d05ed02a616c8258802b0cd436e80a9002a0b9c12882f709264ed2054c335048e0cb4195868928cd005604e8335050e02a43938c61202e00dc196801518763b6a054c0730dd9027616b82db05ed02360148008808b0cd49ed816500220bdc1438f5305b64312014c335008a))) (q (q (ReplayFast.packedGroup 6 0xc05280a980b630fa052c4f101434654001409d83f6313413c409ba0ca301c182408d89e6000a043c6d7002209a4043405f80060044264805f067604bc01391370dae1acc046826d0b52021e0fd8086811b004402f833b0262009c134808703f6250a043c05b20360a047a7806d000d017e68f8002808b016c51c808114ca285c043805f130a026c0468099008a049c51481cb02e2096a04dc6cd008a344a04cc05b010e280c51c8a170d260204532808d028a13940e58099000a291a04cc5210c5e45d2022c05b0089023602d8a5301022994295851b010e28e427481710abd017e02d80871406294c50b8a39010229940e38523025613a404c805f0cf21e1417040878006285c0408a65011a26140438324811b000c02d8a531472285c349808114ca072c274808d008a00446898cf5148e1a941df82691361023602d808114ca294c2748a390396285c34986cd0a3614ac88d9261148e0efc535408b80b6085407181710586385a040c00301160204366801109920eb40a281270cf202545358f6714de42ec403878705c2285a040c003012a1b9c5358005148e18ac50b8081226e038c7b38a6f011a0aa204acb090005023600180050339022e27880028103016c00189850a4a10f409582230c06020453787f1235608045fe8a28810f016c0028a470a4a28e40e0812b0c561a4c52984e900be1e149d5883e8103016c51c8597042a280c756817105862eac0bf405f8e921fec1398d1d12a6017a03ec05b157605ec559407b80b6371484e40718d3a1a7c527406780061394203840d1d090186020807680b7460c001404d9d1e05446ee4039831e076a010c27d230100567008dd70cae380a009c003152a3d548d689fd0d22000c7aa91210636500424e82ae801f1b346979150801304f49504003801e000c004817d0625003e007801300064a54004400f8026000c00481850b7a2bdc122800f049618fc03340098072000c004801121ca00540d38021043e013407b820f02461a4c36586d50f46089c94f404d800601341298244809b008400a804d034e0734507807d01de14c40e391bf2819013610f81a700061a4c026921f17cd013634980030026052c0bb811d0192026c09d40158006216c7ba8003001200541e48186802b00240088003004e18c400a4027810e022a00ac021002a086c1008013025e049c00480110006313492c821705860f2487285ab1cbe06544c78e65088e05aa010c009000618dc1e780ac801308d400485f520aa000a004c009000618c4104892c80130014030824501fa0814004869301de03dc9e640098d9a00140268009013a008425a820501ba016a010c1cd03be0084013406184a6000a02dc7eb0e0601c4693842101d2000a026c003015e02940e28177096a1a4c28e85330d3e0182004c1850006013402d800903d6063434f84b50a661a4c030cb91044a01c2004c6cd00260d0405491ef0d26002202dc04d015e03ec052869323dd01360098003034e147402680af038a03ec07380a50d3e14cc5f28f4b059e0804934404d8a3a02ac28e81a70006002404a820117ca02dc0dd4009839a14cc5b240038006001401c81850012013402d808d00c21474133810f012a070a030c1850012018402d808d054600e4001869123de030a030c04d00b6023415180090072061400280030376020405781eb039a14740c48826809b013403d82a300120184009800f046d01ee0048005016618d429c8063239a02fc1dc8595201e09040d24009800a087400480130022001405081a703b201ec05880bf03c902c60088c5280f709140c280390026003c05081a7067602c403d804c816300440d3800503b2061405880030182473405f83ad18a6091418c858121a1028605e80a1031600448e683b9075a13bc67b818500721b2c00186350a7202ec8c98318817b02840c280030d96004c007801101ea288427791cd19ee0eb41dc90ab018d0286009800f00720614365800500061a442a386ed017a09540658f4d226e028205ec039030a1b2c1a0803900061a449fb40bb8d221b5441e91510f1e03b205bc2b7010500e60098038810304841a081ea80c3004c007821b034e000c34880b700c20204096934d03d502de0018691002628b406c816f05220722059c01303c902c600980b10012079402d40b1830a02f400180cd016202ec12240b1819a016c059801303fe02c2059c0cd000a02cc02d800906760134001869118a6087405b81d9017d0336002805b00c6002205ec00900b600140318005043a02cc026805b000644a415f91cd024e0eb41dc879923561e0c0ec8805017a49e4063d193048902f602680b32252049c3cc877f0f361e1438291cd09de14a41eb80130bea035c909857700ea06fca3c815309aa28b205dc0ff239902ce02d808d018502ae002810e812b3ebc3be8ed3068220540aa80ab0d3e3d2c29485330251020e55580830a5214cc0aa812880b7004c004800f000a069c10e805b009a018406180030d22086c36a8d4b0309020636a878f0dfa3cec0ba8f9c80c3004c007821b034e02f410880cd0c6a03c202dc013001e08740d3821b01b2072402682cf02563c3a004c0090027004c026805b0b1a031c0308011010202cc05d8169043e069c04a40bb80b601840088081238a02c662980be812b086c12740618102) (ReplayFast.packedGroup 6 0x198c51d4039882a04e47598cdb1d723adc26e84451475001e01a808d0156000c7b8812b1f16025400284c907e6011461d80071be63acc75c84dd1496072c04740078d96051c5d28deb1bea13645258a3b011e2934290852d0c560c240038a1d02aa05947de8978806b00cc05580031f163e0406f80d1011a3dc409594e1027a013c79280951aea358c6a08c73015a05cc097894302ea00d400e8d7100721c547cb803b18c602740c58d4e8077004426290a11ade00bc6bb4039a03a353c10a8e4b049a131404880471add007601980ab0006013c04694e112860b5401a81751f1603440678f71025604f400283ff07e6034c01d80f70992019c03986d7254208bc0664003803a02ac001813d17c5000e00e80ab0066046c01c800323d630f40888c39008a1b7c1758c2e822302340a180bf18763d3c0648c22800702ac04a803323ea023420e8ddb01de03d405f91f1000500e60468c370072051c6014039982e046c0468c370066030c41d8039024205cc098810f17ea250c08881b302c2078460e828904421d6c3af87371e2a057485190a11871046e0468c37012a0014078811b029202045e785290bea34bc8868a4f09b230c40a1c48f01a70fac820814280cf02ac04694e1009e08b44a18b9f0726464a001c03305d2469400e8c1d011a30dc00280ab05e22f8c00180d3019e036c11583a31862105c26c805d030e250c64d8278800700cc17582f105d24694046801d015608c47e880350712481400884c51bb646e400183eb180e0344090820300ce52445ec405b80b606aa03fc05b00fd062e02d92108313016c93a418780b646b200bc05b002d000e2098002830b016c0ee417f80b650020bec05b063505ee0ce800282e3016c0b841778006016c69c417580b649620b7c05b13f905b602d941282d7016c138416980b63fba0b1c05b1795058602d882882af016c8db415380b651420a7c05b204d01be02d806e829722940014149988e000a09dc05b0e7d04e67428002826f016c4f9413580b62e6a096c05b211904ae675800282473cd4001402380b6008a090c05b24590476a2b800282373d9c001410f80b64f6a085c05b27fd042602d91028207016c7f640ff9ed2000a07ecf21000503ee783800281ef1b0400140f58d76000a078c6e7000503be35b800281db1ad400140e98d66000a073c6a50005038e351800281c3016c57e40dd80b628aa06cc05b1575035e02d8b28819b016c1ab40cb80b62cea064c05b0591031e02d81d68187016c0ed40c180b62b0205fc603000502f602d82c28177016c51840b980b628d205bc605000502ce35f800281631b1c00140758d8a000a01fc6bd000500ae262841e803b000c00e803f015613cc001805b0d4a3cd403a841f083a01742628399236a3fbc01590670d1a00ee61483a2803b000c00e80b1007e02ac01986a51e6a02dc01d82ed016502de02d81db2242374a01dce331cde0a540b980b9217a32f405b803b0e121c2c7c2871325a608840488e1503c23b7205cc0030332374c27981511ce902de85e8cbd007601da058c003003a00cc05882f1016713cc05940b1807e01d4055803305d202dc05884c50bbe484a058c00300ea00fc05840b7800647c426280b189e6107a01fc003003a02ac01986bf0c0600fc05882f10166016c03a8fef053a47c411884c5006a3f2a059ce750292358a058c00300661afc059403f8006180c30285f5003a00fc05885f1103219a4333862514ce02d631f80448163284c508862523da446201fc03f03c602c43a987551f0a1c2c03b80b9044102c602d800303c600fc30280330d7e17d400e80b1041a28cc1268629058606dc8028e75037e155c67589e48163000c02d81e3007e00cc35f85f5003a1894058820b049a0b0c73a866910421e8c503815106c502c600186250bea007433488190efe206c01986bf000a180c35d86b700ea47e417080b1075a0b3426491b90022147428d8a3e8163189433488190efe1a449d59130803b007405580b1000613cc05a8e25029204f46a740b581d600fc7bf92288163000c02d8b09000a02ac01991b313264b9410a92591062018c626401d856202ac00e80030c0600cc35d86b709e601d405991a50162132420b868709760c7460386208163000c02d84f300ba0ee426283df0162033c0979359005502ce7248149027a3562058cf6b02c500ae02d91211e46076c6f981491a810076001805b09e601d4055841f083a42241dc84c50d4a3cd436086d900563c4c34680b10bc230a400e40b180b641048c0922d1cf205445cb40af87d6036c11840ad80b64482055c00309e6051405588a5057a3494056819f149502b629980448157000c27984d108162f4400184f3099612f469181491fba339a052c05b0205023e02d8a2c8073016c01c406798063e2c67f406594223394509403d8006016c018823106ae515a019c003014a309c0198de102a202aa019c00300b602b40528c270d4a449409e8fdd004a346c019814f1d3a13d40ed922d291a20a4732803d1d1a0fec1f585db011e3a7a01ec00300b602946138d1b029e3a7427a803d00ca2a1c05a40658006042c01880a5184e0194301860500ce08c497283910002387c14481e3026d02b600180a5184e35a40a480ab89e63a72052c0a51bc2023474e8147029a35a409e8d1a814b)) (q (ReplayFast.packedGroup 6 0x17407780f5080600f40cd812f00960354023810e80973c4c1ae4047a13a4bca021d21301ce048c0b64041831e4d1201ec0c300f60522015c0bf005500ee7388bdb17a6259a015c08d0055005e9de801702e100ce28e8a3e805700ac07180f70db21b5c0ab80f101863b540028f1300c61a32015c0e301ee03c436c818501863b540028f1302da00cc3468f71005500e63658f4d012214c49de808e80671344265940b032205da010c49d01b100760af865900b10036000841701661062003d137152900060468007000203c407e807508061a0c8e640018072011c000804f000e100c2648005002212ec18780728003003401c80b7000e100c1fb85f5004200cc0238497008a000401d803d099200140089223003a01e427c8f111d5500f69dc83b317ce027201dd09f000d00ce00680bc805f27fc15b80b8800f011c0034017830e05fc0be86590519001e073807501621b5c00383f101a6132434381d4800f003407380b1016e085405080bd0066001c00b803d1cd238840bf8005026e127497a4017801a085401080bd0a9e279470e80671c25001e00680e7016202f402082d3005e001c027927705a6039c058804f060e01d436c8613224a0cb2003c2d301b6039c03a86d90dae028400382310606125430c803b057a005c0cb402f814200ba020c0db01ce01d436b80a1001a02f402081fd0576108400e40418312039c03a86d701620034027848d20c2056484c400d808a1b2c02980e70142000405880210bea011c05b8071001a11ac0b480410c7a121c24884930066001400e804d072e010c3708bb91cd2213c42882891002015c269805102060c0c16687df0b7e07a402583dc80a340ec960859500a1015e0798289072e01c4034808f149e0f6c2df87b10f6e3e5c3de8f7d03023304212842924520d0c2cf844122e62daa021c4d500d5010600280410a5200340b480a10042014c0008043003a015c2108e6d00f21252021c00d07ca011c07380750dae014c9ec81d5048606240ac4041801a05a40208483091e00cc0ad8eaa8083003406880410312010c08b8eaa808701040068189000a00340b480d101420084029800100f200cc08b815a8083039c03a800d02d21b5c050805302b21864017c421085a0072006c0a1016a00340178005232d00be07380b1016a00341fb80a1005e0014026402f80a600040508021008e039c05880b5001a0fdc201808b007a018405584d5005e023c52787b90086170438780411cda0ae403b40619d223aac6158e871cd20e4423f80eb00c1022e0238135011502d607380b100a602d46248f8681573a0c0558e88816b039c058840b001502ae26a85c1149d00f60508542801b003401e808b81ce02c405b804700ea1b6436b80532086210483084cc807b0034045841701ce02c405b804700ea1b5c36c8157201e34cc121823d007a02aa028c051043102ae07383cb0772419c4d4408b808e034a006c0e7008e01d436b800d04fa0faa006c2b10066105c1d680e7016202dc0508053001a022c19f8301023a3f72045c625008e028402286cb0f8602e45098a61011616ca029c0ab00a605a46484053816a039c03a86d90dae02c405b8052816b039c05a80b08157039c03a80b10dae1b6405580b5817e4692055c28104fe02fc8d1409d8d96298405c8a1314ce04944ff4093a01e05c203cc047029e427c026801d08fe0e5c2e0842100f21354527408b8aaa008203cc047213e488c7348f111d5601cc000865700c23aa40758411185501ce8d2803a80c3195c2e08ea907ba104420187b918563a1c3878060803b01cc00e909f24463a647c68101020a024a00ec04700e6022c04e8079003a4fb474d40799d563a6430586110c2a01e204ec047013a3d3c7558e990c22516c073912c813b02747a782ab1d55027602391a50462007c01880e700ea02c436b804f1af5022e01980730cb2398c9f68e6880e70134023802109aa293c02b8e6300d600cc91184811e224bdc7368dd10aa218fc5b84057808e013401084d5149e061c02b803300d7153c5254057808e125c9118f1100ae000407292f90512170405b8411080630b474480eb008a34bc0358be080af46948cd80e70f5a01d2026ce6100ae00cc02392231e223a5402686571d2501362088c2502da013202bce61004203cc32f86591d263a5405f804f1df600740008e9108e2153c51f810b00e63a2c21f80571d0637742058151184901ce30a945b1ca639fc0de81e680af1084221843f19863a0c860819100ae3a2c2218cc30bce0512033c4d5030d00860108047817e03ea010c0211d4630ec7a7801d0192427ca1d403b8c3a188436b868100e900860108a4f008a14c45304021808e04d47338067004200ec7528047026a399c027800100e6011407485bf0b86022c048c1870a6205fa045c001026a399c2948bb7176a09348008e591082185412184871d2e042401990610606197409f82cd09f901ce073807480cf14a436b86310c6a182c03a808b030e1a0c299813e809f46942a582ab01ce07e403c86d700e9011e05a8ea6807717d401cc0e7016100860108e8e806b03c42bc401d9e9e44f2003c031005a007c11c82490c35000e055808d000a000c7b88f8b009e3e0409580d1006a001c08c8011098a12ec85088610072007409940398072051c6f58de909b2) (q (ReplayFast.packedGroup 6 0x601f80430012000426884cb08161a1c0128bc88003000426283cb0006002400a935d000a4d140fb4005800600fc004801500024d740028007008602542628e4b08160f2c791802f002602f40af4003800e010c00084c500120ee41e58335025e47042c740018012005407f8095007e001c264800324420cd409891c100022e7c005816b1e520854036900c80172e7c3ff8006800700fc26484bd1fca000c34380431f6a015401f8423082e13240088009000a005404a8007023e044c0a7815f0b9a004a001c03f099212ec0938009002a03fc1ff83f707d60c740018169023e0072004c01501fe00fc02180290992134434584bb1ee2002400691b902420faa004c03f0052132400884bd0d0e13440028007020a01bc004801f005a029a004c03f0052134408284c9018e001c011857a800f001c0408095002a03fc00280e7011a03dc004800700524734008868b09a248c48dc84970d0e129c25d830f013e003c093800b02f646ac512400b8bea002c88685331439003e2fa800f0a3a2b3c559800b15a5003e2fa804507662f9c509400b97c244341a08533011d0026003801501ce023407b8019090a00d4941898e800f023400d84c90052001404680090036002c0738131025e005c0158693002a0254002808d0012001c0058033003613241d6812701ce03dc2fa86fd239e003c8fc805f00b5005e04a8009001600cc00a801b026204bc00280ff0062009c004800b025e04c400d8127002a039c04680f7131e000c50780050042072c0188095159a00cca19854f00be2e9c00b40338d960112018c005011a039c015c9290095006e004800b024e001400a80ff012a0044366801b001e283c28d9433004f2814507802715ea03040868ad8804f283c34889eb1da6009c03e849d00c9009e56e8f9b15a5003e013800f1441009e28d91ab0d261b3450e852b09d2477488d80e080370054003400f8f323cec349818317be28fa005c01501ce023407b84d1099600a40054009802a039c04680f70186002426884cb0017102c25e85a08013002c00a80e7011a03dc2fa8005012a006c7898009075a13141e5934503ee270c346826b0afe003a004c3890726023400a80ff0992108c00683eb015e0624004400b802a039c04680f7000a03fc4c7840324461a2c268800b019a0c2c1c482308033354400ac005008e03c401e802b002a3d3c15e8c3b009a05147c580c9027a057c32f83d2802b00dc015804f008a00c404a86d9008e03c401e803b00a213a4507803900a600541588169232e020c8448a211e4e06bc20e841f01f20e642e686d9008208640f98107003232fa00ac095006200dc022803b00a213a401380f10d3e18943488047008200f400a82692482086400880490c7a00cc5c84015812a00c401b8045007601442748053009e03c4015869f0c4a1a4436c80470dae0a0c13d8f8100ae28fc02c8e01002a195c30a8b910a3a0c1202ccf81049a13a401c80f10db2010401e80ad038205440a6877b01462f54a2580871285015e6eb81511841014e0788a0f017a08540bf93a71c3100e636c804701e21b5c044808502f2055c8d991a9018a2332013c0f1006e0254022803b00a213a401880530022009c01c405394c20c7c51f403b8db203c4020803d0a6214cc4ab8011028a04a418284c919ee449408a839b1ff6419c7fb8087013602f40bf803a80a300dc015804f008a00c43128691008e03c4020803d1d8637ec0bc80ad0bee072c7898a3f14c23b5434684b3002214748f7944b04ea0b74510402b81e20484015404f808a1b2c01b80310d2203c406e80bb09d24452026c0f1007a427c15e8311000500e6020803d002205140948cf7022a012a01bc04501e2292c04786cb0062189434880950db203c402086d7007a072c44f8a3b0a42127413b8309007214a42968a1d1e26096409480110372059c1348cf7006d00c604a8a4d01e200c42748a5e8063011407886cb0062032c06080d70a621a4c4a84031942203c452f86930d96072c67a8a408057011c078803d00564bdc06980a9083900be31a824300fd00a60188145000a0f2c1dc83c9075a00ac026804f024214dc0b184cb028a048485080c302a6429c002816d097a00ac7ee80a902c210742fa80510052015c02c8a3f005e018c0b8402f8d0e014c031862109d200bc0fa8eb480af058405484cb097a3f740a281212142015c0498059984234640a08d6680af05140908161099612f47ee90a1018600ac0298bdb00b2015c807802e80b3018c0b7405791120512029c63f149d00a6014863f0d9a0262028c1450242428436682f5013214cc2968a4a809f00c426586830d0e0514002802b01e2048ca0383e1213a124c02791a50c41013e01884cb0d06048c002814501e2501c03d909d0926036c06a83e1097a3f74345868707960ee418580cd009e0c8c310404f866a128486e404d877200ac1f583f102960482018c3b9005600c41f583ed20ca052409040319ee200c2000c28b0001011e07a8000808703bc000404181da000201fc0b3000100f601f80008063131402e803d0062484c082812d00de04a2018c04105ee000417380ef012a392c01380050bce04f4015804102523c4c02585290a861a3401880970c2e04ec052827904620ecc54a8045061601c419f817b109100f60218001098a) (ReplayFast.packedGroup 0 0x2023400a80e701ed)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31301 : (runProg 6 (evenMask 217) (s31301,get4 s31301 0) p31301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h30 h56 h64 h76 h79 h84 h90 h91 h100 h106 h107 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31301 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,(R (R Z5071 u20 20) u84 84),Z864,Z864⟩,⟨(R u100 Z1855 100),Z6786,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u100 Z2695 100),Z7486,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4119 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,Z5227,Z1127,Z1127⟩,⟨(R u71 Z2007 71),Z6926,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),(R Z7735 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4402,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1388 91),Z5519,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2316,Z7078,Z2316,Z2316⟩,Z3333⟩,⟨⟨Z665,(R (R Z4916 u20 20) u84 84),Z665,Z665⟩,⟨Z1651,Z5821,Z1651,Z1651⟩,⟨(R u57 Z2509 57),Z7291,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5108 u20 20) u84 84),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1871,Z6836,Z1871,Z1871⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7528 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z289,(R (R Z4159 u20 20) u84 84),Z289,Z289⟩,⟨(R u71 Z1165 71),Z5285,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2052 u36 36),Z6964,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3032 57),(R Z7762 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4467 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,Z5575,Z1485,Z1485⟩,⟨(R u62 Z2362 62),Z7158,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3386⟩,⟨⟨(R Z700 u110 110),(R Z4946 u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1698 65),Z6247,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,Z7348,Z2585,Z2585⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1056 117),(R (R Z5142 u20 20) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1927,Z6879,Z1927,Z1927⟩,⟨(R u56 Z2832 56),(R Z7594 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4191 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1229 u84 84),(R Z5346 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2128 121),Z6990,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3118 u122 122),Z7847,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4614 u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1557,(R Z5652 u127 127),Z1557,Z1557⟩,⟨(R (R Z2451 u79 79) u127 127),Z7197,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3451⟩,⟨⟨(R u12 Z770 12),Z5004,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u106 Z1746 106),Z6677,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2632,Z7400,Z2632,Z2632⟩,Z3666⟩⟩,⟨⟨⟨Z87,(R (R Z4050 u20 20) u84 84),Z87,Z87⟩,⟨(R Z1101 u30 30),(R (R Z5173 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1971 u110 110),Z6896,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7690 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4284 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5391 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2212,Z7038,Z2212,Z2212⟩,(R Z3232 u64 64)⟩,⟨⟨Z631,(R Z4672 u127 127),Z631,Z631⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5752 u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2478 u64 64),Z7241,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3505⟩,⟨⟨Z811,Z5037,Z811,Z811⟩,⟨(R Z1790 u36 36),(R Z6754 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2656,(R Z7448 u28 28),Z2656,Z2656⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,(R (R (R Z5077 u20 20) u84 84) u90 90),Z884,Z884⟩,⟨(R u100 Z1859 100),Z6791,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u117 Z2746 117),Z7498,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z5239,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z6931,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),(R Z7747 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z386,(R Z4419 u127 127),Z386,Z386⟩,⟨(R u91 Z1392 91),Z5536,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2321,Z7083,Z2321,Z2321⟩,Z3351⟩,⟨⟨(R Z676 u30 30),Z4923,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1656,(R Z5831 u127 127),Z1656,Z1656⟩,⟨(R u121 Z2541 121),(R Z7297 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z943 u27 27),(R (R (R Z5114 u20 20) u84 84) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1897 u53 53),(R Z6844 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7561,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z293,(R (R Z4164 u20 20) u84 84),Z293,Z293⟩,⟨(R u71 Z1172 71),Z5292,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2067 100),(R Z6972 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3071,(R Z7766 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z443 12),Z4524,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1496 u125 125),Z5602,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2401,Z7170,Z2401,Z2401⟩,Z3424⟩,⟨⟨(R Z704 u110 110),Z4968,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1704 65),Z6337,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2602,(R Z7357 u28 28),Z2602,Z2602⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z6884,Z1937,Z1937⟩,⟨(R u117 Z2863 117),Z7623,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4223,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5365 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z7003,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,(R Z3123 u122 122)⟩,⟨⟨(R u12 Z555 12),Z4623,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1574 u27 27),(R (R Z5724 u107 107) u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2455,Z7201,Z2455,Z2455⟩,Z3456⟩,⟨⟨(R u12 Z775 12),(R Z5011 u127 127),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z6731,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2640,(R Z7413 u28 28),Z2640,Z2640⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4067,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,(R (R Z5181 u20 20) u84 84),Z1106,Z1106⟩,⟨(R Z1976 u110 110),Z6900,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7694 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4294 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1369 91),(R Z5397 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u12 Z2249 12),Z7049,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z646 u79 79),(R Z4706 u127 127),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1635,(R (R Z5795 u107 107) u127 127),Z1635,Z1635⟩,⟨Z2487,(R Z7252 u28 28),Z2487,Z2487⟩,Z3524⟩,⟨⟨(R u1 Z827 1),(R Z5046 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1797 100),Z6762,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2660,Z7463,Z2660,Z2660⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R (R (R Z5082 u20 20) u84 84) u90 90),Z909,Z909⟩,⟨(R u100 Z1863 100),Z6802,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u117 Z2757 117),Z7510,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z268,(R (R Z4135 u20 20) u84 84),Z268,Z268⟩,⟨(R u7 Z1143 7),Z5260,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),Z6941,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7751 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4435 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z5551 u107 107),Z1447,Z1447⟩,⟨Z2339,(R Z7097 u28 28),Z2339,Z2339⟩,Z3372⟩,⟨⟨Z680,Z4931,Z680,Z680⟩,⟨(R u1 Z1663 1),(R Z5846 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z7314,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R Z5120 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1903 117),Z6864,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7578 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z297,(R (R Z4171 u20 20) u84 84),Z297,Z297⟩,⟨Z1182,(R Z5312 u127 127),Z1182,Z1182⟩,⟨(R Z2080 u120 120),Z6978,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7816,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),Z4548,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u126 Z1530 126),(R (R Z5624 u107 107) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2407,Z7181,Z2407,Z2407⟩,Z3430⟩,⟨⟨(R u7 Z714 7),Z4974,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1735 u36 36),Z6513,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2611 u122 122),Z7382,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1079,Z1079⟩,⟨Z1949,Z6888,Z1949,Z1949⟩,⟨(R u56 Z2881 56),Z7641,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4251 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1245 57),(R Z5371 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z7021,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u12 Z564 12),Z4644,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1581,Z5732,Z1581,Z1581⟩,⟨Z2461,Z7211,Z2461,Z2461⟩,Z3475⟩,⟨⟨Z799,(R Z5027 u107 107),Z799,Z799⟩,⟨(R u106 Z1756 106),Z6743,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2645,(R Z7434 u28 28),Z2645,Z2645⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1115,Z1115⟩,⟨(R u7 Z1986 7),Z6911,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),Z7714,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4312 u90 90) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1375 91),(R Z5403 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2280 106),Z7056,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3318⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1640,(R (R Z5801 u107 107) u127 127),Z1640,Z1640⟩,⟨Z2498,Z7273,Z2498,Z2498⟩,Z3531⟩,⟨⟨(R u65 Z845 65),(R (R Z5059 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1847 100),Z6772,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2664,Z7474,Z2664,Z2664⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5102 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1867 100),Z6823,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7519,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z284,(R (R Z4140 u20 20) u84 84),Z284,Z284⟩,⟨(R u7 Z1149 7),(R Z5277 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2033 56),Z6955,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z3020 57),(R Z7756 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4447,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1471 u30 30),Z5561,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7125,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3380⟩,⟨⟨Z689,(R Z4939 u90 90),Z689,Z689⟩,⟨(R u65 Z1689 65),(R Z5868 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z7334,Z2576,Z2576⟩,Z3614⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R Z1047 u53 53),(R (R (R Z5126 u20 20) u84 84) u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1914 117),Z6875,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 Z2816 126),(R Z7590 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4184 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u56 Z1202 56),(R (R Z5339 u90 90) u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6982 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3114,Z7843,Z3114,Z3114⟩⟩,⟨⟨(R u12 Z500 12),(R Z4595 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u126 Z1542 126),Z5630,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2425,Z7188,Z2425,Z2425⟩,Z3445⟩,⟨⟨(R u7 Z722 7),Z4983,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 (R u100 Z1740 100) 106),(R Z6557 u28 28),(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨Z2620,Z7392,Z2620,Z2620⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3899,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1092,(R (R Z5167 u20 20) u84 84),Z1092,Z1092⟩,⟨Z1957,Z6892,Z1957,Z1957⟩,⟨(R u56 Z2888 56),(R Z7648 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4278 u90 90) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R (R Z5384 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z7026,Z2198,Z2198⟩,(R u126 Z3203 126)⟩,⟨⟨Z615,Z4651,Z615,Z615⟩,⟨Z1606,Z5741,Z1606,Z1606⟩,⟨Z2469,Z7222,Z2469,Z2469⟩,Z3498⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5031,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1779,Z6748,Z1779,Z1779⟩,⟨Z2649,Z7442,Z2649,Z2649⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4097,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1123,(R Z5201 u90 90),Z1123,Z1123⟩,⟨(R u7 Z1993 7),Z6921,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2944 57),Z7728,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4386 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1381 91),(R (R Z5411 u90 90) u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2297,Z7071,Z2297,Z2297⟩,Z3324⟩,⟨⟨Z657,(R (R (R Z4912 u20 20) u84 84) u107 107),Z657,Z657⟩,⟨Z1644,(R (R Z5810 u107 107) u127 127),Z1644,Z1644⟩,⟨(R Z2503 u110 110),Z7287,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3547⟩,⟨⟨(R u65 Z853 65),(R (R Z5065 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1851 100),Z6778,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2668,Z7482,Z2668,Z2668⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z869,(R (R (R Z5072 u20 20) u84 84) u127 127),Z869,Z869⟩,⟨(R u100 Z1856 100),Z6788,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u100 Z2700 100),Z7487,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4122 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,Z5229,Z1128,Z1128⟩,⟨(R u71 Z2010 71),Z6928,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),(R Z7741 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4414,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1389 91),(R Z5533 u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2318,Z7079,Z2318,Z2318⟩,Z3335⟩,⟨⟨Z667,(R (R Z4919 u20 20) u84 84),Z667,Z667⟩,⟨Z1652,Z5823,Z1652,Z1652⟩,⟨(R u57 Z2515 57),Z7293,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),(R (R Z5109 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,Z6837,Z1893,Z1893⟩,⟨Z2772,Z7549,Z2772,Z2772⟩⟩,⟨⟨Z290,(R (R Z4160 u20 20) u84 84),Z290,Z290⟩,⟨(R u71 Z1167 71),Z5286,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2057 100),Z6965,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z3046 121),(R Z7763 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4518 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,(R Z5576 u127 127),Z1487,Z1487⟩,⟨(R u62 Z2364 62),Z7163,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3388⟩,⟨⟨(R Z701 u110 110),(R Z4947 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1700 65),Z6271,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2586,(R Z7353 u28 28),Z2586,Z2586⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1058 117),(R (R Z5143 u20 20) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1928,Z6880,Z1928,Z1928⟩,⟨(R u56 Z2833 56),(R Z7595 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4199,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5350 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u106 Z2166 106),(R Z6994 u28 28),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3119 u122 122),Z7849,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4618 u107 107) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1563,(R Z5719 u107 107),Z1563,Z1563⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z7198,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,Z3452⟩,⟨⟨(R u12 Z771 12),Z5005,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u106 (R u100 Z1749 100) 106),Z6713,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨Z2633,Z7405,Z2633,Z2633⟩,Z3670⟩⟩,⟨⟨⟨Z88,(R (R Z4052 u20 20) u84 84),Z88,Z88⟩,⟨(R Z1102 u30 30),(R (R Z5176 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1972 u110 110),Z6897,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7691 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4285 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1312 u28 28),(R Z5392 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2215,Z7042,Z2215,Z2215⟩,(R Z3233 u64 64)⟩,⟨⟨Z632,(R Z4690 u127 127),Z632,Z632⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5790 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2480 u64 64),Z7243,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3506⟩,⟨⟨(R u1 Z814 1),Z5040,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,Z6759,Z1791,Z1791⟩,⟨Z2657,(R Z7449 u28 28),Z2657,Z2657⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3787,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z885 u20 20),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1860 100),Z6792,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u117 Z2748 117),(R Z7502 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z5241,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z6932,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R Z7748 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,Z4425,Z387,Z387⟩,⟨(R u91 Z1393 91),Z5537,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2332,Z7084,Z2332,Z2332⟩,Z3352⟩,⟨⟨(R Z677 u30 30),Z4926,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1657,(R Z5837 u127 127),Z1657,Z1657⟩,⟨(R u121 Z2542 121),Z7300,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z954 91),(R (R Z5116 u20 20) u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1899,(R Z6845 u28 28),Z1899,Z1899⟩,⟨(R u62 Z2789 62),Z7564,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z294,(R (R Z4166 u20 20) u84 84),Z294,Z294⟩,⟨(R u71 Z1174 71),Z5296,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2069 100),Z6973,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z3092 u64 64),(R Z7767 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u12 Z452 12),Z4527,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1497 u125 125),Z5603,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2402,Z7171,Z2402,Z2402⟩,Z3425⟩,⟨⟨(R u7 Z707 7),Z4971,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,Z6359,Z1706,Z1706⟩,⟨(R Z2607 u122 122),(R Z7359 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1070,Z1070⟩,⟨Z1939,Z6885,Z1939,Z1939⟩,⟨(R u117 Z2864 117),Z7627,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4227,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5366 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7010,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u12 Z557 12),Z4624,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1578 u27 27),Z5725,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2456,Z7203,Z2456,Z2456⟩,Z3458⟩,⟨⟨(R u12 Z777 12),(R Z5021 u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z6733,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2642,Z7420,Z2642,Z2642⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4071,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1108,Z1108⟩,⟨Z1977,Z6903,Z1977,Z1977⟩,⟨(R u57 Z2936 57),(R Z7695 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4306 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1372 91),(R Z5398 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u12 Z2252 12),Z7050,(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z647 u79 79),(R Z4730 u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1637,(R Z5796 u107 107),Z1637,Z1637⟩,⟨Z2489,(R Z7253 u28 28),Z2489,Z2489⟩,Z3527⟩,⟨⟨(R u1 Z828 1),(R Z5050 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1817 u107 107),Z6763,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2661,Z7469,Z2661,Z2661⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1864 100),Z6803,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u117 Z2758 117),(R Z7512 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z269,(R (R Z4136 u20 20) u84 84),Z269,Z269⟩,⟨(R u7 Z1145 7),Z5261,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),Z6942,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7752 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4439,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z5557 u107 107),Z1461,Z1461⟩,⟨(R (R Z2342 u110 110) u125 125),Z7107,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3373⟩,⟨⟨Z681,Z4932,Z681,Z681⟩,⟨(R u1 Z1666 1),(R Z5852 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7322 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z5121 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u117 Z1905 117),Z6866,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7583,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z298,(R (R Z4172 u20 20) u84 84),Z298,Z298⟩,⟨Z1184,(R Z5329 u90 90),Z1184,Z1184⟩,⟨Z2083,Z6979,Z2083,Z2083⟩,⟨Z3102,Z7823,Z3102,Z3102⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4550 u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1535 126),Z5625,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2413,Z7182,Z2413,Z2413⟩,Z3437⟩,⟨⟨(R u7 Z716 7),Z4977,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6515,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2612 u122 122),Z7383,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),Z1082,Z1082⟩,⟨Z1950,Z6889,Z1950,Z1950⟩,⟨(R u56 Z2882 56),(R Z7645 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4259 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5372 u90 90) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2191,Z7023,Z2191,Z2191⟩,(R u62 Z3191 62)⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4646 u127 127),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u91 Z1584 91),Z5736,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2463,Z7212,Z2463,Z2463⟩,Z3488⟩,⟨⟨Z800,(R (R Z5028 u107 107) u127 127),Z800,Z800⟩,⟨Z1757,Z6744,Z1757,Z1757⟩,⟨Z2646,Z7439,Z2646,Z2646⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4087 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R Z5197 u90 90),Z1118,Z1118⟩,⟨(R u7 Z1987 7),Z6912,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),Z7715,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4371,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1376 91),(R Z5406 u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 (R u100 Z2282 100) 106),Z7062,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,Z3319⟩,⟨⟨Z652,(R (R Z4907 u20 20) u84 84),Z652,Z652⟩,⟨Z1641,(R Z5805 u107 107),Z1641,Z1641⟩,⟨Z2499,Z7275,Z2499,Z2499⟩,Z3533⟩,⟨⟨(R u65 Z847 65),(R (R Z5060 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1848 100),Z6773,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2665,Z7479,Z2665,Z2665⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R Z5104 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1868 100),(R Z6829 u28 28),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7520,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z285,(R (R Z4146 u20 20) u84 84),Z285,Z285⟩,⟨(R u71 Z1158 71),(R Z5278 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2038 56),Z6957,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z3021 57),(R Z7758 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4462,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1472 u30 30),Z5564,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2351 62),(R Z7132 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3382⟩,⟨⟨Z690,(R Z4941 u90 90),Z690,Z690⟩,⟨(R u65 Z1692 65),Z5971,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,Z7337,Z2581,Z2581⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1049 u53 53),(R (R (R Z5139 u20 20) u84 84) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1919,Z6876,Z1919,Z1919⟩,⟨(R u126 Z2818 126),(R Z7591 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4186 u20 20) u84 84) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1203 u20 20),(R Z5341 u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6986,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3115,Z7844,Z3115,Z3115⟩⟩,⟨⟨(R Z519 u27 27),(R Z4598 u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u126 Z1546 126),Z5632,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2429,Z7189,Z2429,Z2429⟩,Z3446⟩,⟨⟨(R u7 Z723 7),Z4984,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1741 100),(R Z6563 u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2623,Z7396,Z2623,Z2623⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3903 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R (R Z5170 u20 20) u84 84),Z1095,Z1095⟩,⟨Z1963,Z6893,Z1963,Z1963⟩,⟨(R u56 Z2890 56),(R Z7649 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4279 u90 90) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R (R Z5388 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,Z7027,Z2204,Z2204⟩,(R u126 Z3208 126)⟩,⟨⟨Z620,Z4665,Z620,Z620⟩,⟨Z1614,(R Z5742 u127 127),Z1614,Z1614⟩,⟨Z2472,Z7224,Z2472,Z2472⟩,Z3500⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5034,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R Z1787 u36 36),Z6749,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2651,Z7443,Z2651,Z2651⟩,Z3719⟩⟩,⟨⟨⟨Z194,Z4099,Z194,Z194⟩,⟨Z1124,(R Z5202 u90 90),Z1124,Z1124⟩,⟨(R u7 Z1995 7),(R Z6922 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z7729,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4387 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1384 91),(R (R Z5417 u90 90) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2299,(R Z7072 u28 28),Z2299,Z2299⟩,Z3326⟩,⟨⟨Z659,(R (R Z4913 u20 20) u84 84),Z659,Z659⟩,⟨Z1646,(R (R Z5816 u107 107) u127 127),Z1646,Z1646⟩,⟨(R Z2504 u110 110),Z7288,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3548⟩,⟨⟨(R u65 Z854 65),(R (R Z5066 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1852 100),Z6779,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u56 Z2671 56),Z7483,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,(R (R (R Z5074 u20 20) u84 84) u90 90),Z873,Z873⟩,⟨(R u100 Z1857 100),Z6789,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u100 Z2706 100),Z7488,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4123 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z5233,Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z6929,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),(R Z7743 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4416,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1390 91),Z5534,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2319,Z7080,Z2319,Z2319⟩,Z3337⟩,⟨⟨Z670,(R (R (R Z4920 u20 20) u84 84) u127 127),Z670,Z670⟩,⟨Z1653,Z5826,Z1653,Z1653⟩,⟨(R u121 Z2535 121),Z7294,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z5110 u20 20) u84 84),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z1894 u53 53),(R Z6841 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7557,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z291,(R (R Z4162 u20 20) u84 84),Z291,Z291⟩,⟨(R u71 Z1169 71),Z5290,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,Z6969,Z2058,Z2058⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7764 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z436,(R Z4519 u107 107),Z436,Z436⟩,⟨Z1490,(R Z5586 u127 127),Z1490,Z1490⟩,⟨(R u62 Z2368 62),Z7164,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3390⟩,⟨⟨(R Z702 u110 110),(R Z4950 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1701 65),Z6329,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2590,(R Z7355 u28 28),Z2590,Z2590⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1062 117),(R (R Z5146 u20 20) u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,Z6881,Z1931,Z1931⟩,⟨(R u56 Z2834 56),(R Z7596 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4203,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5351 u90 90) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u106 Z2171 106),(R Z6996 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3120 u122 122),Z7851,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4619 u107 107) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1568,(R Z5720 u107 107),Z1568,Z1568⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),Z7199,(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,Z3454⟩,⟨⟨Z773,Z5006,Z773,Z773⟩,⟨(R u100 Z1750 100),Z6719,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2634,Z7407,Z2634,Z2634⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1103,Z1103⟩,⟨(R Z1974 u110 110),Z6898,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7692 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4287 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2242,(R Z7043 u28 28),Z2242,Z2242⟩,(R Z3234 u64 64)⟩,⟨⟨Z635,(R Z4691 u127 127),Z635,Z635⟩,⟨Z1633,(R Z5791 u107 107),Z1633,Z1633⟩,⟨Z2485,Z7244,Z2485,Z2485⟩,Z3517⟩,⟨⟨(R u1 Z817 1),(R Z5041 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1792 100),Z6760,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2658,(R Z7450 u28 28),Z2658,Z2658⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1861 100),Z6794,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u117 Z2749 117),Z7506,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z247,(R (R (R Z4128 u20 20) u84 84) u90 90),Z247,Z247⟩,⟨(R u7 Z1139 7),Z5245,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z6934,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7749 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4427,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1427 91),Z5540,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2334,Z7088,Z2334,Z2334⟩,Z3353⟩,⟨⟨(R Z678 u30 30),Z4929,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1658,Z5841,Z1658,Z1658⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7301,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z958 91),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1900 117),(R Z6847 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 Z2790 62),Z7565,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z295,(R (R Z4168 u20 20) u84 84),Z295,Z295⟩,⟨(R u71 Z1175 71),Z5301,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,Z6975,Z2071,Z2071⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7768 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z454 12),Z4528,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1498 u125 125),Z5606,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2404,Z7175,Z2404,Z2404⟩,Z3427⟩,⟨⟨(R u7 Z710 7),Z4972,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,Z6395,Z1712,Z1712⟩,⟨(R Z2608 u122 122),Z7365,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1076,Z1076⟩,⟨Z1945,Z6886,Z1945,Z1945⟩,⟨(R (R Z2876 u120 120) u127 127),Z7630,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4228,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R Z5367 u90 90),Z1235,Z1235⟩,⟨(R (R u106 Z2186 106) u122 122),Z7016,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u12 Z559 12),Z4627,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1579 u27 27),Z5726,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2458,Z7204,Z2458,Z2458⟩,Z3469⟩,⟨⟨Z782,(R Z5022 u107 107),Z782,Z782⟩,⟨(R u100 Z1754 100),Z6737,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2643,(R Z7424 u28 28),Z2643,Z2643⟩,Z3679⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4078,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1112,(R (R Z5185 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u7 Z1981 7),Z6905,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2937 57),(R Z7696 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4310 u90 90) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1373 91),(R Z5401 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u12 Z2261 12),Z7051,(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R Z649 u79 79),(R Z4732 u127 127),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1638,(R Z5797 u107 107),Z1638,Z1638⟩,⟨Z2490,(R Z7254 u28 28),Z2490,Z2490⟩,Z3528⟩,⟨⟨(R u65 Z840 65),(R Z5056 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1845 100),Z6766,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2662,Z7470,Z2662,Z2662⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1865 100),(R Z6808 u28 28),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u117 Z2761 117),Z7517,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z270,(R (R Z4138 u20 20) u84 84),Z270,Z270⟩,⟨(R u7 Z1146 7),Z5262,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2024,Z6947,Z2024,Z2024⟩,⟨Z3018,(R Z7753 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),Z4440,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),(R (R Z5558 u107 107) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7112,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3375⟩,⟨⟨Z683,Z4935,Z683,Z683⟩,⟨(R u1 Z1668 1),Z5855,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7329,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R (R Z5122 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u117 Z1909 117),Z6869,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7588 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4182 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u56 Z1191 56),(R Z5332 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2095 57),Z6980,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3104,Z7827,Z3104,Z3104⟩⟩,⟨⟨Z493,(R Z4551 u127 127),Z493,Z493⟩,⟨(R u126 Z1536 126),Z5626,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2415,Z7184,Z2415,Z2415⟩,Z3441⟩,⟨⟨(R u7 Z719 7),Z4980,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1738 u36 36) u42 42),(R Z6553 u28 28),(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨Z2613,Z7390,Z2613,Z2613⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R (R Z5165 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1951,Z6890,Z1951,Z1951⟩,⟨(R u56 Z2884 56),(R Z7646 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4263 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5382 u90 90) u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2194,Z7024,Z2194,Z2194⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z599,(R Z4647 u127 127),Z599,Z599⟩,⟨(R u91 Z1590 91),(R Z5737 u127 127),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2465,(R Z7217 u28 28),Z2465,Z2465⟩,Z3489⟩,⟨⟨Z804,Z5029,Z804,Z804⟩,⟨(R u106 Z1758 106),Z6745,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2647,Z7440,Z2647,Z2647⟩,Z3692⟩⟩,⟨⟨⟨Z141,Z4091,Z141,Z141⟩,⟨Z1119,(R (R Z5199 u90 90) u107 107),Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z6919,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z7723,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4379,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1378 91),(R (R Z5407 u90 90) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u100 Z2285 100),Z7064,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3320⟩,⟨⟨Z653,(R (R Z4908 u20 20) u84 84),Z653,Z653⟩,⟨Z1642,(R (R Z5806 u107 107) u127 127),Z1642,Z1642⟩,⟨(R Z2501 u110 110),Z7283,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3534⟩,⟨⟨(R u65 Z849 65),(R (R Z5062 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1849 100),Z6774,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2666,Z7480,Z2666,Z2666⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5106 u20 20) u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1869 100),Z6834,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7524 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z287,(R (R (R Z4154 u20 20) u84 84) u107 107),Z287,Z287⟩,⟨(R u71 Z1161 71),(R Z5283 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2044 56),Z6959,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3029 57),(R Z7759 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4464,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1481,(R Z5565 u127 127),Z1481,Z1481⟩,⟨(R u62 Z2356 62),(R Z7133 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3384⟩,⟨⟨Z692,(R Z4944 u90 90),Z692,Z692⟩,⟨(R u65 Z1694 65),Z6037,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2582,Z7338,Z2582,Z2582⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1053 117),(R (R Z5140 u20 20) u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,Z6877,Z1924,Z1924⟩,⟨Z2825,(R Z7592 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z307 7),(R (R (R Z4187 u20 20) u84 84) u127 127),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1210,(R Z5344 u90 90),Z1210,Z1210⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6987,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3116,Z7845,Z3116,Z3116⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4599 u107 107),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R Z1547 u90 90),Z5636,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2449 u79 79) u107 107),Z7191,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,Z3447⟩,⟨⟨(R u7 Z725 7),Z4985,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u106 Z1743 106),Z6641,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2625,Z7398,Z2625,Z2625⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3919,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5171 u20 20) u84 84) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1966,Z6894,Z1966,Z1966⟩,⟨(R u56 Z2894 56),(R Z7650 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4282 u90 90),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1296,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1296,Z1296⟩,⟨Z2207,Z7035,Z2207,Z2207⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z621,(R Z4670 u127 127),Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5745,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),Z7227,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3501⟩,⟨⟨(R Z808 u79 79),(R Z5035 u127 127),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R Z1788 u36 36),Z6750,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2652,(R Z7446 u28 28),Z2652,Z2652⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4114,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,(R Z5206 u90 90),Z1125,Z1125⟩,⟨(R u7 Z1996 7),Z6923,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z7730,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4391,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1385 91),Z5510,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2306,Z7073,Z2306,Z2306⟩,Z3327⟩,⟨⟨Z661,(R (R Z4914 u20 20) u84 84),Z661,Z661⟩,⟨Z1649,Z5817,Z1649,Z1649⟩,⟨(R Z2506 u110 110),Z7289,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3563⟩,⟨⟨(R u65 Z856 65),(R (R Z5067 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1853 100),Z6782,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u56 Z2677 56),Z7484,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R (R (R Z5075 u20 20) u84 84) u90 90),Z882,Z882⟩,⟨(R u100 Z1858 100),Z6790,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7491 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4124 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5234 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z6930,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),(R Z7745 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4418 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1391 91),Z5535,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2320,Z7082,Z2320,Z2320⟩,Z3341⟩,⟨⟨(R Z675 u30 30),(R Z4921 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1655,(R Z5827 u127 127),Z1655,Z1655⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7295,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z5113 u20 20) u84 84),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z1895 u53 53),(R Z6843 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7558,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z292,(R (R Z4163 u20 20) u84 84),Z292,Z292⟩,⟨(R u71 Z1171 71),(R Z5291 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2061 100),Z6970,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7765 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z440,Z4523,Z440,Z440⟩,⟨(R Z1495 u125 125),(R Z5599 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2370 u42 42),Z7167,(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3422⟩,⟨⟨(R Z703 u110 110),(R (R Z4951 u90 90) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1703 65),Z6333,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,(R Z7356 u28 28),Z2599,Z2599⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1935,Z6882,Z1935,Z1935⟩,⟨(R Z2851 u53 53),Z7615,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z316 7),Z4211,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1232 u120 120),(R (R Z5364 u90 90) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u106 Z2177 106),(R Z6998 u28 28),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3121 u122 122),Z7852,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u12 Z553 12),Z4621,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1569,(R Z5723 u107 107),Z1569,Z1569⟩,⟨Z2454,Z7200,Z2454,Z2454⟩,Z3455⟩,⟨⟨Z774,Z5010,Z774,Z774⟩,⟨(R u100 Z1751 100),Z6725,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2635,Z7408,Z2635,Z2635⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4059 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R Z5178 u20 20) u84 84),Z1105,Z1105⟩,⟨(R Z1975 u110 110),Z6899,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7693 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4288 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1368 91),(R (R Z5396 u90 90) u127 127),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2248,Z7048,Z2248,Z2248⟩,(R u126 Z3302 126)⟩,⟨⟨Z644,Z4702,Z644,Z644⟩,⟨Z1634,(R Z5794 u107 107),Z1634,Z1634⟩,⟨Z2486,Z7245,Z2486,Z2486⟩,Z3519⟩,⟨⟨(R u1 Z823 1),Z5045,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1794 100),Z6761,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2659,(R Z7451 u28 28),Z2659,Z2659⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3822,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R (R (R Z5081 u20 20) u84 84) u90 90),Z897,Z897⟩,⟨(R u100 Z1862 100),Z6795,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u117 Z2755 117),Z7508,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z267,(R (R Z4134 u20 20) u84 84),Z267,Z267⟩,⟨(R u7 Z1141 7),(R Z5259 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z6940,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7750 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4434 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5541 u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2336,Z7094,Z2336,Z2336⟩,Z3359⟩,⟨⟨Z679,Z4930,Z679,Z679⟩,⟨Z1659,(R Z5842 u127 127),Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z7303,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z961 91),(R (R Z5119 u20 20) u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1902,Z6851,Z1902,Z1902⟩,⟨(R u62 Z2792 62),(R Z7568 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z296,(R (R Z4170 u20 20) u84 84),Z296,Z296⟩,⟨Z1177,Z5305,Z1177,Z1177⟩,⟨(R u100 Z2074 100),Z6976,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7808,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),Z4531,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1499 u125 125),(R Z5617 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2406,Z7176,Z2406,Z2406⟩,Z3428⟩,⟨⟨(R u7 Z713 7),Z4973,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1734 u36 36) u42 42),Z6471,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R Z2610 u122 122),Z7380,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1077,Z1077⟩,⟨Z1948,Z6887,Z1948,Z1948⟩,⟨(R u56 Z2879 56),Z7639,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4231,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R Z5368 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7020,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u12 Z561 12),Z4630,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u91 Z1580 91),Z5730,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2459,Z7210,Z2459,Z2459⟩,Z3472⟩,⟨⟨Z798,(R Z5023 u107 107),Z798,Z798⟩,⟨(R u106 Z1755 106),(R Z6738 u28 28),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2644,Z7428,Z2644,Z2644⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4079,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z6906,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2938 57),Z7700,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4311 u90 90) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1374 91),(R (R Z5402 u90 90) u127 127),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 (R u100 Z2279 100) 106),Z7053,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,Z3317⟩,⟨⟨Z650,(R (R Z4904 u20 20) u84 84),Z650,Z650⟩,⟨Z1639,(R Z5800 u107 107),Z1639,Z1639⟩,⟨Z2497,Z7267,Z2497,Z2497⟩,Z3530⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1846 100),Z6767,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2663,Z7471,Z2663,Z2663⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1866 100),Z6813,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u117 Z2764 117),Z7518,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z271,(R (R Z4139 u20 20) u84 84),Z271,Z271⟩,⟨(R u7 Z1148 7),Z5266,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z6953,Z2030,Z2030⟩,⟨(R u57 Z3019 57),(R Z7755 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4443,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),Z5560,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7118 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3376⟩,⟨⟨Z684,(R Z4938 u90 90),Z684,Z684⟩,⟨(R u1 Z1672 1),(R Z5862 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z7333 u28 28),Z2560,Z2560⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1046 u53 53),(R (R Z5125 u20 20) u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1911 117),Z6874,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 Z2815 126),(R Z7589 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4183 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u56 Z1197 56),(R Z5338 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2100 57),Z6981,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3106,Z7833,Z3106,Z3106⟩⟩,⟨⟨(R u12 Z497 12),(R Z4590 u107 107),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u126 Z1541 126),Z5627,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2423,Z7187,Z2423,Z2423⟩,Z3443⟩,⟨⟨(R u7 Z720 7),(R Z4982 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1739 100),(R Z6555 u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2619,Z7391,Z2619,Z2619⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1089,(R (R Z5166 u20 20) u84 84),Z1089,Z1089⟩,⟨Z1954,(R Z6891 u28 28),Z1954,Z1954⟩,⟨(R u56 Z2885 56),(R Z7647 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4264 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5383 u90 90) u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2196,Z7025,Z2196,Z2196⟩,(R u126 Z3201 126)⟩,⟨⟨Z609,(R Z4648 u127 127),Z609,Z609⟩,⟨(R (R Z1603 u79 79) u127 127),Z5738,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2467,Z7220,Z2467,Z2467⟩,Z3491⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z5030,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1765,Z6746,Z1765,Z1765⟩,⟨Z2648,Z7441,Z2648,Z2648⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4095,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1121,(R Z5200 u90 90),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z6920,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2942 57),Z7727,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4380,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1379 91),(R Z5410 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2295,Z7070,Z2295,Z2295⟩,Z3322⟩,⟨⟨Z654,(R (R Z4910 u20 20) u84 84),Z654,Z654⟩,⟨Z1643,(R Z5809 u107 107),Z1643,Z1643⟩,⟨(R Z2502 u110 110),Z7284,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3545⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1850 100),Z6775,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u56 Z2667 56),Z7481,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R (R Z5107 u20 20) u84 84),Z917,Z917⟩,⟨(R u100 Z1870 100),Z6835,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7526 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z288,(R (R (R Z4156 u20 20) u84 84) u107 107),Z288,Z288⟩,⟨(R u71 Z1163 71),(R (R Z5284 u107 107) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2046 56),(R Z6961 u28 28),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u57 Z3030 57),(R Z7761 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4466 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1484,Z5570,Z1484,Z1484⟩,⟨(R u62 Z2358 62),Z7155,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3385⟩,⟨⟨Z695,(R Z4945 u90 90),Z695,Z695⟩,⟨(R u65 Z1695 65),Z6079,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2584,(R Z7343 u28 28),Z2584,Z2584⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1054,(R (R Z5141 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1925,Z6878,Z1925,Z1925⟩,⟨(R u56 Z2830 56),(R Z7593 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4188 u20 20) u84 84) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1222,(R Z5345 u90 90),Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z6988,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3117,Z7846,Z3117,Z3117⟩⟩,⟨⟨(R u12 Z547 12),(R Z4602 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1553,(R Z5642 u127 127),Z1553,Z1553⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z7192 u28 28),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z3449⟩,⟨⟨Z758,Z4989,Z758,Z758⟩,⟨Z1744,Z6661,Z1744,Z1744⟩,⟨Z2629,Z7399,Z2629,Z2629⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3971 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1100 u30 30),(R (R Z5172 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1969,Z6895,Z1969,Z1969⟩,⟨(R u56 Z2897 56),(R Z7689 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z334,(R Z4283 u90 90),Z334,Z334⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5390 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2210,Z7036,Z2210,Z2210⟩,Z3231⟩,⟨⟨Z625,(R Z4671 u127 127),Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5746 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2477 u64 64),(R Z7238 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3503⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5036,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R Z1789 u36 36),Z6753,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2655,(R Z7447 u28 28),Z2655,Z2655⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4118 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,(R (R Z5207 u90 90) u127 127),Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z6925,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2948 57),(R Z7734 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4399,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1386 91),Z5513,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2310,Z7077,Z2310,Z2310⟩,Z3328⟩,⟨⟨Z663,(R (R Z4915 u20 20) u84 84),Z663,Z663⟩,⟨Z1650,Z5818,Z1650,Z1650⟩,⟨Z2507,Z7290,Z2507,Z2507⟩,Z3564⟩,⟨⟨Z859,(R (R Z5068 u20 20) u84 84),Z859,Z859⟩,⟨(R u100 Z1854 100),(R Z6783 u28 28),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2694,Z7485,Z2694,Z2694⟩,Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31301 ok31301)
