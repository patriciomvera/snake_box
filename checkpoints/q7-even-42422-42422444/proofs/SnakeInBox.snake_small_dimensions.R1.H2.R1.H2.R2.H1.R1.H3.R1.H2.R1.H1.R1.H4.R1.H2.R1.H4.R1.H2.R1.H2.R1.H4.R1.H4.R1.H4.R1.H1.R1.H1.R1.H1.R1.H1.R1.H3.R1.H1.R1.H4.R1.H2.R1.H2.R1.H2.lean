import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s36069 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618266648) (lf 891813893100847152) (lf 90117)) (node (lf 11208532131) (lf 8486276978811053899804) (lf 11208532131) (lf 11208532131)) (node (lf 1053962173196812426) (lf 119859653066816) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13651140118577370775602) (lf 118760543928328) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 614411) (lf 12214919222) (lf 614411) (lf 614411)) (node (lf 59926672416781) (lf 9371972895929856196636) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232641470487) (lf 8634085142770878251080) (lf 52232641470487) (lf 52232641470487)) (node (lf 3547567) (lf 8191029990041315360788) (lf 3547567) (lf 3547567))) (node (node (lf 3422724115) (lf 136347495612427) (lf 3422724115) (lf 3422724115)) (node (lf 12416639155) (lf 1053962166686400552) (lf 12416639155) (lf 12416639155)) (node (lf 1843297) (lf 8634112170965712289876) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 7305703369191469744150) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236557) (lf 105558888153112) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 9372062976718496792620) (lf 14161633475) (lf 14161633475)) (node (lf 2040039) (lf 118760812798026) (lf 2040039) (lf 2040039)) (node (lf 3514795) (lf 8191246169420499304480) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 125353386082328) (lf 118760410644548) (lf 1204359)) (node (lf 125905692565667) (lf 864776896133988380) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040730831) (lf 8265123235300205346880) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 7453151215494289850380) (lf 7986798679) (lf 7986798679))) (node (node (lf 774704907278172292) (lf 954868679756480523) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154468903) (lf 954863182198259752) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 14630469718) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 6272631656766815633428) (lf 3244303) (lf 3244303))) (node (node (lf 1946361877) (lf 1144037459715145824) (lf 1946361877) (lf 1946361877)) (node (lf 136352328261814) (lf 819749695953223724) (lf 136352328261814) (lf 136352328261814)) (node (lf 1013431976446263456) (lf 1117018059967332438) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440961) (lf 8191291199919214952470) (lf 3440961) (lf 3440961))) (node (node (lf 10805813397) (lf 15301640216) (lf 10805813397) (lf 10805813397)) (node (lf 8412670170696942895236) (lf 119858981978166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407411962027) (lf 882786895388639240) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539307) (lf 972874287541518372) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2483134469) (lf 981870486713761803) (lf 972886384317087812) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 116558702215196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101206735) (lf 9150639008433912496192) (lf 15101206735) (lf 15101206735)) (node (lf 16712130745) (lf 6272613637970259607564) (lf 16712130745) (lf 16712130745))) (node (node (lf 1695889) (lf 1117002667811340360) (lf 1695889) (lf 1695889)) (node (lf 35737416605737) (lf 1053947873035026472) (lf 35737416605737) (lf 35737416605737)) (node (lf 999919527894007962) (lf 136354475212896) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 7305703368091958116372) (lf 3195163) (lf 3195163))) (node (node (lf 47830836387863) (lf 85767678558232) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114341551) (lf 11543429164) (lf 17114341551) (lf 17114341551)) (node (lf 59930162274341) (lf 9371999951612480929882) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244363) (lf 882806692369694746) (lf 3244363) (lf 3244363))) (node (node (lf 1302683) (lf 1008926169741606936) (lf 1302683) (lf 1302683)) (node (lf 8486430125394151096454) (lf 1026920777310191670) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503516619794991923246) (lf 882793492458504200) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3449251) (lf 8191291207615796346916) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 123151745089547) (lf 1071975472126869578) (lf 1368199)) (node (lf 10994466657705893576714) (lf 981870486714236956) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1744981) (lf 8634031099575349706824) (lf 1744981) (lf 1744981)) (node (lf 17114783967) (lf 8191120057635816423436) (lf 17114783967) (lf 17114783967))) (node (node (lf 2214731785) (lf 17046757502) (lf 2214731785) (lf 2214731785)) (node (lf 1499315) (lf 17046683688) (lf 1499315) (lf 1499315)) (node (lf 69825498701855) (lf 1117009263874195540) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211559) (lf 972891878654083092) (lf 3211559) (lf 3211559))) (node (node (lf 18143619751945) (lf 139646432772120) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953460897) (lf 1116987273641639980) (lf 12953460897) (lf 12953460897)) (node (lf 16040911075) (lf 9372063010803357253738) (lf 16040911075) (lf 16040911075)) (node (lf 3408215) (lf 828755800662294560) (lf 3408215) (lf 3408215))) (node (node (lf 123708011454623) (lf 900805692213231644) (lf 123708011454623) (lf 123708011454623)) (node (lf 119311039013061) (lf 8634112154473037873206) (lf 119311039013061) (lf 119311039013061)) (node (lf 9372022478413690945710) (lf 118758396182536) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3441023) (lf 8191237165519779430438) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 155659) (lf 109955994812427) (lf 7305793455477668479024) (lf 155659)) (node (lf 11476983971) (lf 7084369465202851627036) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 128655746220096) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 122060286967816) (lf 1859795) (lf 1859795))) (node (node (lf 1663115) (lf 100061329932299) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 9372062967922403770396) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104422856248672326) (lf 9150620998433449492552) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227913) (lf 7453178241490100633620) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 1008926169741606919) (lf 10134659219) (lf 10134659219)) (node (lf 12416639127) (lf 1035951066443415592) (lf 12416639127) (lf 12416639127)) (node (lf 1585320401457250336) (lf 9372062998708729348180) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391797) (lf 891813891356016662) (lf 3391797) (lf 3391797))) (node (node (lf 10477894764999764770828) (lf 1035933474257109016) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 46734143692867) (lf 8412580088802280210486) (lf 46734143692867) (lf 46734143692867)) (node (lf 1876169) (lf 693631310173929480) (lf 1876169) (lf 1876169)) (node (lf 3424613) (lf 1071975469308297248) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335435) (lf 139647037456408) (lf 936857586492899398) (lf 1335435)) (node (lf 1026915284114751620) (lf 8486367050803601473564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972615) (lf 9150566950839874437184) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 8781316788803793485836) (lf 16712130791) (lf 16712130791))) (node (node (lf 647185) (lf 1026926277217255488) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 1026920777309929512) (lf 11879702695) (lf 11879702695)) (node (lf 12765696389844702937114) (lf 15704342614) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195157) (lf 7453223277486374420500) (lf 3195157) (lf 3195157))) (node (node (lf 5704425477) (lf 1144039658134208523) (lf 5704425477) (lf 5704425477)) (node (lf 1466539) (lf 9150404810258172526636) (lf 1466539) (lf 1466539)) (node (lf 6778806339) (lf 1144042956669141078) (lf 6778806339) (lf 6778806339)) (node (lf 3195205) (lf 6125039693076896153626) (lf 3195205) (lf 3195205))) (node (node (lf 1302559) (lf 17046683672) (lf 1302559) (lf 1302559)) (node (lf 47833655337027) (lf 128655075131446) (lf 47833655337027) (lf 47833655337027)) (node (lf 130857656139946) (lf 118757188075528) (lf 130857656139946) (lf 130857656139946)) (node (lf 3285391) (lf 118759605174308) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 1116978477548142603) (lf 999917877686157380) (lf 10000375941)) (node (lf 1035923583015338118) (lf 125354795368476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1008921229322158224) (lf 13422477384) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040507) (lf 972865489837752332) (lf 1040507) (lf 1040507))) (node (node (lf 1302663) (lf 1106006) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681310224) (lf 981894675969933352) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1843413) (lf 136354743648356) (lf 1843413) (lf 1843413)) (node (lf 3375389) (lf 909828289731313684) (lf 3375389) (lf 3375389))) (node (node (lf 84022336846697872777953286) (lf 1035913683047514136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2089135) (lf 126455380754476) (lf 2089135) (lf 2089135)) (node (lf 13134568224772871192612) (lf 9150612004428334268512) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211601) (lf 118759605092378) (lf 3211601) (lf 3211601))) (node (node (lf 1826975) (lf 1026943867054456856) (lf 1826975) (lf 1826975)) (node (lf 1646665) (lf 8265123229802647207990) (lf 1646665) (lf 1646665)) (node (lf 16040943847) (lf 999887084514967560) (lf 16040943847) (lf 16040943847)) (node (lf 3187075) (lf 7305703377987562766374) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541666230281) (lf 136348502523944) (lf 22541666230281) (lf 22541666230281)) (node (lf 129204227498147) (lf 8265123215508996046876) (lf 129204227498147) (lf 129204227498147)) (node (lf 1531270608053633044) (lf 1008916274136924232) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3187075) (lf 118759604977676) (lf 3187075) (lf 3187075))) (node (node (lf 5436088337) (lf 116554004594699) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 1026937269984591912) (lf 1466515) (lf 1466515)) (node (lf 105785658223678075989245982) (lf 8634058127770183745620) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326247) (lf 7453178242589612261398) (lf 3326247) (lf 3326247))) (node (node (lf 1269787) (lf 1008900880973791256) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 8634058105779951190060) (lf 4765294659) (lf 4765294659)) (node (lf 16040911047) (lf 101165002874900) (lf 16040911047) (lf 16040911047)) (node (lf 3391835) (lf 972874287273082912) (lf 3391835) (lf 3391835))) (node (node (lf 864779649745649808) (lf 981870486713860124) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 972891882211819716) (lf 9372062982216054931510) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1712305) (lf 909823886718533640) (lf 1712305) (lf 1712305)) (node (lf 9059893259) (lf 8191291208715307974694) (lf 9059893259) (lf 9059893259))))) (node (node (node (node (lf 548883) (lf 116553869885451) (lf 7674737344151785357360) (lf 548883)) (node (lf 1351717) (lf 819740899860201500) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 8412670166292385923136) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 5903624713299868942348) (lf 2023543) (lf 2023543))) (node (node (lf 9887652990688889487364) (lf 1035927978913873974) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 792728653582860428) (lf 11543085096) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 136903762026697) (lf 14227783764) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178765) (lf 6125039689778361270292) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 1144034161180262490) (lf 10403111059) (lf 10403111059)) (node (lf 12282388647) (lf 1117018059967332392) (lf 12282388647) (lf 12282388647)) (node (lf 15101321377) (lf 1117012562409111638) (lf 15101321377) (lf 15101321377)) (node (lf 3522869) (lf 7305793441184017317910) (lf 3522869) (lf 3522869))) (node (node (lf 1279039888305586188) (lf 981894675969933336) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11953868501719538221060) (lf 109963377180726) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925227) (lf 118756651139080) (lf 1925227) (lf 1925227)) (node (lf 3359079) (lf 972868789983297572) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597603) (lf 900805696441352220) (lf 936859785516154954) (lf 1597603)) (node (lf 30239321546787) (lf 7822320292945868685340) (lf 30239321546787) (lf 30239321546787)) (node (lf 1712209) (lf 9150593972437638709312) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 6272586616372495335436) (lf 16577781943) (lf 16577781943))) (node (node (lf 385055) (lf 1144019866924613643) (lf 385055) (lf 385055)) (node (lf 1433771) (lf 1144014369366392872) (lf 1433771) (lf 1433771)) (node (lf 14967070923) (lf 125358956118106) (lf 14967070923) (lf 14967070923)) (node (lf 3227927) (lf 6494001592850987663380) (lf 3227927) (lf 3227927))) (node (node (lf 85771907383428) (lf 1144042956669141003) (lf 85771907383428) (lf 85771907383428)) (node (lf 11946770586) (lf 8412580083304722071596) (lf 11946770586) (lf 11946770586)) (node (lf 15369789635) (lf 9150593986731289870426) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 972865490777276442) (lf 3211591) (lf 3211591))) (node (node (lf 2080595991) (lf 1035944469373550616) (lf 2080595991) (lf 2080595991)) (node (lf 56630687883331) (lf 8043735279319965663286) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315742821) (lf 891795194289242120) (lf 7315742821) (lf 7315742821)) (node (lf 3359091) (lf 7674728330355460833316) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221666949) (lf 100064618266664) (lf 972891882009526342) (lf 13221666949)) (node (lf 26940786663461) (lf 139648446742556) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107619411) (lf 126457259802696) (lf 6107619411) (lf 6107619411)) (node (lf 25502367852) (lf 828753600296828940) (lf 25502367852) (lf 25502367852))) (node (node (lf 1695903) (lf 15033171979) (lf 1695903) (lf 1695903)) (node (lf 12953460909) (lf 14227767336) (lf 12953460909) (lf 12953460909)) (node (lf 1826911) (lf 139653412798566) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 1071957876316946452) (lf 3522845) (lf 3522845))) (node (node (lf 819742003734659206) (lf 94560953106456) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1144019870683611294) (lf 8486457131592242069548) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 15369543845) (lf 9150639026026098540640) (lf 15369543845) (lf 15369543845)) (node (lf 3342673) (lf 828752502127362080) (lf 3342673) (lf 3342673))) (node (node (lf 53328528777241) (lf 1144037459110920216) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120437257) (lf 8412724203990356328502) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718439) (lf 909817289648668680) (lf 17114718439) (lf 17114718439)) (node (lf 3416479) (lf 909828290939273254) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79790579942186610048679940) (lf 11543085067) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15771984035) (lf 9150566931048665137180) (lf 15771984035) (lf 15771984035)) (node (lf 14295916741) (lf 8265123239698251857992) (lf 14295916741) (lf 14295916741)) (node (lf 3260675) (lf 972886380558991372) (lf 3260675) (lf 3260675))) (node (node (lf 14026940557) (lf 1117009263874179083) (lf 14026940557) (lf 14026940557)) (node (lf 169328146415636) (lf 1144030862041055272) (lf 169328146415636) (lf 169328146415636)) (node (lf 140202699612367) (lf 8486511196778003169364) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162411) (lf 972865490508840982) (lf 3162411) (lf 3162411))) (node (node (lf 10671595675) (lf 900819985864507416) (lf 10671595675) (lf 10671595675)) (node (lf 6644359235) (lf 9371954890327439704108) (lf 6644359235) (lf 6644359235)) (node (lf 15503777959) (lf 101166076616740) (lf 15503777959) (lf 15503777959)) (node (lf 3539291) (lf 118759605141536) (lf 3539291) (lf 3539291))) (node (node (lf 1008911880453079184) (lf 1053928081825529884) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12175328519692063694858) (lf 8043681241621995257920) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 974931) (lf 108863999754248) (lf 974931) (lf 974931)) (node (lf 126452897726475) (lf 882806693443436586) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 1138821) (lf 119852807421963) (lf 1071975470382039088) (lf 1138821)) (node (lf 6778331173) (lf 8633895967397272535068) (lf 6778331173) (lf 6778331173)) (node (lf 7449862223) (lf 1008911876090413120) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 6493920523659648335884) (lf 8121147447) (lf 8121147447))) (node (node (lf 6346382602072256233604) (lf 1144014369970962486) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 1035922479140667432) (lf 1433647) (lf 1433647)) (node (lf 136354476007636) (lf 126458065109076) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293453) (lf 972865490374623252) (lf 3293453) (lf 3293453))) (node (node (lf 14161240211) (lf 1035951068658057312) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 1144050653250650152) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272273) (lf 1117015860944044118) (lf 15101272273) (lf 15101272273)) (node (lf 3522871) (lf 7674737329858134196246) (lf 3522871) (lf 3522871))) (node (node (lf 86322065875085) (lf 14227767320) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182341) (lf 9150485880549023481910) (lf 125908377182341) (lf 125908377182341)) (node (lf 109412288176133265261609002) (lf 738671705165299720) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359083) (lf 972870989006585892) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409359877) (lf 954848891969896476) (lf 118761215950928) (lf 1409359877)) (node (lf 56628540153895) (lf 8486403079600620503068) (lf 56628540153895) (lf 56628540153895)) (node (lf 1513254010252492816) (lf 9150611986836148224064) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 25233924214) (lf 972862191302819852) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187979) (lf 109960223178824) (lf 1187979) (lf 1187979)) (node (lf 1958063) (lf 981890277923356712) (lf 1958063) (lf 1958063)) (node (lf 122610245066955) (lf 139652607492186) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408153) (lf 972868788909555732) (lf 3408153) (lf 3408153))) (node (node (lf 954848892909928580) (lf 819740897712504856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 2089153) (lf 7822320301741961707564) (lf 2089153) (lf 2089153)) (node (lf 15772442819) (lf 9150612001129799385178) (lf 15772442819) (lf 15772442819)) (node (lf 3342663) (lf 7453232287984164061210) (lf 3342663) (lf 3342663))) (node (node (lf 10805829783) (lf 119852807929880) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768226848774) (lf 9150539923744552026166) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438324327) (lf 101165404733448) (lf 69826438324327) (lf 69826438324327)) (node (lf 3252619) (lf 972886382169604132) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 327691) (lf 1071975471858434118) (lf 188423)) (node (lf 1333091880732508196) (lf 8486457122796149047324) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14295916691) (lf 8043735289215570313288) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884832141422) (lf 828755799320117260) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1140957193) (lf 16643981319) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 15301640232) (lf 1466419) (lf 1466419)) (node (lf 53332690001999) (lf 981901273039814740) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277089) (lf 8191237155624174780436) (lf 3277089) (lf 3277089))) (node (node (lf 819742003734659206) (lf 123151745089560) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926222913568) (lf 981879282807259180) (lf 175926222913568) (lf 175926222913568)) (node (lf 56631493189671) (lf 9371981942711529554020) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473749) (lf 7305658338692754096160) (lf 3473749) (lf 3473749))) (node (node (lf 87045020344130017658339344) (lf 1144040757645852696) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13490512069) (lf 8486529194683838267446) (lf 13490512069) (lf 13490512069)) (node (lf 140203773485287) (lf 101166210138120) (lf 140203773485287) (lf 140203773485287)) (node (lf 3539325) (lf 1071957877524906022) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1138699) (lf 864791193073483830) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 9150593952646429409308) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564368533) (lf 9150566955237920948296) (lf 14564368533) (lf 14564368533)) (node (lf 3350935) (lf 828744804740546580) (lf 3350935) (lf 3350935))) (node (node (lf 936845490254913676) (lf 123154362794070) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 65424633159703) (lf 126450683002920) (lf 65424633159703) (lf 65424633159703)) (node (lf 1144037465621479582) (lf 8486529211176512684116) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3326251) (lf 828753600967917590) (lf 3326251) (lf 3326251))) (node (node (lf 14698111123) (lf 1026920777309929496) (lf 14698111123) (lf 14698111123)) (node (lf 15235326147) (lf 9150620983040286703660) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 122058139721822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375457) (lf 972885282389524512) (lf 3375457) (lf 3375457))) (node (node (lf 2885984291) (lf 7379472334386467536924) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 9150485886046581620800) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007667) (lf 122058139484168) (lf 1007667) (lf 1007667)) (node (lf 85763786211339) (lf 999900283755282474) (lf 85763786211339) (lf 85763786211339)))))) (node (node (node (node (node (lf 155653) (lf 105562176487448) (lf 936849889374634032) (lf 155653)) (node (lf 11476967587) (lf 8633850931400998748188) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478159274122) (lf 123158187999296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023651) (lf 999907975236206600) (lf 2023651) (lf 2023651))) (node (node (lf 1155211) (lf 12214255627) (lf 1155211) (lf 1155211)) (node (lf 59926403915789) (lf 9371981903129110954012) (lf 59926403915789) (lf 59926403915789)) (node (lf 47834326425623) (lf 9371954905720602493000) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 6051225691885624573972) (lf 3383707) (lf 3383707))) (node (node (lf 5570207763) (lf 136348770959446) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 1117012562409111592) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332689952801) (lf 9150621005030519259220) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244337) (lf 972874286601994262) (lf 3244337) (lf 3244337))) (node (node (lf 15944730714125) (lf 981890277923356696) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 105565330604086) (lf 15235375299) (lf 15235375299)) (node (lf 1892553) (lf 122060287205470) (lf 1892553) (lf 1892553)) (node (lf 3539297) (lf 972888580924456992) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335431) (lf 126452897726488) (lf 999906881764573252) (lf 1335431)) (node (lf 125905692565637) (lf 8043645193033766928412) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893198023) (lf 8412697187890150195264) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 7674512144379207122956) (lf 7986798647) (lf 7986798647))) (node (node (lf 139275) (lf 105562176667712) (lf 139275) (lf 139275)) (node (lf 7449468971) (lf 100061329932328) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 15033172054) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 6493992585651732906004) (lf 3260687) (lf 3260687))) (node (node (lf 46731190542357) (lf 1144037459110920203) (lf 46731190542357) (lf 46731190542357)) (node (lf 16644513974) (lf 8264961094718503436332) (lf 16644513974) (lf 16644513974)) (node (lf 1859683) (lf 1144039658134208598) (lf 1859683) (lf 1859683)) (node (lf 3506497) (lf 999917874599149590) (lf 3506497) (lf 3506497))) (node (node (lf 10805813389) (lf 15435874328) (lf 10805813389) (lf 10805813389)) (node (lf 1026937276495052932) (lf 123157516910646) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407411765419) (lf 891794094777597960) (lf 131407411765419) (lf 131407411765419)) (node (lf 3162479) (lf 882806693040783396) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630618117) (lf 1008892084880637963) (lf 8191246189211708604484) (lf 4630618117)) (node (lf 88859811120685952419553286) (lf 10469687324) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15101206729) (lf 9371999937318829768768) (lf 15101206729) (lf 15101206729)) (node (lf 136905775325369) (lf 828750301761896460) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302667) (lf 1117002668079775816) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 1144019866924613672) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1843419) (lf 139653010145376) (lf 1843419) (lf 1843419)) (node (lf 3244315) (lf 972874286467776532) (lf 3244315) (lf 3244315))) (node (node (lf 47832447000599) (lf 981870486713761816) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499311) (lf 119858310889516) (lf 1499311) (lf 1499311)) (node (lf 1603340847750594628) (lf 9372063002007264231514) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3293515) (lf 891813891624452122) (lf 3293515) (lf 3293515))) (node (node (lf 14966579355) (lf 1026940568519524376) (lf 14966579355) (lf 14966579355)) (node (lf 1035937878814244998) (lf 1035927976699150390) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13503584176538449985582) (lf 891800691847462920) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3473785) (lf 999917875538673700) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1630343) (lf 125351036780555) (lf 999917878491463760) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 1026906483659030556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 186922681647172) (lf 9150539933640156676168) (lf 186922681647172) (lf 186922681647172)) (node (lf 17114718431) (lf 828759097855049740) (lf 17114718431) (lf 17114718431))) (node (node (lf 3288473609) (lf 17046683659) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 116554004594728) (lf 12282388643) (lf 12282388643)) (node (lf 69825364451415) (lf 1144030862041071700) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 8191291198819703324692) (lf 3227943) (lf 3227943))) (node (node (lf 1261025489527685140) (lf 11543085080) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115288670369) (lf 1144008871808516140) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007367) (lf 81372115009544) (lf 15504007367) (lf 15504007367)) (node (lf 3424599) (lf 7305676353091263610912) (lf 3424599) (lf 3424599))) (node (node (lf 106113677893777) (lf 10469310492) (lf 106113677893777) (lf 106113677893777)) (node (lf 14027399365) (lf 9371981917422762115126) (lf 14027399365) (lf 14027399365)) (node (lf 1958097) (lf 101166881308680) (lf 1958097) (lf 1958097)) (node (lf 3473791) (lf 7674737338654227218470) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 286731) (lf 1105944) (lf 7674728336952530599984) (lf 286731)) (node (lf 12013854883) (lf 7379517370382741323804) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 136352327729216) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 130856380121096) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 981884780365135883) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 819749693805658152) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104422856248672278) (lf 9371981927318366765128) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260681) (lf 972862191839690772) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 1008926169741606923) (lf 10403094675) (lf 10403094675)) (node (lf 16577405111) (lf 1053965465221333032) (lf 16577405111) (lf 16577405111)) (node (lf 193520556703776) (lf 1008926169741606998) (lf 193520556703776) (lf 193520556703776)) (node (lf 3424565) (lf 936849887629803542) (lf 3424565) (lf 3424565))) (node (node (lf 1279039888305635348) (lf 1053947873035026456) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042021443) (lf 8486367065097252634678) (lf 55531042021443) (lf 55531042021443)) (node (lf 16711983305) (lf 720652908340805640) (lf 16711983305) (lf 16711983305)) (node (lf 3457381) (lf 828753601907441700) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597579) (lf 139646432641035) (lf 118760544862278) (lf 1597579)) (node (lf 125355399856260) (lf 8633941003393546321948) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714439) (lf 8412724209487914467392) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 6272568601973985820684) (lf 16712130743) (lf 16712130743))) (node (node (lf 253963) (lf 1035933476472012864) (lf 253963) (lf 253963)) (node (lf 1450159) (lf 1035927976698888232) (lf 1450159) (lf 1450159)) (node (lf 12765696388194831515674) (lf 16643981398) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227925) (lf 7674584206371291693076) (lf 3227925) (lf 3227925))) (node (node (lf 83418980732527781374738436) (lf 1117019160485757030) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466523) (lf 7379562415175108132908) (lf 1466523) (lf 1466523)) (node (lf 7181492323) (lf 1144050653250650198) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 828750302701420570) (lf 3227973) (lf 3227973))) (node (node (lf 2214846491) (lf 116554004594712) (lf 2214846491) (lf 2214846491)) (node (lf 56629748359235) (lf 136351656640566) (lf 56629748359235) (lf 56629748359235)) (node (lf 130857655943338) (lf 999880487445102600) (lf 130857655943338) (lf 130857655943338)) (node (lf 3309935) (lf 999900283352629284) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074117765) (lf 1144000075715018763) (lf 1071975471724216388) (lf 11074117765)) (node (lf 1035927981061849222) (lf 126454307012636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 119860189937736) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 6272631652368769122316) (lf 1007723) (lf 1007723))) (node (node (lf 1433735) (lf 704523) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 1008916274136809512) (lf 11879702701) (lf 11879702701)) (node (lf 1843357) (lf 139653278580836) (lf 1843357) (lf 1843357)) (node (lf 3391773) (lf 936849887495585812) (lf 3391773) (lf 3391773))) (node (node (lf 84023517438318590189256710) (lf 1053928081825431576) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2089119) (lf 128654404042796) (lf 2089119) (lf 2089119)) (node (lf 1603340847750348836) (lf 9371972933313251541088) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3244369) (lf 7674737332057157451802) (lf 3244369) (lf 3244369))) (node (node (lf 1318945) (lf 1035951066443415576) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 8412697182392592056374) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718443) (lf 101166075904008) (lf 17114718443) (lf 17114718443)) (node (lf 3219847) (lf 972874287675736102) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852274697) (lf 136348770959400) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772000427) (lf 8412697168098940895260) (lf 15772000427) (lf 15772000427)) (node (lf 186922681532436) (lf 1035937872303800392) (lf 186922681532436) (lf 186922681532436)) (node (lf 3195139) (lf 999900281742016524) (lf 3195139) (lf 3195139))) (node (node (lf 5436219409) (lf 981901276059746388) (lf 5436219409) (lf 5436219409)) (node (lf 3422855189) (lf 1035944469373550632) (lf 3422855189) (lf 3422855189)) (node (lf 140202833862875) (lf 9150566961834990714964) (lf 140202833862875) (lf 140202833862875)) (node (lf 3375401) (lf 6125039690877872898070) (lf 3375401) (lf 3375401))) (node (node (lf 10404098780955983101962) (lf 1026915279751708696) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5033730115) (lf 9371927868729675431980) (lf 5033730115) (lf 5033730115)) (node (lf 16040911015) (lf 936830094608564244) (lf 16040911015) (lf 16040911015)) (node (lf 3440987) (lf 882806692772347936) (lf 3440987) (lf 3440987))) (node (node (lf 1008894837821505680) (lf 1008892084880736284) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1663051) (lf 109964048269376) (lf 1663051) (lf 1663051)) (node (lf 15973613744) (lf 936845484885409800) (lf 15973613744) (lf 15973613744)) (node (lf 9060024331) (lf 999917875672891430) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 548899) (lf 9060401176) (lf 972886382974910512) (lf 548899)) (node (lf 6778298403) (lf 8043600157037493141532) (lf 6778298403) (lf 6778298403)) (node (lf 7449731147) (lf 8634031095177303195712) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 6051198665889813790732) (lf 8523817079) (lf 8523817079))) (node (node (lf 9887652997286160605194) (lf 1035927979182309430) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 96768634470540) (lf 954857684640038952) (lf 96768634470540) (lf 96768634470540)) (node (lf 136904298930377) (lf 119860995244116) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195149) (lf 828750302298767380) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 1144034160575987723) (lf 12013723795) (lf 12013723795)) (node (lf 12282388631) (lf 1144039658134208552) (lf 12282388631) (lf 12282388631)) (node (lf 123710025179345) (lf 1144034160575987798) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359031) (lf 7674728322658879438870) (lf 3359031) (lf 3359031))) (node (node (lf 88521223397525) (lf 1008916274136809496) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953940559313576148996) (lf 8043681236124437119030) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030211084363) (lf 675621309442588680) (lf 61030211084363) (lf 61030211084363)) (node (lf 3408231) (lf 8191102056431446442020) (lf 3408231) (lf 3408231)))) (node (node (node (lf 7158066364012550996100) (lf 900805696709787676) (lf 118760813297738) (lf 7158066364012550996100)) (node (lf 56627600613411) (lf 900805693153017884) (lf 56627600613411) (lf 56627600613411)) (node (lf 53331750412361) (lf 9371954901322555981888) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144050661371723958) (lf 828747003226963980) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 647199) (lf 13422878792) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 900825483422728232) (lf 16040452267) (lf 16040452267)) (node (lf 14967070875) (lf 126458467762266) (lf 14967070875) (lf 14967070875)) (node (lf 3277079) (lf 828753600833699860) (lf 3277079) (lf 3277079))) (node (node (lf 954848892909928580) (lf 1144050653854679160) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581239) (lf 9150449846254446313516) (lf 1581239) (lf 1581239)) (node (lf 15369789603) (lf 9371954915616207143002) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 7453223280784909303834) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 1053958868151468056) (lf 6375596059) (lf 6375596059)) (node (lf 56630687948871) (lf 8412670160794827784246) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742765) (lf 118757322309640) (lf 7315742765) (lf 7315742765)) (node (lf 3391859) (lf 972885282657959972) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221798021) (lf 105562176487464) (lf 8191291226307494019142) (lf 13221798021)) (node (lf 22542605918217) (lf 954848888681562140) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839151123) (lf 128656283091016) (lf 5839151123) (lf 5839151123)) (node (lf 2089087) (lf 7305658327697637818380) (lf 2089087) (lf 2089087))) (node (node (lf 1695919) (lf 15301640203) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 704552) (lf 11879686289) (lf 11879686289)) (node (lf 53332690034775) (lf 136355146301546) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 7305793440084505690132) (lf 3178785) (lf 3178785))) (node (node (lf 86871553228934) (lf 105557411561496) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 8634031084182186917932) (lf 1581121) (lf 1581121)) (node (lf 125909249589412) (lf 9371999954911015813216) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375445) (lf 7305649331493499338784) (lf 3375445) (lf 3375445))) (node (node (lf 53330676293661) (lf 1035953265466703896) (lf 53330676293661) (lf 53330676293661)) (node (lf 1477224663142154308) (lf 8486511180285328752694) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16040911023) (lf 936838887815544840) (lf 16040911023) (lf 16040911023)) (node (lf 3441021) (lf 936849888703545382) (lf 3441021) (lf 3441021)))) (node (node (node (lf 79791760533807327459983364) (lf 1008900880973791243) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 8412724189696705167388) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916693) (lf 8412697192288196706376) (lf 14295916693) (lf 14295916693)) (node (lf 3293443) (lf 5903633724897170210836) (lf 3293443) (lf 3293443))) (node (node (lf 11879587985) (lf 1144030862645379156) (lf 11879587985) (lf 11879587985)) (node (lf 20669825044) (lf 119852807929896) (lf 20669825044) (lf 20669825044)) (node (lf 140202699612319) (lf 8634085149367948017748) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195179) (lf 8191075027137100775446) (lf 3195179) (lf 3195179))) (node (node (lf 10537361555) (lf 12214255640) (lf 10537361555) (lf 10537361555)) (node (lf 13356277955) (lf 8634103141776224976940) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 101166210834470) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277151) (lf 999900283084193824) (lf 3277151) (lf 3277151))) (node (node (lf 1008911880453062800) (lf 1116978477548240924) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291233317385788735498) (lf 8265042170506912530496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 111063023042568) (lf 974899) (lf 974899)) (node (lf 136348502523915) (lf 909828291207708714) (lf 136348502523915) (lf 136348502523915))))) (node (node (node (node (lf 1204357) (lf 123154362794008) (lf 891820490707484740) (lf 1204357)) (node (lf 6778363941) (lf 9150404801462079504412) (lf 6778363941) (lf 6778363941)) (node (lf 14027448523) (lf 1026926274868330560) (lf 14027448523) (lf 14027448523)) (node (lf 8523800679) (lf 828743704692031500) (lf 8523800679) (lf 8523800679))) (node (node (lf 702640716170477700) (lf 1144014369366392843) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719403) (lf 1116987273641295912) (lf 3288719403) (lf 3288719403)) (node (lf 136354006204616) (lf 128657088397396) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326221) (lf 8191075026037589147668) (lf 3326221) (lf 3326221))) (node (node (lf 7748434236364146507923) (lf 1053965467167572064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 7379517379178834346028) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272225) (lf 1144037459110920278) (lf 15101272225) (lf 15101272225)) (node (lf 3350935) (lf 972886381230080022) (lf 3350935) (lf 3350935))) (node (node (lf 10537361557) (lf 704536) (lf 10537361557) (lf 10537361557)) (node (lf 1026937276696404162) (lf 9371846809433940754486) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 109412288167125515646877738) (lf 747678904554258440) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391851) (lf 828759099465662500) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483101701) (lf 954848888546885643) (lf 999913478834339920) (lf 2483101701)) (node (lf 30239724199971) (lf 8633977032190565351452) (lf 30239724199971) (lf 30239724199971)) (node (lf 1513262256791076880) (lf 9371972915721065496640) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 25233924214) (lf 8781343810401557757964) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187975) (lf 981894679258415176) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 1008911876090232872) (lf 1450033) (lf 1450033)) (node (lf 122610245066907) (lf 125359358771296) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424537) (lf 6494019607249497178132) (lf 3424537) (lf 3424537))) (node (node (lf 116558702747780) (lf 900805692213133336) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953510063) (lf 8265042159511796252716) (lf 12953510063) (lf 12953510063)) (node (lf 15772442787) (lf 9371972930014716657754) (lf 15772442787) (lf 15772442787)) (node (lf 3408201) (lf 972868789312208922) (lf 3408201) (lf 3408201))) (node (node (lf 1319071) (lf 123151745466392) (lf 1319071) (lf 1319071)) (node (lf 98531217821735768159698950) (lf 9371900852629469298742) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076833839) (lf 909811792090447880) (lf 61030076833839) (lf 61030076833839)) (node (lf 3375481) (lf 8191246171619522560036) (lf 3375481) (lf 3375481)))) (node (node (node (lf 319495) (lf 116557292929064) (lf 8781650087062056714310) (lf 319495)) (node (lf 1333088032240467976) (lf 8634031075386093895708) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14698569923) (lf 8265096218100487585864) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884832141406) (lf 7453250294686092181516) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 2214731789) (lf 16644104312) (lf 2214731789) (lf 2214731789)) (node (lf 450611) (lf 15435874344) (lf 450611) (lf 450611)) (node (lf 69825498701911) (lf 1008922871206690900) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326241) (lf 7674737328758622568468) (lf 3326241) (lf 3326241))) (node (node (lf 18143619768341) (lf 125351036780568) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926222913568) (lf 1008900880974135340) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 9150639028225121796196) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 7674593220167616217120) (lf 3490133) (lf 3490133))) (node (node (lf 87046200935750735069642768) (lf 1144042956669141016) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 119311039013063) (lf 8634103147273783115830) (lf 119311039013063) (lf 119311039013063)) (node (lf 140203773485263) (lf 882796790993436680) (lf 140203773485263) (lf 140203773485263)) (node (lf 3359103) (lf 7305793449980110340134) (lf 3359103) (lf 3359103)))) (node (node (node (lf 106507) (lf 864791188308672523) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 8486529180390187106332) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 9371927884122838220872) (lf 119311307415701) (lf 119311307415701)) (node (lf 3416479) (lf 7305586274501646270484) (lf 3416479) (lf 3416479))) (node (node (lf 1204243) (lf 123151745466379) (lf 1204243) (lf 1204243)) (node (lf 1396180759362289702) (lf 136347495612456) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9371954918371161129118) (lf 8634103163766457532500) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391789) (lf 7305658333195195957270) (lf 3391789) (lf 3391789))) (node (node (lf 8043492070650799079562) (lf 1035927976698888216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 9371981911925203976236) (lf 13624729795) (lf 13624729795)) (node (lf 1892581) (lf 118760410144836) (lf 1892581) (lf 1892581)) (node (lf 3408225) (lf 8191237162221244547104) (lf 3408225) (lf 3408225))) (node (node (lf 2886000675) (lf 94568469331996) (lf 2886000675) (lf 2886000675)) (node (lf 981897982089117834) (lf 9371846814931498893376) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811091) (lf 130854232637448) (lf 811091) (lf 811091)) (node (lf 9060024344) (lf 7674737340853250474026) (lf 9060024344) (lf 9060024344)))))) (node (node (node (node (node (lf 286725) (lf 105557411430411) (lf 118759605272624) (lf 286725)) (node (lf 12013838499) (lf 9150359765465805717532) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 125357211287616) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 118761215098888) (lf 2023635) (lf 2023635))) (node (node (lf 1269899) (lf 954863182198259723) (lf 1269899) (lf 1269899)) (node (lf 11068532857727317475340) (lf 9150638988642703196188) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232641372183) (lf 9150611991234194735176) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 6125012668180596998164) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 139647037456470) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 1144034160575987752) (lf 101717107957911) (lf 101717107957911)) (node (lf 193520556818512) (lf 9150639019429028773972) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309873) (lf 8191147084731138834454) (lf 3309873) (lf 3309873))) (node (node (lf 18143888187405) (lf 1008911876090232856) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 864791189785149494) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16711999689) (lf 130856380227694) (lf 16711999689) (lf 16711999689)) (node (lf 3375461) (lf 972891879459389472) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597575) (lf 136348502523928) (lf 1071964475802632260) (lf 1597575)) (node (lf 94569074278532) (lf 8265006121918684200988) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972619) (lf 8486484164185122619456) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 972858892767887372) (lf 7986667575) (lf 7986667575))) (node (node (lf 253969) (lf 105558888153099) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 981884780365135912) (lf 7449468967) (lf 7449468967)) (node (lf 12765696389844703002698) (lf 15301640278) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293455) (lf 828752501322055700) (lf 3293455) (lf 3293455))) (node (node (lf 5704458261) (lf 1053967664244621323) (lf 5704458261) (lf 5704458261)) (node (lf 136352328261814) (lf 8412535047308448284716) (lf 136352328261814) (lf 136352328261814)) (node (lf 6913040483) (lf 1053968763756265558) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 8781650060673777647638) (lf 3522881) (lf 3522881))) (node (node (lf 10537312397) (lf 15704342552) (lf 10537312397) (lf 10537312397)) (node (lf 1026937276696404100) (lf 125356540198966) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 129207851638955) (lf 909808493555515400) (lf 129207851638955) (lf 129207851638955)) (node (lf 3211631) (lf 891813892295540772) (lf 3211631) (lf 3211631)))) (node (node (node (lf 2483200005) (lf 1053928081825431563) (lf 972891881875308612) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 119857237147676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399313) (lf 9372062987713613070400) (lf 14027399313) (lf 14027399313)) (node (lf 16711884985) (lf 7305631306099873546252) (lf 16711884985) (lf 16711884985))) (node (node (lf 1433739) (lf 1144024265575612488) (lf 1433739) (lf 1433739)) (node (lf 11215841098488869093392) (lf 13422362664) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794261) (lf 126459138850916) (lf 1794261) (lf 1794261)) (node (lf 3277083) (lf 882806691967041556) (lf 3277083) (lf 3277083))) (node (node (lf 47830836371475) (lf 1008892084880637976) (lf 47830836371475) (lf 47830836371475)) (node (lf 1499295) (lf 123156845821996) (lf 1499295) (lf 1499295)) (node (lf 1603340847750594596) (lf 8486529217773582450784) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3342667) (lf 909828290133966874) (lf 3342667) (lf 3342667))) (node (node (lf 1302679) (lf 1053962166686400536) (lf 1302679) (lf 1302679)) (node (lf 1035941177416278150) (lf 1053942375477067830) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13503584176538181550126) (lf 936836688792256520) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3506553) (lf 828755801064947750) (lf 3506553) (lf 3506553)))) (node (node (node (lf 22541666164741) (lf 126453166161960) (lf 8781650092559614853200) (lf 22541666164741)) (node (lf 10994736874783047434250) (lf 1116978477548617756) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 186922681647124) (lf 9371900862525073948744) (lf 186922681647124) (lf 186922681647124)) (node (lf 140204243271902) (lf 972874285930905612) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 5435957257) (lf 17046790270) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 981901273039798312) (lf 12282388627) (lf 12282388627)) (node (lf 69825364418591) (lf 8265123246295321624660) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260711) (lf 8781587009179482718228) (lf 3260711) (lf 3260711))) (node (node (lf 1261021641035644936) (lf 954857684640038936) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115221553312) (lf 8265123224305089069100) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504007335) (lf 666609718919331852) (lf 15504007335) (lf 15504007335)) (node (lf 3490135) (lf 828759099197227040) (lf 3490135) (lf 3490135))) (node (node (lf 123708011454621) (lf 954848888546983964) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564270277) (lf 9150639002936354357302) (lf 14564270277) (lf 14564270277)) (node (lf 1958065) (lf 882802288551657480) (lf 1958065) (lf 1958065)) (node (lf 3506559) (lf 972886382303821862) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548875) (lf 196619) (lf 972885283463266352) (lf 548875)) (node (lf 15235080355) (lf 100066027552796) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 139650862661696) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 5534689831825006821388) (lf 1728691) (lf 1728691))) (node (node (lf 80999653353768227677749252) (lf 1008906378532012043) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 864785690750451752) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709622493385) (lf 9150639012831959007304) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293449) (lf 8781343814799604269076) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 1117012563415990362) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 1117015860944044072) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321433) (lf 1026940568519524438) (lf 15101321433) (lf 15101321433)) (node (lf 3473717) (lf 118759605059606) (lf 3473717) (lf 3473717))) (node (node (lf 1279039888305635340) (lf 1116998268757737496) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55531042054213) (lf 9150449851752004452406) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040009) (lf 765688905285599240) (lf 2040009) (lf 2040009)) (node (lf 3506533) (lf 7305658340891777351716) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335443) (lf 819740897712504843) (lf 999907981276201030) (lf 1335443)) (node (lf 1026915284114751620) (lf 9150449837458353291292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 8486511185782886891584) (lf 16040845519) (lf 16040845519)) (node (lf 17114783975) (lf 6051225687487578062860) (lf 17114783975) (lf 17114783975))) (node (node (lf 385035) (lf 1116998269764829248) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 1053942375476805672) (lf 16040468655) (lf 16040468655)) (node (lf 104576584825607806998102042) (lf 17046683734) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162391) (lf 972867689397911572) (lf 3162391) (lf 3162391))) (node (node (lf 117108525670547) (lf 1117019160754192486) (lf 117108525670547) (lf 117108525670547)) (node (lf 1400987) (lf 105564659515436) (lf 1400987) (lf 1400987)) (node (lf 15504023779) (lf 8412724223781565628506) (lf 15504023779) (lf 15504023779)) (node (lf 3342661) (lf 7305631313796454940698) (lf 3342661) (lf 3342661))) (node (node (lf 2214846487) (lf 981901273039798296) (lf 2214846487) (lf 2214846487)) (node (lf 47834058006599) (lf 139650191573046) (lf 47834058006599) (lf 47834058006599)) (node (lf 129207784521898) (lf 1071938082556772360) (lf 129207784521898) (lf 129207784521898)) (node (lf 3342703) (lf 1071957877390688292) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221601413) (lf 94560953106443) (lf 8781650085962545086532) (lf 13221601413)) (node (lf 1035927981531652230) (lf 128653330300956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5839167571) (lf 123158724870216) (lf 5839167571) (lf 5839167571)) (node (lf 1007707) (lf 7453223273088327909388) (lf 1007707) (lf 1007707))) (node (node (lf 1695879) (lf 14630469643) (lf 1695879) (lf 1695879)) (node (lf 12953460911) (lf 1053952271081603112) (lf 12953460911) (lf 12953460911)) (node (lf 1745053) (lf 128658296356966) (lf 1745053) (lf 1745053)) (node (lf 3440925) (lf 118759605043220) (lf 3440925) (lf 3440925))) (node (node (lf 84023517546408279848181766) (lf 1116978477548142616) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 17114259631) (lf 136350985551916) (lf 17114259631) (lf 17114259631)) (node (lf 15369789637) (lf 8634112177562782056544) (lf 15369789637) (lf 15369789637)) (node (lf 3260753) (lf 972886381498515482) (lf 3260753) (lf 3260753))) (node (node (lf 53330676293663) (lf 1053965465221333016) (lf 53330676293663) (lf 53330676293663)) (node (lf 40136939708425) (lf 8634058111277509328950) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943823) (lf 882795691481792520) (lf 16040943823) (lf 16040943823)) (node (lf 3375485) (lf 882806693175001126) (lf 3375485) (lf 3375485)))) (node (node (node (lf 40134926016521) (lf 139647037456424) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745452195) (lf 8486484144393913319452) (lf 11745452195) (lf 11745452195)) (node (lf 14564368595) (lf 1053952271081717832) (lf 14564368595) (lf 14564368595)) (node (lf 3227907) (lf 7305793435686459179020) (lf 3227907) (lf 3227907))) (node (node (lf 10805715085) (lf 981901273039798283) (lf 10805715085) (lf 10805715085)) (node (lf 20669939748) (lf 1053958868151468072) (lf 20669939748) (lf 20669939748)) (node (lf 140202833862863) (lf 9371927890719907987540) (lf 140202833862863) (lf 140202833862863)) (node (lf 3408169) (lf 828750302432985110) (lf 3408169) (lf 3408169))) (node (node (lf 85232590831888008332066826) (lf 1144008871808172056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 8412724198492798189612) (lf 5033746499) (lf 5033746499)) (node (lf 16577781959) (lf 118757188919316) (lf 16577781959) (lf 16577781959)) (node (lf 3473755) (lf 891813892027105312) (lf 3473755) (lf 3473755))) (node (node (lf 1008911880453079196) (lf 1026906483658653724) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12175256455500754599946) (lf 7822320312737077985344) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007735) (lf 118759067353096) (lf 1007735) (lf 1007735)) (node (lf 1105931) (lf 7305703380186586021930) (lf 1105931) (lf 1105931))))) (node (node (node (node (lf 77978150488493595035746308) (lf 5771558923) (lf 972891880533131312) (lf 77978150488493595035746308)) (node (lf 3020234789) (lf 8264961085922410414108) (lf 3020234789) (lf 3020234789)) (node (lf 6375989319) (lf 9150539929242110165056) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 6124985642184786214924) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293082253) (lf 1116992772206690358) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119165653132) (lf 94563771711528) (lf 95119165653132) (lf 95119165653132)) (node (lf 1117015867454554312) (lf 123159530176596) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244301) (lf 7305631310497920057364) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 1026943869403299936) (lf 14161207443) (lf 14161207443)) (node (lf 12282290327) (lf 1144040757645852712) (lf 12282290327) (lf 12282290327)) (node (lf 123710025179297) (lf 1026943867054456918) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408183) (lf 972885281718435862) (lf 3408183) (lf 3408183))) (node (node (lf 88521223397517) (lf 1053952271081603096) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182403) (lf 8265042165009354391606) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 693635708220506120) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424615) (lf 828755800930730020) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1089541) (lf 10469212167) (lf 999910180299456586) (lf 1089541)) (node (lf 30239724216359) (lf 8043681221830785957916) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750363153) (lf 8486529200181396406336) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 954873081225707592) (lf 647215) (lf 647215)) (node (lf 1433767) (lf 12885426216) (lf 1433767) (lf 1433767)) (node (lf 14698569931) (lf 128657491050586) (lf 14698569931) (lf 14698569931)) (node (lf 3293463) (lf 7305658332095684329492) (lf 3293463) (lf 3293463))) (node (node (lf 116558702747794) (lf 85764591550488) (lf 116558702747794) (lf 116558702747794)) (node (lf 1581231) (lf 9371810775139363586092) (lf 1581231) (lf 1581231)) (node (lf 15772475619) (lf 8486529214475047567450) (lf 15772475619) (lf 15772475619)) (node (lf 3260743) (lf 972867689800564762) (lf 3260743) (lf 3260743))) (node (node (lf 6375596055) (lf 1117009263874179096) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 8486457137089800208438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693613) (lf 999881586956746760) (lf 7315693613) (lf 7315693613)) (node (lf 3424627) (lf 8191237164420267802660) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1105927) (lf 109960223064104) (lf 8781587036667273412678) (lf 1105927)) (node (lf 26940786663433) (lf 8043735265026314502172) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698586323) (lf 136352864600136) (lf 14698586323) (lf 14698586323)) (node (lf 69826975227999) (lf 972868788372684812) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 7600842271574581133446) (lf 15435874315) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 14630469672) (lf 12953460881) (lf 12953460881)) (node (lf 53332690034767) (lf 139653681234026) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211553) (lf 7674728321559367811092) (lf 3211553) (lf 3211553))) (node (node (lf 100065692762246) (lf 327704) (lf 100065692762246) (lf 100065692762246)) (node (lf 21475369008) (lf 9150539918246993887276) (lf 21475369008) (lf 21475369008)) (node (lf 1892455) (lf 9372063005305799114848) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 972867690203217952) (lf 3391829) (lf 3391829))) (node (node (lf 53330676293657) (lf 1053967664244621336) (lf 53330676293657) (lf 53330676293657)) (node (lf 114912455614661) (lf 9150593966940080570422) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718415) (lf 118758261948424) (lf 17114718415) (lf 17114718415)) (node (lf 3473789) (lf 118759605190694) (lf 3473789) (lf 3473789)))) (node (node (node (lf 79791760605864921497911300) (lf 1026915282100977708) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 8486511165991677591580) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 8486484168583169130568) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 6051207677487115059220) (lf 3318163) (lf 3318163))) (node (node (lf 14027071633) (lf 1144030862041055243) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 123151745466408) (lf 1499191) (lf 1499191)) (node (lf 1144037465621479630) (lf 9150593983432754987092) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244331) (lf 828752501456273430) (lf 3244331) (lf 3244331))) (node (node (lf 120407060603027) (lf 100061329932312) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 9150611975841031946284) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 882796794684669990) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 7305793446681575456800) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 1144000075715117084) (lf 1335331) (lf 1335331)) (node (lf 129206509461699) (lf 8486403099391829803072) (lf 129206509461699) (lf 129206509461699)) (node (lf 1007715) (lf 114361557975048) (lf 1007715) (lf 1007715)) (node (lf 139647037456395) (lf 936849888971980842) (lf 139647037456395) (lf 139647037456395))))) (node (node (node (node (lf 1335429) (lf 123151744958475) (lf 909834889216999492) (lf 1335429)) (node (lf 6778298373) (lf 7379562406379015110684) (lf 6778298373) (lf 6778298373)) (node (lf 14027448519) (lf 1053947873035206720) (lf 14027448519) (lf 14027448519)) (node (lf 8523800663) (lf 7231790286609372577804) (lf 8523800663) (lf 8523800663))) (node (node (lf 774698310208405636) (lf 900825487650652224) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 1144008871808172072) (lf 3288719399) (lf 3288719399)) (node (lf 136354476007624) (lf 136353669906516) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162383) (lf 8781370836397368541204) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 1053965465221333003) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 100067101294636) (lf 12886417590) (lf 12886417590)) (node (lf 15101206689) (lf 1035953265466703958) (lf 15101206689) (lf 15101206689)) (node (lf 3375425) (lf 8191246163922941165590) (lf 3375425) (lf 3375425))) (node (node (lf 10537361549) (lf 14630469656) (lf 10537361549) (lf 10537361549)) (node (lf 954873085387358340) (lf 116560447045686) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 109412288176132714901618730) (lf 792714901499052040) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3441003) (lf 7305703376888051138596) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630585349) (lf 85770967367708) (lf 122060287705182) (lf 4630585349)) (node (lf 56628540203047) (lf 9150485866255372320796) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396644407632502259728) (lf 8634112159970596012096) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3080313) (lf 6051252709085342334988) (lf 3080313) (lf 3080313))) (node (node (lf 1302673) (lf 1008916276754251848) (lf 1302673) (lf 1302673)) (node (lf 26941189365801) (lf 1026926274868150312) (lf 26941189365801) (lf 26941189365801)) (node (lf 122610245001371) (lf 126458870415456) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 828755799856988180) (lf 3490073) (lf 3490073))) (node (node (lf 47830433718291) (lf 10469212184) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953510047) (lf 9371846803936382615596) (lf 12953510047) (lf 12953510047)) (node (lf 8634112179769926238370) (lf 9150621008329054142554) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162443) (lf 7453250302382673575962) (lf 3162443) (lf 3162443))) (node (node (lf 14966595743) (lf 125351037157400) (lf 14966595743) (lf 14966595743)) (node (lf 127007486189767) (lf 981884780365398070) (lf 127007486189767) (lf 127007486189767)) (node (lf 69826438291535) (lf 118757590777864) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408249) (lf 972888581192892452) (lf 3408249) (lf 3408249)))) (node (node (node (lf 581639) (lf 9060401192) (lf 972891882277961802) (lf 581639)) (node (lf 1333091880732491784) (lf 9150539909450900865052) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698569875) (lf 8412670170690432434248) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884832075870) (lf 7674611223571009454092) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 3288473613) (lf 16643981323) (lf 3288473613) (lf 3288473613)) (node (lf 417827) (lf 15704342568) (lf 417827) (lf 417827)) (node (lf 53332690001951) (lf 1026937269984608340) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309861) (lf 972886381095862292) (lf 3309861) (lf 3309861))) (node (node (lf 13745439023113) (lf 126450682626072) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526449) (lf 1026915279752052780) (lf 12953526449) (lf 12953526449)) (node (lf 13208400242012121219142) (lf 9371999957110039068772) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539285) (lf 972868789714862112) (lf 3539285) (lf 3539285))) (node (node (lf 87046201075363972919787536) (lf 774704900767809564) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14027399367) (lf 9150611981338590085174) (lf 14027399367) (lf 14027399367)) (node (lf 140203773485231) (lf 891803990382395400) (lf 140203773485231) (lf 140203773485231)) (node (lf 3383707) (lf 7674728331454972461094) (lf 3383707) (lf 3383707)))) (node (node (node (lf 221195) (lf 900819990092513334) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 8634103132980131954716) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295802005) (lf 8412724213885960978504) (lf 14295802005) (lf 14295802005)) (node (lf 3449251) (lf 7674521155976508391444) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 126452897726550) (lf 1543675923) (lf 1543675923)) (node (lf 1396180759362289686) (lf 1008926169741606952) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1144037465621381278) (lf 9150611997831264501844) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3440941) (lf 972868789043773462) (lf 3440941) (lf 3440941))) (node (node (lf 1286173) (lf 1144014369366392856) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 9150638997438796218412) (lf 14161600707) (lf 14161600707)) (node (lf 16711999717) (lf 999906877670932548) (lf 16711999717) (lf 16711999717)) (node (lf 3440993) (lf 7674737335355692335136) (lf 3440993) (lf 3440993))) (node (node (lf 3422871587) (lf 7822194192156302082076) (lf 3422871587) (lf 3422871587)) (node (lf 1053955576127045770) (lf 116561118134336) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 811059) (lf 118760409694216) (lf 811059) (lf 811059)) (node (lf 2684551179) (lf 972886382572257322) (lf 2684551179) (lf 2684551179)))))) (node (node (node (node (node (lf 548869) (lf 109960223064088) (lf 999900284157935664) (lf 548869)) (node (lf 15235063971) (lf 9371720694350722990108) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 126456722931776) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 999913472794427400) (lf 2023603) (lf 2023603))) (node (node (lf 1400971) (lf 100064618528822) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 9371999917527620468764) (lf 97318390292645) (lf 97318390292645)) (node (lf 65426780905495) (lf 9371972920119112007752) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 828747003763834900) (lf 3211529) (lf 3211529))) (node (node (lf 5570224147) (lf 139646433148939) (lf 5570224147) (lf 5570224147)) (node (lf 12416639143) (lf 1026943867054456872) (lf 12416639143) (lf 12416639143)) (node (lf 193520556818464) (lf 9371999948313946046548) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375413) (lf 882806692101259286) (lf 3375413) (lf 3375413))) (node (node (lf 10477894764999764770828) (lf 1026926274868150296) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1613893) (lf 8043645207327418089526) (lf 1613893) (lf 1613893)) (node (lf 2040037) (lf 666609712007053320) (lf 2040037) (lf 2040037)) (node (lf 3391845) (lf 999917875270238240) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204363) (lf 136347495104523) (lf 909835988728627270) (lf 1204363)) (node (lf 125355869642914) (lf 8412580074508629049372) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040714443) (lf 8634058116775067467840) (lf 16040714443) (lf 16040714443)) (node (lf 17114800375) (lf 8191020978444014092300) (lf 17114800375) (lf 17114800375))) (node (node (lf 385041) (lf 1008911876090232843) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 1008906378532012072) (lf 11879702699) (lf 11879702699)) (node (lf 12765696389844703002650) (lf 15435874390) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326223) (lf 7305649324896429572116) (lf 3326223) (lf 3326223))) (node (node (lf 5704491029) (lf 1117018060974129252) (lf 5704491029) (lf 5704491029)) (node (lf 16644571321) (lf 8486322023603420708908) (lf 16644571321) (lf 16644571321)) (node (lf 7181475939) (lf 1117021358502264918) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 6051252716781923729434) (lf 3547567) (lf 3547567))) (node (node (lf 720662262378037388) (lf 16643981336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630279) (lf 126456051843126) (lf 1630279) (lf 1630279)) (node (lf 130857656139978) (lf 936830091722391560) (lf 130857656139978) (lf 130857656139978)) (node (lf 3244399) (lf 936849888569327652) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630683653) (lf 1116978478555529244) (lf 8191291225207982391364) (lf 4630683653)) (node (lf 819750800901554310) (lf 123155772080156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101206673) (lf 116561655005256) (lf 15101206673) (lf 15101206673)) (node (lf 136905708208312) (lf 7453205258689818394636) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1695883) (lf 14227767307) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 954873077803057192) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794205) (lf 128658162139236) (lf 1794205) (lf 1794205)) (node (lf 3326235) (lf 891813891221798932) (lf 3326235) (lf 3326235))) (node (node (lf 47832447049751) (lf 1026906483658555416) (lf 47832447049751) (lf 47832447049751)) (node (lf 2089143) (lf 125355869110316) (lf 2089143) (lf 2089143)) (node (lf 1603336999258325028) (lf 8634103170363527299168) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178833) (lf 936849887898239002) (lf 3178833) (lf 3178833))) (node (node (lf 14966579351) (lf 1144034160575987736) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 1116992771199778870) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110621361574202983892762670) (lf 118757993480200) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3539321) (lf 828759099599880230) (lf 3539321) (lf 3539321)))) (node (node (node (lf 40133852209157) (lf 128652189450280) (lf 40133852209157) (lf 40133852209157)) (node (lf 11745468587) (lf 1144000075715493916) (lf 11745468587) (lf 11745468587)) (node (lf 1531270608053633044) (lf 981894675970048072) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162371) (lf 882806691430170636) (lf 3162371) (lf 3162371))) (node (node (lf 3288604689) (lf 116557292945492) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 1008922871206674472) (lf 1466531) (lf 1466531)) (node (lf 105784551419033653416149022) (lf 8412697198885266473044) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 999917874464931860) (lf 3309863) (lf 3309863))) (node (node (lf 1261025489527668744) (lf 94563771711512) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1597507) (lf 8412697176895033917484) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 738671711003901972) (lf 16577847527) (lf 16577847527)) (node (lf 3359067) (lf 7305703374689027883040) (lf 3359067) (lf 3359067))) (node (node (lf 123708011454609) (lf 85767678656540) (lf 123708011454609) (lf 123708011454609)) (node (lf 14564335817) (lf 9371999931821271629878) (lf 14564335817) (lf 14564335817)) (node (lf 16040730801) (lf 891809487940616200) (lf 16040730801) (lf 16040730801)) (node (lf 3539327) (lf 972891879862042662) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286739) (lf 116557292929048) (lf 8191237171017337569328) (lf 286739)) (node (lf 8338730055520019054755) (lf 7822239228152575868956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 8265096213702441074752) (lf 5302214727) (lf 5302214727)) (node (lf 135255098540210) (lf 5682263784414951669772) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 9887580933094851559428) (lf 1026920777309929483) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96768634470564) (lf 900814488306286632) (lf 96768634470564) (lf 96768634470564)) (node (lf 136904298930389) (lf 9372062992111659581512) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326217) (lf 6051252713483388846100) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 1117012562409111563) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 1035953265466703912) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321425) (lf 1053962166686400598) (lf 15101321425) (lf 15101321425)) (node (lf 3506485) (lf 999900282413105174) (lf 3506485) (lf 3506485))) (node (node (lf 1279038238836817932) (lf 13422362648) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042021381) (lf 9371810780636921724982) (lf 55531042021381) (lf 55531042021381)) (node (lf 136354878750920) (lf 909804095508938760) (lf 136354878750920) (lf 136354878750920)) (node (lf 3539301) (lf 7453232293481722200100) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597587) (lf 864776894657298443) (lf 1071965575314260038) (lf 1597587)) (node (lf 125355869642884) (lf 109961632350236) (lf 125355869642884) (lf 125355869642884)) (node (lf 8781650092566125297862) (lf 8634085138372831739968) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114783927) (lf 6125012663782550487052) (lf 17114783927) (lf 17114783927))) (node (node (lf 385031) (lf 1144019867529101376) (lf 385031) (lf 385031)) (node (lf 11745452199) (lf 1116992771199516712) (lf 11745452199) (lf 11745452199)) (node (lf 14967070931) (lf 123159932829786) (lf 14967070931) (lf 14967070931)) (node (lf 3211543) (lf 8191093040436098662420) (lf 3211543) (lf 3211543))) (node (node (lf 117108525670533) (lf 1144040758250029158) (lf 117108525670533) (lf 117108525670533)) (node (lf 12013887643) (lf 8265006130714777223212) (lf 12013887643) (lf 12013887643)) (node (lf 15772459235) (lf 8634085152666482901082) (lf 15772459235) (lf 15772459235)) (node (lf 3162439) (lf 7453205266386399789082) (lf 3162439) (lf 3162439))) (node (node (lf 6375612447) (lf 1026937269984591896) (lf 6375612447) (lf 6375612447)) (node (lf 56630687899719) (lf 954863182332723254) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071985919098699946) (lf 101165136265224) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3482023) (lf 7305793448880598712356) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 94567328481320) (lf 972888583474593862) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 136349911810076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107603027) (lf 125357748158536) (lf 6107603027) (lf 6107603027)) (node (lf 1007725) (lf 972867688861040652) (lf 1007725) (lf 1007725))) (node (node (lf 1433759) (lf 15033491552) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 1117002666804314152) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159933780124) (lf 136354877866086) (lf 123159933780124) (lf 123159933780124)) (node (lf 3490077) (lf 999900282278887444) (lf 3490077) (lf 3490077))) (node (node (lf 84023517546408279781031942) (lf 1144000075715018776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114259615) (lf 139649520484396) (lf 17114259615) (lf 17114259615)) (node (lf 15369789605) (lf 9150621011627589025888) (lf 15369789605) (lf 15369789605)) (node (lf 3293521) (lf 8191264180520473935898) (lf 3293521) (lf 3293521))) (node (node (lf 35736342732825) (lf 1117015860944044056) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120453641) (lf 9371927874227233570870) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943791) (lf 891802890870751240) (lf 16040943791) (lf 16040943791)) (node (lf 3391869) (lf 891813892429758502) (lf 3391869) (lf 3391869)))) (node (node (node (lf 40134926082057) (lf 900814488306286603) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772016811) (lf 8634058096983858167836) (lf 15772016811) (lf 15772016811)) (node (lf 119311307530437) (lf 1144024264971305032) (lf 119311307530437) (lf 119311307530437)) (node (lf 3252619) (lf 7674737324360576057356) (lf 3252619) (lf 3252619))) (node (node (lf 11879456909) (lf 1117009264881107028) (lf 11879456909) (lf 11879456909)) (node (lf 20669939732) (lf 1117009263874179112) (lf 20669939732) (lf 20669939732)) (node (lf 140202833862815) (lf 8412724220483030745172) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457321) (lf 7305631311597431685142) (lf 3457321) (lf 3457321))) (node (node (lf 10404368998033136959498) (lf 864791188308672536) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5570617411) (lf 8634085127377715462188) (lf 5570617411) (lf 5570617411)) (node (lf 16577781927) (lf 118757591572506) (lf 16577781927) (lf 16577781927)) (node (lf 3490139) (lf 936849888300892192) (lf 3490139) (lf 3490139))) (node (node (lf 8265006124671624773776) (lf 1035913683047612444) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12175328513094792527882) (lf 900825484362317888) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974947) (lf 107764488110088) (lf 974947) (lf 974947)) (node (lf 9060401163) (lf 972874287944171562) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 1106053) (lf 119855827861528) (lf 999917876343980080) (lf 1106053)) (node (lf 55528357437477) (lf 8412535038512355262492) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731143) (lf 981890277923536960) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 6272559594774731063308) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293049477) (lf 1116992772475125814) (lf 95118293049477) (lf 95118293049477)) (node (lf 96768634421388) (lf 1008900880973791272) (lf 96768634421388) (lf 96768634421388)) (node (lf 123159866671304) (lf 125358553464916) (lf 123159866671304) (lf 123159866671304)) (node (lf 3260685) (lf 7674566191972782178324) (lf 3260685) (lf 3260685))) (node (node (lf 12013756563) (lf 1026943867054456843) (lf 12013756563) (lf 12013756563)) (node (lf 16577388695) (lf 1117021358502264872) (lf 16577388695) (lf 16577388695)) (node (lf 123710025113761) (lf 1053965465221333078) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424567) (lf 8191237156723686408214) (lf 3424567) (lf 3424567))) (node (node (lf 10805813403) (lf 1144024264971190296) (lf 10805813403) (lf 10805813403)) (node (lf 125908377215173) (lf 8486403093894271664182) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288176133265261609034) (lf 720657306387382280) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457383) (lf 7453250307880231714852) (lf 3457383) (lf 3457383)))) (node (node (node (lf 872488965) (lf 10469212171) (lf 1071967774337515594) (lf 872488965)) (node (lf 56628003282983) (lf 8265042150715703230492) (lf 56628003282983) (lf 56628003282983)) (node (lf 12396644407632502259728) (lf 8634103152771341254720) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 25233924214) (lf 7453178237092054122508) (lf 25233924214) (lf 25233924214))) (node (node (lf 81605370723245044590002182) (lf 954873081494143048) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 954868679756480552) (lf 16040452263) (lf 16040452263)) (node (lf 14698504347) (lf 136354072559706) (lf 14698504347) (lf 14698504347)) (node (lf 3326231) (lf 7674593213570546450452) (lf 3326231) (lf 3326231))) (node (node (lf 116558232961156) (lf 774704900767711256) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581215) (lf 109962706092076) (lf 1581215) (lf 1581215)) (node (lf 15504007331) (lf 8634103167064992415834) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 828753601236353050) (lf 3293511) (lf 3293511))) (node (node (lf 10805829787) (lf 1144030862041055256) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 8634031089679745056822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 720660604922314760) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 7674737337554715590692) (lf 3506547) (lf 3506547)))) (node (node (node (lf 73735) (lf 1105960) (lf 999917877820375110) (lf 73735)) (node (lf 26940786647049) (lf 8412670146501176623132) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916739) (lf 139651399532616) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529118) (lf 6494019602851450667020) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1187857) (lf 15704342539) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 15033172008) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825498701915) (lf 139654620758136) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244321) (lf 972885281584218132) (lf 3244321) (lf 3244321))) (node (node (lf 100066162565254) (lf 116553870016536) (lf 100066162565254) (lf 100066162565254)) (node (lf 21475368992) (lf 9371900847131911159852) (lf 21475368992) (lf 21475368992)) (node (lf 61029808365639) (lf 9150621013826612281444) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424597) (lf 828753601639006240) (lf 3424597) (lf 3424597))) (node (node (lf 53330676293649) (lf 1144039658134208536) (lf 53330676293649) (lf 53330676293649)) (node (lf 119310502125765) (lf 9371954895824997842998) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114718383) (lf 999889283538255880) (lf 17114718383) (lf 17114718383)) (node (lf 3506557) (lf 999900283486847014) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79791760605869320014209030) (lf 1026915279751708683) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055131685) (lf 8634085118581622439964) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564368581) (lf 8634058121173113978952) (lf 14564368581) (lf 14564368581)) (node (lf 3326211) (lf 6124994653782087483412) (lf 3326211) (lf 3326211))) (node (node (lf 14027202705) (lf 119855827861590) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 125351037157416) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008928926708908190) (lf 9371954912317672259668) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 972867689532129302) (lf 3309867) (lf 3309867))) (node (node (lf 14698127515) (lf 1008906378532012056) (lf 14698127515) (lf 14698127515)) (node (lf 14161584323) (lf 9371972904725949218860) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 118758396878886) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342687) (lf 7674728328156437577760) (lf 3342687) (lf 3342687))) (node (node (lf 2617548835) (lf 6715389547731715719196) (lf 2617548835) (lf 2617548835)) (node (lf 129207314800843) (lf 8633977051981774651456) (lf 129207314800843) (lf 129207314800843)) (node (lf 1007699) (lf 14497021960) (lf 1007699) (lf 1007699)) (node (lf 85770966892568) (lf 118759605223466) (lf 85770966892568) (lf 85770966892568))))) (node (node (node (node (lf 1597573) (lf 125351036649479) (lf 936856486981271620) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 105563585773596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14966989007) (lf 1116998268757917760) (lf 14966989007) (lf 14966989007)) (node (lf 8523800631) (lf 7305577262904345001996) (lf 8523800631) (lf 8523800631))) (node (node (lf 774704907479523466) (lf 12885426187) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449485359) (lf 12214255656) (lf 7449485359) (lf 7449485359)) (node (lf 1117015867454554312) (lf 139652204838996) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211535) (lf 6125057704176870785044) (lf 3211535) (lf 3211535))) (node (node (lf 1946329107) (lf 1117015861950873696) (lf 1946329107) (lf 1946329107)) (node (lf 136352328261814) (lf 7822239236948668891180) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622460577) (lf 1053967664244621398) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408193) (lf 972891878788300822) (lf 3408193) (lf 3408193))) (node (node (lf 88521223348365) (lf 15033171992) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026930679425286276) (lf 12214517814) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411962059) (lf 101165002031112) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457387) (lf 7453277329477995986980) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1409392645) (lf 85767678558219) (lf 130856380727406) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 9371846795140289593372) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448521) (lf 9150620994035402981440) (lf 14027448521) (lf 14027448521)) (node (lf 16712130777) (lf 6125039685380314759180) (lf 16712130777) (lf 16712130777))) (node (node (lf 1433745) (lf 1035937874518523976) (lf 1433745) (lf 1433745)) (node (lf 35737416622121) (lf 1035933474257109032) (lf 35737416622121) (lf 35737416622121)) (node (lf 120410684874907) (lf 128657893703776) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 828759098391920660) (lf 3162395) (lf 3162395))) (node (node (lf 30238650343447) (lf 954848888546885656) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114341559) (lf 116559775957036) (lf 17114341559) (lf 17114341559)) (node (lf 1876069) (lf 9150639022727563657306) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 7453277323980437848090) (lf 3195211) (lf 3195211))) (node (node (lf 10671579287) (lf 139646433148952) (lf 10671579287) (lf 10671579287)) (node (lf 927851487757353094) (lf 1008906378532274230) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 69826438291503) (lf 101165807435784) (lf 69826438291503) (lf 69826438291503)) (node (lf 3424633) (lf 972891879727824932) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1237127) (lf 123154362794024) (lf 999917878088810570) (lf 1237127)) (node (lf 1400875) (lf 9371900838335818137628) (lf 1400875) (lf 1400875)) (node (lf 981901281160872082) (lf 8486457146985404858440) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17114783983) (lf 972870987395973132) (lf 17114783983) (lf 17114783983))) (node (node (lf 5435957261) (lf 16644137080) (lf 5435957261) (lf 5435957261)) (node (lf 417811) (lf 16643981352) (lf 417811) (lf 417811)) (node (lf 69825498701903) (lf 1053958868151484500) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162407) (lf 8191246162823429537812) (lf 3162407) (lf 3162407))) (node (node (lf 18143619768329) (lf 136347495235608) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526433) (lf 1053936877918928940) (lf 12953526433) (lf 12953526433)) (node (lf 13208400242012121219110) (lf 9372063007504822370404) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359063) (lf 8191102054232423186464) (lf 3359063) (lf 3359063))) (node (node (lf 106113677910173) (lf 864776894657396764) (lf 106113677910173) (lf 106113677910173)) (node (lf 14564270279) (lf 9371972910223507357750) (lf 14564270279) (lf 14564270279)) (node (lf 140203773452495) (lf 936839987327189000) (lf 140203773452495) (lf 140203773452495)) (node (lf 3408255) (lf 972885282792177702) (lf 3408255) (lf 3408255)))) (node (node (node (lf 352267) (lf 900819985864507403) (lf 352267) (lf 352267)) (node (lf 59926672416805) (lf 9150611967044938924060) (lf 59926672416805) (lf 59926672416805)) (node (lf 972894631594852500) (lf 8486511190180933402696) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3514795) (lf 972859992816402452) (lf 3514795) (lf 3514795))) (node (node (lf 1812111379) (lf 136348502523990) (lf 1812111379) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 1026940568519524392) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1144036915530023070) (lf 9371972926716181774420) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178801) (lf 8191102048734865047574) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236565) (lf 12885426200) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 9371999926323713490988) (lf 15235342531) (lf 15235342531)) (node (lf 15504023753) (lf 118760544362566) (lf 15504023753) (lf 15504023753)) (node (lf 3490145) (lf 972886381901168672) (lf 3490145) (lf 3490145))) (node (node (lf 6644097059) (lf 8412490002516081475612) (lf 6644097059) (lf 6644097059)) (node (lf 1053962173398212746) (lf 12885606464) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 679987) (lf 999906875724562440) (lf 679987) (lf 679987)) (node (lf 94560952975371) (lf 882806693846089776) (lf 94560952975371) (lf 94560952975371)))))))
set_option maxRecDepth 524288 in
private def p36069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c05b869d0f921a1403a80052361475616980d4a3a7014c1cf514b816e452c0a544038112100a8e8c061055203528e7c3d1086d473620f84fea39710b427f43ff88360ffa8e4c03701211a9605b86a5238f1dd43d585c48deb1a2437a50ad84aa42b28e1c40700ae0db48e151c580ae470e1e783b6a15b42b48915105816e441434e46a1816e1a843448074a383147c22451bf87b61122353c6a7016d46f62c08326a377015c0af814aa37302f4061809aa36f140c84251b58d121d2a337c0570cdd46ce34e80b6a36308bc12050ada15a0b228d7c64506411ece3e887b30c0146b6280843ca2a70dcc23d839ca263015c129803b00e11c0e34487028d6b057c0708255053a1ad2373c50308791ad602b86b50eea1b9c11f800f000a44c235ac0570d1a1ad48a95143a286090a899c0b7226607728d5c27505ad46a635886c2a26f005405b91370cd51bde3ba86f6a34f04248d2c05f038e054a8cfc05f0212467a395c7b90e55468e1018292a343017c8cfc1b902a51ce638d87388cf319e405b519d80960a2c8cdc20304491a7e34f80b6a10b02dc21e90850d39466607782d6a32f080489f415180be07140a8519380ae03648c951958c6a0c9a8c9c08d00e646463448694a31f114426984a6a31b134c6a5511b80c2446a130c07f04c1462e160835aa31315ec11551878c8a0c9a8c2c7510e361a6a1dfc063083a0dcc1df51838dee1dd434c518181de0a3416b5157810603bc1469156a2ff1efc39049b3936604840928a5a936726cc093894aa2fb18e48bdc6510f7a1f443e751798e1a1bbe3d786ee82ab017c0848154a2ef113c33f511b8552446a8bad0c50a0d45ce3098638a2e31f7c3b4c7d10ed11efe3e087bea2df1a9405b47558fa21d5232dc61d09b6196a33dc67b0ca11f6e3ee87db2219449602f81c522491bc63e486f0a2db07ec2ad82448dc71ee4371516b838a0c240ab51698dae1a263dc868882af017c0ab515d80b609548ae516786a60b228b2c059016e452c0a7516381ea147c0f8516181120ffa8afc2ed2217442c31c409d810602728aec03900e11a4e3e58692a2434484162507d8c02194483e87b08d071a0c32d512b8a8a18048958784a2af012c04c51498dc21bce3e586f2a287452437146df80b6455a33cc69d0f921a4233ac739016e19e435346698dbe1b9c33486750d0a1cdc8a147338d4202da337c0b70d3a1a84334866f0d0a1ccc8a1d14300e9456e3dc8732a2b31b9c3ba8736a2af07ec120515586da12141dd515380e2000c0a45151811a0b0c34987cb0e01453e044914d883603528a3d147016d1ac63dc86b0a2971ac48a4c7b90d41451e35190a30291451605b86a5058e1c1633a8704a287001c1db46ad8f921ab28a0c059007603840af911f80e202dc88f8684a27f0ad40308307048d1b163d486c4a27b020c04d512da25a1b7a89dc1b1029144e63e486de8d831f2c360472f8f921cba89bc7cb0d3d44d636981daa267447c36946e5817a0b5a359c6b30f521b92898c14900e244be356912d8f921a12354c7cb0d5144ae3ee87b0a25319d437351278fbe1e6e3e8879aa24b0c240a8422f8dce02dc33a86a4844f089c00e822ea24707ec11f5121816e1bfc88fc7c90d39447603082b522370804123511988f604da83bd0770c6d445e0318373078541e600f803104491a0e3ed86830f9b1f3432847198c2641e2340c6810e314456105820d0c1d444e11c8efc8cff11943ad863b0cfe1f12888c1d10a0d443e30a8636a21b184c877510b8f7a1c263e887088cfb19f43df8636a2131efc33e872106a9441e15d8354a20b19a43a38438a20718841d78488a20318ac18d8646a1ff425c01950fd8406012c11450fb8c3e196a87cc71d21ef07541ab50f58e3a1c4e3ee8712a1e71d543e8877aa1e3074c1ab50ef8c92196a385c70b06ae19f439050ed8fb61f74383509985de194484c870aa1d7050c17e50e985b6439e11c82fa8f6b1ed430050e58d9a1d5e3e087568ecf1d9c3ee86c8a1c71c3c0b386bd8cfe1af2870c06f1b65437e3a990dd8fba1d9a86dc7670fba1eea86cc0f305ad435e300876b0f821ed286ac48921a71d4c3afc7dd0ebd4346866860ea19f1b3416ac7c10e150b3616a82cd01a94336016802f0a79432e31281430915432631b90c78a0a43163df87c10ef9430e30f82faa183113423150bf803600bc1ce50bd80a20e9285dc20504060cc285cc331216f021c10182b104e542d626490b3837607aa841c37b210542c6044842306f6100a857c131005a08aa856c6df0f921bfa855c0bd018213da854c0c101a207aa853c063077d429639a90a38f521aca850c3c1213f158c2b6860ea13b031c0668032a13719443c490998f821f4a84bc205040e183a84ac06308460efa849c62709e9424621680d4a11f107c846c1bd09ed422e203843a83e702ec06481ee83db07cc05e81eca113189c3235087819e07ba842c7c90e8d420e044842307f513e60448375210513d627c80d109e9420e20d83faa10319441aa87cf0fa21c7a33dc7d30cfa1c2c3e7867b0f7a41aa83fc6510ece41f63ee87cca0f718e42a287bd0f0f1f443c350798c72196483bc7bb20eb1f743ed50738c2e18ea838c11902f541be30c863aa0db115c22c8032a0d718ec2f982eca0d30824157824ea0cf193426984510949) (ReplayFast.packedGroup 6 0x4af604284ed09d60354010817aa577154426283a2a573037c0218090a56f1a1403a52b5809a027290cc1c502a51b7629d92188aeb107c27e45738ae615d4307453d8a7a183a1bec37f06fa183a339c6dd0ce544b68968240a567068c89e52b1883a0f02957c5d50cc94ab615580f306c20b5a955d0bb04554aa60fb9131225a08fa81bc40d081240dc813856907b20f02953c40b0f014a6601b9298a54b017c0e280d4a547145c0f852a1805a04c294fc2f502ad4a3e01b83d1251d4a76347875108794a6e2c38326a53306040475297a1ea0d5294ac5db0cc94a4e2e585aaa3f3017c8fc5291819e07a2947d16d00e54a361518732a517034c22446f78dee1a643d75289802e44f293ec0ef009649f2943c1bb03d14a161a8928385c20cc2940c6c10daa076293fc33701a947c615581c923e149f6146809ca1230724848527b86d20ed293cc5cd01a949de029839ca4eb1a4c36a5273862e0c4c307527188520f1a848c2b9212149be21483c4a4db14bc2d6526b838a464a8b4d16903b549a621490a6a0c3418420c905ea4cf41fc833521b806e036490d515380a2454a932c3dd214d498e20e90a6a4c30bb4384871f06a9497e1ec90a6a4bb15a41e3525b829619c68518670a4b31074224525781e2069489e52558b0e089a929c373214d4946116924f80620e7a926c7810d4e1a1439c80752497001c1da5249890a053a89ac7812269491e85d8224a48b05f409c45c38eea170a921c373078d49060118224a47f012c89e523da12e08b291dc68900e948e62158373078148de33b8706a46b0bd418e523386be0c72918c7250ca148be1b983d9074148b633182b906a148ae016822ca45315441d0476587921122300c7650c01489e0e28156a44b012c911c0f122794886078809ca43f0124050521b811a460c13151ff8d2602428f9c0f503d547a632891cf8e4a0d5a8e4c37906ee183a8e2c1b30f0144ee038912f2275026e025809aa3770bec8d9c7130e0d450614e825101ba010413e9140a36303d422451938212054a8b6c6870d26023a8aac3c9241545460af913aa28701240cf809aa28301ec8a8467980f619e287dc05b236142d602d91428d07192434150a180c64282857c0eb23d119d62078674a15b0a74856466980ba19a23eec1ad22811f6607291ce8dcf102c37347d780ba45b23eac41122a91f4603d91928f9f133485a47cb809e42ba3e4c1ad23fd1f0603191f28f7306b48dd46b5835a1ad23dac40923891ebe03d91c88f5b013c11247198c921c623d5c64921f501d602b807480e3015c038407380ae01ca03bc05700ed1676325859c8b37192c2cd45998c9616622cbc64b0b2d12b632684ac8953193425444a58c9a12920b5c07d02d508fe02d823e812301ec048426380fe098a0b6c07d02d905be03e816e876f01741db408d80f602321f7c08107dd0ed602e83b4877701741dd43b980ba0ee2122c05b0489090602d82408487016c121414f80b2053a0a5c0590295053602c814c829301640a443ed81020fb21f8c08107e1023e03d808e812701ec049426580fe09921f9c08107e5195e32486568957193425544a78c9a129a32cc6490cb11976324865c8f531f043da47958f821e523b1c7c10ec51c5e3e087168d771f0435d47898f821e223d1c7d10f9d1bee3e886fa8d971f44365466d8f7219b2355c7b90d551e063e491b28ccf1f24333473d8f921e8a393c7c90e791c9639387248e231c9c38846d18e4e1b423bfc7810efd1dbe3c0876e8ecb1e043b2475b8f021d6a367c7810d9d1e7e3d7879e8f2f1ebc3cb478b8f5e1e2a33bc7dd0ced1e663ee87988f231f743c8471b8e361eb23bbc71b0eed1d4638d87508e5b1c6c39647758eea1eaa36ec7750db91dce3d487728db31ea436c466b8f9619aa394c7cb0e5119463ec86508fa71f5c32847cf8f9e19423dbc7d50ca11ec63e986508c031edc30046778f62180200ac677002919ce33980148ce319c400a466d8cda0052335c66b0029199e3338014a247016c891513b820a016489d518f8356486a8aec64d231d196e324865a87f702241fd40a181060282123c061048d0ff604483fc88030224200424f80c2093a125c061049509260308248849b01841264273810e09ca1e0c0630781056602f81588133020c04c409f8106027a0a9c05f02a541c6042907082f702140bd43c380c60f0a1e2c063078942561bd9094a0d3018483446bf81ce06ac0b0915d0d0a1f2435f921aa43b14c41c2521b80fa03fc0bf816aa43314e4019521781c6457290ac1b902ad484e12882c4a11f145c847409b810603b404d52118e8e10ea907c51f03d948360de851503d50f1e03183c6a417191424e52098a2a06f427e520789b62d623a2c71b0e89481634892038f921afa900c07b01ba09f4020808ca3ff03f40ad8148a3fb02140e191f0a3f70adc8f3c06123cd47e60dc80d4a3ef02f406084fea3eb0acc2f046a3883e17aa05bc6a3016d47ce07b841d01a947c607b91ef883e03528f6c485194119e633c8090a3d709d416251e9879e10e28f3c56b049147961a981f0a3c71cbc342467580ae020433a91c2a3c31c9c392835aa3bf1b0439850ad80ae42b21ffc08907fd47766a08d2f09b6343a8a1d143016d448e1509122a3b71d1c21e51d98e621cfe3e5873ea3af021c15380d48d3b)) (q (ReplayFast.packedGroup 6 0x400c02f8f2320c6382406480bb03e23e1c0af80611fd61feca27c2550bd2405aa26c729072150963fd9425100123f642e88870472160447e544ba0065112a24c58d1171511e47e888704722172a19c0cd019250caa22c0cd019240f4a19c6470c4e13f2801c0cd0192400c27e9432a88350fca208d9f00be510e0ad8daea883017c6df943fa87e057c0b08e78a87f3a4c0ae8eec8d670914359814ea87b008400b8136a877057478554338c8a50cc06680bb089240eaa1cc15d02be3a6aa1bc05f1b6a50dc6e45433a006033406484fd286550de0ad8daaa86b217c0ea8852a86719141f3903aa64f4c9c3bc54318f5650be1aa942d8e4a1f9aa15c70905dd22f645e880703aa2272a14c15f02c239f2a13c8f903aa228a801c6452005509611c8822a84713341ce5421850e0b5a9e7c839279d21d610a821910e9400e2c680cd017616042c384492005505e031805f1e1237c40af8f6ca007032405d80632052400c0f89417283f208c40383af1025400e6fa80611fa6017c785801700460cfca0e825504a6400c7d382d1045150763fd885d02862142a0dc0611bb23f1c12b8f8a9f3709541298f9aa83321f411c88bea82f017c7858df502be3dbaa0ac0631be2094c7d25413875e0e3480d5411802e008c115540f8c421804881540d8b0e08aaa05c0cd01761122869c44d2812434c8655409824a4c8aa03c4b707f550163458735079e0ed40038072a8070a7487d46698cd20902a00c1bf02a54ffe0fb93fd854a09029fdc137099a04c29fcc437247748ec3a553f7803e0094015803120da11fa84ed09d07814fd621583c0a7e715c49bc53f181a203040f853ef818202fc33185e0a7db0dd41fd53eb853e037439953e9894605ba9f3c059036a45ba9f2c3830c1d4f8e25e9082a7c30a8412253df84824f769ee86e88df3098c37c93dd8e3617029ccd3990b814f6e1cc804f0aa54f660ea93d7a2fe18f29eac60f084e167c1c183fca7a71edc3cf8596a7a34f444a3812514ad4f460908127135d4f3e3fb8127101d20e6090812510714f360308249005203529e5c4a70ecf1d9c0c653c98ba215263168664874b0e341d284670bf617fc2a493a105dd0e963ac875d0f161c441d253c7871a4f162938542a72717c42f99392a78706ec99e53c189ae12929dfc04d014140968128dfb079a40ba9decdd91f9a0f347e753bb9f8a3f442ca8fd8a25b44b403a53b982464c8a9dbc6230a5641f29dac1431e1d4cfe99f8506a767163424b53b18c2e45f29d7c75b08c54eb62db8658a7573a4c74381811c354ea688582eea74f020c00c8087005208ac14a53a58106021c14953a38a8a4e863c5870ca73f020c04382d105254e7616d812105dd4e6e16d82eea7331dd48b753979d1e06047095395889e1192875c62521d54e4e232939185de4e3e388875c8ac31584307538d803200a4115538b8112021c94946818c320bf431d86810f8d4e2626b84a6a70f00dc03991910f5d4e163d487e0a603113c98087b0a707172c2f54e49830639229c0c2af041209229bfc2a926f10a0e38487a305060bca9bed06709a61da49bdc77b0a0d4de61008248a6ef103c1b683bb23b20fca9bac05b03ee199a9b9c41306da156c1dd53718ab60ee29b7c10522954db604084110f01417e06e80e71b153e0e82f85031f054dae077828901394da62c88272a6cf186c32c536581e606ec06a536381e64d860de80d4a6bf40841e89038a6bb3b2c1e88ec4a6b710ac1e25359854e169c13947db8fb61eea9abd33d01aa02141985355a2f641ba960d2c1076945c68b884a6a6a70fec2d740158e8a00529a8c31d0c8d4d3e07a80ed1c454d3601b808ea697128c1f6534987a23c529a3c04f026d460e0fd808d230609829a2c1b1020a05aa9a1d1b508714d068c8808ca67f1dfc3e9533d810e0ac406a533b81fa041470753398e3e0d5a8a5c059229546a60d8816b2352052a37ac6f504c14cde13c933583f60982999c05326631544115532f8c62183a996c1bf0222056298ec42326394cae1959284a6530b543905327a0ea195a992c5250a894c8e2268464a257149489553218a0e04ee3bf87e4826b04ec00d8134a63f0ac41a8531d86f60f021d2c2f10bfa15221cdc39b003e0e9298dc05307494c66026837507394c5e16d871105d94c5626b8506a5d716c497544ad89c612b2989c21105d94c4626d8506a61f0b6c17e459b8f6e1e7c2cd530d8bfe0bba985c26b06614c2629785a6a60f1b3c3e9530589ae12a2981c07d01024b6c227876b26031d5c23252ff8ef61df43aa87bf08ca17c431d52fba5f60bba97ec5330a6200ca97dc5f30c75475616591d4a5f3175c06a52f78c7645fe8bf8356a5eb049c0c752f384d616a2978c6510bda18ea977c2d10bd54bb61018272a5d7020403f92dca5d31efc3ce52e780fa01ec972c1d303194b8e8ae92e18cfa1daa96fc41f088e035296ec5270b354b6e22784aaa5b3016c39b915b22521ccc0058240a5af02042098780a5ab020c07680d4a5a7006c11252d186e60f5c853527583b249d404652cf809a44f2966c04f0455478e1db91e300e947be0de80f523dd429602c84850faa42940a752cb807e016406d92c90f921ab434852c9830a0232963c5350b4d4b1606e80430cf14b0e01e83cd076e4b068f18072a57f404c806c3cd2019) (q (ReplayFast.packedGroup 6 0x1543f788ff05ee246c6d642f78ab60a94399915b077600441b8836f22ca0be417b94958c6e19dc3dd50c78a2a36a248dc7190cc6241248ac3870a46153429a8915123616c42a145098792033405d85010866142486384491b4d524e39a915b21461ccc004814aa18f14048635491847221a2a46c4491c09522e29385b10a89431e1e480cd0176142422490c6a90f211c0e988aca18f10cc70283c9104211e424f4509a82a10cc8638508a8fb0844179504b8a4a150a284c509079a51f4219882100c2008ca46892b290e412ca45948f8aa24b32825d0450bc6412aa46c061004615ec966948b90d25226a44825304ae3f9c2f48fcaa9133e447df82550bd23e82a43c3c9019a02ec030855b08923f9a284c4331042018c03090511fca17a4809825510d2018c0308fe520a217a4809805f1e3618f43de87c50e121dfc28494858d6a0bdc177548388924142a40c663105151fe38482f2a8fb10cc1e480cd0176018ca3e84491db551f621983c9079a502c76a947d28fe5044755547f80c23adc129882110d2431e863863ca8fb018475b855128de3aaaa3dcf0702be3daaa3cd02928ef0f3480f5229804a005c91454759f36506aa39c55128214a2605d92889e5b51cc79681831c8951ce0c2817f1c6910cea1a83d108660f244108063093a410403180611fca009400b9471873e15447dc946f84a6215aa32c8251026185c31e87bd0f761c243af82ef0bfe1222a30c15f1ee9517e031805f1dde057474a54578c26195a3fdc2530ff550d60318433282a38029b7c35f03e122f6410849488670f2c1e783c9086622f46fe485b86da0fb2219c3c91042515c24a84328fe306c49b74433804a005c1e49457074215ec1e78433086a2084a30943500c2378402f8db30ca6198c42d87f11256511431e81ad22e9515e06680c9282a23f4a30544580c2378402a8e0b10b60a943524db78f7a362e38482ec9b1336246cb8d87030236526c4cd891b16060c6db4d89830a05fc6c45415879222f6410849c90a3032405d81f1284d208606480bb10a222f44108645288a0f24a2b81f1282a0f3c1e58def08f6509ca3254158c8a018c0308fcf282e1fec2c394112829515e1e48063004a005ca2b945f1be1515e1e48025002e0f3c1e59456a8db50646f854458b1a201c45e863f0c8a018402f944528d70b8418c54598eaa4dea8f1c013000a478a410c8bd0c8a224445e8063002e008ca2c84910b02161c3fd941f104208ac10c8fa4a8d300f403983930e521a1aa33c2d106c9518e1e88f10a8b3516444888510b1a018c0128017100e517e1e783d10b0e0e8480d5459912251642c280cd019201846ec8df9284a0cfc27e54599122201c012801728b2515ea2b8deea8b3214403183cb1be151060319441289f0f3c1e88ed2a883018c6d0cda307963682a13c05f2881224619988bd0c8a2144a138891288a0f3c1e8806300be3c2480d815d08f63b1aa22c8bd284e124432280cd0192017c43e88b902863c3c47ec4c509ed224645e864500c2376445e94270922224443e94451171224645e864500c623f4a22858111220ebc6f85445828622f4322805f1b5d509e9d988bca8330f3c1e8901a80cb019489b48bda84e5064403858711795066a0c91010b16161445e94251f0922f6a2c9419117a018400b8023288a08aca27944b1f220d8c12b8fcaa89f094c12a944f06c63e82a2cd42728b1516e092846aa8671614a125419917a509ca2c94190b1a201aa0cc0c9017607c400b80232896094ca06944e917b509c06480bb1c1250cca0c81f11b8e163445e541980be36cc880941d220201846f0801700465064a2f542790a2018402f801700465184a1994272202516c6d98de1283a161ca2fc22b1baa09441ae8deca8b744041af9462a84f032405d806300c2005c01181f1284e0f3ca2f8fe528b61feaa13c3c900c63804a1394658b02507aa13c0c9017607c46e380631c02509c1d794650b022462a32c1d50b0222aaa31c06300c20f3ca2f8fe50b025092a30c0631c120f3c82b545f80c6017c1e78f1b02be3dfaa2ed1310d0a08f43c0545b8b0e094c1158fb8a8b3163442a526185b64982a2bc58707414b0e1b492c291530864454545580c601846ee8fc99f1a095c7e45451a46e0bb2a0cc57d0b165062801c25104a637b242dc0631c16156c7004851a006214442d5435819a032427e485b8ff650d470280611bc2005c011885aa86b1fec00b8023286a094c12a9451281a3efaa28c017004617a42c3822b1f4150d62c38f8490a3161c42880c9017607c48018017004608aca25944f28a238146e3943504a2514e2f48deca8a3094c42f8853286a14248e78782a89f017c77b8dd502be3d52a25c06100be378477e815f1eb92146a25900300c2017c00b8023063621446f08efd0b0e08ac7c28f9102be3d741b18fcb04ae50727c2c7fb00c2005c011822b104208647c84851a8960c6c801805f002e008c4288db31c0a507442dc5e91bda0944a068dd490a3512c801885100be3c7c18d80170046507412a8253202a3efc1b1822b1f0a15f40af942490a3512c18d944f20060334064805f28a213dc2f48f0304aa21743fd885121a6131442d5451a816005c011858b04560c6ca0e85e904aa094c7d0544fa896400c030805f1c12418c7918feb28a20c6ca27941ca8a3) (ReplayFast.packedGroup 6 0x3fea736c1ff02fa0be41e8818500c60f249448e6d0a1239c27f6c063053a0a841968fec9fd33f0417c81ff02c2018c814843310353f061e480cd01763f042244e979d2e018ca2a8f9d84a63e727e0c2f903fe05842658fc10fed3f8600b92409f8303240be802100c607fc7e08f2d098605ea7e0c17d251110ce28184329b8b06146e24f1380fe07ec3354dc581b6023a6e1c65306a10be603182f91c013706262839c9b63009400b84c907390be603182f903fe017c6d8880b02b6146c6e147658b6645f217cc0631be2018c1e4920b1c0107fe1e480cd01761d9422481ff1e26018c17c8df11bde0f2c6fa47ef9b8237141e58dc285f30be48aa876583fe3c4c17c8021002e146426484cb026651046d341ff85f207fc28c80cd03fe02ec3b241ff8fde0f440ff82f900c63b6c010801708f204da769c27d01211fbe0ff8f1305f20f24031901b0c8a1fbc7694f7b8f8618f2790c485102507fe1e783cd1e260be41e48f2103fe19143f7c479093507fe1e783cd1e260be41e480cd0176018c02f94791e0e07fc224815f0a3e3daa0ffc3cf079a3c4c0ff806300c2017ca3c8f071f9a1fbc7bbc5e91ffd3c8676a8f178a32502a789c2f91dcb0f242844dad9b36156c6d64ee38ea210ea770c1f7047d3b7e38882f29b57147ca05485d9b3e3b1c1e78eca8a13009400b847707390be61e480250042005c17c84cb09920e7409c850885f33b0417c450980c636a476e83cd1dad0dc697f81d30a150be60ff8063004636ac76f8ee10a120be417b90511efe0f4428183712081142676f8ee100c2017c0118509079a0f3c8228fe71e3e523c2428fbf04a62172770c0c9017606840f54edf8042005c26584c902651fbe20a8055036a12143f78ed981c6095414e878122961a1400180709d830f24a054dab80c636a476e83cf1dc1246e03189159bee40ac1e790388a13017c6e38e051b66140c24288f885f3018c70041ff879207fc48a82f91b5614241e783cd1236412428790449d6f07ec87d450983fe0be46d585091d6d1fee3fd8fb69d6f018c1e4905107a2246c8204e7d85421b7a284cdab05f2017c0318f1b122a39f428b8f7f02be03840308fe50a123adc820803d1d8201c412a85e9257d3b0602f80631e36145c7bf81ad02be03840308fe5019a032c0648055004a1a1434586d903ba0d4c2f49013053a1ad417a8351245a13ac82c92d707f6413a75bc2f900be018c78d89151b5639f428b8f7f00c23f94218838707a61cec38485e9290a404a755c25325513a5e15d825528a939f603190569b570be40ff80631b5638041e48e050796246c6fe4e7b8fb645ca6d5c91505f2143c7044da584fa44826cad10b2735246e012801708fa0e7217cc9150a320be40ff8d951b4a381c1e5891b1bfd369628689149b2f1e049084d9585f2018c48a850d1c050be648a81ff00c6017c17c83d1079a50f42478d9520a63c6428a8f7d02be209440986170c6e1eec83a875f0912114440b84eb21de20a26cac06300be144c28f8f1d1f02057ca3242f983fe2454284850d05f135f67b783cf1ed9358e7ba83cf1eed0be617c8d63079e246c823851f1ef5358e0319043123711eca1e42f980c6008400b82f92232410a17cc0e112360f24030805f00aa0f3c6b1943d091e11ec40987e9104a3c5c6be90231fc20ebc1d68617090618dc3dd81fd05f20a742f4900e9b27009400b839c9ac70384030805f0042005c8238f211fd211ec0d6922902663f040be891fa2d244c248dc021002e4464031805f12360f3c8218f110a2a518248dc91b208e3c4c28a815f1eed246e289851f1e2e057c7bd4915a82a245248cc57b0741245648d850903fe24541e78d931ac5245648d85091042247c06680c900be38246d98d951b2e246447c84fd090e198431b806300c21ef43c389150ba215e26cbc3af11f136561e480cd017637f41e5948c9ac70f341e78061208a3f7c2f48d632019246ea0a80631c02246c1e480cd0176018c82083d12905246e284891b03fd364e0308023291e522442f4d6b8f7a1c249cd491b8792009400b839d08f60bdc03180231c020dc6a4783711f710bde03180611fc907fe28483c900c60184012801703fe3ad46d182f71db6510448d839f0aa20dc4753491b83fe018c6d182f71db63b7476f805f1cf6145474a815f00c6368ca2080611d6a0f240128017073e15443fd8ea685ef018c0ff8edf05ee144c76e42f78a1207fc0318da300c23ad42f48d631d8107fe0ff850907920bdca05891a9ac7095442f491b879a0f3c76a891b28e63aaa48dc0611d6e0dc6129885e85ef0f240ff83cd079e142402f82f70a1e3b2c77086450a2a3a5c07094291ad6018475b8ecb00be39f402a88130fd220941d78483090e0eb431b87bb03fa0be41528ee50e32520217bc05f1dce3b8c7408ed90a3e50e40128017073e15eca0f41ff9b5614241e481ff104212746d441ff80c2366c02f8d931b3e033402a90c71b2e06b46d485131b4e510420483cb01d2191417b83af0906121c0ff837105f2020403e8da51b2a12f49f6437180c2366c152829d1b5a17946ce42f9835a02dc8b786d922520be20ffcda91b3e19146b180611b3607dc0ff81fd1b321e143dd85510a8e18dc49342f9835a091417a8143064a0d4c0ee41fd83fe07f433b42f79ac601846cd805f1b26)))) (q (q (ReplayFast.packedGroup 6 0x4ac37a91548def0f2c70346f58c8a0f2436fc4c909351aae227846283ff113c0ff46a9a0ee195a284d1090c7913660ed8ee30db510d625e817a886706b4073914a875b08942a942f7830a036c93a423b8b8a0d746e141ff8eaa118a0a3c3c905ee003c0a383cf079a07fc6d8904483ff003c17b81ff028e0574790850f04750ea60c2817f1c7108ee1e4800f079a08ec82442f783fe051c0ae800f1e420bdc0a381ff02ba208441242f984aa21a217bc3c9019a02ec224800f028e0f3c1e6904500c23f9c1e480cd01920bdc242848720c618dc27b87c5098a1dfc9148fbf04a6141442f42f783fe051c0ae8812828f003c17b8147075a204a0a3c2f703fe051c3f48dc7001e0be417a83a91b8e003c1e48e05079610cc6fe8db110350ea60d680611bc203f406680c900aa17a46f6829d01ce02dc8a586d9090a38241d485e309fa194ca2243a98196032405d850103ba076c1a9817d02fe0d4495e8dbc85f31fa40d680fd00aa13648a380e901ce514c7024147801e0f2417c8e05079637f46d8812b001e0be426c81ff01fa0bdc702840906be033406480bb00aa07bc0be83a9086a051c05b914b0d8a12147049345211a05dc6de414785f2381428481b5028e50d447c45098256003c17c8e0503fe03f417b840906be10d406480bb03de0ea426c8055228e06c40cb8dbc89b301846f0829d054a37b42f28e0a886b10d446743a980f601f46c881951b790be617b800f0792033405d84490a2e3c8470442f7801e07fc1e4815b1b8e0bdc6fe83cb1c0a1474a0542f783fe056c6e383c9019202ec012801705ee508c0f542f7879236c2095c1ff02560bdc17c815d1bed0be617b805f1e190bde0ff811d0256509c00783c900be0bdc6d783cf1b5650ea17bc1ff023a04aca13800f0792032405d815d119212146fc851503e2224424e412b82560f2417b891b1bea003c1e585091bdd0bde1e480cd0176112402f812b1b5e003c4098df7090a144c6fc423b819a02ec6d88448825704ac07080e301b208ec73182f71ec908ee2f4800f079e0f24031891b0a1251e2095c00f079e018c030812b047651e47e9913128e63e9a11dc1ff0256003c1e6806104763f3490b8f76847707fc01c812b00e217a4a399474825704ac11d8ee5123508ee095823b0792033405d805f05f2470478642f98792033405d91c1001e0f24a0585171e4240f211dc6850d5a1a1c0ff8039001e0f24030805f00aa1fa41d482f91ee23c347ea84d90f9206b407e9033081e0db411d43a983fe017c3f486850d5a1a1c00783cf0072018402a8f6f1e163f4c3e481ad01fa052c1d483ad047708ec33542f987923c5a146c1b5090a052a11dc23b0f0104ae00783cd00c23f341e7901f0d1a1c14342873d2272032c03180230bc617a48128fff082e156c14f8255058a1b7c2e0827526d23fc2007c3c9019a02ec03182f9001e04ac14686a92832470481446a9801e0a3428d83c9051a11dc01280170742161c24a428d80c640ac095c28d001e04ac17c44d9804a005c6e084f8825704ac1e48025002e0e7c2a88e9710ad0bde05d801725650a3600782f903fe0a3417b815d10150e2617a91ae85ef018c02f94631e310a3628e8ec082570d8c2f491870792018c012801705ee51c482083d120a1003e17c81ff00c601840078f6d1eb20e247b3812b09b20a34a378f5289b302ec00b809c8257018c01c8e4501b213640958695011d04ae26c80631c8a036402f8eef01fa01847ac811d28be00e41e486890d5644c40958f5308c248a42f48f7507a23df226cc0631c8a3cb406580bb00c60d741968f63235601840318f5903f60a8406c86f704c10e260ff8063001e01847ac811d05f2517c90b829d0d0a1bc41c484d91c8a3cb419693371ec513660ff82f9001e018c1c4817d023a517c0308f59242e1a34382829d04aa038c05d801723d602621c4c06300be3bbc07e811d28be01847ac92170d0a1a1c354869301c600e41e48055025611846c98f750712023c7898e451ec646747a987ed26e9003e0ff82f900720f24031806100be05847e086f50ff6136405881ad1e123bec78c8f0107a2485c12a8f111e361a14343864522721aa46c984610256003c080823f0d02209226cc2f903fe05841e4806300c2017c45e8fe31e32404490b8255053a41443f584d8917b0be40ff816101c200e41e4806300c2017c1e8843303b61b5c34486ab00e23a5c73692171df622f47ed4e6d80c6017c8048f01117b48a407e846102551fee73687fb09963fa23fdc7fb08660be41e88e6d0dea07fc0b080e10792015445e81ad06ba076c36b86b1246a1f22219c501086522f6031805f004a005ca118f108ff739b437a8fc105f207fc031902906ba018c3fd8f4b1fda0f2403080631fc6179482a819d054a39bc03d88bc9fdb018c82847fb80c601847f18161023a032c0b481a723021fea736c6f505f207fc0b087f6917b017c0318f1900c23f8c0b080e10072005c01184d922623edc1128275051a0a1c73791831ff513660d680fd02c2038401c80550d0a1a1c34586ad0f021aa436c87b90256076c230850109b222f237acfc105f207fc0b080e10176018c030801702fa06140bf8e6d1fc639bc7a5809904ea3fb48ab82891f6e3fec89881f705421bd27f6c06300c23f8c8088fed242e1a14378832d266a) (ReplayFast.packedGroup 6 0x184ca5947e384be18543f18cc3296630321b8c25f07d6478c1fe900f005e007c1c18375086215ec09c855323ea1624145844901ea0dc4a5bd4b7149d0dc60938e8d06e23a7666b85b9199d0dc609394b90b7232f41b88c069d1b3a3474e81811c5152e60938cc306e23032a5bca51214a292aa59c1d30cf9478e20d91e2a7ab086499252dda5ba4f5464d825f07d63fea96ed3d504be131c1f592dd1ff61634526812715ba314c10c838d20a94b769ea92dd0672097c26383eb1ff633545268cd3024e184c1998d9517514f5696e84c727aa33ec53e812706662f6c9cd870f0eb64c8c68f53d5992e4b7419c83eb29660ccc2c08ccb174a331430f93d4a9674b7419c84c7199229246658613024e0ccc6ca8ba4a7ab097c3f152dd84be131c1f592dd26f64f547fd94b11935529638787110eb619442fb8468a7ab52ac64b537b8c4e199419484b527a94c369868468a5bb097c1f592dd192e3fec64d52dd898e0fac261825f25ba3fec5268c091ff632a465f937b19a94b7612f92dd186e347c6ae8d4714fa4dee22681d309b652949bd52dd980a097ca598a7325ba298c54094b589b61f7c30e90eea967049c65d8ca51996074ca2cc4db28b24c8aa58cffb149a049c66993930c761ef4384930d294952aea558127149152aea558cc8a95f356ca56cd1f22fe29f2a55d3930c761ef4652844d294952a626d933ea94f0dec21183fca94b1d542328127149a4b763cd92dd1491528e8e787e6a94305ec942549f85b6114483e549d8662526e0e0817aa9330864a4bc64b0a4e16c4a47d09b0a8936de16d8db6a7a7192c29385b127a5523603e807b11aa4e042ad8e2ea9131da4833548583a6073c4e45483a51e18ea97fc5b925fd520630e84e30d054fa65428c4103a64fa2831d063144d51e60688350983b1ef43b48c1ca8eb17c48774c2783a6252a60ecc2720ce3072a39c4db1a19435e691937d1a751e763ce8789278930fe00788c0983f003c44e4b8d985230fc6188c1f171a113c86b5471805e007c09b546f889a1ea2a32c2db05e151564ed812528a9518e09282eea8c3097c7fd545f824a45daa2ad39322ed514e30b8d22a5bb16c496e54458bfe0bb2a20c219160150ee30f8658a87347542f554358c9614ac30a9494a85318b42bc52e1a5c24a22a0fc2db246e4e6aa0ac61b0fc716e42ce879f0fc5502e0df811102f5435e83382db0a56435aa02c63b0f7a3ffe38487551ffd50062ff8464a7fb4e3c23253f984220e1c2a950dfa0ce437c99153eb9b6e18f29f4c34717ca4f86385939aa78f1ef431e52fb8f461ec43de82d525f54dc62718d16a6d3074c0c85365a0fe4a229afc6451b7d4bfe27192fea68309442af53378c1e4cd63158350a5ff0ebc82d52e9a6ba367a964c2d505e54af638382eca1c3050c87052bb89ae136c66c52b3824e04944a752a99ff630ea947d47f0f794a2622793c0a4eb113c9e0861325c1495e2719430a483189c9575235889e4b6c86f8462a46316e438c522d89ae39ea914cc2326fa306a90bc0eb220919f633e835aa2ff11348bf5211a6be37da86dc5b1185530f66098c41184e30f496d90db221d482e00f822aa3c7109c2f5517b889a45ea8e0d23106b14316862863ca357431428551a9875e15722cec52b0b7216728c1c2030aa546061c690c0a2ff049c8bdc6170cfd455630b867d8cfa1c826b5cd6b20dd44c63ae871127351f8e3f18658a23345fc837510b8446154a863c2d505dd42be3d890ad85aa4e6a2cdc64b0b35429630985b90a5638e42ce5077a5d218f2831c1d1130d417e7658e930a063b3a418c00f106141562359049a71e0bca45ac00f116940960e9818aa037042c09c500f8bd60acc2bd85e0a01b06dc0f74ffb8c9616c47fd4fffa61a11927fdc5270b353fc63248fed8c2645f27f4d17b0c793f2607293f89f83014c95d4f9f81ca50127cec07b27d53dde07582c89eeb06d48524f67881a42ba33ac0e50ce93b4e07190ac808301047694f6583664fa27b1c5b1278d3d4e20b93709e970aac9b24f31820a46a2796c03f259112b622884ac9e43037c94746e781d21b9a3ebc2a30fad1f5602e87d48fa300dc3e84e638416398a48dc0531235224620388908fdb070c3f64f19838610d204cc0ef0131371601f8dc49e2f0444a004f1581c6417a789c1c924591ebe06c87ae8deb159437a4f118092495a48bc8730436245a784c55b0cd137a615980d49ba337a46e882551f3d37a612882531bd13c0621492d09df7433c1774eef84360a12772c21910993b8e24786469d831e242a24e97a5c2419a10bc2170b6a4c92737c2a9049939b6016801b0455398e181824a9c9308041254e39a5d218ea705c60d0631370e89780729b8303c404f4669a3c619a26dec1fb27c136c6027813887530ea47248f309b5750fc6fb4d9386620a1c85c49ff871a2b1240dc0371035246e14388f98aa222f610182288d53184c354489186d60fb242fc56927e9206e06c934100e11fee7e482551f391fb621284bd09f51fa63f48215043227fa3f4c9dd043627b23e4c0f303d2132c0f8473d84d60a3a37ac6030c124454154824881330a240268098828f0b6c83e412b8ab64ff2007c0cd0176017c1e4800f028e04ac37a83cf1e3e11240958147001e0f2402f86f5079a36c478a46f580be36ca0a3c1470257)) (q (ReplayFast.packedGroup 6 0x4f449cd54dba72211aa682c1251a0a1e32a6ac4db0cad533e1d7863b0f861e5c2ae53fd8a4a185483d537b85b6188c33b51a98a5616e48d44db785c218c418c4d67889a4ff49cd4d039b6e41ba680d3912811165e313866486e30dc4681833926f6359c1a393c90b2e2d4c6808bb7296e33ec10d85252746532aa5ec2db299e1c341764597a81a0d1c1f594bd0b2e325aa67c5270f1615122cbc527167e2e742cb8c9ca97b50349e48c970a4e2cfc64c8b9d0436188c83d537ba14a52f26b3c3711a06131c6b38a4d068e131c9bd459784360b6c313859705d94deea06864b0f620b54a6789fa9acf340c19c834706e24dec0938cc7296e05f45d48b4b2736086c99b871107fa1944018802f003e08b409c8d66a6f70dc4681834707d647849bd45978b2e1c329bdd40d0c96049c328871126f64f4c2db86650c4e4e6c5d5537b824e4e6c5d245978f3e19942db85969a074dec64d937b06e20fac32594d50af6161c64f8b3f0b661e8c3db87bd0f3e52e48b98d02a9ab4dec1b894d4a9b310c42db85eaa9af012c05054d5a9aa534c1f5940d0c961edc3cf94b929ae52ec67e858119f1535e5aa858116a153567f694d396ae33fca5dc21b292d4dee263937b149a0dc4263937b297615ec2c38a4f0c96534c2d987a30f7a3fc48878a82a9a7281c9188a00a9a32944a5c8a4aa977131c9bd94bb0c963a743db879f07d6293c52894b90b02292aa5dc4c72975533e5248a0d299b086ca65c2db05d952ee3258e9d1fd14deea5d94cb0b0e4deaa65c371297653229f2c38127c953260938b4b296e331c66a94c78436531632494c39dbe1942a5dc3712976161c2bd83eb23c2530a5bccb8129722de2a61c64b169a335c66785b329831edc3cf94b8a9770dc48f094bf024e52eaa5ed33707f952ee325940d0f6e1e7c328871107d652f4a5c94bb1992160466254bd8c9650343288711297952fe325940d0f6e1e7c1f58b4f169a52e42c08b48a97b332ca5dc21b05e53fb63258fed281b16c4a0650a58062007c852533781a6030499b54b98a5616e42cb5317a62e1942a5bccc70b6a2d2aa06c5b3168d4fa612f8ffb14914cde16b91e2a5cb3fec66450a587060dd41d64c438aa616241ce43718112131c1b88c43096e0cc417382e1214a4b9492083fd004a007c8ea940d051d4b9699b92e506a1429605e80d107fa007c89e940d0529310e62184c7214a0d1c19c84c3193a2ff49f48a40a6270b6c989540583a647a2852c4c7188629042638c4306e24b9464e8bfd098642949f4cc95173a074c88c50a585c2327c64a83590fce196c6484c43898e0dc462183470672130c85293e9024e2a145158a1920de0b6c3de87c70e121c94176835504220aec14753e9a5ba4fa46a850a5898e310c2618339068e4f2432590a5280a28b45148a090a56185416d863b0f7a1ecc2268a20a80b0dc42638c4309864294a0284b706620b64303860b255e0ff41ba855304224fac52754058c963a7432887a30e4a1c443de8a4f06aa0aec147821120d54296621837106960ce41a384c7266e0224852831f096e0cc430382e9255e19941fe8025003e475409c82930bc64b54093905f180542961a58339068e022485284b706620b64303860b255e0ff4012837523aa154c14982110116049c178870f0e221b3c3e3819103a62e8c8378cc0a14b192c09391e1201e42948578bd4a6f7049c96e8cd2a3c3049c96e4c439886131c8f084c3148d478626191e0a5bb4e4ca0251e19886330409391e11985310e1b884c725ca310c96e5337817e034c16583fd0526007c89e52e585a2478c147829307fa012c018913d017e03c497791890bc14b765278a510c2618ec3dd90750cb6290a621c3711886302c863c12723c23032812c64b22f9310e621812703a64f845d5812705c20cc41ac81690eba409423286cd0bfe431a1acc6d10e4a074c198816906b24b928d5c5b119754296605900f0c96074c32881270e4a1b440c8835981160d64149500f8b623322621d00f0576310c746435985760d6274ec5b1149134163ad846a988708441474c138b724f4a3d0c26705c20d1499b4371898e4b74261837127924dec19c87a1192a2ff45208c9d21e21c843df910f19311e861a387a1149e049c6058cc11756074c9f047a1a7920d1c83487a1063e4f244f18a0d149608e42c484951fa91e861a393c9024e1e8415d8c43180e304c5c14c43824e403c65e8ba3182718546ca47a1868e478c1fe802f003e162409c8495063e3b321b8d2dd0986131c2c383710af6310c6838d0514b633cc68086130f42304c1998bb705b618e474e8aec8f43341c30981d30f420aec33e47a18f42341a621c57b0b0e097c64e83eb193e429464c437186e2334c96e83710986131c6218a4c9d3b1eec11c871305f5310e62182d11d39310e0938e9d057646ac62191e18c2650128d5d00f1aa6184c884d1090c71403e093939329653a768f183fd07060dd42a982111d1b049c9c994828f43478c8078431235645ca1b8d2dd0986131c25a84b706e20b448f183fd201e00bc00f838306ea15ec09c855323ea1624108828b089203d4194860f0c221e845278a510fc748c452547a1824e3a3417987110f8e18e474e437184be0fac1b882bb0af652dc12f87e31816335c6608ccf03a616748f087a08fc71f8c65e8c0719a2) (q (ReplayFast.packedGroup 6 0xdc41a39161255e18445bf8c41a3c630f615d910896ff192c675900f19fa2ee46708527293d1e861b88b7f0be20fac200838306ea42942a987a10422327464f91730f7a1c243b482ed0bfe324c9e08c94983b184c2d88e3929712dfe2f88b7f192d2e362288ce096ff525c10c8ad0958352e4893907c8be30dc41f585f127920ce45bf8ac129be458420080d1255e49048f1802f07060dd430386110576154c1438d93238205a45c68c3c958317c41b88fed15812f9630a86171a492b062f8834706722dfc1b89161255e18448b083eb23c60aec60e84cb295e2f946208ac1145608647464be586aa1c843df863917ca2c5c10c9260983b0aec5c68c41185e307431c4b8d86aa1c7c39087690f7e18e46a88d2720ce34fa5bfc5f106e22dfc9148b8d22c2100426580d1255e478c017838306ea181c0bd8d930aa548a61b88fec9ec70e347b193af0f194706265817b0661437e2268d10971b17c41b8916108024abc3038b7f005e03441f584cb02f60cc412f8ffb29552dfe2f8837122c249042f8833916fe192c2f8834727920dc41f591610802034495791e3005e007c1c183750c0e184415d85890aa6133c0ac831f092a08446c98137032e437c5c686371b561ef44c289812912260a86fd2610a122eaa7f6d24122c12a3610d821915192dfe1b885f122c20ce42008031003e0fac8f18fed16fd426e0ce82949fdb4abc30380c101a60b5c267822b1fda3ed6a30829496ff0d1c95783390c0e490406080d327920b5c15d864b099e08ac7f68b7f1f693fb60ce828906613ed67da81cb052a0cb40d3811d210230ac60d90df18453ed68e0922918552dfe8078cb1198a2e94566c44f05b650d23b2d09b2789195612385788be31d9432a85f1099629323b2c7650b0e0dc432a876521624584200841b0062007c1ba822b0b1a335465a8cc716fe2b3427184d71a2d2b367da9047208637fc10c83cf15992dfe1c68c528ecb0dc43b28fed16fd460e092846496ff0dc42f886550eca2dfc8c1923109962a12918c61328be26928c1cb7f1a6e34fc30989c5024a18ec3de870928820bca5bfcd4128aa35823cdc533230519ee6a08b7f1ac219342da821b0cf51d961b8865507d632d465f8cd524ea334a32ac6550be20dc41f5879b296248c4265940d0b021fa43b285270a8a1e143cc94d08ecb2a04535876514f548c61f58581246252ec5a78b430eca2d22918d23119951d962dc861b0eca41fe3ef86588f3719542f8837107d6458420080d301a2106c213802f0b0e4bbc3cd84cb27d252823cdc3eb22c2034c068841b084e4bbc2c0879b2462505483f9289182632f2a0acc13196548c66588cbb198a135c30d87650fbe41f23cdd231197119561b886550f363fb6a5887a187fe132c8b0840101a6034421391e3005e0e0c1ba92ef29420a1c2a9479b8caa17c43d0879b1fda132c52747a186e21e843cd53d38a4e08642a247a187d6458406980d10836109c97793d3196e403c32587d30f424b929e9c6131fe216c4658945f13411e6e66b879b250b192c7f452318f36192ca7287d30f43097c3b792848f3716c466547658a56113c32587690f361ecc96d94e30b39195632a87650f4233041b883eb0af632dc94484d70ede1f94667907d8b72186c32b47a18f4215ec9188cbc8f430dc41f592750af648c465947658caa335c661876507d615ec668910f0f7a1da48338cac8ecb0dc465c46558c960dc41f587a120fa53843b294150b62149c65b844f20fe4a24252833327a61f345ea865505b619da83fc5b10c9641fa3b2c3eb0c261d94a74844f24ea52ec293864b06662c8ca4ac2db292953a6a5d8b428ecb192c3b2844f24ea2db42d987cd21ba12945b3c4e31a291d96309864b0eca2d9aa70ccd70c96503419994e129762d3aa70d35517bd4d96a5d8b6aa0fb1e841b883eb22c21004069803104e64d94a74844f281a192c3e690dd094a4b6c0b494eb0a4e4f4c32a94e120f953ae7f89414a9d35034a73cff1196d4d968b080d3080200c413980d1281a192c1f58cb90f9a4374942d2db02d24a12970d1e322c11e861b887a107d64b84660900f0c964d9465b52e1a5c253268d58ff0a5c3184c9708cb120d716c47f847a186e20fac8b0840519ae1e8466547a5824a4b723d0c2750b62192c7fd87b127a60b543df82a3221e17143d286f304c207e483545f186e21e842f894b1a14a10022f8c7a10be2532299bd33722c11e860be837122c2100406980d10836109c017838306ea4bbca5087a1295b154c14391e28f430dc40be8401005e458406980d10836109c97794a10be20e0c1c08cd5295a478c15d8cd30f42495e5d48c09196a495c65454ad87d60dc42f8817d22c2106c21392ef080200bc06980d12942097c31a94b12959538e12f94e2a97f525c10c8a9b0b022a62a0ac64b1a922dd469c85b326c917c6093864b02fa0dc48b0840101a60344018802f02f650548528273281a1ec416a87bf0eae0cc416c82f108ca17c42278637297e086c10a8afea82b0dc42008375070600bc8b0842708360344069817d07d64bbca50825f1ff6539c8f182870aa64b942c094e5282a3312a73c3eb02fa458420d842725de100401780d101a6528412f83750706478c14385530c6a3fec0be94aaa9cb3fec66554e382d2538616c8330a9bf429499b8402a9bb) (ReplayFast.packedGroup 6 0x15ec5da479b889e0b6c31d87bd0e121d543d982ed0d56148c9fc43ad975216cc58e426d993616cc59f412982520d1c2668c9d20a60b846609257075a1f8c00e803104da0e743cd43ada4ce1f4c3b783aca4af414c93387d30ede0b8419883ad82d232dc6788cd683ff0074018839c82530d1c0948387075a19c492b8ff122e641940ff87bc875b133433883ad24af416c7f445f18f7e17c26a8c52d265d19c63258d5082530b840948671003a1f8c0b49288a483495c388924105d94a26944905b250a3352944cff122e61ef43b488b319e2419665a85b3168533c62279388916732fc2d98b448ce3133464f83ada2e61efc64985f1192904a617092fb025214cc2989289029f003c459412999e215ec26683ad0aa600c4108840103ea00c417a84f5092a0f0c8328611062e0c2c31b87bd0eaa4fac7869033207a40ac81085ff05be01640da808106d61214232814f025219c2678c57b099a33c49f08c93245a416a9f0cfe927a719343258ce8a75f186430a8bb499ef0b6c30c82fa99e34ebc67b8cf10b7233ca9d7c71919ed4cde0078806a0cb00b422f9064a5ff136c86952fb810a00a43f152f18c26186430a8be2a5cb4584964c425084e165a95ac0ef25694a2693a803302e61f8a93ac2e705d200ca5c2c63b0c32185c5c252678c9a192c69f52578f8e4bc2920c5f90be645f2893c2a704e5435e1ba83fca16343b4177506585ce14cc307505b99aa16cc5a7505399a616cc5a64c1789b6305a826d42f0cb1411e10a82ec9ff704749d44fb589b61aa2703c21122bd1bf696486fc9aa319243268d409a9b0854a654d2f8e3e0d6a643c1d3190e064268bc27d05e532063b1876a98834bec511c5ed0bf24ea22cdc3710992449c200838307024584213841b0b36288c9778c4119a6490467091e30576495c66a4c41a24e4584213841b14464bbc2cd8cbf19024abc3088c41181132062cd9127196a166c9168cd497cb411c82983cd1c0d2dbe947863c9447449c200801f006242c42cd83eb214a08b4a5b8a23266e0ce45b78cb50c9a499c6544b6f9a5e35445b78d471aa616042c6821b1a2e353464084e3075e3eea511c59b224e100485294b7006245841c1802f084e0344858837107d63ed419c8333197e13340bd8a23196a19343e690dd20ce34a45f284d70d053ed68938401006245840698273005e03441b884cd02f64a226abc64d22f934e60e8818a990f1b3436882d50ca217e41774c13a8fe1f7a2cdc3710992166c1b891272162458420080c10062007c1c0838306ea161c2c08ce1099a44f4115841b084e16342c3924107d6321c69c83eb1f6a52ec31a83eb182652fa69cd4bb1f6a2d3a643cc871a722dfc66285b9209a416c83283cb189d34e663e8d151a8a4bfc6964c878c9634ec6918d59190e2f7c6a584d308a214ac16d940e96ff135ca394a9784362d3a512c21b04322a5a2f7c121039e4f822cdc3710992449c8b08a25255e181c9e485ef06e21334200916106ea0e0c0178427083603441f5817b16fe0cc42f5825f050e154c807859a96ff00c43f14a2586e21334512459b9ff6166c2958d5696f3162424e4a25a24e4584213841b16f24bbc200802f01a2034c2f783eb2942097c972912722c2109c20d8b7925de0344200802f01a652841ba838314492de61b884cd224e17bc200802f22c203440bd90a5201e00c41c1842721620fac93a833314462dfc32587b70f3e52ec5bc4b7f9a72357c6a48b7516fe355a693c5370c1d346607785ea9537086c10c8a9a983b138c26b8d1896f701bc0b34a258aa60a1c2f54a238fc6181c2bc82b50ca91f8e19882b104e517be89383710bde0ce42668d2722c2106c21392ef080200c40698273070600bc06890b102f60ccc19886070caa106c21392ef281a192c1f587e329762deca4b8c1d04322a623f1c7b10f7e45cc31c86151ab117be893837121ae45842f784c9255e184426683eb188228945118e97144117be89390d706e21334200802f22c20344069864b07d6528412f87e30b3617bc8be47e39d3a29442bd87e2a553184c30b8d12a1af449c1f5817d21ae16c429391610802034c068802f02f64aa4957860728c20cc2954d4a104be166a86bc17d224e0dc48b0840101a200bc1c1837502f64ebc26490d7255e478c30386110576364c2a991091809435e0be80d101a600bca50825f06ea0e0c1f594ad23c60aec86b8613299252cc60250d7a1ae4aa29d7c401005e05f48b080d102f600c40698273251349d49578607066149d6200803122c2034c139802f01a25282918ce6d2941435e6a581d321ad3bee16d81211df6063a5bdc64b0f621efca5d910f16f548a6028839ea24f13141b8510da0ea4d9a83ec613204b185466847a1842a2c1a2f8c4d70fc244321b8c5f119361e842f883710b0e40948b084270b02106c97785871fda49041f5864b29a6530467c94bb16a140961b891610be2478c15d8fed0c9642045fe4fed8b62325a670c2e10c56183a3d0c3710f42349c6704e3985aa532a3cdc79b04e52dfe2d98b7e9a4f4584200841b084e4bbc8524d258b624f4a670c7a10be20dc48b08c9d06662e7430c841b084e4bbca06902496ff135c56047a18f4217c45fe47a18f420d1c2f8837116fe458420092af07060dd430885530422478c15d926118822ee25bfc7a10be2))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec09484c71a7e16cc5bb8613240e2f3a69fd17d1fe2514a68dc3470252503458b81290cf6192c68d4d338e221f1c8374c0f859a0d924c2cc0f1842517c4c24d21a0ea138c8774b5b89c62d6a5afc4e30fb52c8602992508cf72c8433d8b17025219346198b5f296e4ec2590cb1720d62c8260cc7510db52f3e3ed863a964319ec58b85b10c9a30645908347179d344e10c9240983316c460c4bcfa7622d8a590c64d27624d545904bc58f7a1eec3e287550ebe1dfca2a4b7d979e15125b4c5b51fe119ee58b867b0c2619242638b7d16d216c48be4b7d8b6a45f25acc4db1cf519ee33d84c520ca2d6458b83470ce24ec46894b5996fa192458b84c718662da45e28b5896fb19ec58b84c520ca2df461994af22f930e60ea81431dd92f6e0378dca962f133458b4b7d8c2e18645de467b962e2ca41d284c70ce219ec2d88fe8962f2c5c1d2812916524bec6af8d491ab62dd42d994b51a412c5e1d28cc1074a2df459492fb162e2e04a5a8b60962f0e945be8b2925f6194438887a30fbe131ca5d8d611a7e135c58b4b7d8b6a16c45be4b73825232ea594cc39165204a45ed8b730c962d74a5693b097b730e40948b29098e52ac6998e39068e2f6a71cd4ad26a934cea5583470b66346e9aa93b1178130e6594833902520e945ba8d5b187216cc325908105822c42676d185086d338e0758438986716d460cc21b24812f5e3938690979f1e2c7bd479d8f3a16625e6c0eb053e44825e2c5b127612d2e30c9494965304a4a568b29098e490410d94af26aa4ec41a38b2096530e9466983a516960d1c32585270f620b545e2821b16c24d945944bc5874a0d1ca658baa96970e9464e8bc5068e2d2a5e2c5b50b622d4a5a5d24104362d4c3cd8b1e965f1d7c3dd47a98c4a1ea2591d15506ad25a69c784688f53050c5a584a68ee70e3462643a5874a04a465d83a50f5232fa273c0b70ee6139a3d4c4c70a4e192c1d287a906660ce44b48caf1946149c325861d08a22d145d1821b05b651424b4cd3312d22dc24cdc61d08a2138c8b890ee8f53131c2d883a50f52266c6618b2f168a328c10d861d08a2138c87787df0fc21f9c38487630e4a2c8c4cf4b2f898e0e946574b2386ae0bcc0ad848a933730cc6109481183125a65eb8bc51a351ea62638347074a1ea4293864b1746086c16d94cb0e0e32bc4cd8ca28f53149c3258b65165e2c8c5ad82db08a218943d486770f661c84383871506ae0bbc17e815b12d12f1610d82db08a2189491b94ca9337114431286768ec30b6ca3143a593360ccc1d28129178a131c3388bcd16fe2f3c69b8d1f17b61144a5b87a30ec2432c4ea4bcf8252266c1998bc5098e0e945e68671281a52d46524bcd8ce2348c69d8d5d16ee2f7c22884d30b661e8c3b090cb13ad2f16094899b179e131c67194b719c6192419987b105aa2f3419986490f461f7c26b8bc4979b2f34a668b6899c7192419985b10f6252d45a08ce3173d2f3e4cd83a50252131c2668bce99c7086c71c4bcf8ce20ccc1a9817d295a1f343d890dd0eae45743d887570f9a43742938bcf19c64f8492b928119da32b2940c4d3195945766a08d291a0e4574269940919db1ec43ab87a30ef64c8c99f8505231e06ac074928099c7338c5dd84510f530b6c31287a8979f344c5e78ced26cb0b6c312946ea6434c848774bc58cb61eac5e2499b898e04a44cd83a519962dfca5694bf1949266e09483a5098e4d94a5694c1297a135c33894ad0f461f7ca07899aa96b1e8ca5a499b8cb6266aa5ec6712979530660684d717fe52fe30e8682a6cb0e942638c0126ca32845a18ad50cb60b04a175365a6ca3502a5eccad1352134ca0754018f6242643ab94009e0705747815327a64e141a903c4d7240d52e63d590eda1da532a60bc4d709b626e237ec4d7182d16662938598850b086c37e8284a9670864a5e47658c961d92a58c38d0d5552be326864b16d152ae326864b1a6d4ca687b932905dd4e461798cc78e121ae2640c2390abd2d2e640848a8fa7109427b43a5867204a41d28cc7074a04a41a3864b295a1f4a4e2c2db04364e8c17643a5874a04a4a568347138a2d2c64d84c519692d2e32687b105aa2d2ca668ba8938b04a4a568347138a192c3d882d529561e8c857c71f21ed27161a3864b295a1ec416a8b2d299a2e0a1d2c58d068e0e923e9cba5168e52bc3d843a58252131c1d28cb113424e445d243a5a95a1f4c8578c77138a2da4092821b074942be325899d1742049485747d3a95a19343e987b10eb60b5492b94aaa95f2b6416a8d4ca95b5034a5b54ab9342258ca668972a93f012409b539185b64e42971c61725c552260688448a8e704540a854619902419aa2ad3230916056c2835441884a4582a0ad0dd094d503e0ea933ea7f319343258cb4a7d3114426990caa72304949c89394a7c34574656531fa63e0cc29e9c02d0062117a680c1251a0104a62c38128a76f138c6515389818213f2094c4c702514cbe3d187df0cad4bee324864b1ac14a2621283fca4af04949ca4b1796fa43bc2f982ed042a2c5a094c58902510eb60ea835a825304a492b83ad24ce32dc227905319a62eac16d93b70af6333a1d6c3ad20ca32d45d0879b8c964d521d6c64d25120eb430c879aa51319343d193550f7a443c2bd8ba6a4af133464e826d27a61e8c3de9355221e) (ReplayFast.packedGroup 6 0x247c14a829727020aec2f4933f295a184c26384cb1cf6442437e8984a97b024c0ef891f0aa242fc8b88295297a0a5a99fc49f267d52f619681a7297706ec3e454b78376069aa21c53328c50dc6a208370a87f50fc6df94431b3d52be2e485a8a92b135c5a254818b663022a29c085010e0cc2a0ac1e30bd5436604494809fdf072427d4e659a7a3fbc732827b1f413e660e581a69a7b34f413b827d1cbd34f672782791f31215605c80c505ad078e06981e28127436404981df0996131c42a8129039652bc2bd8cd7236217ac2db8c0b294634f286cc4cb0252024c26381df28a609bc86c94af282a4c242db94950c7a1f1c39281cb0e322b848c58b4ea92b1c646065489817a5222049c855099604a4a5784c7123e514ca0a826f2612178ca4a8855099604a426394af282a14bc2a984cd2612178ca2994b70b22247c0be832d034e01446218367092a024c7d48e6904fa4012a4ad4952976013c0b881a6a977514c0439495002e03e406a46e5819e1b92a5bc1df064d52568cd945290ab077c26384cb02522154a2982a705ae03048cd801f07f64b862f2930890ab14bc2a985e5261216a41ba82a707f6078e06082d683bf132c2668855292a065c263891f06664cac0ef82750d7e0b44970857b223a127c0f194b5a6322b7a0f1c49f03c625866fb8fd5200a09544b041e38e3237dc7a48fd51cd240148198e7b00ae036412a807d03660a94208912083bf52540cb88552176077c0f184c702520894a298019002e0d8413780d5295f17348f19308a95b484462a5251817e034c92852d3805a4b4aa4ad49529574caca3354958252131c42a891f28a6466c027832d034d52061ba8032a6b30dd48f183fa90ab247c95a84c726b2078c99581df0af604a4a298087270209bca4085cd0bca215406a54818a5e154c98484f906c217aaa37c4010a620dd42a95359923e4ad49958365098e04a429794530aa609c419685e526b2069c85280511885518e00e8031188549fe93f8e991b52057c73f545581fa052aa29c52f0b5216b42e69415a14a0fea95ac2d1052d49fe93f8db302c23bc293fc15b02ba371a48fc91f03465054a338365256a49faa28c32920d5505648f932b86660c8a90cc38107f534c690c8318923f133448f4d11983a344426d8d30923f068c48f49918e160bb248fc91f24fe0254265932b08924d5492c841b092a06740d284c7064e40846fb8f71205640cc7668f49207a0f34251816113214cae48f84cb092a4caa9b2cde3159d4cae1939211034a3dc46fb8ecd02c2263a98ccdf7200a09547ea527f899604a42978553009608940ce90baa40b0ae42f051b388520f02808c61f261d1fc624287f0a01703bc9b24deb9bd6402c1e690109afb35f46df50df874a437c6755007a99646cc987491f899a247a42ac00f1bc6215248fc57b123d36ae7868df7200a3f5435a8f70923f132c48f81290a5e4c642d69381261201348ce85e5013a06940d1819d073a02f406b83270652472498f82f5092a0c5c6d58fd51bee3ea49029004923f01341ce86bf012a132c2a8891f0bd211249aa84c7034a068c0ce828f01a20c9c9c08de30652472498f831705ea125480389611b56305a48fc04d073a0dcc01893190996247c2f582cb26d609240ce833105c24cac18f81a9093e3fdc7ea902b207e40cc81c8df7054649fa48fc04d073a00c4265817d0bca4aec14781a5034606748fa80d1085a125419491c9263e0c2c7b8903d035e247a609cc130cb13e6e01c807297b708545ed4de39bc6372c7cd8f8aa81f085412c540d86324f8608a860ea6cb2dac2f5535785c64d5a8bbc04d24412dae05f80c10bc12d8e5b88b6b09a62d8a6f1d1771bc54d5e1728032a6ab107c2245345801e215295dc2b704913b6602d8ed8a00f3f5c6fc90071e1e1ad47b94cdba576336a99fc32712c23f547d4928184a637da93fc55b0ce9494622485eaa2ef095c1288dd89243248448884d31209258658c8af1162a2c144b081250c2a45da6a7c45109c6440a049ce69200a40cc81c80dd080e024a48fd0051d9a3f547b8903d1f5237dc81c816101ce140c48f4d3d8cba4d9c69e84d71a9d33966fb881b1cd1336e66d84e319c9305e60b89c109c626ea4e3c9c7246f134c4df4de39f8e3e6c6f15205853a3aaa8b8c051026d457638b87e0821f0434087860e9653184c5945155824a5162049c3ef17ae024a876d0ed287541ae319860ea0cb185c65650258c7245cc81246bf898e4194297826b0b5216b421383fb06ea154c83584cb0b0e15ec2c485e5063e392414984cd033a068c0d28495200a37dc7b88fd51e921afc766506b804a09ac170834506864d5c2f2809505254196263826b0a5e16b42d4842701120fec012826b059e0cd619a927e859f025416782929ef7005c012806307460fa271cc4cb0251358605f80bd06a1357e0ae8eaa9abb110422393569a4318746904d4982863c3269fc2ab06a1346e6818b9c96fb4fac2fe8b7c971b19243258d0696e748149a247cda82a1f32594c61d0c3e2f1a3d4c4510f51195e30e84e308a245c432b4b17871a315233dc38d18950e962278b8c825319ec5b981290cf62c5c68f8129074a19ec58b8d5b0c2e2ca426294ab296e45f2594c129074a19ec58b8d5b165235743098d1f09b62f3a5e2cbc520e52c5e68d8b170c96)) (q (ReplayFast.packedGroup 6 0x5c09b82f9295a122e248857e85f3008400b813d026e047406680c909fa0154467882112660be41d98895098a0ccc48688ad1a4243e21d9c2f506450be602f82f9276a225217cc93300c2017c18c82d92162196a0f9c06100be51aa09ec2f9119d01a606680c909fa233c09e806903e50be641283b3104107ce02f8bf7076640f2034c8cf00d207cc8b987bb20ea196c0f98069027a032405d805f1cf61fcc409927f03d605f424541f380d204f406680c909fa07cc47f800f289107ce467805f09b620847048f231dce05744124069827a241446780c90176017c414927f039607c4034893320e61ef43e287550efe502447984c50fe6141a034c00f118a241446788210636524c2c28068827b04f4a1e800f118a20a40f9858d126507ce48280cd019213f4467805f20e61f14262877f0fe63824791815f0a0d04f609e87f31cf6033406484fd1c12208405d806100be40f44128feb1e46057c7c381f106c60be480b413d8042005c263813080ab015409e855903e6208440788230c5e225446780c90176017c321482380aa04f40f980cd019213f44108559119e02ec41281f103aa0c9c7b9480f827a07cc41088fe83e7015409e80cb019207cc47f86272669190e41281f1064230e20f9c643027a233ca56862f00aa18b4495831f112a233c269890d00c6203c263948703e63db2407c06100be1214a488ef88feb018c02f902b090a3c32321c055027a156431588cf09b6189c44c80c90176017c0f883b303aa050c77686431de1156646788ad1042189c45784db114504f602a8559114601542ac8803027a233c31a861109b622bc317887906420b6c7fd88508ab304f446785590fea205c26988128feb1844467863b0f8e1c9487b45598c6a015402f8021002e1314263813903e6156424c927e8ab31fdc8f0880e8917131c41e445381d60d6a1d8c0fd08a6122a09ece7b0c6a015409e83b10642156442888128ab304f41d88611023a365444343b18c5e241209ec055017603240f888cf0c220334031806100be1564318862f125e22bc27e87f5105207540078ef31ebe3e046e4867d027a0ec40ae825501c64adc5b7455980aa02ec06481f10c6a233c06683210ab222bc27e882903aa3dca2acc055017603240f885589003131c3fb45598c5a18d4190866100c6018402f8d791e1e40b47eb8df91ee6120c0af8823100215645a5405580aa23bc19c8927179e2414488882908a241cc3dd875f21960ccc44c4bcf91de39ec02a4bc58b460ff2493c4c5067223bc4678055124e18445e749278c222414479844d178a20a2477c33911dd2486093939a91ef0b6c6a948ef9192233c26d88e090db0b6c3404233889a122202ac055046621b4317889511fe23bc02f8021002e209409b84990286049473f48c1919e52b406680c909fa23bc0108017104a04dc24c81251dcd21b64678055046624cca5688ef11fe21b43ef875528122092436c61121dd08ce46780c90176008400b88210c4e08cc32187f3026e0ecca1384c703d51fce467892109b6135c47b457f801e01921d9c82909b6204a119c6270c56524c31480610042005c03488e7288e04dc40981251d7101a6030805f00d10156467806100be003c02a88210c4e18ac314949300ca1244119806989b601a4497911310d908ce48284d7098a23da034c06300c2136c242892f10da08e47f240659172136c4624055819a0324030805f11fe01a402a8ef928ba13f431788950286209202ac06910d2209400788c100be005c01180551b5e36d412988951dea08e4115857f1255015647f87f3119e0334064806300aa050c09e8141112a18c419f892b09fa52b411982371bf20194816406990d2003c46088ff0fe6233c06680c900c6015400b80231dfe160c2c4892b124e08ac10c8069047208cc11b88950c5e209427e94ad027a05047dd80651bad01a606680c900c601847c684851f2613f4317832280cb0ec41d9806900c93bfe1918db5919e0334064806300c2017c318862f125613f4a568eff1b6a3c742ad82551e4a17947824847904a233c06480bb00be008400b8847026207ac0e881211ce552b649984db11fd524e44384db1131517603180611f9e12147eb53c580c2017c305860306314dd66ec855b1be14ade01d9375256d3bae0e78eeaa67f172c9844f77853e3dda7cfc15b1f3d16662d88598a5f316c49e2404181ba0102796c0db1e594b0602d945ca28f01648a35037880e40da90dc059292545662ad937322b2090a7cfc1ad28a934be1e8803d00e51ee60af8f9f079e428c3dc801100064b0268bcd170507193c14082831a5d345e3d187b10e3e0b5468b835a8277141409d90eea283014485f81329fef189c15c8664873b01441ce4d5382424ea22eac5d525f1350627692ae9a530ab49b14ce583a6141a5fbcecd1bee05747864bf5a00a3ea473491411fa9261620884a310b52586185860e923f34a46a984d31a811bf65fa85b917ed0dc6360868683bf106c2244093899a15ec265849f03be131c193809304ea247c0be837105264e044b086fd2969258624f89608dfb127c19391730f7a1d5498c8ce515aa495c568437181261bf435f84c706e2077c265849f064e09d448f817d050e4dfc2f28ff720663f547348df7207e0a840fd859524351bf6a5e80930996127c26381df064e) (q (ReplayFast.packedGroup 6 0x518e157945d860e386a75bc07f1d6d515e70b93b5865a383a25dc053035206bc0d681ab1c4e3834707841f0a26017c042811109fa13dc996866109760c4c84b93b4a89309546c354479b0e50de07582a504aa50ce1e78dd6a85716442e053df853a016c87d916f224207d40fd877504ea385c2e0832d0b220ca43f1512d8002002c8964a7588124f7c3d3915b076e0d9c009836914ea38729efc1a9053e03ac20485c10b8a164432993df076e456c3a5843d0a024a243f6802f1c1e06c4706831502b14f7e1b3928894eb0a7c2048a75251212f42c88e0f1f8206c47098e0d285638542ad825127bd50ae18a93aaa81f003414f80eb08120174882540da65a383a9dad1c900654eae0d481568acf156c1b484170775098613b82608ac3159c2b0539787b2217a351c0d50baa1a8c9575045a72e37f41e79044a72f0f2c1e68e049ec3140c7b04d538b6a2d3a60acd53275527f68378bde936f30540938a2c92cb4acc4db4937926e048409289fc926f25940938936a70f51ec6f7523b81ca48ec42743a380620834a3183a2a70b102421c533588321e0295bc0d9270d4a0e1b59282a51f012409c524fa49e10e2941c84f0b2a493e3a4873f07dd492602983a28faf0bd43eb517980a204e28a6d34300e5444e4ab81271269442e21583c6a1f3461421c50d7a7024dfc14a50d580220ed2858c1c1066127ae4a4812514b1277e078935492a7277c4a945a18c16168419849df93d607540e889de93d72aec0e789ea92a725644a981d31269411e5468abc9b5f12c453a43a9875236ba80bc083010e0a52793d4a30f5509ee13d82791d453a3e9cb8e829c7b38f479381831d1d401e0e781211d1d3fee0438085250538fe0c18e3e9fd7130c27e4fbb805600641cf4f938faa477c7b24f8d84323e1e94791729f0316c4a594d278c5a349a7afc52f005e09ac17492f324da0cc4213817907f53cae043808924d93c961cc910a9e4709ac39e8f1d852a03bc89e411f85be047c1774f0fa7021bd42d44f098f0e362e6c585fd0a8d3c1625e908c96db1c0c16447a1944a1e845b64eff8bfa0bb277ac12114a53bce62d8127146d3bc6342807099eb03946974825840620923b2c5b10ec9305e53c812719e929760928a5c938f305c4e389d09903188c6404eeda2f2503a3c8c2db0c4608e4823855f0f221c1a1c0c3810972100a74ac319038a50340a943118c1e15e488a83109d2300749274311856a0c441234d29885a34a2745c42d084a4b1a742c4d728ad3a0630b84d3219139ce26184cb02f538ce860844d21a935e629a94ae9aa738cc6a98d789c8717249634e33830a35e2717c18502fe38ba6ebc4171e11372606c80749b6b10741e24d959b2a38526d7ce251d16060474c4d959d0a06047484d799c8605fc7194d5383063caa592c219042a2c92495c03b1255348601d8072987337dc0af8f0c861f0934124830f22292f3e0878130969704140b64a75884a4fb2514c20923cd24ce250817a925f0de41cf492b84ae01c21eac3d5077d249e1b6840f076d244601b8072921b106c86b48ef803623ba482c1c702ad23fe03f807d1c6123be017839e91d7103413e8bcc8e5b1cb434d48e194ea25240ea8a28919f28544f5823914e90abe10482af048d2326211837b078d2306006801321f5228e37a937f0aa50bfe02c805b05fd227615b824c912b0494a15488189a6141a427c407087108b6029822c908f4e14877483d884a0fea41cd1e30b9a169a414c5b725dd209602990d89047187c803426f84de099c0944821836e021407a914c902f06640bd46a180ae1a82409c08701060a44427480f807203fc0bf80e1100705b41b880729003021c15780d48fef103c1b683b48feb03fc0d5816c8e7706d492446818a264d522bfc0f1083644f400f83fa8ab314bc2d442f98b9616a20f9c7550e750156464806500aa0be40f9857f1042422426886650d02208417a800f119e018c03085590a061fd40a18485100e50cc7f247f580be178c78f4681819202ec9b7457f8afe1a0446782f9028607cc17a80cd019202ec0f8832110063dc43fa903d03a6200427b4681867201922bfc1f305f20bd402f83231e1907ce17c80650afe07cc0a18821119e134c312800f05b60bf438a87170e121d5439094090d020ce487b889c8d031244475939b098e20e20f9c821001e201c0f9849106721a023f9d38f26451a0646784d3102e032405d806300be07c440184c70fee4f3c0e98e95090a39ca2bfc57f1015190e07180748aff0be424c857f02861334423457f85f20b6c0a186808ab3018c02f8ef1090a3dfa245c58d183d0be603283471101019603282f911910ece395839285f3233c5ac88e0827b41d432d40698a6a4bca032c069119e019447f8821027a15fc0f9c021002e124409b413d80ca204c03288ff104201a4467813d024a122c473413d80ca23fc034805500c207cc00788b9027a3acc2c29446827b0194034864511fd019617c813d00d2233c02f85590286003c1d9882109b6019424888f3024a191473c43b3827a15640a180cd019213f4467805f295a0ecc787455985f204f403480cd019213f402a88cf01761564a5688c10c8613340f5464380be50dc3218e9b02be3a02321c15d02c23bca2acc8cf1042524c0f9c1f30c8a21420f9c31b03e50be603488cf0042) (ReplayFast.packedGroup 6 0x38a4399915b01f638847b28e270852107c70f8e230ab6470c6c354c981f610b421387451c4d518e8858e1e94eb0084013801101ae14dc06a84211c450fc653a83f09b2700440ab43f1805a091a057c0af053200b41f882468e8b3d9471043f1a8ba02be14c8021004e00b40088e15053a0a8470c8e17015e0fc48ea827287e3385405782a51c520fc4363cfeb1c4d0fc670a82a11c2e0a9471485a31c4216441968e0f016a03ec2518f650d8e1d141f840af9c2a0a9471484271c4210ac70f836d085a389c01082a11c2e0a7470c80b5015e02b407d802f0036009c93a832d1c1e128c7b286c30d8e1d141f985911b26384c0fb866d0076361a9f9c6650c06169a9d5c30927554dfe0da81b329914d4e0a98e0ca58700c492fd105078546de0d791b6a20b0f7c7124d518b2a385a3ebc3dd24c51cee1a886b38ca61712337c40d082e104c7118e1f1c4202243e046438022054a1dfc55b076d0ee612a864284ef102429b92c302be386c7068309120908de11b81af1c2252fc00887c8846f0f3c29b841700ba0a8c03f80b70f021a9c85186850e7208dc13b855b1c2a4dfc7378e1305ea00ec03a94fd1c1a121486a873a84ef01fc1518417046e017429b916f22521a9c39c83cf002219bc1dc8e0d29fa38543eb8156846f017429b86a70e720f3c00885550cde0ee4706815302ae0b9408a94d31aa239b4709414d80fe09dc89040119b0e00441df8e23029a387c06883d1220900461df8e2300220534a6f40119b0e004403e94628023004470a925f1c5253dc92f8e29077e388c29b8237002238540d4869d04aa1aca92fc3bf1c4614dc0a68e1f0022385402d81a901a24fcc15287330d1234bc882ce1d06e6497a693d4cd1c3114de0728d86846f361c2aa814d1c3e0efc71180111c2a016c0d4823726a64c747108081220908de0088e15047a08dc9f98d270a6d4d4e712814d07be387a0a6c14d26a5370e1e5927a829b370c242814ca677057c6c34dc3877e388c0dd8e11081203a41f1c7b91b0d0efe6c380111c2a016c0d481bb038a07040e493f31c223834707933b1c4e038403e83e31b86387ca7f85e9077e386470e829d04aa00f488f54ff8832104471494ff1c41370e0e08e0f00fa072471381c51c1a4fcc0088e15035210542428ed900d90f8e1e483e307ba387470f803d1b860a32a7fc37b10bd479e2f18e28a35b038c0364d27a25e01da335c3db1b6915de0718d868a6f06ec0e281c11c2214dc70640118022033c6938e1a829715c41244011a9fe38346c3801101c2057c2bb8e2923ce0804709803b00e21a1435681a9038246b499d814a8aef361c0af866b007615dc709466ba7e60044070866b2276518e0e08e0e802300449f98d8680db17a470c4011819e0044a2e824c80234d4c2b58e290ae2387c20b8d8700da00440a6c1c91c4d01b606782470402384c70d806d0b020c7a036cd871c36095c1ae8e188023387c2428e290aaa06a417a814d0d6e1ce41dc83bb00da003400891470546518a8f3c0cf23cd4fce9f994ff837638429f9c15f26a707147064d27861a53fa3eec417081a104c70f8e231c421cc61ed9094877312141dc466b85ea0abc70b82a300fe033c12382011c2609346c387dd082e15c470f45e78bd2388a2bbcd8701c2033c10093f326f2387c2aa856b1c52105c96193331c3914de8a88e0e8703179c70c420b85ea091a0a2c2091c2e01fc1008e131c1a15dc15a84851c4e07240fa8555235a38a420b866b041638840a28e23269e03dc7088e1904ae1f72105c0c10412082c29b80310702349c8fb84bd06610e0625c9353070119ae7098e0d090a389c0fa80290046035420f84251c4638846c3814586da017401d91c30cea1cc40a2866aa35b15ac1048e170402384c01880290046442c70f84851c4e389421690910cc607248d6920929c603e22bbc2091c2e080470980310052008c1518e292a06424471384851c3e15dc8855503854638a414d8e190ad646b2a31d4631c2d54061578e16a9ff091c0168150a9fb0aa49bf824d29a6384aa7dc0f323f153e6203836b07dd53de14e86b2a9eb1024a79c5e31c451ace2f28e188017002400586b2a9e30ad4a238e14a9df53ac0ee4315862a05649f0c11327c146b607b8e2329e2035c6c380f71c4603cc70894ef1c2a02fc8d68e1f29e609228d6c0f31c22361c0af81ad00fe015c07b8e2301ae030405e83cf0f7212146908e270d0a1a3c3c08751054638a433191ad09f953ce01880c1078d53c620384091c42232470f54ef80fe057c15082531d561f7417a840b081a386c7138e2929db0d7478954eb82be52f2130c29b04c153a624294bca36f102c8db4feb8392198c7f584fea32f386c8cb8e12a9cb0f3c71185131c49538e21086630a2613f2a70d34f0812537e203840d1c3e388471485691191534e1298e1b061a3852a68ce1b061a3832a66c5e51c5153267068f171c1d28a614c829b053a0a7c70b8e15145238a2a06c1b50366503470654c19c32095c075829f27020b1413b8e1689bb137421e54bf86ba386aa5ec1591c1952d61968e16a9671d2c21c54af81ca01d2a56c0eb0879524e1e78d86a81f109c2d184b722c1484e13b921294eb0c3470d44dd879e105c3da91c30772503c71084dd14ea389a37cc2a30df1524615382d704d6166ca43c4250701)))) (q (q (ReplayFast.packedGroup 6 0x2bc017825503fa156c714823b090f01fc0408e171c42109c2d18179080508ee1328e0d015e06d470d81191c3e121407d914b22ca057c71282f51c220d7c8d741fda5b223041dd411b8232387c1328e0d00b202bc03e81b1077238543528e19047615dc2aa811b1c4e121420a86a70e720eec009944921f5046e08d8e290232387ca7a811b1c52198c01386a51c3207f401080110aee121c06a82651c1a06c403e8059015e03ec34f86c102de12848fb46a5823638a41328e0d036201f408c8e1f015e03ec010802700220ab453a848701aa03cc07b8d871c22388c0af84091c361fc48a38e2705ea53b2243c11b1c52099470681b100fa046470f8059015e1014213842d08421a9c7108e271c461ce4352423b823638a41328e0d036201f408c8e1f00b202bc70c8577090e1a9c39c823b084e10b42108e211c4e388c352c36d090a524c1da423b82d200bc00d8021004e08ec08c8e1f04ca3834008811b1c5238640fe8feb1c4e1214013802101aa15dc0d880af00fa016424386a70eee1a7c36080fb005e1a9432984e90942128c71085a308051a965b585a30e89121e0fe811b1c5205a408c8e1f005e006c01080270022101420a840f01aa389c71093ef0b4608ee93a833083fb046c095c2b91c51046e1dc8e1504ca38340d881191c3e02bc2ad841702361c046c3411b8232387c1dc8e150ab6099470680fb0042009c008811b01ae14dc06a8e23083e106c7138f931c41046e08c8e1f082e0ee470a855b04ca38340d8807d00b202bc8b786a722521ce40fe811b1c3251240958d87002600141dd8143223d046e1328e0d0772385470d81191c3e105c0d880af00fa01648b787750236156c008823a83fb046470f841704ca38340d880af00fa0164353873922de44a41dc8e150ab603ec8a390b5048a004c1db806f1b0d046e08c8e1f082e0ee470a855b04ca05a470681b100fa016405780fb1aca0bd4172811b08961a748b786a7228e459485a91290e72121ca248245002607dc0fe83b70dd601bc12e469d8232387c1328e0d01f60084013801101ae14dc06a8e23083e106c7138f751c4119d620f851309ed0ee601682b5056f517412341199b0e0ee42aa82b704ca3834057802f0042009c3798e15023202940da81ad036204fc7138e111c1e10a41968f4b1c2e38640fd8255048244e434286c68233099470682b70de6385470d8d870cea0ee42aa82f500b202bc017801b0042009c00887010d3a38643e0835d1c460d4429b86530c5a49d42b185690c1e38a408c8e0f00fa1a9234ecd870cea0ee42aa80af005e15dc12a8d930856429c1e4912d0d39364e05785770cea0ee42aa8d8704aa3adc70b8e2927be01f49da470185560ac470c8e170aee095475b46f38ae20ee233ac3b90cea388c370c40d0ad238a233ac02f080a49921f8c021004e47c21dec03d24764f8c71043b9805e497a15bc2651c1a0164057802f056e10142148423083a389c7108e23036a020429b86a70ea20ee41e183c9109d0ee615b84291c4e09947068405036a1074711853701f602bc2118e21010238948a383bd1b0e057c70d8e110c8a146c24e42b7805e44148534075856e01d2186c25507720ade002823e84cb00bc1868e290e02518c1f8830d1c520adc70a82650566385c1568e192892448c17a8d928b4307c4708426587e20c3471482b71c2a016c0888e0f0566385c0fd82ad1c3215dc2d080d300fa02bc07d802f0dc21b8c37986c10e6609940b7840f0b2219d2380c30d1c5204540898560861b0fc418682ab1c3119d625084031c410c3633a8e151c360c346c94675a89219d2363c0770792429a33ac02f0cea103420b8e230fae387a33ac5771b0e16840888e0f00fa02bc1f880d3005e004433a8e1f0ab64a7c85a4675878e429c2aa83c90d3916861f880d3017e04447078115022602bc0178021004e02940d981ab1c4e38448488f4b056a38a46c38e191c2a09542d08e1f1bae50dc1e494e526aa388a1f8c115022600bc8d683f12141168684f83c68ae738842aa88c887e315cc7148675004e008400891ad01aa035c1f88e150222383c057855b082e168470881ab29bd168606b934f0b3f524c6eb8d868ae7044408a81130ae6167c2d0860e8b3f167c8d680110222044c2b994f71c4219d4013802101aa035c70780af01f60c5c1a88353059a386416487010d823d9436354f78b460cc22b9c59f235a0454089802f240a15542b98e1f29ee0ff471054f78cea009c0108011235a035406b83f11c2a044470780af081e537c0d58e11269e524c3348d86a9bf01f485a82f5244d167e0138021002246b406a80d707e2385402d81111c1e01f408a8113015e03ec017865f0cc6183c71381b30b3e388420880b70d8a3d9233ad1ad022a044c01786752143387c88290a08ceb009c0108011235a035406b83f11c2a016c0888e0f00fa02bc07d802f29be38a42ad9449082e38647a580f71b0e384471181ab1c3602dc8b7867506120d7436287751c4235840b786530942171c2c88402a9bf0fc470a85e529a7512470c459f8b3e0ff2a64c4251c4146b6a6485371c4646b46c354c9a9924eac70d54c9880a0fc470a805b0222383c03e80af016e45bc3628775299238a4a698423084a387c2ad942b0b35534e0888e0f00fa02bc20283f11c2a016c05b86c52992) (q (ReplayFast.packedGroup 6 0x45bc7138341a7564f9c70642779c2e02244328e210ac615a42d78e290b2a219a11bc06d1c46386408c80631b0e00448eb891b08463874710803d068104662f48e1f061a361c7118537079e102408c8e212386456ca5941198232004404491d11c2a388c70f8d870bca38a4152848704a6384c11b82d11fc20b3211bc5e51c52388c6c382a5090e094c70982a71c2e08dc713830d002236bc70e8e250a1a09dc2d042a7854e508208cce1f061a361c1dc83f10bca17a47148e23076a385437a90d707c615bc2b38e21084a389c11b8e172922046430745679b0e0f3c29b91c322b61d2c42743b584ea10146c382a5090e094c70982871c2e08dc0fd83b4890f361c29b943287e30b441dc43e3855e446c14a43b9a97e078a1dac6f91c4e1654a644381879e52ba1a0c3d124750c362f394bf0bca38a41868e150ab6387c2aa9105263a3884209808100c60a946c380570016004429b8341054e475c16b8429050e389c709825303ee00ec71283810e66447c371823f0f920bd4a758e10870306bc708851b27e10d0629b85e51c520c3470a855b1c3e1554882931d1c42361c70b8341222e38721a0c41307a24a0a186c55500220aa49e6830d21ae078a186c3331cdd0c0e88a8248856f5344a744265853e1cca122d1a51c4d01d670f8e15053a017429b840500160044a238e29084e10b47108e2701020db4a49937f22de1e0439991290d0a456c1da94e905ea01d20a6ce29085a389c02e8537080a08041048e131c2e0a6c0a6940d047706d4a68414ba586052a117c15f29a1082e12a829d0aee015c2aa912d0dc21e020fec3dd263a4ac41bf85a682eb14bc2a9412b86e64e5a08dc00b0c8502be15482b6815306bc9b640139c22361c0548013070102a6057800b0052006401580891c42103c70f856907ba4272009c15f015202cc005801100c2385435a8255001e0bd403b8f130d160d4c36c94ef0a02004a08cc3031c3502be15c801125be004e331840509f9002e01781191c3e046c707800b080a1054207823b1c4d002e08d8e0f04ca383405780fb0042009c008800b1c4e004c09581751c52121c21680d503fa388c9a791fd1c2238646c3815f086507f610581fd1c21082e117812b02ea38a4243800b1c4e082c00983b91c2a046470f82651c1a01640578021004e34a4a498d871c32493412287370e7244a4347830d027e01da122c1191c3e524c0ba8e290016389c009842d0236383c01787f7047708ec710422f82ea38a41dc8e150016389c010802703fa384469494d283fb04ac0058e270416004c08c8e1f04ca0f8c70641758016389c095820b0026046c70781191c3e0994706802102ea38648fe8e2303fa0f8c70841fd83fa04ac0058e270042046c70781751c3247f471180130772385405781191c3e156c013936306c2524c6c3842503c63d4c1298e210e6e384c3ba82871aa217020fec12b0016389c010811b1c1e05d470c91fd1c46046470f83b91c2a082c057859e82eb046470f83b91c2a156c0058e270256082c00982651c1a02bc0108027289207f40d68e1123de361ca1b8e228257004c1dc8e150232387c09582b91c52156c15582b11c32385ca2494f11cfa388c374873926e6159c71084f91c3904ae095811b1c1e002c71384bd1c42128400983b91c2a046470f855b26ee16541588e168027002c71380130a6e15dc71183f11c31004e08c8e1f04ca383471283b91c2a002c713811b1c1e00840138013035a384428a86eb1b0e38a40ba91ef1c4650dc70c936306c24fc20bac515017e034c904908d068205d480640138772385408c8e1f00260aac15882b91c32385c714807f03f6156ca2494028027004c24386f31c51004e1328e0d077238540098e1b02860bd408c8e1f0016389c02c80af00221ccc35386890e3608bc12294491c3253b41ae873b1c5109161dc8e150236383c0578eb7296908be11c83af00ee361a009ce250016389c01080270022004c71494e30dd642442f280f880eb01d46c34013845e0ee470a800b1c4e046c70781191c3e09947068059015e00842ad86f30e6642d48ad86e32892091470c801323fa0edca498e228de7046470f83b91c2a156c2db800b1c4e046c707802f0042009c008807f0102235470b8e21084a12f420180d523ee1694a14422f877238540058e270236383c08c8e1f005e0044069822f00fe020470b8e21056612f42018e2909fe16942ad942911a908be1178e19077238541328e0d00b202bc39986e30de638a41598e172892448a379c1191c3e02bc2ad9449048508be1dc8e150232387c1328e0d00b202bc15682a71c52385c2ad807f045e36f2375c42d0cc64822363c4251e091a76212823b897a0fea105c021004e004406b853701aa107c711400b805a002c70a82b50416002c70a82b504ca38340da81191c3e121408d8e0f015e03ec11d916500fe52d211dc02d0d3a1554124400b8dd608ec70c81191c3e1b1c714855b0556099470681b5090a02bc07d869d00164592375c23b1c321b1c15584d100220bd470d835d06a2165c19246c78476386408d8e0f0022121c3638e1106c203cc0b981e8890f046c707802f090d1b1e11d8e19055a29d41328e0d036a046470f8485015e03ec99d914a847708ec6c346a58ab651240fe423b8aee099470681b50232387c242811b1c1e) (ReplayFast.packedGroup 6 0xab4000823a854f08dc70c8007023638340368d8704ee08ec0d881b5035a383c7138e11269e0ab43429139054e387ca1b8e291e260bd489194b4854f01b408d8e0d035a38449a781b51c4e06c47078007018202ec05c8d8700160a9c15b83bd1c390ade0298373006607d4120855524850a9e036811b1c1a06b4708934f036a389c6c383d1054e3872156c06d023638340d68e11269e06d471380d71b0e34bc03b8e1d2926387c153cf011c4908ee11b8e19000e046c706806d01ae03046c380570f021ccc88f8ed90d0a1b8c002807704820f241d78555078a387a11bc00704ee052e08d8e0d00da03cc70881ad01ee388c06b80c11b0e015c3c0911f0d0a00f411b8076800f046c706806d01ae03046c3805704aa386407b80f31c4638440af81ad04ee1e04399868522b634bc11d8e1d000e000c8a382390f6a052a13bc07f00fa515a11dc06d01ae03046c38d2f00e608de70e83cf029738940a4d2d11c3d0466100806d017e091a059c5150d8d01d60a4912f125501b603a8e1f016601b4214937f1c4d01b605980751c3e018c08c8e1500da361c008811b1c1a06d40d68e271c224cf470b814b027e3894769851523c9052e03a8e1f1b0e01b408c8e1504aa0044031933d1c2e0a742bb814b0d0a1a3489c87051cfa0b14909855504ea384c83c83c68297052c71180751c3e361c03681191c2a09542bb822f00ee38741e492528167052c71180b300ea387c03681191c2a0a746c382550aee08dc70e803d07a21a8489680810ae508de05980751c3e01b408c8e15053a361c12a857700ae0dcc11b87330102388411d8555225a090e1e49094847701d470f80811c42108c921423780ea387c11b90a7046e02cc03a8e1f1b0e01b408c8e1504aa15dc21584231c52388404083c30aaa4f7a11bcd8700da046470a82550296388c344822f1c3a01d470f83d71c4908be01e83d1295d052e2f1814b00ea387c11b822f1c4238a403a8e1f083a0044031933d1c2e165408c8e15016601b414e8d8704aa4f7473e42378aaa36d20a5c075029508be03a820b9c3e0f7484a40b39c4a01d470f806300221f7471480b31c4e102c2088e231c420f6c8a785d3263902ce3ee8e2900ea387c7808e1d0166388c1ed814d8ad24d6a059cd87007a02cc03a8e1f00da046470a8255080e0f44a578e210d0a082c46440758016004403a80b3029901d6005801104760bd4a5e82371b0e01b408c8e1504aa0a7403a8e23045e15dc3348011036a06b47138e111c3653949b7413f85ea002c008813f297908ee11b80751c46361c03685770232385414e8255045e178c7148669079a387412186e90e3608ec12291591c4250ac4864245801600440a093528477046470a80751c4608bc6c3806d04aa0a7412186e90e3608dc2bb85e31c5219a41e68e1d1c4a002c0088eab1c2612ec70881531c1a06d4713841f0d66482211bc00b002205360a9814c845f156c8f3414d80ea388c8f3814d0aaa361c03681191c2a383403a8e23053a09542bb80111bae105c352800f1d6e121470b8e27083e4cf20a6ce0d00da046470a829d1b0e09542bb8057029a38a42ad84170d4a235487d90b50f0200140a18ef0829b53cc03ac3a700da046470a829d1b0e09542bb8011286e01d41e784091c52053470b80870566035402f8e0d045e1fac02b87810e661a8492686850dc6001403b8143047d053608c8e151b0e01b412a94371c520e9c03a800b057205341178e0d254a021470781b3048908be0058011036206d40d68e0f1c4e38440cb84b302f5053608c8e1503f601fc2048d87079e01b414e82550aee015c00580110f021ccc92686850dc601dc11f814326a5052e1ee8e1e82330ad4030806d1b0e004408c8e23229e38840a68e1f04ee052a0a6c1191c460184008841d01aa00ac2b883dd2561052e08c8e2300c200441f5814b1c4e107c40080d51c2e178c71485950bc616ac433414b8232388c036800b0022178c7128e2902960a7c1b6840f010215dc6c3805700160044399915b029a1f5415b83ba829b0a7c2bb8d8700ae4b5c37f8685001600442aa93791c2624ac0a68e11045e53aa0a6c29f22ce458a0a5c23b036a52f208cc06d1b0e052c70f81190aaa15ac714829f029a08dc13bc257232d08de2bb8d87070200d4003803d00761ed470e8e130e6e1544100870523d608a20a6c4091b0e0f3c2bb86850d1e1cbc3a884dc8233052c70f806d0576361c00893791c2600ec12b83810d1a1c14a608249029a4f32036ce19023201b470a82a9029715c40a5406d80da388c70c811900c600441538237081a101c7148e21055a022406a42379c32533470c82a70232018c00882371c42022415580d4846f386418682371c2e0a840368e230a6e361c02b8277054e08dc70b81fb1c36386408c8063061a004405982ab06ba03542f282d7011238a413a8e210b2a1be2153c2371c2e0a846c38e1b00da388c29b8e1902320c3402b84050852108c2158e271c4238a413b93ab036a383213bc59500fe4e6211bcd87046e386c1298e131c320d74153423780da388c29b8e190232018c18680111c3609dc8eb8237080a10a4211842b1c26389c7108e2903ee02049ff82a522520d0487d42779c3601b471185371c320464031830d1b0e015c0088e1700fe0a8473e9129055609dc06a84050852))) (q (ReplayFast.packedGroup 6 0x31be26b84d318dd09ee13d800292c34d5c4b04d65807203840b080709aa301fc14d87329a5f038406c8e449a5309ac2ac4d27999216d45a643d39d1613da0f9d0c103e60f4a671c0c101a207a2663c4bb0af131ee2e5866498cf186c26b90ee8b5f16bc1ab4c2fa4da1564613c42707f5297e041829092cb4acc4b2812114bd04e6017801f02710ad615a877c979b014c2a8922e96db082c09389ac94bb059c0378b02936b26d40908a5c936b26d4093894c965f16c466a4a7794a2478464f4a7597fa478450f4a2ba1b630ba4e6d0ad0d991c6e38d8c2f14ee073c4e64a29943a075451b42f1a71e0bc24ffc11302a1122630b845109a618dc597848893d72ca43128be893bf34446a1466f8c3619ba0c5c4cd0315158e0d5856293171874a6a492f837a4a8a495c40d19c5216e207885a8fbb0f6c3ee491b8812370a488c28b21f9243628789de91ff036448848c185a20a3a44ac0371b911fd60bf87f4910301ec47f486781e24b3a432c4251fdd20963268fe8902f10345e6480f8c2e533a400c405206d1fc62da8eee850b16d414247eb898647023cec5b10f391f7620e86688fab319c63d84db18e11f4e2d385ad085637a23e0c0ed259d07e625e81f887bb013c87f423d890a016c3e083dd047208f488f47c18e72486c347823500e11ee60268375073d037606e8da48f6f0acc2d192ec8efb18147054149a08a05248204745a8da40a239dc6030c160b1239bc2b504991c6e38d81d103aa28aa38dcc2713151c0686291108adf15bc14b46f98e2e0bea37ac3df10bd1bce8ba90728de313c4957413b89ae04ea374c2d10ade4ad2371c1d31e4d1b860ea85068d8f50b487746b580de36a2359c7750b811a96292855c8293052482846a18eaa4c8a235c12708d519be29585b90abd19a628f91b08c874b4c6d845f581e607c22f3c14302c5083e138820e8bbf103490b431986320ad418145d39eae3be40af8dd88b5f43d417d425b8dda096a2d0c2190aed167e3ca8c808aef1edc328878b0e2215da2cac5b504361e1c38485779dfe15122b9c7e721dd15be11391a3045515ae36e85ac8acf06b40ed456382c2203a29bc56b113913f631684ed0bbe199226ec61522bd121e2438ad889770df485344b3817e4a42243c9ff15a10fc64f58127024226c21f1c0ed013d0f7620a848507750ef620d83fa87730f7492c43b588224d2a1c4c26b1ebe1afca4e4341821605ea186c0492445062e656818b14a211e426284c909ea32e466b8cc308a2134c4d481d1061a2eb486587630efa2202186ccc3135207440908e9b03da0c6c76741638242058c663939a858b0df41e142b78b0212720c5ca51056e419431d84c9098a330c4d481d119721ef43e286cb0efe4444251812103150ade2628a51099232e46618cad135207449be42ad89ae4c9a153c42727d909de6888d548477086411d82f284cb185c74b426184d60a52123c5c900d109162e79278848317d483d423fa552185c30c8347177908ee9d08546846f00bc00f8130841704940908a5484130224212936083f3070c3e9414ba57616a20a4d04507a238020a2d309125e169a09fcc391ee1046e0739120823302740d340b585b622543de9072815f072427e406d84d616b201ac135287d004e08588168023039c132400b894647b2003c1c1296d001607492a68007001c17a800b1c2a046c706800300da001488d8e132a065402002c005000600440364007800a000c03680070023386407c829f23cd001e0058e150006046c706806d000e385ca818e13040202ba003c00b1c2a001c08d8e0d1b0e0014708815f00da035c104832d1c1e44ec01a803b1c260a1c112400b8016000a003c003000e3854005c29d054a349a003c003016a001a002c00300da03cc5148e18800701b400194e10006004403680f9000a3884005820a800b046c706841308220012008c0030016387c03680c1017e004407b866f1c4638a42038e2106f64972005c11b1c1a01b42048417082a388c9a780059c52004c7134003800a38540018007a8ba046c706806d01ae02fc6c38247049a447470982571c3203dc07985711c46384470f81450f71000e0028e15023638346c3800302be386c70883072465000e00182ad0d0a1bc408d8e0d0362383c0028e1504ee052c70c832d1c2e465c0fc82608007001470a82770236383403680d71b0e015c88f80030076451c70982f5023100166c380051c2607dc03680d7000e002c3429139047e04fc37882371c32098470b82410236383413b832d258206c4707413f800a384c0fb800700161a1489c823f00da035c6c38057027e09dc3c0400b800a384c6c3803b000e046c706806d01ae03040388e2502be38449a7822f0702052470e4005800e046c706806d0176361c005823b02be38449a782a70d0a08bc70e80050dd21b8c8948739048a01fc0408e17104a3882122cd8700da046c706815f1c224d3c1178e1d1c4a035c02b873327ce09147138f011c3e0f3c9258380800b001c036811b1c1a361c11d815f1c224d3c1538685045e387402980051c360d7c7128389047d00166c3822f1c3a01b405d80b9001607d4002803307020dcc70f42a79b0e046c706823b000e01b406b8057227209dc3c0813f0362448ca2b423b800e01b406b82371c320a9c1a98b6d000e01b406b8d8700e2) (q (ReplayFast.packedGroup 6 0x8e06587210c9a0184638833917e20d5c0e98a35001619343258c77099a316403280cb0e4201d415d85eb08620184638833917e217b41a4834b019a31e403190c9023a134433293f30c06453c2d480f100450336326834717260d242668c590b0e16046398ac9049a31d41cd867b047235d2065c64d0bf217b43df87170c7231e42c08347159231d48738b9280eb193419c835517e10196326864b0b9631da030c64d0c9631dc2e58349001601d4326806506722fc43138c79117617b403040758c9a192c63b80650c064bcc19c80c105ae20e2032c64d0c9631dc1a4806509da4a52032c00b0c9a019463c833917e2192c63b88bb0bf217b42e5858115920d1c1a58c751726035411c826305f60aec94b40658016193419c8bf10c9631dc45d85ed0b9601861a580d5187a098a02fc539107901566238127145d008e1968f9906ad00862ec8548802f038c03a400f86c252ea006d3e102a5002e006800b001e0c6c00b93370b0a5094065858b1f09005e02a84c9002e0034005800f004204dc065831b00aa008c02f927f00ca07949e78e7f00c25072065c00f0c8a002a007c00f001621f42458054801f003c02a800b091e214c06540238016008c00b822b0b16053a065c0cb100d03261e68fdc81770da41c84065801a017c5fb836324fd018e2f685f70cfd00962ad903e8017215c0058c3f004a002c03184c900a9018e45a800f001a126c45c90730f7a1d549dc883100c6079402a406380be008400b813724fd009699b800b80aa002c00685890176005c265913d0dd1002e2c4802108861324032850d0996130c0648e73002e00940118229004204cc06683fb00c6017c9e788751cea3a9c7548e8300163aba030c061110e22646cd82511b39226612982571d61221e0308e9f1b32095475148799d6236741298ea290a3048c73b448b801a005c02f8bf70042122c09f467d879a3df2065c8b5001e22e400680bb00c6017c0108017026e015443c8bf7024a079490680ca89170794098400d801a461c33e848a8efb3c0c761448b8efa21446ea848b113237b2428c8510efa095444c888690a321443be80c900c2512c7c887c909163f2a33ec0230cfa005c115800d0b160c9a44cc0550cfa17a42c484c91ef519f602a84cb0cf9221e3be80611f42094c7e5487d8b1a4cda428d3370b1a2142434c4a107f52146193800c8efb1df4434858d268919f699b80c90176017c01080170cf9202e16d8d008efb4654006467d83d204c493f448b80c2095c1288de0833f149411d40a5814a01ca032c5891ef50036405887d0192017c010801700ca118409b8bf7287e21448b1800c819739e476384851d9d003602f80170042118409b8bf7287e14540308125001a3aca032c48b00be008400b80cb00ca04dca1f81cb1646239a032c0cb00ca21f424580c90176017c3be813f17ee07a40cf819302fa017c5fb811d18720d1c4438f0d1cd23d2433e948316e648023bec48d00a9032e3be88da80cb1df446d887d0916017c45680cb027e123403240cb8196032444c82f506a1226606480bb03d2017c43e81f1091a2fdc0c9811d115e2264309931f05b24ea2457c05f039601846db907d25ee122a456c05f0042005c09b88f3287e184c0e592f690fb22b43be8c3f266e21e408e800f00c2017c2e994171172185c9d482db10fa36dc1a388bf118a156c38c48ad8efa30fc24581cb001e2c8c45c48ab88f645c243cc05f287e4cda3bec06100be21e43be93c519c121e606580c910f20d42454c6290c8d21e602a858d266e422406480bb091e50f4a1384cb03d1214e24980548917307c24585831155122e245806300c221e445688531f4a3e2c2ad8fac90a7307c2c488a910a522b600b80231c1a307a43cc5b71c3e21e41a388ad0e3222ba70fcc1f0916214c11c85890bca5044a0d48ad983e16344564e1d84ae3782245c48b064d386e22a90709c330cbc30748878c2e18644434e178c2a18645554e159d1e38f40c2817f1c59384e26184c908bd37a66f4843a9c2301ec0408e36897312e421292189b27140c6c94e0f835a4b12706c5890455382e20384371bd346140484dc980fe01ec0408e5a88bb183c22dc45d08b600ca6e1ca4f2762290a206c40d087936f66d891790aa536be036842725e50a86025822a84c7111c2f541fb83f60a8413143718fea0dc46b24da58a7609a42d44bc584d60a4a4c2c127298508be2138bc4801b3b3c0068daf045d10e603e91c4845f3b2c20583c91d8e367c0728ecd08723afc12a83e51d8a4d0c117443981ca102c1e4843900b61d2c3a4874722b61cfc6d284851cf2468401381111d0e01f40d9878105320a94a7d8ed1084e26147644da5879249ec1f28ec4801b3b3c765840b07923a4c82f80e9086e1d2c3a486890d621cfc349800d05320a8414e82a51d7a3afc7688da51d8e370c7528dbd1b3d370e101828704e61edc2c88ec906da0fba6dec03b04a63f226d2c2a51da20a8475e83c9085636941968e869b4b367c1508ebd010e0a7475f82991d26369495280ef2532000a6d2cd9f1d2639e4a1f9151046a01da006cecb20be3b3c20583c91d2603a421b87470e96456c0d7805b1b261e04764800d1b4a3b441df8ec71b5f0f7c7664da580fa3a1c03f940f1d79364e20380e90152476a6c3c5250432151a5b3cb671a95) (ReplayFast.packedGroup 6 0x18dc3de87090c6a12744c08a2112fd164e2658592913b39bc44e85ea964739bc126889d24a1289e2c480b48b27164c3cdc2111a05164e31a8325016a13342bd94430496131ca3785930b12127c7d48fd525021e944aa45938c3218dc3e187970c9645f45688c990a5608e464085931fa102d630c86370f7a1c2405a879b144e5374264840d2231289e266879b0c963fa45918fec816b186431b87bd0e1202d46088a27130d30462d89284816b18646088987099a02d2608c6370f7a1e1ca458219156902d605a8c1a80c7048c03187a296471e944d0479b8b621e6a513d39d144d12ce259867e816b02d46084a219a92055c0aa81b9164528262d987a2930326049ce8a2093d7357450445ed91ee2932206cd6f290a418c61540eb81d610321d1c61713d509062f68240840308041d1492f81ea24ba6bdc07d1c2127fe18989fe8343068423c8134847b105411e4d7780ae447a423c649108d0c560e283148bbf0a7c2ef42418c9e090247bc61911ed00160d78004874700741d14d75854a375a515d48d11011c6e38d85b11ade52148318a2a9adf289c4a381d514e5357650a81d512711176302845c99d3337c5af8ce89a6f347c5af8d369a330e345ce899902863242680c38d1331037603d80dc96ff0b6c6364a3b96fe28ea663c04f034d321630c861517b12d9e5b388c098ff36547178e3f1e5131f63248c7c97cf19243258be698fb192c5434c778b662b72639c1d3231531c65b3828e98db049ca6d4c6b81da0a4a634cb370b66314a62ec7070e26430a62dc28f0526132c91f4c59842a340a08dd06f0f8e1c9438c841922320d540d7811a987f186416d8125275130e69cd901102b6446260fc5b31499303e671852082974e040a548c59e2e23125fcc0bf22792fc66838befa3c22a1a5f6c8e1039e074c4e54b73a512166a5b3d23f05252c8e6fb8ecd02c23dc258bc4db19c92b2e154830e9593030406881ee845300c400f8228958f4e049bc828e951f34749918cf894772d9c69644fb817a030427d4a37817a4e22519d0b90252386a511c4550c1d28769b891dc93c310fc22280d4932b0d3406a499386860d1406a496186e6217a49dcf0b02be37d2150c28f05420a4a16bc2d7189d23ce30984d72191239ea51865891b7138c73d48c582120ea245fc33d01a90bc6226812705e2119245dc1d30de7136c37948b985b6381a457c9051e19122e3ea84d709c631a21c8c06918ad0c861c892c680d30ce41a3834b06420d240348581049a122c26484cd02ae28bc5f581ed0042501463f8acb18d22e544c9823902863baa3ccc45103c90c8619c8320891701a42648c4f063617dc16b43d3a79207241e94321931e1e640be88af03da122c5fc81cf093a3dc41a3832089171e64457806911722fcc0e8848a91731e6445788b900d1122e5f98bef091613145f848b9898a073c6268c490916312a457c4c900d11d9e3b384aa8f331e644578a3d143a4f6451b48b5893a3dc2457c4cd00d11e662658a2e8bcf07442f345998f0a1e642cc45c7817e421a22ec6090c1a331a10bc27d151d01a662385c700d2313c0108217004217dc16b85a11589002e005845c88b7002c22d43dd80160f72456c00b12c11f4e00587d28ad7002c2b5420980160822122c00b04892266005914e8d47002c351488780164bf2410c00b1041175600585d490fb002c86c433580160cd243ac00b1ab9215e0058c0e90a7002c93a483d80164f0a418c00b23ad201e00593628ee7002c99e472180163d2a36ec00b23a919fe00592d48cf7002c84842cd80160b3206ac00b01a900ce00580328cab002c83645798b9609ac2bc45f78b964bcc135860b0c064a4c19881f90cc901a66278c490042113462a93b120e60b5c18d87bb0b9601a4979834718a22e44291937a8bb331543d2898e8b8f171c0938c4f131e31242a482191589171e62784cb146624ec0928549043227822bcc05f0cc91526824940889d7073c1ad448b89a61bca10bc58106362cdc3d8878918a2085c243904a877f370468c809e872342542bc431b8b6a2cda16bc5b118a5079610c852505b64dec95e414f87d6390a050c54127d501d6721858e80cb002c6a092df2871017e949805f05f1018629a8e431d16420c1fd80310ca90086010864918ad008e05093bf009605d2010c14f0c96008463085f918da34044ca40218042189c0a78023067217e42e584c700ca165c2c3834709a201d40308bed1462317456381d304322642030ca2f00c22faa03ac07518b501862fb812700c101d63278c7d146e2e543b98ef3294a2482010c0230c9600840a78c6100ea131c0938a3a80430084297814f0c9617b432481e50b9615ec17c9309092a42546c28d7f082e4e046bb82a50ab6171c6448c6b18be1e9c31b915b0f7a0efc3aa8369218100860a781e5092a008408e839b1af6288c0b7cc63162e3212010c1e5029e008c325864d073600842588495068e36046bd836b0b96390c9498d8524de41a42098d7f1aee0fcc8ec83be80430d1c010814f00460e6c0f2864d0b9619949f984950c064c7425b8d6d1af6360c6c282f91afe35bc20c906906d203fc0d98d77077e477c0b741e58986008a0a7c4c5004504de065860e819b14bc17c40cb80161b7203ac64b0c9e310464640698bb201a2032c4eb0cc9018623290f319c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x162401d820f0c6a011446082d1055e047e1918de2808b2a7c2bd8e170c721eec38982db05fe1ef4384803b041e131414082750a7e4e6ca65804513c62b6c56a811f03ee4bbc2188e8115a507de42c86390f7641d43e187970b6e3a1457085cb15ba14aca1a855f0aba0dbc0fb821e8503132456b403b80762c7401d82810af6186431b87bb0e2614dc5a4403b8502316410a803b059216cc5c88ba90af614bc0ba89cf0bd211dc6c24281953e278c47b895480770a0401d8fe90c9a13145a1403b85020b2401d4281807618f43de870905021eec389857b16922c7429bc23919ed0a0610a85b31a9a2ea40ba802308ee3e841408e4e85930854920403b8af6385c01d8ff122fa193432582c9098a2c045828e8f27050b260ba84c5160100ee1078c770a6e008c75083530c6a0c8c6fb8fa9200a3f545fa803b04fe0a7416488f715153a867508c7798ee2a42750c47702e9079e0f382449bd3037c6f44e9793d605d2107c0b502ea083c4f5cf23009a09824f3c0211fd1083e2bd820e88d7172c750420f8c6a02d40ba831f041e16248a089eb25e218dc3de8755070e279c23584951d2d279e2618ea888d72b44860846b13cd3ac62f28ea09d5302d410781751d42179431a831f0b1245044f592f10c6e1ef43aa8537070e378c56886ab15a927ae9df85370b963a842618ea913d53abe7b88e9712a5083e05a817507320e547958853041d3aae7f8864d1971083e31a80b51d5605d41cc852f1e56083c32a906a9d5702d40ba85cb098a3a82754c3e509293a9e2c48092841f14dc10743bf813e2dac1df4ea1a6123a3c2f581e327d93a5e6fb8fa904a6095c7ea90050bca3c3a747c5e309f24c22743c5b5163939a62da8a909c1f178c0a44813810636544094887910e002a409ce651025358e4a98d62932b0d3c4ca4de7a44a0a4a0fdd123229207ea60fcc1f13f519863fd8ddd04a2379a190c5cb0c5a160c29a83208b331664a4540658cc2198c032457984d63a1c2bc4deba00a40ac7b8902120663f547348f0d053a01742078e0e9b4308e44bb45dda12e14f200ac36d002a216a2edc5dd0bb6035217cc0bf05960ac4638420d84960abc10682f893d707b47348fd51d9a3dc44a9818513d608e447048518472050c4284a279bd636845134e1fa1ca4ee20b7ce1f02dd3a1e30182f88a7316a42d5853907f53a0e791804904c10e0601d83809cfb09ec7504d539aa6332a73bc5b513f539d630b86151a3930c6292855e94f316d45a247ef98621fbc0ea8a789c8b403c6694d438c9219346a14d758b6a2cb26b1cdc71ed23e247ae8f7f1ef23c541e68d74931b0cc485883408fdf26346188a2c8cfb1fbc6b183d10cf938fe0678273216138f685883509c5f11ec71749cfa63a48e42d3424f81a6093a4a6c9cf129938de26289c69c5f04e41d04e2982a22fda713c0d328f138969f89208870b181430183848df3187c32c86f90fc1388e324932e98cb325c2da8b3e86370c6c6274c6398c61c646324e219e3a0a3a70fce1f19fa0e346644e1f871a327270ec5b5134130c60e881cf1861273e4e781d3131934ee5f689889a23463469d49df8c9a4c0213bcd1104ee277c2698d2a9c230e3464a4e0d8aa2163a703c3cd1f6d380ea538d79263937fe4b982391345362623d914098ff31fc6c44de5847225226efd31d27ea4c226d3d44f1daa0f3476d4da187a20f3c8044d9b9b42369a6cccd9904a2366a6edcf1f269236ca6ebc4cd073531fe70a825318fd14de15785370ab137366e68dd89ba742a48d84d9d89ea36726e6cfcf079e3f4a37bcdff0dee380a6cec48b207936566ca90031baa09547d04d959f9638747c84d859baa3efc1e78fb8874301441d0477d9b0a09543be4d859d72057477e4d83873605226c0c551029135fe28e91f29abb35746f04d6f9f4a0f3c7d34d5d9fbe0f447f34c8381b644ca3eacc831bc11c0e6f08fe5079e3f9a164c0e304aa0b243818070819303243ea456d8ada12ea6a4d2bf04aa320e7ef83cd1fc9320605f80cf03d530466e78dd3079637323eacc111bbd122e24587d518de320a608cddb07963772064c0c907a20f3c7ed40c981923f8a5abc039006e000a513cde50796379a0eec0e103b91d163a28a2728ee37d252cd26f26b6165a510ca212041294e037816494632a840a18ae2944f50641e58dee944337dc1e6902a941f4d7c6e34a09989646a465949f19406049c5a949819a9a27c2234c5fb08d125fe2d98fe8926b14ac2dc8c80916b2d5c6a68af08ce7294c52c83af1461087e339821e8c6715ec31945ed8c96282205ac0b5175202d44d288b5016a17b245ac6190c6e1ef438480b50ec2133464d471b8e120c9610c94ca816b02d419289728b2718f43e387250f861bbc160918b042a09740b08b6e864b0c9445a863d0f8e1c943e286bd0b2602d43d28a0f1542073c275812112fd0c96264871b016a22d42c98635064a07b449a81cf13d525fe5b7825702cd24d65bc8f708e37132445a8593250a1c6c9eb48b5816a2e0a2c9c0b5099a1e945ce40b58b2602d451388b50c3218dc3dd87130f7a1c2416d939b0af624d426490e707e124d638484c912fe24d4490895692ff4e743b089e4916b15ec4bf898103da18d419288b50c3218dc16d87bb0e26439c5f6498183da18d41928953116925fe31a83250c32) (ReplayFast.packedGroup 6 0xcc211ac031241508c619c82cf0abe0844414861322e61c6473d87bd0f7610643c387090e26522c56e8ba911e60b6c67b946527fa41ec2a582ff05fa08d4118804701fa14a42e087a711ae19b2167c53f09ba2a749d386350abe2444167858f1602173419a4b01a74e4bbc21f8334859f09ac1674a9d8a7e29de113855e93c3135c253817f2629137629f84dc92c7160ca33939f0376320485489e10bc24bba0f3c1e103cd1ba6992910d0f091376374896300c608446818063042230cc05a8ba3141a2e0c58e8a9d09ba443c16c87c704d60d62374c8b90dd124466bc826b044d22e630c88b900c51ba64b1806304222e8c5069497175229dc6bc8e430b92089c48892ef23c21ba45ce801f098a0ef253bc211174e525c5d491e116fa443c5ce8e870f76131483a8ba10af2319c5d6496394ee018c1088d03016a018c1088b7d1d0e258c54ec247174d258e031821112c529de53b806304222df42d88d03175129de0318a771af2390c2e4822712224bbc374801f14f3130c1de4a7780c60844681806304222e9c4b1d10f09921ef4582947e91ef013c91581308de70fac9e040638abe00540318c0514921bcc65d81d327ad21d65248ba511ee2682379c01500c62924652917f0992325a355c4c3167e3c8c305801f12c514c650f90c717f9018e35580630a62344c26293f916d914c661980630d5625a42628a7680c72c042af85b100c61aac2da85310abe2c0400a896910ea2a746ba8a7903a61bcc5a04b6da2fa185c56940639952018c8394b0189921aaa53bcb410c2e2c02355cb6d0a621aac1a38a7696db18d45b68a4d0c9616c46e14b6d96da344c620812715a12db62d88c9b22fe32a259fcf232616006c0e08e7290eb0d1c6a946ab8abe00543098ff122e616d43e3872510ea2cfc39e86ab072d1cf6883873c8a83049c179854126192cfe5fe81271f1a2ad243ac55f143e27ec61e873c8a632cfc43a855f0c6a0c7c05a82191a2614c44b48e83160a3a925b3c4a121050c866bc82af06412cfe54f86190abe278c05a86390f7a1c246198921152225a45684b05941a049c5ce4b019866355c5a14ae78c921ec254ecc3313f52a1e96783e8950734044c74549824a152211ec1b5047928ce3068a3280c317240304a75817a316a533c0e9236d28261688b6693cf0d4c5f649db82fa2db24e7c9370b6a4f4243ac2191a0514c62988d331d0d157e19c855e905320a4570455f90ea157c5708015199620a65978d128abf273c2af882909960b448b987bb20ea1ef43c38613098e133439e89db0f4a32d46928ad493b71e1c4ed899f28be32ba4edccf31a4a2b9a4e7c8290abe132c16891730f7641d400a84c7099a273c3d28cb0939f184c6778d2d28be27224b4cf230036007c26289630c16526c985496380da36bc1fd48299052157c31a88c1256a4caca3390a901da20f2479c5b115ba0c945d448298abe230495a863504ce4caca3381e10cfe1104414871890eb157c168873c8f4b3a14a6c88f28abf0ccc2af46ab98ca3e3409389fa8cef18d42c7455f802a19dc2af87a50d55157e00a867710ea00542af867795b219dc5ef8c5916ed21d66198b4e901f372c1e68fa48f4b2da454846ab953a30cc589455fa2e61ef4384855e8cef45cc3de8709168e35345d2455f8a62344a29bcc190dcd14c61928e868a47384465d4489a7a2086c49b43979cd22b62175c3f70b350a0670e8962807732c42da8b42802b15ec2c4803b068e0a0400a41f781be382a00ac015068e00ea031c7c70e4a32fc60490f11499005600a858900c60e5c6568cc319a2315c1d78489098a32e2031c06320fa0e5c00a86370f761d7c83a87c30f2e162426282eb03ee2d7c50441f79942329c0fb8ca285d70bac629439789920052175cccd196a353c65442a7a9022cb2107c52f054d018e00a820f0c6a018c0ba8397099212740f68eae854f16b4153855880c7083c8ca401580760d1c83e820f0a6e18e43e2877f002a29d46488c9f192a2c5c5204015a0fa18d429b86390f761ef43aa80631d2e157c32786ab089a43041c385890aa61254291873b0cee29dc3de875521820e1c2a9853122f6011c5b98b5f22f604048f082eb05ba20dc41a8fb9002a3ef2355d1e1148514de29b85530c16148c2c4820f007629d41a2834310ea142415d85eb0b6e1c6464f86ab23c22a0c4078a3e8d5747845334537a0fa18dc3de84c30eaa0e1c29b86619926327c5af8c908a6f1aac86091e114c1018e29b866100763fc47f4863d0c960d1c3de8a871a0e018c4ed466184da1e948f0893c8abf45f47f8864b17de2e3229bc20f0c6a14dc0f68589064e127c75745378b12008c01d8343068a0d1c0ba81ff0a5e3cac1078635064e052c29b88391bc60354223826301f216dc0e5871927ae2b0a29bc4c31d6111ae1d782c98ff619846e742818c6a024a10fcc6913cd083e199803a83ef16e4742403b807618d40fb86bf023e02d20fbc03b0c6a38e40ba811f1d4e131c235411f86723a9a01dc03b03ee2e7401d81f72886087c140857b041e047c4f242818af600ec0fb93af0c6e1ef4384939d1331047e168824b0c6a047a10fc03b03ee2b4462c8b3e83ef07dc96e8127141907de30c82db0c721ef438493a9024e15ec01d94430496083c31a89e31a9a27ec168811e808b049c4b489208077)) (q (ReplayFast.packedGroup 6 0x3f3276dcdd9006e015c7e380911fa6102c2b080d703ee10dc13c87471f8a10e476cc32d1e6d3b5602b8dd89da715840488fd301ae476a2b0c5611fa93b4675984171fa115862b080c11da24b447e64ed181223f4c764c3d11bb115860488dcc886b168c19494870ac24fba20bc17d03023cdc085843481230244209c5e31fb10b0e3db8fc4845305347ec40919bb203c4728803701ea3d5c06b822905863f5c20993bd012201cc07bc5d302c2469c759409188263f3c20b80f71f8e0a7c6ec805701e2394403d80f51eae035c34280910f0206ac79b44139faa0b0c7eb851301ee3f1c14f80c1017a0f6c93790a70cea425451b855506ce12847e8865308260fb43a1d1c70e850b0e07a8f57035e03c47288dd90832035c07b8fc7053e08a47e680571f3a1a2405e8ec9277a0b0c3eb92c504ea41e2764cdd91eae3af647f8ebb8ba6058475e40918d0e1a4c07b8fc71bb203c4728803701ae024413c832d1f8908a67ea83d51f9e105c07b8fc7053e376402b80f11ca201ec07a8f5701ae0f8475d869f0d2608a41614ec38ba63af68c98eb28453014c2a8839f045209d47968eb30dff11ec5eb42c380f6376402b87810dfe1a7c34980371f8e378c7c582c31aed3aee07a8f57035606b475bcf371e2e3be23cdc79b00293ac63229012910f088411188869d5f071c2ba4ea9805e3a8e26283fa9a772794090895691c3238469d4ea1889e049ca0f426784ce0a4a0c8c121273a07440c844698eb611a2702c29b14cd360e0709134950f13442089060930b049482a489d8c46186c5f445cd9fce405412a8e0483c3132c26481e10b9a227462391e1145d257e1938ecc913b078426585cd00c613245eb81e1130917360f084cb099217344af805503c21734264895f113a311a4afcbd71309227629081e10b9a227426584c912be2a1c5ebc55107352a1e4c28587189d26160a68e0e92bf084429f895f071a00845178985044e0b5c2f2826b16d9257e29f839b026a3b5a44ec4c9099626d42648c9d098632dc2e6889d0eba4e5244ec2111dbd173626481e10b9a22740b7839b0996132409a89b51dad22760f085e512be160426184c9057222746ca8ac4913b22743158ab292bf07840a684c91b0517362c384c9288615ec95d85e51b4d078629084c909962f5c2e6813500c62a1c80b85e5052e2db42c6858301da0acc9c0867f23f207841938bf712bd2a1e29084c909962f5c2c4813500c616344da8a9b1d4a0d7c19345cd8b1204d403185b7018210ac2e68ce30b1a2a1c95a89b50bca000c54d8cc9169a334c75182790b312f5e2648589046a160c924910b07d10ed61b583b517ae023a6edc3c9222e0f0c6da802f02a2376a73ec6451e3509ee13d8e7c9d2f00749504e9580fe4a325bac4a109e92c46097865495372a6c588821516e93a3e10880149d0b38cc99c4e83846a0fea30fc6bf1d2d0bee30f82fb22ba1eaa740c2db265139a60ea91549c9f08e46a682c11dd938fe09290af1c3b1c243aa8e1c9c671d5438485410f451ba62dc85b10dd1387617785ff230515ae13582d111822f141508e6d046a012c10390bb0ad636bca034e17987a0a82708c01518a9382e19387449be7179414385589bcb09aca50495f9bc6257a6e7cd2904d617941494dc3844608840194d698c9225946b44db996ae01ca6d3cd9515bd32266448c8f0b723232689c57b0b124c72616c05d0102103c39942c381ce09f490081cf05852cc63a88d12951b2a3482382151661238647089e703a230b26cdc231016933be6f98df9094636e251dccef1476348a45ec2270b1201d692a84cb025201d4049854f0b960ce42d384c720f20ef41fd81e3270501d619684cb0252495445e801f009e012c26381a71b360ef403a4d9b9ac64ab42f54d638b92163a6abd30b0c1601b26a9ce91266534ce2c380689a4b101c3ec4d1387964e1220ac6ad0e5e121420a90d50519344601e807319ea03847ad4cf3a7a6425a677ca3b1a2133460a89473003600bc2f044bb89760522666d01710a932067bc8f7f079a371a63bd0ab26a931ae6f28938981f49bc1e28db5181d316e6ca8d6285230abc737829098b34f941fd482990522af262bcaa702862bd23f1ce3f02f61f8a629c0bf251530660a4864105892fce7388fb904fa404a428cb91158a28bc6238c5110a23122514ca2903a2073c5f94c099b723d1c1e78f42937f265c4ec83af137d2fee937935b0cc9203e4078fa285cb0b9486847cf8f9e0d92336c6050cd92fd67e784151fad2fbe6da83c526b650525f2c67f052d228e9c08249114602fc63846f78dee2f925f6c36116d91bde37b83cf07a2410a299c5330442154a5d3c6091e4a19525bec23727ed2db66358c7096ab1b940f184fe8403228c1008248967f18ac7714b01842a0bc23e9c4230fa52ace12493d30605297e13583590fce196a0c8d0cf032125465aa8127140924462da94c691e701a45fd4829956e0e34559427b800609ec13e8eba8f4f1924a544759843608644a846a59b4e366a09bc00d219a054a096c12d026d0bfe1c682fe8cdb18243068e948bc30e7c23f45c18b6a170217fc3af0c424304719875909a21e5c17f86648b83086ca47455f8c360ebc26d8e328a973ebc7d883cf182114a665583af199d0bfe2db86a4819f033c06885e085fb021c52f42cf82e6) (q (ReplayFast.packedGroup 6 0x44c0a940f7801a3f5c0488fd30ac214da075c00513fe02447e9800d1fae03b47ab850301de3f1c6ec856101ae030477c85d30ace1b5c36986db0d1210543a88d111f9e03ac7e692430ad23f62006c0050ac2024406b81391eae08bc0a28fcd1bb2003468886850d16480c36c81171e6e041407b8e5102723d5c08b8f3702fe3acc0248005021a0b0c0984117828a3f342b08091027200346ec8d110d0a1c9c16180051fa602f408b817b1e320e0207bc1451f9a15840488139001a376468886850e4e0b0c7ab80051fa602f40c080f71e6e3f4408b817b09422242161c2c31e6e05f40a28fcd000a04e47ab822f0ac2024406b8dd9001a3444342868b24061b64082c1db0a0242ac25089ff02da041477c42c382fa05147e6800502723d5c117860b0c0e18342b080911fa6035c6ec800d00ae344479086891ca203bc1618fc71c324f8c7e28fd1080e35420a2c1451bb108be0d689ff1df105160a28fd481ef061407b4145800a04e47ab8f011f9e05140778fc700ae0e5477c81ad01223f4c20480d7009a08bc3448d5106523f12117c00501223f4c117820526610e5600281132349003609c80050c16181c05e800d0ba504e6002860b0c0e02f46ec83ed1f9a04e40068ef91faa057428a8eb308f60f9424b413987da3f3405c80c1017e201c7e380bd0cfe39446ec856111fe1a1c3498037000a181c30680d701724adc020808f04ea0d047c5817d1e6e014c91e818310a60e5409c8eb287db0fb479b80bd017e030433f8e5101223f4c03d8dd900ae02e44038fc7000a182c3038561001a3be47ea81b10bbe1bac7ec43ed817a02fc060867f1ca202447e980b9100e3f1c6ec83410f5e1a447ea87270a2a42ac0fc838189420e021a0c0050c16181c306827906810e064488fd0868338647e24005800a3f5207bc4171d6501661a08f36800b03dc72880591f9e00146ec81451eae02447e984090ac2035c87c80c10a2a00dc06b808f02fa07b419c9208828b39446ec803701223f4c204856101ae0e0434a87410e9610dc28090ab0942035c05e8dc5011e216c76840f780b23f3c002856101223f4c06b80ef01da376407b82c31f9a0514117807300723acc1f286fe828b02447e9800500b23f3c07680f705863f34204856101ae1a14346868f0e0a1d4421e8501009a03b47ab80ef1f8e02447e9856101ae030405e80b907ca0fb47ec8857028a3f443dc8551002a161c9b24145853e1cbc02e83eb124e4b5c0a28555039a3ddc37e88f307fb15446f143ed8cc628da161cdd91f9e158406b803d00e61a3c344875101223f4c0768f5701de3f1c204805d0ac2035c427843d1fa214040fc8f3700fa06ac0088d511fb210d47e240f79eae03dc6ec4059800a03041ef856d24dd001606080051faa01647e783df029a0f1422e909e80b301647eb429b8aa207de1f291d280b301647e880bd017e03040488fd30a063d5c33f8e5100f6376402b80f31f8e102c2b081f704ea09f413c8f8b1f8a1edc9768fd90b220a7c2ef8f6709c2170c3a741f7817a02fc06080911fa6140c7ab867f1ca23764205856101ae43e43d7405981223f4c2818f5701e63f1c05e80bf018219fc7288dd9081615841b680590f5e1a54348915b0e4e1fdc26983ec80b302447e9856101ae02fc13a827d04f23e2c7e292ed0b22493a002c0911fa63f5c205856100b23f3c0028e5107fa3d5c0798dd91f8e00dc14d8fd11db607dc15e8fc88537376401b80f31f8e0a6c0488fd30816158406b84371f921d246f186930f5e09d413c82c287fb37640488fd30816158406b83810e9610da1c0c1cb0ac202f41c0429b9fb20a6c7e38dd901e63d5c2b080911fa602f4373874b07031a2475e437b89424fb214dc07b00ba02447e9840b0ac2035c14f80eb0e8e1e0421c80b1836a3ada002c0591f9e01747eb856101223f4c07780ed1f8e3d5c0028fd1010202c47ec829f14cd02c67e8836d01da3d5c0778fc71bb201740488fd31fae15842db829b01623f3214dc40b007a34947e4874b0e92364c12b872b0e7e0a6c1c9859929f102c67e8808101da3d5c0778fc700ba02447e98561016238147e240b1809a03bc0488fd3016208bc14588f8845f37646f183811f1502c63478751016100160488fd30816158406b8005087902c62b080911fa6102c769400581da3d5c6ec805d01223f4c205856101ae1d2c3a3915b000a03bc7e38dd901223f4c060829f05363f647e285a307fa0d9c9f287b50cbe155490240599fae01647618fd106f602c472880ef045d02c67eb805901623762117c22f1f8d02c67618fd10162158406b8edf1f8e03cc7ab8ed91d6605840c2916911fd3b7e1bd822f853e0a6c7ec822f1f893b660488fd30816158406b929d0ac202f476f88fe9d8702447e9840b0ac202f4771874b0e921a2439f86931db23f1c07780f31ca23d5c6ec8dc51d8623fa76fd1930ba53b660488fd3053e0a6c7ec8fc51dbe22442518ed89dc715840488fd31da7035c21b405981223f4c7eb840b00b2394407780ed1f8e3b4c6ec80571eae02447e9840b0ac2035c3a38005800210e477185d28003015c3a587470d12001400080729da7158404894ad1fa501660488fd31fae102c2b080d700f63b4c77c8059036a4212769c0911fa63f5c20580d71bb2015c76984391dc73c5c79b4edf8256) (ReplayFast.packedGroup 6 0x5ae25084f880e33f4c0b5837307b242547e890a7080a445c6ec80e5006e3acc01c8501001a2f34845874b0e921a2434980711bc606a4728804d123106a601b8eb31bd2371413a92ad1ead064e01b8eb3001a071c0de81c31df23d5c79b817f0acd05ae7ea8fcd0a023f4c0068dd900ea3f44099c3df212901d667a91b51a4900de7ea813302d600dc8a98fcc806f00dc03a85191fa506062f48fc6828b06041da407582d604cc6ec8145080e01d2099cdd91f9e064c7e98dcd081205147e680e5026600dc280800d000a4b3c728929d11fd064e0b58133032636247e64193806e147c7ab85131fae37640708fcf001a0f3401e80730d0a10549358ef882d700dc099848d0269051601b8501001a0512099c4cb006d04167ec829f1f8d037647f80d922d900de01b817d026603741e4800d02d639442f48dd91f8e04143e8416b9e2204ca0b3c5e91bc501de6ec80018dce06bc074800d0e961d3400086890db223fc03b8d2103ba394415f8f8b22ae3f1a099c1331fa9051667a868f0ea21f6209cc005002219ec7ec41339fa6376401b800d02663f340be8f21034a3942099c3e501b900de01b813482570b6c62e939a81bb3f5401b8496811b163c2f483fc806f00dc7ea4075a12a3f4201bc47b1f9a00dc7e98461001a01d41e483df1f9e0da46ec803d011a33d203ac47b1f9a00dc7e98461001a01d47e790951bb23f4405dc3d1007a33d41b5808c80eb11ec7e680371fa60f2c03a408da89a1a1a03ac00d131d00de002803700ea4964224935508423f5c2628fd5277a122c2cb849c80eb0f9c7ea4041801a13d44e38fd6806f11ec7ea400d9faa01047e9800d1eae001428f90b301ba05f405d8e511bb200dc06c805700f601047e9800d1eae178c2f48fd91f8e0a7c03a808d0d221a6438282c706a6458c49781a9266a3f5a03ac27504f209f47e280751f1504361ea8fce820b09d413c827d1f8a22f47c540f3899a127a05dc00d1eae068c05d40dd80820f9c7e940bb80823f4c0068f57000a02ec0f5851f1fa902ee6ec800d1eae06e477c815d01750106020800d1eae001406e81eb0a363f5206ec00d03763d5a020c041001a068c7ab40bba2863aca020c0bb008102c606e8fcc80833f540208fcd086200347ab80f31df206e405883c91b9a0dcc08b83c302ae03de336909e816302c40be8e511bb200dc7e380f71f16378c9009191295d03de0208fcd01ee3f441ba829a81ef02c40be8e511bb200dc203808e81e702c40208fcd1bb200347ab815d1d66064c79b81b108f6394421883e501ee3734079839a81ef376402b8fc700f604ac5e68fd91f16378c47540f39f8e39442a88f8b1bc60a5c10b40eb821222aa058c0411f9a02c406ec3e51fa902c67ea800500823f346ec800d1eae02c46f185511c5e3acc0ae8ef90372146c0f540b1801a3d5c002920d1fae102c0208fcd1bb2015c7e38e5100f610c40758dcd02563f6414f80b1102e037413a8f8b0aa22c82058c1b3016103ae01b80df268652ba047c0df21f2023a020cec9008202ee006800f1ead01066ec8e511f8e01043958dd91f8e394405d80418d2a1d043a587af008224ac13a82791f163f647e282030f6e0acc1398fd10b2253e205dcfc71bb2015c021807b001a3d5c8ad8689112a378c0758eb3009e03cc05d8fcf233e015c77c8fd507be03dc2ef822881ef050462440bb9d6600347ab836908120edc05d891b072618842308133233e1a840c98ef90f263cdc0d885df186103ce7598057005e04240858ef91faa3cdc0d885df1fb21bd47e7836908120edc05d891b0726188461886a10f2503ae0068f5702ba3f5477c80eb1f9e0f7c08b91a1005e045484f83c281d70da41c9853f1cda4682048d1a11df1016635c8166801b37640e585d3038a072c75d400580b239446ec80ef1f8e00347eb80f31eae02447e9856101d600147e240eb80ae01fc70240058652001202cc00d1fae03cc7ab80911fa6140c205856101ae10dc3a4869300b2023c01b8dd880b303dc75980f31eae03ac05e817d0302016207bc0911fa600347eb80f31eae140c205856101ae00fc0c28ced011d03ce0068fd7018202f405f867f01e639447e380f71d660414361810d06823cdc0d9818301fe05aa086c1050d2a02f405f80c10cfe39443d78dd8820b03dc75980bd017e030433f8e511bb200142b0868911fe057408b8ef881ef02f405f80c10cfe39446ec8037000a181c306856101223f4c05c810d01ee041410283dd06ce08ac112853f0aa209d47e692b90e5a0e4a082c0bd017e030433f8e511bb200dc0798fc70ac2035c6f18f8b112a09f48ff868681ef03cc7e380bd017e030433f8e511bb215840488fd3009e01446f18f8b1f9a225413e9191257103ae25080eb02723cdc07b8e510302060c7ab8eb301e63f1c082804f1bc63e2c14b827d1521041600284a101d604e479b80f71ca2060c759810d098a491207bc005094204e42628f3701d605f40768f5702fe3acc086928e81d702447e9800d1fae102c002856101ae03ac72880f71eae03cc6ec8fc7020a045c77c8145169604e479b4145806e015c03d86c30d8a1a2434b80b7112a0af404641398656001208bc113234104160068fd7000a06cc0da8f371df20c4c99640f7801a3f5c0d780911fa6140c0e5800501ae02f407b81db0ba6)))) (q (q (ReplayFast.packedGroup 6 0x1c40398fd30a06003407f407380e206bc0008fd1006e3acc00680771f9a011c0428fd5011a0f241ed8dd91f9e0384039868918590236042807100023f4401b8eb3011a394406d8dc50d223b54054408d80ee02347e793bd010a00dc75980771f9a011c03881af00023f440068133185a1a240398dd8811b0014931801f24b2132c89e40858bd2178c082407780e206bc01b8eb3001a01dc0428ef9011a3e7c35890a30dae1a2c04e80a703b2376406f8d64813b01c40428ef9011a00dc75980fd00023f4420881af01020034099914a811b12140864085813a0f2403b80011fa201c420881af010200dc759800d1bb2015c01c80e1016e3cdc0df83d502023f3c250836d281602146bb8d83185a134c8ad83bb0aaa02342c38dd6820302746ec80b71e6e038402b807700023f440388411035e020400683d51f9e04441d781011b0645bc26d87750bc617147ec4111816e3cdc08080011fa20db46ec80e100ae01c420881af010230b434f86a722b61cfc3bb83bb07e613a42dc8412820306fc042c085000a0a6406a84211fb20a7c0c040b79bb2038401b8eb300ae01dc0008fd100e210440d78081001a128c1b887f50d8a480c05b86d303b2037e15f8180813b01dc04e8f37010a037c0df8dd900023f440388411035e00dc759800d000a015c01c80e100e61a14345872f0e4e02a436c829903b60354210841d1fb23f3c1b687f7124e134c2dd83f281bf01c401b8eb3001a3be46ec803901c201cc34284150219027603880011fa200dc75984a302d901de01b8eb302fa06144338e5080e33f547eb8071013a37347eb8077000a1a0204ecfd700ee0014340800d006e3acc7eb8dd900720384039868524061a2406f80711f9e00fc728804d02023be40d6813903860272080cfd701be00fc728804d010601dc62480711f9e00047e8840f06da003401b8eb31bb200e407080730d0a1cbc1db86210d12017404080051ae6071c09c81ab045e3cdc088932d0cf60c5c7ec91c90aae00cc0fa86670202040c30083b08273020c0008fd1081e017404080050f020a6409c80d51f8e10b47ec8e9526d63f1201fc0371d66061401f413381c2376206fc00501be107c03b81330891037e0008fd100e23f3c1b680771f9a04cc06f87491fa603a442741339f9a00047e8800d0a02144c7e980ff80ea376206fc0371d66011c0008fd1000a02cc9aa8fd281671ca439f88910726128429f806909e901de1f283e71f9a01c47e7800d1fa603a46ec8cf516621a3a038c1cb00023f4400680051e023f3403b8fd301d201c41e48dd919ea02263478751109d01c60028077011213240384089a4de160421490a7003e001401b8077092a131426684f7227a070c7288c15007d01de2148513237d000601b8eb31faa02cc7ab80011ca2061401f8731000239440598f57006e3acc0c2803f01fe3f52000c0b31eae037c7e6800d02663f4c0748001084610947e78fd702d60f2c0d7850303b605f403b4001800204cc7e980b31eae00dc759816701123f3c84193e309423cdc0b6c5631bb102266ec81331fa6037c7e6800101663d5c01b8eb3001a33d43429203011214040fc809da31e3cda044c00d02663f4c06f8fcd19ea1a2c36c840900ba00040598f5701d2022401b8eb3000a064c06a829902da3cdc25e869d09fe458400f83830bb64bcc04e416d80fa06ac0bf8d82800302cc7ab81331fa603a406f8fcd001a3f5c0d7850302d6076c0be8dd907a200020b5c0df1f9a003436b868919ea37620b3c0df1f9a0f241e590951f9d04ce0598f571faa1cc407f40b39faa059c7ea8fd3016604ca07dc4a1080502ce00680df1f9a376467a868901ca015c0598e511faa001407d8ef9234207740dc815700363cdc03e816b03663f5c2128209069a48220b5c40901120014399829901aa109c7ec8e95053e3f149b58fc681f710247ea8091001a037c7e68dd919ea1a14356868901ca015c002828d1fae14540fc82091e6e0a6403e81b10e65024601b8eb301f603f404840b381be05ac03d8fd5006e3acc00681dd1df203f40598fd7036a05b4410829903523f3c5fa8485229603646ec41a98e623f520b6cfd503ba3be40598fd7006e3acc07e80df1f9a00347e9816d026704cc7e7416d8796102414684850d6e1ce493d40df9faa00dc759800d035239440e28fcf02da3f4c01f80df030a060c7ab8f371bb237346dc868503ba3be420a80b31fad077608891a082db3f540e2841b07c205b20d4cfd507ca0134002913d06ea508a06ec4c9073500fe01f8fd4811f10241e5808e807f00dc759803f001a37640d480dc838b0f5c84a41a99fa600346ec8f211f9a037c1e48dcd04860dcc400934d0d361d4421d8501056e445a0b6c0ff0cd23d5a0b5c0371d663cdc0c18dd9001a3f347908fd31faa059e20d83e70cd103fe6ec80ff1f9e00dc759800d000a03840b386850d161b640b5817d030a39442bf8867097a4ef47eb84151df206fc9968343113105ae20d800502d60f9c224416b801a140428981db035e3f5a0b3c0e1006e3acc01c800d1aca01cc9de837509f23f040b340ff806e3acc0068f3701fe05fc0d58dd9007203840d486d70daa1a24360807302da05ac9de41a99bb2038401b8eb300723cdc0d5817f0836003400281db0a0211241e480730d1200dc75986c3231d) (ReplayFast.packedGroup 6 0x30c2bd8ccf004e14ac56f8b4d0f220d1c5d540278af616249378101000a00ac0138ccf191a0ebc193902e818704040159053004e00142688b550af62b7c667810500ba033c2f585132032302c1608e23170101768e591cd0bd5009e002802700ba07248e685eb06ba143481f405d804e04048e5857b019d009e2bd8019004d00ae00c857b00ba00ac013c139004d01762bd8101000a134405a86a900ba19c483e905b22f9017600a84cb29ae143c00c800f09da13bc1a680d502d603e2015c5890af600640808167022e033c8e540278202143c03985ea8033031c06184ff067216242c3857b003200a40138855044a04ca013c587018e132c2c4802b0af60f1c00c80870992143c710850d1b02237c624883322fe22da002c587000a031401480c7018613fc2bd824900561624853802702020d1c0a88339063e02d444b805d125a08e44354133818a00a4124802b018e429c00a892d120621ac23588c2800b05b4099816b0b0e15ec2c4926f199e13242868181000a156c815416d82da4a6a0c0c2a9040105b62c381330bd216240b6857b24dd05b60808589026605ac09c857b19120d74286891482d7162400a816b0a1e15ec2a881c90a1a0b4415d86dd09da10a40a4907d0c721f1c392835517d505ae080816b03c602d4372834709fd05ae2bd8167802a41e48d98139099649f4080800f0bd21544264850d0c8605246348167038e49fc7f8899682cf005483c91b30a1a0524264864325a605ec1d48a2e827313b427782cc826716dc08bc50f0bd504365da8aeb1a9a2d42085c61b2099041630d86211a55003e00780fd8a3a03f42f54101898614bc0808105003e20e41fd93090bc603f429781010216007c082883907f64c242f185870096162408681158dbe1482086c5e301f23cac33d410b8202161c00e81050b1215ec29780150aa6052c1cc849b1b4d040608a8587020a04349c18ea7004617ac085852f1072162479584c9020236f408b849b03c1045e9c1867b01f248240f3805512bd043608a852f0bc61564984919b214a043208ac10b022a178c6944115822e04142f584c9022a08442db938309961624624858707120b6463181330e320bc451e413385e228fa08bc1151e5602c208ac5890b0e3842085c5870b121b7c08541118b0e162424d410b820a042c28e851103c217aa085c1050986042c088930926b214bc2c381050b1215ec41c83c5064e2882088c4c30b0e04142c4857b0a5e20e41e28e0f0aa2083c00a93811b4d042e2618587020a14bc41c8365021604442e585e309fe0782088c52f10721564131877282170cf41914105a5c214bc08282d1214a161c2bd85e50216156400d83331c260ce4a28410ba5c20b44852852f021604362648c42821717942ac8df323350416970852f0bca4bcc0f184c30a5e0fec9f690a51be6154a080c01b005e4b4c62140ff83c620e207ec51b0a220782046c5e3011903de6678afb075e2b3a074cb251516086c55440e5952e2c4c10a8b7681c72a1453f8a1b1f0227ca020c7590081037e3f487a103a62a3206dcc451aaa074c54440d98422166205bc61d09b61a0a059c1d708a6142a058c52f00da08841118f5f07f200ca054c5b70b31029e024810b033204c2052c239000102760f186e5106102662718c228123025c149408da6ea37ea044c31d00010216992878f0e220bb42fc857680ef464c0a9811508fd01d61ec9116808325ac10a895a807f132c03140399d4a3afc12b8d9e806f185444e400d87e23b32000cfd5006e0f246ec800500023f4400683db07ae3f4c0448fcc806f00dc7e98005007e3d5c3ee8fd4806f00047e880411f9a0dac01b8eb31bb200e400680e507a233d403a94690d0a1a1c280853f0e4e02cc034889118de3f5a020c00506e6429c42f9117007e3d5c020811701ee4852020c00508523f5c6ec83d51fa603947ec84050aaa00dc759803900023f44040800d1df206d403b80411f8e0a7c6bb8de3065a154402992aa80ef37640728fd900023f440408fc527760a8c35993e680830014214803f1eae0d849e48db71c4d0016020805d007e3d5c0dc800503d20ccc0ab4041807e3d5c02e81b900023f4401b8eb3001a05f46ec80391faa02440ee81571e6e010428a851f1fae3f4c6e681b3094603944014041807e3d5c00281f1067e131c0204073885a198c902405d9df23f3c0008fd1006e3acc0068dd9007201dc02e80730fed017603b80371d66376401c8ef901fa00047e88fcf06da103c02e8081001a0f246e685e31fb202147eb81b5051a496c35786b703ea1cfc39c83ef077616449dd85bb2296038c06c8fc71ca20a248934085807e3d5c002807080ef376477c80011fa23f3c207803f1eae12147eb8fd5037a145403b8dcd075e423c2ba84a10ca6178c042885b0e863f6203bc0371d6600e40008fd11f9e103c00680771fa603948a6408999ea03940444077807e3d5c00283e700e101ce39a873921461a3c052945480e3145c9aa403f9daa01c40398fd30a0603a40008fd1082206bc0408d9700e600fc72880771f9a02340388fd30a0603a40008fd1082206bc006809d014e25847ec829f05463f1c7e2809902fa1362053c0731b9a1a240398fd301d200dc759800d1f36376204ec07300e23f4c28180e900023f443a5908a811b02c403bc0011fa2)) (q (ReplayFast.packedGroup 6 0x422411d80390a4a14fc1c3822701d2151c3c290750e6e0bac6f1836515462ac45628d850cb6147455342eba20208ec2c690891152445c29f822701d20aa42f48d851736093e4888b1a84770b6c01c8525070e0aa4177823b0e1a1e2c2a18547042214fc454858d158a445c48a839728ce4ad46eb80f5259d04f61e183c50062093a01cc587055222a48449101007209d4113813d17c6356407282db0b6a35c484c413d9222331201cc0390c8e18444549089027a2c2458a8a9915f20b1e26d946703964c8209ec0391152422488082c711262f0c5f18bd917a62c9c10c856b17c2522c09e8784858f0b1c10c8fa91cda0aa4766804f27f50b1e01c82a90c8e22a48448d451a3a356426d903d212613148988a8e858716341cd42bd9f56094c6fc4039899200e4159d46704cf0b4407e4039899604d42c382270b1a0aa4454910104ce00e42f48521120a0aca133d215056500e601c922704cd0aa615e82a91152326409289a2857b0aa4323811d0c0a22a4880847f0b1a161c477815105672fdc4d142a9855222a488082bd05660b0c15b8ae28587161c2c682a90c8e047430288a9220211fc47781510e6e00045fb823912a90ace1548647023a18144549101056611fc39b8001047216342c388ef1c522552159c2b302fa0af415488a922021cdc00082391a750ace45491010e6e0b0c15982a9000208e44f142b3857a0aa445491010996133464a84db0e6e000411c895714620aca161c2bd0552422416184cd057e2bc2161c2a91152422488082b713e90afe4549101056d0af61548125115244044aa82b78472059a159c8af20790aa62c3858d023a191c3029101055211fc477815117ee25ca154d101173a161c2c6839b0b0e16348808b91174a0e3481042a3a2021604168816d1b290a6e72483c305a235246d98e09090a380214cc005044d0a469fb847f0c1a1164a298dc30fc628cc10190b0851b08545ae427da35632fa13cc27d22e61ef413c828d1fe216cc50e428d96b62d9213ec67116c625fc48f427989b6135c90385ed1a1d09ce0b0804084ab21e46cc825704aa3a7a023cde11bfa36a46d98d91008e06b496582f70472279a133c39b12aa121c9c3426380de2bf2121c0bf1fee0b2c2eb85eb0a1e16349aa422f85b652e4a18825105f508a63228de2844b0e344c24217a57e37b2107c2db23764e6a080c101032a338a104c5250b810816292832504324e8a100c4c90996263c4aa8d01127a266409381f984320bcc11d84690e1d07d63c382191b1507a60928d3a83cf2a0c0908a4083bb04fc6f189548263014411b81312452153408741db8b1a2b120eccad10c564ecc88085810b1a2b140ed81d915c20774734895a83bb136c8c0838d0eaa157c3bd86e112b9076e880844d160e2aec4ac91811ec61524512875d16160844392873c83b32b1455b8829157a2afc17f855f1585075e4f78aab16fe2baa0e3c1d3024e4c8c8e7875c81633cac0584101836e04020e2ce490521023e21282ea80e303d40384087810e204a032c4ef00c9010e021808e837f09f413f8c86837b048469c41b99bb640aa0dac5e318ee19920d9c58715d106c60908e9a8357313c4b88b9b0b0e3a9c5cc8a0b02423a3c7c341a985ce0a820c9ce6d02f503ce2c3857b01e62f546678b0d04720c8c0b341818aa24b3c95a40f38c6a0b44191857b0b121cdc0b3818117a62c244e586190c6e4c643de80f30e124e744674181830236844ac41818c2a16240c08aa70c6e1eec3898c57261d060631a8239172a01bc98c849f08f203cc6cf8121142905b67249069118105ae39b8de082cf1cdc000414588ee0e6a09ccd6f1b9504ce06688bd0029045e1658266816302c430f41158422018a082c549192904060ca84b281f351849f440c586be4222061c3330461019e157911d051d01763128ea0807b161c753400589860012008d1e113f5003e2a88014800b04042648011099600140078015042218f45b78bf119d2049c526400f820200ac0084005802213242bd8589001e001431e87bb0ebe478464f8c991926311c6a78c9080570d1c00cc3390169003e00880150422132400283471d1a346a002c57b0996292c2c4857b0022006426584c9001e19cc3258005005614ac00783af0022132c30a863714c21eec227937b141900ae51a8a39159a282a002c4cb0b0e004400a8551001e1624002862f0cca178c517833f074e382a00cc5871d4e003c2bd8589145e00645254011801e15ec2c385890a523152007c00f000a004401585e90b12161c08a402b805616242bd8db50bd500ae2c4814c8023161c2c48005001e040429f8501005614841ff85e30bd2132c02e80150aa248940088e01209e263c95f80811a5e015c8208e7120ae3dfc82c803d035e2a1c14f8d770cf20b0464140119c02413c697801100ce32048208e7120ae05140af8f4d28163c6a008d04f0102015c82090571efe4164809803d06d606bc54383b3002101764d38e0118aa01bc56f402b8b12161c36f4027a87e269a00cc3af14850016286802709de04042bd80cf022e161c01384ef0af60404067858924de0064002816b199e00ac65540278af6162493785870032001401391cb00ba05ac6678cab0a1a00ae62a83af20b1009e013801909da1b7428786630bd5009e2c380c30cc600ac65580050056) (q (ReplayFast.packedGroup 6 0x222212ac07d00f6223477d8842849f093c2628c94849f0ccc262807b110a0644263883a841f0854430420783aa4c52050c2310142081c6198b850f7a083c59687691b36137411884c703fe3002107c0a10462300a0ffd2e303fe419a103c23117fe028605084cd09b90286050863d0f7a1c246198207163a0c9454842078bee366a050c63d0f7a1d5426e84c7040e2eb464f8cad19720b6c86080a11049081e31e8c330f7641d410384dd098e18f43e38725041e340c5cf88db1741083e6cd82110e79081e5a78b450cb62d020ffc16907d6355a0f9c4c70be230020f5c33b117d076e09f8915131d072e6a389d50e0229f20e2c31f0387333c56f80a51755060e018853b030506e61158207030709a40ab416b8a9630441e88e0682af16a461385ac827b1d14a1f898e818b26d474940678fde2532023c01b005a4622021cb29074634aa01cc5810b0e031416180c5027a019c880804302ae16346298db5049a00e40c1822705a206e41138275018a39b49a39101027a314c126816b1b6a5224033898f05363524038841f09ee24346e384c7008d060e880813d00861634629824d00ce17a46ca4039807203140339471046a0aa40f5898e82af055c2c6948880874404913858d018a019c88081c31c9239b4113823503064d1c16385cd0292263c0e5927f0efa05f40d18d911c02010c6fe41c3807205ac03391010546070c60c8e6306ba36520e1c98f189e086477b8dd502860e440ae824e818b13340e180c5036f014c2a882350b1a0e7a062c0390c82161c880813d038607142c681b7098a1f2c23f8cd10c1a49fc06281db09163b9c0908a2e838b163401c8b7d038606dc09e898f0b0e1f2c23f86410c1a076c0e2859710be383a0edd0a9236212ea0e2c039131e070c2c387cb08fe18340e28581183107160e187cb098a04f4033816b22024894a44858105e20ea40e241c380720d740e141c5928e253c4a18949127219243cc41c38386160488087368387365403341b7827a131419c84f482c7058c934413d8992132c01c916b0b021634033816b220206dc09e91171b6a070c4c78dff1ab9070e09a88510d6a438458241b7826a1634033816b220206dc1f889a30d6a317c4058b96836f00e409a858d00ce05ac88081b70862070c0ed898f038a0ebc1c381ff12e607cc1258239127e3ad46ee8e5317ae1fec0c283631eb1076e0db81350a3a49fa0e2c58d00ce44044c7897304721cdc3ea41c3807204d40339101244a03c4433913d003a092c0f5898f0faa08e44b941b7807204d42c680672202070c0e28149131e015493f8363013606dc1f141c583fe4b3c12580ef17ae36520e1c039026a1634033816b2202071485f81ff0496076c4c783af0e062f5c1648c6b06c631fc0e1852083b700e40338bd703d507162c681db038a00e409a8067220239240a4927f06c6072a0e2c039026a076c2c6806702d644040a481eb00aa0abc73781c504f62ce44058b1a83b716340a4898e8387070c73941cb931e01543be8da882c71614938406780ce04744aa816b22022a7c16d939b0e0e1c4c87540678396019c0b189552202048473f81db1d3207442648c5683b70d7c01c406780ce278a0b1c16b2202019c0b1895528121d7438881e927362a7a0e5d101244d058e4aa81e9026a27945188aa102c639fc0e5815102ae231400d91b880cf160456d820f12aa05ac88084cd15a2049403381da841f440454f416b95a616040b541eba4fe0d8c6ca416b8b1a05aa0dbc255049609340e2801d17f1060e168822682d74404653816b12ea188c11c820f194e44040b58975047207ac4a08c49023a049c4d5831305fe0bdc43383171caa06140c18f5d1e7606dc1784317a0d2392473781c51cca259a189c3c3222e4fda17fd10118921cdc38142f78faa1324629824c85e313140bd9071003600bc2c385e082d7312465381eb220201bc17882f7047244040b542f782422842178cc4900de329c0f5803922020bc435a823707863a5c12582f7047228445df81d105d6371c35c83630e1251f46ca42f798921f54320813085e3312403781eb099204d46d442eb83a22dea0f5c1eb0b02329a146c219051907ae2c681ea858f217c95892ee83d715540f582c703d644042aa80310496312488b8db51aba08e45cf42c798924404018824b099a0aa415fc58707350aa60a485870bd208d46ca41eb898e161c01c855518920f0c26684cb2202375c0a486410bd2314c9138ab30faa352411c8dfd1b6634645e041b980720d7c1ae8d951cda4d1c892927e80cf050c1d78ddb1e36055476e4039807207ac10c85870b1a019c15488a9211206e426584c9056604d41138eac837308640dc8d9d1d9a3ea42628e6d268d07ae2c6806711522b140dcca2101d336d490840398b0e163401c88a92202313c0748aa915ee25541d78143037103a62c3858d189e019c01c82a9115207ac26584c9056604d40748db525d107ae2c3858d189e00e44549089220207ac5e08bdf17a20ebc26d823ba05649bc81e41eb857e00e2033c58700ce163462788a9222e422401c80e90566519c9d381bb1bae07ac6bf856b16d64bba074c22701d226f457b8bdb16b903a61d7902a80cf08ec29f86470c224224880858d01d20acc1688067058e354c6f142c795462ac41638aa681d322a42c691172202) (ReplayFast.packedGroup 6 0x52009c08100f601fc72d857b077d001e8528b728007001c00180a30026237400b887325ce074c36686bb0ffe04844268b7b0b1a21ba00bc00300261ffc0018013000a21dc051807d00f6073c09081870d9a0b5477282f2800723742c3800304360854431400391ba005c2c08013044e01f403d807f0006392c1968e2c8007004c11380a301f201f4040807f0232000c7998f97014e04049c090071f1e1ff404e8dd08007004c00180a31b8201b208cc58d11b901b603d807f0f724c740b58809189e048414240178b0e2372009c003106e005c036801300f6046448583471116064440c411981f201b403e807b0232229c45284d308a24f2c0e88804823301b403e808100f6046447d84510ece073c40e406d899201f4040811d0d9a1b2416a90dd00da005c0098003108223b4093939b068e222a08ec013000601f403d8123023a210497a88ec8247000c07c807d00f620bc97a88a0823b000c03e807b023a06340c481cf1021047641d81bd0ff101b696d84ab08a223a200bc0170006212c07c88b10026244c03e808100f6241c2288767039e20aa00bc06d11a2005c05181230ee21b4403e807b25ea0472091c07d010212b4465411d8992231a036c0a301f2004c03e808100f601b448988b103a61d9c228890680db01f4040800725ce1b2486e9305002f2334009c0f900fa01ec0368013002e131445092f5024e273200bc06d002e046697381d30d9e02b639183568027004c05680f9116201b4261892325ce131436688f50eae049c9918906815b130c0568347111902b6262806d01f20d1c43d888525ce049c366875726462222036c4c501f2000c41784c3108620ec71f87f88027001c00b801311ba028c97386c920ea01b2055c26b015501b6135824711aa186c036860b01574c2c25b93ad0b5501b6979806d0b6e12d4a1d8ce11105028e00188368027001c46b8013002f130c46840138006192446e80810026005c41f84db1582069a00bd30725cd004e46e85b10b0e234a003c0f9113d000e46e80f90996131c46680031106001c26688c700fa020496d876b05aa21c46a68858801304947404003898e001c094862b05c20024266801700064f9405540038012028c0098007010201ec05680030232065c7234119810201ec45e85871b1e09cc72640ad833a028e009800905ea028c056807d010204647448d7b1e8a0c1c184919d1e723ba47998d5f1b75046600b82e10c564f9426684c7000e04a400480ab8b4a117c67040178026002413782e10c56131c0038347068a13d40b9807900fa020400b8c5901aa3a246bd8f4f01da271c6dd81611e5d005e0b9801b01824fc408c4013800e04a4004827105c218ac03c8013162204bc0964013800e04a4004827100261eb4137862b0336047403e80810332527c8cc8f3f1b763ccc08782570a5e093a009c0070252002413882e10c56131c03c93e50b4a33840878b1108bd002617084c7000e01ec03f8331068a048c00480130c8a397a004c007098e04a40049079185e089a004c2e1000e131c0918309068a0cc431582f502520024055807b00fe06740018e2b1c9605d42fa8e571b1a057400b41759b9201ec001807f1c8231640ad84270ab20102091c2e106620d1c3158129010201ec03f8ff31cb24f9443281951ff2048c7ca820f009a0ef40ba8243122d083e03f8f9500f639649108243041e21ca091c07f00f6396402592210486248c091890a81df049464a409d81de0272127c07b00fe2134142886284873d847fa41a78b022352003c4c7048609a4003862725924b9462c826b06562202003c269049e131c121807b00fe09ec00381a711023984195828922c231645e2862b1a7d0a26121807b000601fc20d93f11cba390428184cd192a049440e41a7865a09ac0d393f122c109ee03e807b00fe51043f6826b1c6109a6121807b010201fc72d8255865a35ea127c243049e066e0cd8d7a849f131c121824f04aa1004266947084ab098435f83f5009e06e2127d16104c2060c35f92cc848706741278627012a01e403e808100fe131c121857925ca3cf4144834b0d45093e0ce807d0102131c471858711a62344466930509ae1db43b7879f0fca4bac3d588d711060b84985412389c623ea07cc0f90996048c03e807b106e20344658e1f25e9048e07c81230072123c03e807b102220ec1998efb1109062603e807b25e9048e09180f9099223c4261884900fa020403d890f25b61dc436892f48247132c07cc123031203e44138189024603e448781bd11e2093c0e884cd1091093e091818901f2243c040937d120106f6092930281f323344068255007203e40de8491049d06f6040807d01f2419c982803900f6125c48384cd067e09a441f40f980fa1dac3b887630da206f413d88d505460a6c040845109a603e4881833310fd0a8e01c8081092223a419982a884f70a8c2c2827a855303e4442427b84f63122151c3c904f60a6e47484cd107d09ee01c808101f2125c19984cd10590956040807d25b61dac3ab92571019093e03e808125b6419c47441898246242c19c89230666223447d807d09c61ea440e41238672048c0c484c70ff10626262881100fa01ec09392f50d9a1d5c991881482470ccc12784c704aa048c425883f25fe20b2091c07d00f6074409181890d9a1d5c99182698322))))) (q (q (q (ReplayFast.packedGroup 6 0x2c606b80370d7e02c46948dcf1ebe15e42e7923f017a379206bc5890b0e035c09d8347012504ee00280370b0e00546058067000a161c00a813b06ae3304655871d20ea196c66b413b868e035e2c38037063e00142bd8589164600542c3857b0385032626d8afa80e7161c1938037866603240398339007a035c97780370a9e05b4299857b0b0e00149cf8329099e2e9c83540f386461f3a01bc0d725de05b42188339007a161c2bd800501e601cc95a85530c123c44267806308fe333c0c58037027632da0b6c339007a154443392b481af161c19180d705a20ce4064857b04e2178c01e832d1aae48145b5842b03021d1206bc5b7019215ec9c085870b120ce429f8ac5035609a40008239199e1c6464540c9800a1624079807306720b441a9853f04ea2304149857b02da161c01e8551247e2fb491280d709f6402c2f5926d071216dc1f58e0305b2032456281ab1892122c0cb8ccf191e08e417d41978d52099465c40c98b6e289c064867d0dee0a7402d8277035e065c38c84d5197101ce2c484c706720b4403982931412096c2bd80b1201501ce263826f04f6519c2bd827300e64ad430487c10aa509ee199826884e709bc9cf82230442116c2bd807386720cb41688073098209c68f185a3240901ce058807284df161ca55800525de52242638d7e84d3161c191425b85a2379c460417f8c9a1ec2099c2e100da15ec0998347098e2ff40bf800517fa325464c8c9f1482186c2dc81d311cd05fe6838a5b000a32540e983570e3a41d432d8cde826704cc31e83470cc104ce2c38c9c8223086c0bf40ff8c461c6c38a90e8819b16240888587019a0ce400680050af62fbc09984c5036a17ac12d80fe838b02d40e2425b893a383a099c3390b0e0444099825b099a4efa12dc57b17de383400a8c55199e2d3465583af17e504ce2c38005093904460668339000a17940f186e511fa199207fcc49004231a49d88c54819b003419c862d0c5e189c2c48bef063e02d40668e49038903366678cab18aa2b7c1d78fa51be2094c12b80011cde4002009c4572439003619c800d267e429429780ff1d450036066852f001a004c2a9400da67e429400685890739004e45e8643001b044419c83470b96161c18f80cd0af641a4000933f119200340098cce801b04cc066857b068e41a499f88c90b9618d418f8001205640fc2ad800c84ab280c8f08b52849f15ec1138243898e018a11ec63d0f7a3aac3d1420f844e018a106c22f104612040f240038006496a08dc00302350726001823c837b000c27341a7800644da0cec0030865066e00193e68333000c8904197800645120c8c03f032214fc33b4191842214fc0c88d791c86172411a8227050e29e42f54191a78e1e1ca45947f024a1324630418d800a163a04cc0991875062671380ae830f519c168883d16d905fe2da857682eb16d44e2416b83924f2209bc13703a2073c61041379306074c4e041318c8a1d12097c34f0639047608e82b281470ce405183470639048e287811f8bc6165a051d0890146178c2cb81c90ce9028e1a590890ca6160405183c9023e172c2cb926f024604b623b8744823f14fc08f81238ca6028c1e4853f0736160452c8ca11926504c659411f8ca6028c2c083c90c4e422424784cd026e29640f68745079223bc098817b10ba50fc6be8c0902fe250a08ec645007104661928ae48203125c07cc03926a103163228e00814b123c01c40a39972028c0528069014f163465b40a58b12161c63c40a381460294053857b18ea1854562910f0f761c4c19990e91725029e0518589014b32c419f82308147028c6258589068e02d431a8583044e0c7c1068063014a132c05040a5979634d40528afe81470d1c2bc80b4813b32845d0899d1016324a040c2390e36086412d407f824a387203ec4f109e60b3203dc07b024a269a03dc7f305e501e63178baa804b00147224023864e04d40f680670189005e13583590ae5004e012902a800f137c2de86a88007001c1a3800300261ef4011400780261ef4001906f000e004c3de80171135001e003800300261ef4887832111a9008e8b986390c2e241a009c0230ed21c2403e80810026084417685ff098a12ac466401380f2000c37d807b00fe005400988d280f3008c26280070046000c3b488cb119a07fc26488d080db02c41c44023918e020403e876925b61b2c03d88cd25ea131c41b40138fe221c2003c8d7000e000c83b92ea800f000c0038023002624c48b987bd0d962494002891d25ce00f44224023800641dc009802311aa15ec4694023810201fc2ce88e28027000c0038353068e02d2003c89f0006030c00180130046000c00391730026227c19f89288027001c0098002802f000c30980168047001c4478619002f18e400140138af6443c46a4007913e001c00180c311a5001e199800700260ce400b80b100060054011923f244a15ec8054023816201b40118d7a80db12c42cd402385a20a4c00180150c6a01e419781790c66221a00bc0030c6a047a009c7bd0006005410887690e1201f404094cb111651142554007800e14bc0018635023e01f403d807f0046004c852801702ae12dc71840178026000c31a811f0046168c2bd8d13065a01f403d8e35145638ea009c0030c6a047c011825524d9001e19c80030c6a047c0038013216e) (ReplayFast.packedGroup 6 0x4ee665948b19a904ce1a28192820f0d1c03180b500be089c26485f681ef10ac92e40e981ea20f2067c235214d026e98b8aae804303a42c0802118a1015626b8106804303a42c38c4f158a015401082d70b410156099839101d2161c02a809b01134e7c2b5405580aa02245f54055958a015404d855517d603a401c82d111824e041144055958a015462480e90b0e313c04d80f70432033c265898f0a9225a462340cf819e0d4c4c781ed14523d52067c4c7091613d47e1405581d2161c627821900aa033c081c4cd092d033e074805506a6263c0f68a290c8a3d4202ac0e90996123c09a8055019d022656283530aaa040c17a82391c920222081cb9101d2161c11a861b013603dc08184cb098e313462581b900962f1415d942f18cd040e0818a2e820f113c423410381d2161c627823506a6040c0dc804b009e041c62384c9131e07b424584f5145206c2083c0e90b0e313c0108e330e3e263c27582bb1789040e01084c5188e38cc3ef82e10155005e1708016813703a42c38c4f00422b1418d85a08007086430d809b04720b6c001882324c2083409585af0b7e16f40ad81070339000e16d861b0a4a4d9c87687df0fc21f9c10e82130e121ecc38b87950e4a15749cd810320220d5c1b7815b090606b400141338b0e03a207bcd3301d1032e3228fa2812b025404b82e113264c2c6d78173019503a662a80e9043e03dc0098c4e81ef3154074863d0f7a14fc01082d70f4503a607b8c5501d2315407b8133027618f43df80210f6204f418d8247031904f618d8a2f189a315431e87c705c209ac1ac8bea8277315407b80c3189d04ce62a80f7027604cc31e87bb20ea2cdc1c88c4d048e131c6288c67189504ee6278191131d04ce31e87bd0b2a313a07bcc5501ee18f43e38725026600340028093158a28bc626833318e62faa099c00d0126001462a80f700262cec59e89f906662cac45d8c4881ef315429f800d0f3606aa074cc4f0193032405040e38c8a053442e40cf8c8a3a92057d3b3007101a609385411881017e01580690032017c19c800d015e033c64a8bfd14ae33e406bc1d30c2a4bda067c00d067202bc31a801900d20d1c18f91e1142e29ec15b89ec815f00641a384dc80d315ec2c18069003218f43de87870eaa02bc06b838d019e118a06bc05f0c7a1f1c3928019067232545fe90f11481033e2fd81150a8d02be31e87c70e4a02bc19c805f003232545fe90f114ad02be96e812714920066263834706920ce402f80a10032003403c85cb0cca13440308c850c721f143bf8cbb0a0a10c49c182bb0a12301202fc4cb00bd01ee26e807a80bf018c14c8347098601e400c8d412716172c33284ef00ca017c05f877280f7285c8bf8bc080f301ec05780d700f218bc06780e31a062e92071c62f00f2033c6818e872481033e03c80230173084401f40798046001403c407b8c4e18bc00c80d701722f7403d8219155d02e601184cb0c4e18bc00c84c30c5a333c06b80b924ce437c067937b0e0e2484071407b8c4e18bc00c80cf00f62f1a06bc0050045033e01180050046130c313862f0c5a033c66790df177233f404d8aee819f325c011862f0193132c26e402380460ce406786110c761ef4384862f014203245d994cb042233743b48c95016a180c03185cb0b4e0fac83384c719cd033e011862f0142033c30891e10c761ef438480c91962131c0319313142d033e3178339016a0034227862f067202d4308863b0f7a1d543b484651976113c308945f024e18bc30185cb0b4e0fac255906717823cc443640c9804618bc19c800d016902be30180ae817314942958d5a815f197c979400d80260032011c0790026003409483390c4e008a03cc0790c4e332203cc079015e189c56f40af8c4e18b4667809b015e113464e40af8c4e32aa04dc1e50c9e081203cc62700f1023e862850680e70d4c18f8073098e00142668b03161a2bec24a80f709a608ea039caaf000a2c344f980731632023c57781c715f5023e00980cc80e703243714013806e15ec2c380d70162002c1a38e490389002e06b854f0442088c00980731ff60b84005830b000a035c058801300e60b842a78ffb04460884047857b0b12002c01e8587006e154404d926f015e107c26287450bb204ca04dc0d70446088422d85870aa216242bd8005098a130424a901b02f23b346e1805501d20e12047c08f015e166a039c0d7016200dc2bd8551044200f445185870af60712009c57b01ae1544110803d114602c42c38037038a01cc06080bd017e02e401e803701ae15442a782230b1215ec17083c500260a2c04d80f1131a0cc4a50940b20e200bc456813c802701cc060857b0b1202e41e280b122c20014169803d0b0e127426780d70a9e088c110857b0aa2228c01b800504ea2e9c0099273115a07b46f540738af6035c2a88221007a228c0588587006e01cc1a281c480e7035c01e923f022e00dc1a880d7007a48fc08b8073016216242bd8037000a3fec06a84f50b36033c14385e9294210bc01783c2819f035c05880051ff6088427a859b05ea00dc01e81ef0af615444518587019e0ee42678ba70026370c09d847f02120c9c6d5413b800a16242c3849c819f17ac039c57b01ae154401e80b10b0e00dc2c480050bca178c0678b6b18e207bc26791f5085601cc24e807703b5)) (q (ReplayFast.packedGroup 6 0x3c01a81b700c902766d68da280cb05241f48020806b00d4289811e806b124c01a8a590afa003c249803514b213f40674035891e124c0108587073604c2007c00f05a6003c3138d41202e0aac1a580d4801f0a5c01a908900720a3c17e809d025e01943b984ed001d019617e80350072422404e80bf01da0194290409d81e2143c2cb8421132a0c7201ac4c90996143428d85190b2e3fdc2c08493004204d4261862717f62acc09892cf217e02f40a9864501c600d46f19112801f07842cb400b813a18d4066805f0126002c009800f0a5a017c31e87c30f2e1ef438480e723c204345c68aed12fe2a4a073c05f18fa3fa40738a1913020952073c5b3022a2772007c09d0af6027431a800b0026033402f8093001e154c108805f25e218dc3de87090236532c0738aac8237017c97886370f861e5c08d8255022a04368f0810c8237017c97886370f7a1c246a682f317ce046c7f481270b662862007c00f013904565038a01126a27da086c7bd0e12043408a811b976e17b458f41158f861e5c3de870900be08e445a8d6b1a9a19bc4f8400b813a033400a8bd7013a15ec00a80cd00be002c83c8ddf0c6a0014010849506462882066c09d0c6a008408a857b019a005483c8ddf0aa241e4262811906461d1208cc5e3077a4c22066c09d016a045431a80cd0126005426292d302320cdc0bd4119813a001408a8635019a024c00a84c50aa2153c92393db093a0a4208ac0130139039e2f68a8a81732c745068c7317450276064808f811e2e9426688b8811f023c02f809d0f761c4c3de870901ce045413a811901722ecc61c8bfc823302743e387250f761c4c83a87bd0e1225e440f89870f56532c67b8355053a094408d411580be039c3098649013a1ef438487c70e4a04544bc896b130e532c1aa827f22f9045602f809d0f8e1c943dd87130f7a1c2405c8bfd176640441ab815b273502e602f809d0f7a1c2405c40e780be2f7c4eb8c3f19fd02e63b08ba4813b45cc4fe408f94ee027411880b901ce18d419184cd22e61eec83a863500420e6c24f9021011e148a073c4cb013902e619c8cca813b08c443a408f85a21e94040c4c7007700ec2c3809d011e308c047809d1572023c04e89830232008403780b9170e00ec04085811849027601d80390172039c247809c82071d1401040e7822a00ec01c8119092d02e6199808f0232008401d8ab9130604540bc8bfc815b09ac71e8e27057214e2051c09504c1023e0518143011e046408140a3828602b44ce80a31a5a342c57e8219022a0412051c14301720454051899d01ce2ec47348bbc8173028c329814309ea267401d80b9022a16340c8802100de060466d8e088287132c04741198b1a00ea051c03b1972028c05c40e781ce267401d8e8121ee049438f87090b0e046467340e7921232544e0880b0ec204943838709025641d438f943b0f560d541ab82a5035e106407381bc817332c4056c5870077023c01d8cb9196e00662668018807732dc05c8b69196e00ec05c82750b2202b40478129000a308c4e1859315fd02e601d94e70b6205ca01dc08f017232dc31e87bd0ca61924753803b0f450456266808e817332dc31e80ad011e132c05c81f3184102e60098cb5030632dc309826b1c2d02b665b80c3067202b4753808e815b32dc0b68a76814f0e34010408f933a2914047863d0f7a1c24090811505e5023e04780a70041023e04784c9031a276c0568143017230a467581cf00fe1ae452e40b9831a276c047823f0172520a0c6c0ad011e29c411f863b0f7a1d540c9820b14aa4ea42ff818d08cd064e264808e831b0e340028a6a815b02b40c68a610286023c1e48581181e29b41d7902b13d201bc062418d811e132409a8121015a1ad42c38135024202b41e48ae515fe04de1c6839b1dad02b60478143091e02b409b81cf17fa2ae40bcc1810b0e308a09bc08f091e27a452a8181031902b60a1808f091e04d410586451d26338c9078d9f07924d74929885c811f29144ce8143026e023c0bc8587024202b46968afd04321c2c17940ad811e050c09b8179015a064c0108ad5024208649c882ea8327163404740ad8242161c57f80ad16f6163401040ad8d7a02b20c8c58703b22bca047c08f02f3050c600408f995e32dc0478143020e05e20c5c72521e1023e047800d02f332e48b987c50efe29140e993111941023e0478cb50a7e18f43de85ed02e5023e0a181070ce218f43de87a3197205e42d88a6f03a6477404741798c7a1f143bf8a6b03a64c44686416580fe1dea0a1c33302ca050c65b416580c608446818ba0828700e40b2848f02f200840a18bbd14c2336416d858718da0e34686414382ca05e40a185870402270a0a1c14302f20084405858717962a940c0c2190449050e01c8165091e05e40108a55176226b44ed8143273a1c3c0c98ae482cb05e4010818b02ca06440c041938d7a294a0c8ccb9014606442c389c2832332e405181910b0e2f2a0c8ccb90146179c0c6c58714d5062e0bc8021177a342c53089b9273a0744090870f0d7a2dec5794165831605944ce8121148905964ce817900420634509814327361c3c35e816500de27a20c6c4db0c3a0744990418b82f200840c0ca6917922704090939d02861c3c35e826302c905e601c8491013905ce5a1816d802632c209ece771491) (q (ReplayFast.packedGroup 6 0x60ea4c80628303086405a417f83a602fa003c007182d05ee0038cc88137001c04d4073800e01ca012c0070049009e003802682f3001c4d34043800e010a033c00700cd05ce003895081b7001c06d416f800e333a0b6c0071535056e003816e82af001c86f414f800e350a0a6c00704ed05260038d268287001c4da413d800e26da09dc007074904ce00392fa825f001c60e4123800e237a08fc0071939046e0038baa8233001c5a6410d800e32aa083c007181503de0038cc081af001c46c40c9800e27ca061c007149d02e60038a04816b001c58c40b3800e2cca058c007170102ae0038c448143001c66b4099800e34aa049c0071aa9023e0038be88113001c684407b800e28b2034c0071511018e0038ade80bf001c5b0403f800e299200cc00715dd00560038e448023001c669400b88aa00ea003c0070032002c31a8ea7000d002e0348007800e002c0588014800f001c1a38010800f017c0088339117200fc0038b89142e2f6406b8bd080bf0044264805e802300540058089000e00440318a8123c233fa008c0110c7a1f1c0038015001609ac1708063150230ec1ac84c91a95018e00a801100160b84135863d0f8e1c943dd9075000e00fc73a87191cf616dc6d282a105760d5460d80ab0131004600388b9178201ec5ef801117661eec83a865b09922f42008c03f000e443c5ec400b841e023c008809300c641e431a8015001a00fc0058531058202cc00283c91bbe49dc24a82170bd20192049c4c500c641e400a803f0b12377c010852f0c6a00440ab919b00a60464705401186660042047c00500c6084400a803f001a40943de870905e624dc01f801520f216246ef84c50b12008400690790a5e055c08684f523360e6408c86f6808f02e45c1403f807e15ec0038583011d00fe17080470af600540498227007d024e31885350c1e390c25c8c7b089618f412780a0808f024c00a85350c62183c2658e4300c64f940238e12812700542bd863d0a6a18c4307844b0126017c0508e43097e4c2a050c7bd0ed2001c01d8a3b029e1292049c5350c62183c225863d0f7a1da40038a230076390c1e983eb14761292015c32306c9005600a80110125005619980b5002a024c009802b25ba049c60f402b8126004c05a80150c7a00ac05082a704da131482d88b30f8a1dfc13c803b19ca2d7c52140b5805600f4049401581260054108924081430014049c0930142083a049c02b0126028400380b50186351c68f84db0395030e00380b522e6130c69b40b5816a45cc3de87090142132401f821124820bcc74e81271fd902d60038cbb018602d419991730f8a1dfc00380c909b6339460240c9800e329205ac0b5273e001c04780c90b6e4bbc21f84450669032605080630422001c8b987bd0e123ed4a658bc08187028474e8ff0814300ac034c63d012601a40404093800e332a034c00716be3292005c0690056002a034c0a1001a002e06480c300d2028431a8093001627d431e83330f8e062c56140c98b120282061c0a10ca618d475389e30c2602840348015042218f43de87c50e121da43bf91e129060bb456885ff098a278401d40b38b120082034c0690143001c56c4069800a2b5a008c5890015001e003801100d213240618c0d17fe2d646014069800e0ce40344011800e0d4c00880698a7e1334083401180d2001c264853f002232b466180a105c2185c31c87bd0ed21e1c3df87c7016600ec263806314a208441ac826b027502ce00881ff165e05fa034c0071cf61324262803b245a4eda003c0c9000e132c05980070c7a1ef43c380f70422522c0348c9a8167001c07b84cb016501a6008853f05c201a2059c63d0f7a1e1c108948b04820044384853f1c660bb452682d900d34c2c2618132800f18f43de80c30eaa1c2402f811b000e3034601806903e6287a003c0f7042218f43de87870236017ca4587550e12004400388e519aa01a41768a510be6025461e8bc4800f047c30980f7042218f43de87870236522c00887c70e4a1f143bf87550e1201a41768f09149a20d452382df05ba0e3c1c582470166292c884871906ae001c14f81cd034d047e31e84c700762d7c3ed84d71945046e061863d0f7a1e1c07b8211291600445fe8c950c7a1ef438487c700be327c64d82ed05b209ac1ac922d0102290207bc0630996090c0089017007603dc2d8801100c618f402f853f014609f42f88cd480232a740084115898a00ea008c01118662d1408a853f1aea4f641404115802202846198ff1068e25b45b893d9166900462658011098a00ec326863d0f7a1c2429f806304221e8c1798281024204f2008c63d0f7a16540318211048214fc0088c651fd1043601d949516c503de02f823c81cf06ec3908be481c73e0c82e40dd892600e2067c4511316195c3ef81690ed21bcc6ab40bf817e345c64340bf85064da436686cf05aa1c8c17981bf06b5021e17084c72616025401d8169178a441c38f871d0ed241d4a3a84a6806b11d41d04029a04640742518f40801f003c286800f0926123c15f800f0b2e048c24980210c8a05343a2400f8b0e163406e858d001e422401c8627063a0d3c1a685811a82296403285e9088e0354014913f010d003e92a80350b2e143c00740358bc6003e01a800f017e08d40b180f70b2d03360f49112817f15f42c58a58806b) (ReplayFast.packedGroup 6 0x5bc0948347001a05ec292805a8027010c01a83470672004c008804700ba161c0b781191c9e046a02eccc5168e393c5d24047820e161c6024043806a0d1c19c80130022011c0218c0701fe2e0a023cb4901fe2c72021c0350022004c1a383390432003c2ca82c10dda1c7c12c8047047232f48788a4a806b00d419c8ab4806b0d1c008803500861624039404380260d1c01a83390292010a02dc11902ea046a021c16d063e089c6b8809a806b00d41a380130b0e2a7c56c852502ea2a4201ac01115b5008e010822703da04e406f8d7c802b04d40f6840d27a23a62009c013001e17da009c0130c4e000a009c00f0046133c3788035002600441a580030dba16340108a5907360054378803506961b741a480d5002600442f180f10cca0a4c14b84af065208d42ee40238672003c1a384c5000616340da80210022296400980430045015623891c90a79010e0a29350806f3db43228f7e806b004c9d3402780260a82012c135019a3b1200ac0150bd5008e0988064802b04c47074011867215ec0088581000500462c191bd0b0205b411380112792174400a8071004218b40318de30aca15c4188880f06ee00d418a8026802b00842c0813900c615c46f140118b0605ac9e480230af6005403e84f10dba16040088347064100460a4800f0022192c26380a8802b00ec9e4857b004216040bd80251d16004400a804325f21e343ad94b1007619340078037023d010e01d864d001e056c01bc4cd067202a2012c0230af6160401d864d057605ac36e82cd029203a2011c5810245003e007800502f6008c0088527098600ec32684cb01860434264811f00ba0d1c08d40238046130c2bc4023899201e463d84c3001e055c01d864d000a05ec0a4810d068e046408d821b0692189416d8061225605ba001c019004a008c00180110c96004c0bd85b1099a02a2001c02501b217dc0018d7902de00dc7fd834505c20cc4036816902f614940218bc504c20b4c36e8211048a16ac1f583f7007605342548ec10ed5010e01184c5004a008c2fb80d9006e3fec04a896905c201b41a18345003248c201bc025004617dc00c8d61006e133491f8968806f009401185f70032389c06c811704c238f430585ad098a004c7414003804a00640018ffb05c2041c07b80a1021a136c52f80870185000e06c8d790c9e05bc00c831f0e6e000402d801302f6041c05080630006046a011c0d9004a006402a9017004635e430f816f02f617dc01b864f020e035c050811f00c6036c00180a3023500de02a80230c3e05ec0128019006e19240c080aa806f006406c8055051e0aec0744023804600443258013002a006406c8055051e0a5404582cb0576009401b80431c7a0624306832b0b361302021c4c700f500de0118011002605ec293864b002a006406c8055051e0a5404582cb0576009401b8e3d00f6009401180d900260054008864b02f6149c01b833100aa426a01bc15705b20b84079808f0086051a011c0d900aa0a3c14a9017004a00dc00c834b068e008c18f86dd0de2133c07e81a502b2009a02ac0d9004a00dc00c805506960d1c01185f70022004c00a864b0152006407e84c702b233cc115831f009e009a02ac0d9004a025c0098019042202ac6bc816f02f64e9c292810701ee028408f861b01b6131c01d805509ae0b6404380ac81b7041c0338e85018502ae32485f9029e02ac4c884c701b5025e00c8025002604cc00a80a9098e025c19580ec812f006401280130266005405480d9006e0cc407a8097198d03f617482ce81eb004c173822a81e700ec0a6813b0086211a076c03b00260054099802501b20cc40b4814d02761f3203dc2e10662194484081690da201ec09e818e81d3420408340d984d6004c0bd8183002102a603391e9020d009600284c302f600ec054826b004902a605480d9000a0a3c0d48e6d0fd50366054800502f61324068834b14ea097c13580d90886056c3b2801081b300440bd85eb0b6e48143ce858302b502a62618005015203440e080d91aae00ec012817a81b3130c265800522c20fec11a86aa815302a426582f9098600ec002817b00320244012c64d004902a6002834b01524e9c36e40a99a82132403c4037837600dc00c87c8804b009410c80628123130c26580051bca39b43554025804a15da01bc0d901fa06ec00c93a5006e171c0f78ac9015100de07482b1022e0a3c0488013006d03a69d280d901fa06ec00c81f127e202a607680e705262f14108825f0022004c2f580a902f5036607e81bb003203d40f84037832a4aaa00cc03701b200ac1cd815b0032132c01082d101d217ac07988c10b1e39b42b48db102861a92079c2d10bd616dc06c803702f6097c3ce8d63002103a600c939f0882111c0f582d10032132c2238c7108820c8c41e9466803300ac06c8021006e05ec0bc849f01d2050c09a8da900de04dc00c40e98056036424f8179004200dc6eb815b1bfa01bc031402b866603641688037005617ac2c7856900420c8c096891480570b4407480f5005503a616880f281b30364008939f006e15aa06cc0d903164bbc222843f05a2519c0c380e903460a4a0c5c0d925de10fc2228323273e07aa06cc2d101b24cac1b240d983760d7c16885910b0616dc01b817b273e062c2ea826712c6068c14992b504be03620c5c33916d5)))) (q (q (ReplayFast.packedGroup 6 0x4d4029802500ba1134019800d009a011423287530eba41d43af871106661cdc0008c6b12424e4c4bd897d12ee262c26d855b046501160018025089a01340148135006600e406e8d9f00c63b1c059808312920ccc022897a80bb000c012804d005204d4019803900ba26c402f80dd0106367c763806380ea19ac76280871d95017e0018029015d01760018029009a04d40294025800601340148135004a01744d58ae300a71634029405d804a01340148ef513550096001858d00060094014804d026a00e424b80ab1b3e01bc02c858713790096001858d000600342c38025009a00a402e8029019a0e5ca0040258006161c0268029026a0334a3382d1274a01cc6cf81bb05f242a46bf80e71d964c6c043802480b700d457b40559f460e1c6e58055010e19ac7d34059814e07e202acfa51f46023c6e5405380de367a028c3c10205013e5ba8955000e0af2026c003003e00a401c84cb092d012e6cf808b1d8d00a6001802908ee00e2014c003022a160401c8645099a1244052800d16ea00a40819095078a0f0c068802f126603ca014c003014a00e424884cd1ba6000c01c86450bd20d92009c013005101261e181028087075401ec12500fe0162015c10f22e1001e003923713a1001e2718006803b0afc001401399de023c06f400789ae26ea002c0030b1a000c2c3800300260014323860508fe18ac0aa8629000e00e426684c903da2c8c5f7813f00ca25542f482271b2900160018013000e00e426684c903da04545be800508fe00ac5b387d7214e058c06080d1013e386c03b927f0039001600184cd00262df400384c9243e23dc2398e970b020f0c01e80650bd2178c002402b8026001c015401d8006089c01c81ed00820072015c003044e11fc2668039099207b408a864d00ca00ac6e08e1b00ee49fc0208e1501ae251a019c5810005004e001847d08e2004c00384cd00f23a4426481150b0200f48b5800311de00e40f6927f008200ca01ec4c9061e2b2c8fd92508067000c01c81ed24fe25540068b75277e36542f486e503c624cc1bd801d8752010c4a2401380063a4447780070072133426481ed0c8e18a4315807502a208b4591804c800f0074001803f08e6004c0198003007e1334264858100ca001c62985e912aa2b1c6ca4013800600fc23984570c1200e426684c903da04541088013009600f403280070056028c2f18e1b001a16042d383a9128e25244a786e9129500f60018473006716041894013899a00fc302938d0026195200ec4711d22007411580030092191c315862911de3eec238801d1d2200cc1b984cd007a00e426481ed1c4241a4026c1dd0bd2076a024c0031d22190403c8581009100fe23f84cd003a00fc01a830d0bd215ba01fc003003e11fc266803f0c52019411b83c2807f007c032803f213e0b1201fc47f003a13343058bce803f1634001401d80061634001801f003a11fc01f8581078500760268053052e17a400185810039010e0718fc309463cd200ec0530036007426484cd0732010c024c0030072191c18e82e1099a27ac02a4043800600e4314862b0c82445c076403f80a2013c02480650bd20a5a01ec003073e23bc0a8862b01960c1432340358b0e000a015c47129120192003c0030c0a132401c81ed01f2191c239830924fd0016001803903da316a001c003000e041c0158005001a028408c80c7000e043407b806701862c5c3c187252316018a015c003023205ec04a8034800f003400340199bee4084047902a800f001c0158019012e05ea00cc57b000e045401e800d003200145ba809b0b12018c0bc806f1c1100f600c800516f1006600c80070056052200cc333000e00ac0b6816f02f614942a2878f0e22532c08d401381b6002c84b4007818e04d4003803d028612646b69401023d001e0038019001a00f400280ab02da53140504007820e031c006803d0006047c0218007002600fc02d94c302fe0854064405b8c9217e402d80b5160201a201fc00d007a0224324803e8027003405881730026516402f403f81ea00fc05b80688087000c002816d028600f402194c280b7192404c4007801a024c324803d000e500201ec003029200f40018149000a046408f814300b60ccc0868d67023503d6093817e81e702a4078c029010e33ba076c15103da076a074c0a919de022c06fd02d1e86128c81340ad81663b12044c0ad0111036e01682e72176080c858893281b3086412e40d78eb20a042bb40d58e4a0eb2065d1c916f9031e0068ea7018e05ec040864d0221031e0018118815302a481840bf81a2030406387d281732a0c4d040b39b3e023c76340ad824e01a2055c4cb015602b403984cb015600140a180390912089c9e881430736032c05381e6815b03740a140ab899602940bc8121014a030a054d03b09463d1a051c41b10d1026e097809309a6026204bc11901420256324811080430eac010408f879a0082045c3cf0041021e1e8802080d701ac010406f80de0082041c3af004100ee25b803a80fb05dc01d407b898600ea03cc5511aa501ce08e801880e33fec4c9406d8c4643a2030c083012900f6006803c80bb04d46b4405b81ee030c0838067017e010e3248035801a0282009c0b903a602ca008cca7152a082457b400d801a16343138013001e0d1c2668100801b000c009800f0022) (q (ReplayFast.packedGroup 6 0x34c4081846f0605001e00c849701a60f140324003800202dc124946b00020924003866d0032125c001853f016e3c5c004802f02260b941e1930b099a008a004cf1702a646940688115078a040c43e80e8800f000405b801b05c234c2001c035003e000c00c849708c2001c4de89d71392020c26d80091bf240b484a80751b6a40d481180bb00bd002600c8011092d001e001800f1a46022466181d50032125c570806f004200240034021803201a46df400f8032125c00780b100ce02a403784db002237e2007c019092e003c008cb750229003e00c84970006001c00480770229002607b8114800f001c7b981d5160e01bc6fc4007818e37e41e2806f205a020c57b40038032329c6a2809b1ab2274c73481d509b633e405a8b0f00de36fc0348df88003489c019800f0032004405a8003000e002403380af0002434c02889548003026404b862128121d4c39b90750ebe0004119855b131601e2004c00f0022000c0038019016a00244aa81d50a0e1dec3aa802115465024550402192aa0754283877920ea1eac0314009801e00440038019016a002401082b7009e26c2010c019016a2e72004c00f0022000c0038009194e0adc4ba81650dc1002600780110006001c004822f004100260078011000e00dc4b94007803202d464a802900aa001c4bb80ef020a086401a804a800f202c4cf4003801e006400880b5000e002464a80030052015427180808007006405a8c9500520154001804912ed015665382b7177d000e00c80b501de325408282190006012a004c019002202d400480630043006400880b50042019c057805500f3003404940559016014615b809e804300440108049009f006400880b5000638fc857871b192d012600682b713b10086010800d12f9008600c80b5009200dc0104049801a2eea01bc1d52812152401e875d04ae0352010cbaf1c7e25d2004c4db194e002415b8b9e8013019c4aa8aa300122b8a008c007001e003401a802115c2192401b8049072e013c26684870f463e8c3ef87a10cb60042027c0351bae001a024c03502fa006413a84cd0736121c6f7804903420694a3d881b1ccd01267838def1d8a05744aa40378042003c003803502fa006411382351cda09d426681f7090e37bc783803724fa399c40d815d268e3b1201bc00d00920142010c0350032008411a81f7006e013c028c10327ea17aa027c00d001e01266299489014900de00c803503ee17a40244021800e00d46eb800f000e00d40108de30bd2017c00c80b90bca039c0008103006e032c1e18081003249bc98e837d00aa094c677832f213500de937931d07820dfc04085a71c721b740b880f08043093412580d318a600c47488050800f001c00680c8800f00cc00c8021001e028c05a8035000e3a5c11b847b0f96092c1e18103006e015400080db01ea094c0464007806a00340198021003202d400780a3287e255403c800118d6013c11a83c3022a11dc91f800716ea02b401b81851cd5013e01080790002003c051943f001a013c08a407980661cda010c01f001e0082025cbd11ace3452010c4970031003e019801900f2132c0078b0507e2059c11c80cc801f006403c84cb026a003c06480f31d26030c06f83c51d8e39e402580ad1b3e50fc02f80e1137e144c4338ecf16ae12146538975025600840e440198066007c043805f1b6a0064002801c810f021c07c80752055021e81080871bed03e60458df681ef134c2718cc2805742f42a6802a808f017c04a8fbe804b00940234023804a008a048c025012103d601288e08007162c00140c5818a000a079c025250d03b6758800281d739f400140e7804a3332071cb3f0005037e0128e2681bb009467140db804a254a06bc0251519032e01281e2819300946b040c7804a4fc2061c493000503063208002817318fc00140b78c56000a05ac491000502ce0128c368163009455e40af804a2ff2055c025180d02a60128c2a814b00941a840a3804a07b2050c025130d027e01289888137009461a4099804a2e2a04bc02512dd02563228002812700945c74089804a30ea03cc48f000501de69184d71a2901ce00185870102295a036c01514ad01a60128e2480cf00945ff405f8006163402f4063801a2b8202fd0390006161c033901f00c6017c05c406780060afc031c03300c6019623b810280c7000c247805f24de296471b903a80bf0094001805f1ede40e4031848f099a07b2031c05f1ede007c28d849680bf007c6fa8161127640e476580eb0212040c8d290951e2e464c05480d1022a51c485340378006191401b8a0f011e3daa02ec2f30e1a1bbc12e8053803e01ba026c025063900560018015009a161c0128bfd0bde26ba026c01515a200940018bfd0bde160419287070e2601b44d84015973a2b440018015192a161c64b8025000616340298bfd039e048402640538006161c10089ae809b08640268200802f000c170858726161aac1a28e6d1ce50056001802519222ff428081d3003e04d40f684971d3200342c38965002a18743d384db0b62273c00b89b2809b01bc87182f2808b03e400140398366000a012c00300721914012402992aa2a9c4058af4804b000c0148039004a02ac9d94025800616340018333008a00940268029026a00cc01c8d9f00c63b1c059808303ad0116001804d0052) (ReplayFast.packedGroup 5 0x525c4cf89a500124c2a00dc013024e049449e40198026049c00e8a0d001a00745d68001001e086400e84cb17460214a4b8e87175202040678b9e8027003c00f8058801f25540068ae1003e000430d80a728b61d4c83a86588017000411c943b0df21f842fe859e801305a403e8cf109ae1dbc3f2865c800f073c01e400580220012000c003003e006c00580110aaa16dc00080350082089c6ea80071f720b840044007802215542db855b0106022c0478f91008e3ecc9c08f0f22ee3e8469e89668003006c00580010b6e00d4113801100de37542aa82e10012008414640018b6e002c00d80110aaa0b8400480070002156c0098de0801300240fe837d0bd6032c1e0400780d6006c01a8009002200742de85bf0c36004c00780190ab6023c77e8fdf02ba001c75c4019844e3ee47f2801901ae3b840af912906ae066c3634007800e00aa00dc5b70016008c00f8da504ea004400e85b90aaa009c0418029004201bc00d80d304923f940fd826b1ff9006e2db85550b7e16f40058023004e007c04180110052008402b806f00d609d400d85eb05a601c200dc0110ca617a400d81990282139400c90570a1e3aba014c3c50e7602fa013c5b70016008c00f80110ca6009c01a805b00ce01bc1a183450122001468a804319b9009e2db800b25e616dc005802704d616aa013c6090046007c00885a5004e0e1c053803f1921009e0088029000a007c6d28ae300de07d401386ed05760362014c125033e2b4a011c01f006a0044170930b04d6008c0b480050b5626ac1f5803b137a029c91a402385c24c2c13581690b56266c01d402181063802005c0110b7216dc009800b001e2b74002801f001200444d28035004202cc05780a71a0a361a010c06f006a008c26580208047155409a89b3013a49fc1be80dd078100860108d4719f639a468f40218c92168413e8ca91cd2326a00ec2f5000500060628000803703b4000401981d60002009c3070001004604a8000801f0c24000400b86020002004c0b70005001e01a8001018211d491483790c1e0b840224003809a000600680190006030c00380010a32040a000c0030002006406180e30039001e00080030032030c01980b705c20b12001c033003e000c00c8477092d000e00c80030cd6125c0038f171d5e0454009841b00123aa40a940098032000c33580071d5e3c5c24b8115002602f40ef4007800e000405b82e10631001e00480010006006433584970c12115c22c800b0cda2dd4124814b000e0ad2004c0010032125c05b802d05c634c42369114800f3c5c0a9801301a203ea001c0010032125c05b8007000600b401882e30786))) (q (ReplayFast.packedGroup 4 0x640198b0e800f000401980aa8003002400080248007004476b4001800a001c0078009001a00d400980030016000464b8d4b006e348a000c0050c36000400b8c9503aa0ab4039401780fe1dec65d82070101002e0028003002600d40068007001229cc0368a811cd2298a001c005006a000c003800b0012132c9e8800500da01ec00b89df1d3a29f2009c0350025001e002801b001a00d40be8015001e002400389d6803700140be8015024e3ffc000861b20fd001e0298006801f00240078063006a02c44aa801b13da073c03f9338803700d4058808100fe1dec2658207160d0066037800680170014004800b00c6003401a8b7713ae325c04480e5024a0b0402e400b8012002c01a8ad8801700d4005401380122682005c0130012002c000861b0216196416087df0fc225ac3848795024a0bbc17985fd2681004e00580010c36002401a80d701420494609400f800a002401c400b8012001401a8c968013001429f8009001e1924009800b18ca1682005c0050012002c00a8a408017001400480af001e0004009800b003216c45ce8c9b00c22f1415d810a8033004c10c8084802700140048ad0801f0024002800d193d0026009800d024a26a40098125001e14fc004828127aa1e245734009803600640098125001e086426582e10002) (q (ReplayFast.packedGroup 2 0x4002800d0002268c0018081024a002400180070002016403f8ae10ef6132c1038b088013000c003800113a62c3c037803d03aa132c6a24005800a3262001c00500120e6c09a800b002a029c0028015024e000a005c0010066292a004c001001200cc53d40098002002401989d28013001403680070002) (ReplayFast.packedGroup 0 0xf80350066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36069 : (runProg 6 (evenMask 217) (s36069,get4 s36069 0) p36069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h44 h64 h68 h76 h84 h90 h93 h95 h102 h107 h110 h116 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s36069 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3990 u76 76),(R Z7690 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4932,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1922 u102 102),(R (R Z5600 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z6865 u44 44) u68 68),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4326 u38 38) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1092,Z5046,Z1092,Z1092⟩,⟨Z2202,Z5689,Z2202,Z2202⟩,⟨Z3339,Z7050,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z395 1),(R Z4615 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u95 Z1368 95),(R Z5168 u84 84),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2454,Z5779,Z2454,Z2454⟩,⟨Z3546,Z7241,Z3546,Z3546⟩⟩,⟨⟨Z654,(R (R Z4829 u76 76) u107 107),Z654,Z654⟩,⟨(R u65 Z1703 65),Z5312,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6659 u44 44),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3763,Z7471,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4026 u76 76),(R (R Z7744 u28 28) u44 44),(R u65 Z25 65)⟩,⟨Z897,(R Z4982 u107 107),Z897,Z897⟩,⟨(R u71 Z2013 71),Z5625,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),Z6895,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4431,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1141 7),(R Z5092 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,(R (R (R Z5717 u38 38) u102 102) u107 107),Z2295,Z2295⟩,⟨Z3385,Z7083,Z3385,Z3385⟩⟩,⟨⟨(R u26 Z452 26),Z4670,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5213 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2505 u128 128),(R Z5805 u107 107),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3616,Z7284,Z3616,Z3616⟩⟩,⟨⟨(R u110 Z691 110),(R (R (R Z4853 u38 38) u76 76) u102 102),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1762,(R (R Z5456 u38 38) u102 102),Z1762,Z1762⟩,⟨Z2758,(R Z6740 u68 68),Z2758,Z2758⟩,⟨Z3809,(R Z7518 u44 44),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4091,(R Z7799 u44 44),(R u1 Z41 1)⟩,⟨Z940,(R (R Z5002 u38 38) u102 102),Z940,Z940⟩,⟨(R u120 Z2064 120),Z5648,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u116 Z3106 116),Z6934,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4506,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1193,(R Z5123 u84 84),Z1193,Z1193⟩,⟨(R Z2347 u125 125),(R (R Z5736 u38 38) u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,Z7121,Z3443,Z3443⟩⟩,⟨⟨Z500,(R (R Z4742 u76 76) u107 107),Z500,Z500⟩,⟨(R u95 Z1588 95),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2579,Z5834,Z2579,Z2579⟩,⟨Z3665,(R Z7354 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4876 u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1814,(R Z5475 u107 107),Z1814,Z1814⟩,⟨(R Z2848 u56 56),(R Z6785 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3861,Z7558,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4163 u84 84),(R Z7839 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5021 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2136,Z5668,Z2136,Z2136⟩,⟨(R u95 Z3256 95),Z6979,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4550 u38 38) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5147 u38 38) u84 84) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2411,(R Z5759 u107 107),Z2411,Z2411⟩,⟨Z3500,(R Z7163 u44 44),Z3500,Z3500⟩⟩,⟨⟨Z557,(R (R Z4767 u76 76) u84 84),Z557,Z557⟩,⟨(R u95 Z1640 95),(R Z5283 u107 107),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u116 Z2640 116),Z5871,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3718,(R Z7424 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z794,(R Z4909 u84 84),Z794,Z794⟩,⟨Z1855,Z5499,Z1855,Z1855⟩,⟨Z2877,(R (R Z6814 u44 44) u68 68),Z2877,Z2877⟩,⟨Z3883,Z7609,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4003 u76 76),Z7705,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4953,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),(R (R Z5604 u38 38) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R (R Z6878 u44 44) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4335 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,Z5056,Z1105,Z1105⟩,⟨(R Z2210 u44 44),Z5700,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3353,Z7062,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),Z4621,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1373 95),(R Z5173 u84 84),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5788,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3564,(R Z7250 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z674 u46 46),(R Z4833 u76 76),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1714,Z5437,Z1714,Z1714⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6715 u68 68),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3778,(R Z7485 u44 44),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4046 u76 76),(R Z7749 u28 28),(R u65 Z29 65)⟩,⟨(R Z913 u84 84),Z4986,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2021 71),Z5630,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),Z6900,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4446,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R Z5096 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2319 u46 46),(R (R (R Z5721 u38 38) u102 102) u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3413,Z7089,Z3413,Z3413⟩⟩,⟨⟨(R u26 Z460 26),Z4691,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u95 (R u93 Z1484 93) 95),Z5220,(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R u57 Z2515 57),(R Z5813 u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3633,Z7294,Z3633,Z3633⟩⟩,⟨⟨Z705,(R (R (R Z4858 u38 38) u76 76) u102 102),Z705,Z705⟩,⟨Z1767,(R (R Z5460 u38 38) u102 102),Z1767,Z1767⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z6744 u44 44) u68 68),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3823,(R (R Z7527 u28 28) u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,(R Z7812 u44 44),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R (R Z5006 u38 38) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2078 u102 102),(R (R (R Z5654 u38 38) u102 102) u107 107),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6942 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u56 56),(R Z5130 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R (R Z5741 u38 38) u102 102),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3451,(R Z7131 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z514,(R Z4746 u76 76),Z514,Z514⟩,⟨(R u95 (R u93 Z1594 93) 95),(R (R Z5263 u38 38) u102 102),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨(R Z2585 u58 58),Z5841,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3690,(R (R Z7358 u28 28) u44 44),Z3690,Z3690⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4883 u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1818,Z5481,Z1818,Z1818⟩,⟨(R u120 Z2852 120),(R Z6790 u68 68),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3866,Z7581,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z158,(R Z4182 u84 84),Z158,Z158⟩,⟨Z1056,Z5029,Z1056,Z1056⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5673 u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3318,(R (R Z6997 u28 28) u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z343 7),(R Z4555 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5151 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2427,Z5764,Z2427,Z2427⟩,⟨Z3506,Z7182,Z3506,Z3506⟩⟩,⟨⟨Z599,(R Z4777 u76 76),Z599,Z599⟩,⟨(R u1 Z1663 1),Z5288,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2645 116),(R Z6131 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3735,(R Z7440 u44 44),Z3735,Z3735⟩⟩,⟨⟨(R Z805 u76 76),(R Z4913 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1866 u68 68),Z5508,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6833 u68 68),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨(R Z3895 u76 76),Z7624,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4011 u76 76),Z7713,(R u1 Z16 1)⟩,⟨Z864,(R Z4957 u107 107),Z864,Z864⟩,⟨(R u7 Z1992 7),Z5611,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,Z6886,Z3018,Z3018⟩⟩,⟨⟨(R Z270 u38 38),Z4350,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1125 u118 118),(R (R (R Z5062 u38 38) u84 84) u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2282,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2282,Z2282⟩,⟨Z3372,Z7069,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),Z4646,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 Z1378 95),(R Z5181 u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u110 Z2484 110),(R Z5794 u107 107),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3570,Z7265,Z3570,Z3570⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4841 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1734 u38 38),(R (R Z5443 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2719,(R (R Z6727 u44 44) u68 68),Z2719,Z2719⟩,⟨Z3784,(R Z7497 u44 44),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4074,(R Z7754 u28 28),(R u65 Z33 65)⟩,⟨Z919,Z4992,Z919,Z919⟩,⟨Z2030,Z5636,Z2030,Z2030⟩,⟨(R u121 Z3059 121),Z6920,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4467,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5101 u84 84),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u110 Z2323 110),(R (R Z5726 u38 38) u102 102),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3425,Z7096,Z3425,Z3425⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4719,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5241,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z5821,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,(R Z7303 u44 44),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z716 7),(R Z4863 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1779,Z5465,Z1779,Z1779⟩,⟨(R u62 Z2777 62),(R Z6757 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3833,Z7541,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4130 u84 84),(R Z7823 u44 44),(R u65 Z70 65)⟩,⟨Z971,(R (R Z5011 u38 38) u102 102),Z971,Z971⟩,⟨(R u57 Z2095 57),(R (R Z5658 u38 38) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z6961 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4527 u38 38) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1223 120),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2401,(R (R Z5746 u38 38) u102 102),Z2401,Z2401⟩,⟨Z3458,(R Z7136 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4751 u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1604 95),Z5272,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u116 Z2602 116),Z5848,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3696,(R Z7401 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z771,(R Z4888 u76 76),Z771,Z771⟩,⟨Z1831,Z5488,Z1831,Z1831⟩,⟨(R u120 Z2856 120),(R Z6800 u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3875,(R Z7591 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4211 u38 38) u102 102),Z162,Z162⟩,⟨(R u93 Z1067 93),Z5034,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u110 Z2167 110),Z5680,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3323,(R Z7018 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z364 71),Z4583,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5156 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2441,Z5769,Z2441,Z2441⟩,⟨Z3517,(R Z7198 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u93 Z628 93),(R Z4801 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1675 1),Z5297,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2649 116),(R Z6363 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3741,(R (R Z7449 u28 28) u44 44),Z3741,Z3741⟩⟩,⟨⟨(R Z809 u76 76),(R Z4917 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1895 u38 38),Z5590,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2940 57),(R (R Z6841 u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3955,(R Z7644 u28 28),Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4019 u76 76),(R Z7729 u44 44),(R u65 Z20 65)⟩,⟨(R u26 Z879 26),Z4962,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1997 7),(R Z5618 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z6890,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z294,Z4366,Z294,Z294⟩,⟨Z1129,(R Z5068 u84 84),Z1129,Z1129⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5712 u38 38) u102 102),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3378,(R Z7078 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z431 65),Z4654,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R Z5192 u84 84),Z1391,Z1391⟩,⟨(R u110 Z2491 110),(R Z5800 u107 107),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3579,Z7273,Z3579,Z3579⟩⟩,⟨⟨Z683,(R (R (R Z4849 u38 38) u76 76) u102 102),Z683,Z683⟩,⟨Z1758,Z5452,Z1758,Z1758⟩,⟨Z2741,(R Z6734 u68 68),Z2741,Z2741⟩,⟨Z3801,(R Z7508 u44 44),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4082,(R (R Z7759 u28 28) u44 44),(R u1 Z37 1)⟩,⟨Z926,Z4997,Z926,Z926⟩,⟨(R (R Z2053 u38 38) u56 56),Z5641,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6928 u44 44),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4478 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5119 u84 84),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2332,(R (R Z5731 u38 38) u102 102),Z2332,Z2332⟩,⟨Z3433,(R Z7103 u44 44),Z3433,Z3433⟩⟩,⟨⟨(R Z491 u90 90),(R Z4736 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u95 (R u93 Z1583 93) 95),Z5248,(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R u121 Z2550 121),Z5826,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3651,Z7326,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4868 u76 76) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1790,Z5471,Z1790,Z1790⟩,⟨Z2836,(R (R Z6769 u28 28) u68 68),Z2836,Z2836⟩,⟨Z3854,(R Z7548 u44 44),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4147 u38 38) u84 84) u102 102),(R Z7829 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),Z5016,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),Z5664,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z6972 u28 28),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4545 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1235,Z1235⟩,⟨Z2406,(R Z5753 u107 107),Z2406,Z2406⟩,⟨Z3472,Z7149,Z3472,Z3472⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4761 u76 76) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5277 u107 107),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2629,Z5856,Z2629,Z2629⟩,⟨Z3712,Z7416,Z3712,Z3712⟩⟩,⟨⟨Z779,(R Z4897 u76 76),Z779,Z779⟩,⟨(R u116 Z1847 116),Z5494,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2862,(R (R Z6808 u28 28) u68 68),Z2862,Z2862⟩,⟨Z3879,(R Z7596 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z194,Z4318,Z194,Z194⟩,⟨Z1079,Z5040,Z1079,Z1079⟩,⟨(R u110 Z2175 110),Z5685,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3328,(R Z7043 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z386 u68 68),(R Z4594 u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1361,(R (R Z5160 u84 84) u107 107),Z1361,Z1361⟩,⟨(R Z2450 u107 107),Z5774,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3525,(R Z7217 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u93 Z644 93),(R Z4807 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1695 65),Z5305,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,(R Z6559 u28 28),Z2665,Z2665⟩,⟨Z3758,(R Z7464 u44 44),Z3758,Z3758⟩⟩,⟨⟨(R u1 Z817 1),Z4925,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,Z5596,Z1914,Z1914⟩,⟨(R u57 Z2944 57),(R (R Z6845 u28 28) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z3975 u76 76),(R Z7649 u28 28),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3998 u76 76),(R Z7692 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z4933,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1923,(R (R Z5601 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u121 Z2955 121),(R Z6866 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4327 u38 38) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1095,Z5050,Z1095,Z1095⟩,⟨Z2204,Z5692,Z2204,Z2204⟩,⟨Z3341,Z7054,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z396 1),(R Z4616 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1369,(R Z5170 u84 84),Z1369,Z1369⟩,⟨Z2463,Z5781,Z2463,Z2463⟩,⟨Z3547,(R Z7244 u44 44),Z3547,Z3547⟩⟩,⟨⟨Z657,(R Z4830 u76 76),Z657,Z657⟩,⟨(R u65 Z1704 65),(R (R Z5432 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6691 u44 44),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3764,(R Z7475 u44 44),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4030 u76 76),(R Z7745 u28 28),(R u65 Z26 65)⟩,⟨Z909,Z4983,Z909,Z909⟩,⟨(R u71 Z2016 71),Z5626,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),Z6896,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4434 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),(R (R Z5093 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,(R (R (R Z5718 u38 38) u102 102) u107 107),Z2310,Z2310⟩,⟨Z3386,Z7084,Z3386,Z3386⟩⟩,⟨⟨Z453,Z4671,Z453,Z453⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5215,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2507,(R Z5806 u107 107),Z2507,Z2507⟩,⟨Z3618,(R Z7287 u44 44),Z3618,Z3618⟩⟩,⟨⟨(R u110 Z693 110),(R (R (R Z4854 u38 38) u76 76) u102 102),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R Z1763 u102 102),(R (R Z5457 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2761,(R Z6741 u68 68),Z2761,Z2761⟩,⟨Z3818,(R Z7523 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4095,Z7800,(R u1 Z42 1)⟩,⟨Z942,(R (R (R Z5003 u38 38) u102 102) u107 107),Z942,Z942⟩,⟨(R u120 Z2073 120),Z5649,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3107,(R Z6936 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z324 71),Z4508,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,(R Z5126 u84 84),Z1203,Z1203⟩,⟨(R u126 (R u110 Z2377 110) 126),(R (R Z5737 u38 38) u102 102),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3445,(R Z7124 u44 44),Z3445,Z3445⟩⟩,⟨⟨Z503,(R Z4743 u76 76),Z503,Z503⟩,⟨(R u95 (R u93 Z1590 93) 95),(R (R Z5260 u38 38) u102 102),(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨(R (R Z2581 u52 52) u58 58),Z5837,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3668,(R Z7355 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z746 71),(R Z4877 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1815 u107 107),(R Z5476 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2849 u56 56),(R Z6786 u68 68),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3862,(R Z7561 u44 44),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4167 u84 84),(R Z7843 u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z5023 u107 107),Z1046,Z1046⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5670,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u95 Z3257 95),(R Z6982 u28 28),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4551 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R (R Z5148 u84 84) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2413,(R Z5760 u107 107),Z2413,Z2413⟩,⟨Z3501,Z7164,Z3501,Z3501⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z4773 u38 38) u76 76) u102 102),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1649,(R Z5284 u107 107),Z1649,Z1649⟩,⟨(R u116 Z2642 116),(R Z5959 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3719,Z7427,Z3719,Z3719⟩⟩,⟨⟨Z798,(R (R (R Z4910 u38 38) u84 84) u102 102),Z798,Z798⟩,⟨(R u116 Z1856 116),Z5502,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R Z6829 u28 28) u68 68),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3884,Z7613,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4006 u38 38) u76 76) u102 102),Z7707,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4954,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),(R (R Z5606 u38 38) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R (R Z6880 u44 44) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z247,Z4339,Z247,Z247⟩,⟨Z1108,(R Z5058 u84 84),Z1108,Z1108⟩,⟨(R Z2212 u44 44),Z5701,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3355,(R Z7064 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),Z4623,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1374 95),(R Z5174 u84 84),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5789 u107 107),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3566,(R Z7252 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4834 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1720,Z5438,Z1720,Z1720⟩,⟨(R u116 Z2706 116),(R Z6716 u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3780,(R Z7491 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4047 u76 76),(R (R Z7750 u28 28) u44 44),(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4987,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),Z5632,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),Z6905,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4450,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5097 u84 84),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R Z2320 u46 46),(R (R (R Z5723 u38 38) u102 102) u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3415,Z7090,Z3415,Z3415⟩⟩,⟨⟨Z462,Z4702,Z462,Z462⟩,⟨(R u95 (R u93 Z1485 93) 95),Z5235,(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨(R u57 Z2518 57),(R Z5816 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,(R Z7297 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4859 u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1768,(R (R Z5462 u38 38) u102 102),Z1768,Z1768⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6745 u68 68),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3824,(R Z7528 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4119,(R Z7814 u44 44),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R (R Z5007 u38 38) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,(R (R Z5655 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6947,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),(R Z5131 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R (R Z5742 u38 38) u102 102),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3452,(R Z7132 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z515,(R Z4747 u76 76),Z515,Z515⟩,⟨(R u95 (R u93 Z1595 93) 95),(R (R Z5264 u38 38) u102 102),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨(R (R Z2586 u52 52) u58 58),Z5842,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3691,Z7378,Z3691,Z3691⟩⟩,⟨⟨Z758,(R Z4884 u76 76),Z758,Z758⟩,⟨Z1819,Z5482,Z1819,Z1819⟩,⟨(R u120 Z2853 120),(R (R Z6796 u28 28) u68 68),(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3868,(R Z7584 u44 44),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z159,(R Z4184 u84 84),Z159,Z159⟩,⟨(R u93 Z1058 93),Z5030,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5675 u107 107),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3319,(R Z6998 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z344 7),Z4558,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u26 Z1296 26),(R Z5152 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2430,Z5766,Z2430,Z2430⟩,⟨Z3508,Z7189,Z3508,Z3508⟩⟩,⟨⟨(R Z620 u29 29),(R Z4778 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1666 1),Z5291,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2646 116),Z6151,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3737,(R Z7445 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z806 u76 76),(R Z4914 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1871,(R (R Z5587 u38 38) u102 102),Z1871,Z1871⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z6834 u68 68),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,⟨(R Z3903 u84 84),(R Z7627 u44 44),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4014 u76 76) u107 107),(R Z7714 u44 44),(R u1 Z17 1)⟩,⟨(R u26 Z873 26),Z4958,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1993 7),Z5613,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),Z6887,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z271 u38 38),Z4352,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5063 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2285,(R (R Z5709 u38 38) u102 102),Z2285,Z2285⟩,⟨Z3373,(R Z7072 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),Z4647,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1379 95),(R Z5182 u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2485,(R Z5795 u107 107),Z2485,Z2485⟩,⟨Z3572,Z7267,Z3572,Z3572⟩⟩,⟨⟨Z679,(R Z4842 u76 76),Z679,Z679⟩,⟨(R Z1735 u38 38),Z5446,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2722,(R Z6731 u68 68),Z2722,Z2722⟩,⟨Z3786,Z7498,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4076,(R (R Z7755 u28 28) u44 44),(R u65 Z34 65)⟩,⟨Z921,(R Z4993 u107 107),Z921,Z921⟩,⟨Z2035,Z5637,Z2035,Z2035⟩,⟨(R Z3069 u107 107),(R Z6922 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4470 u38 38) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z5115 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u110 Z2325 110),(R (R Z5727 u38 38) u102 102),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3427,(R Z7097 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z488 u76 76),Z4730,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u95 (R u93 Z1580 93) 95),Z5245,(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨(R u121 Z2542 121),Z5822,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,Z7314,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),(R Z4864 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1782,Z5467,Z1782,Z1782⟩,⟨(R u62 Z2781 62),(R (R Z6760 u44 44) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3835,(R Z7542 u44 44),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4138 u84 84),Z7824,(R u65 Z71 65)⟩,⟨Z973,(R Z5012 u107 107),Z973,Z973⟩,⟨(R u57 Z2099 57),(R (R Z5659 u38 38) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3211,Z6964,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4531 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2402,(R (R Z5748 u38 38) u102 102),Z2402,Z2402⟩,⟨Z3469,Z7145,Z3469,Z3469⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4755 u76 76) u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,Z5273,Z1606,Z1606⟩,⟨(R (R Z2611 u118 118) u122 122),Z5849,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3707,Z7404,Z3707,Z3707⟩⟩,⟨⟨Z774,(R Z4889 u76 76),Z774,Z774⟩,⟨(R (R Z1839 u44 44) u52 52),Z5489,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u120 Z2858 120),(R Z6801 u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3876,(R Z7592 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z163,Z4227,Z163,Z163⟩,⟨Z1072,Z5036,Z1072,Z1072⟩,⟨(R u110 Z2169 110),Z5681,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3325,Z7038,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z368 71),Z4586,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5157 u84 84) u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2443,Z5770,Z2443,Z2443⟩,⟨Z3519,Z7199,Z3519,Z3519⟩⟩,⟨⟨(R u93 Z631 93),(R (R (R Z4802 u38 38) u76 76) u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1689 65),Z5299,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,(R Z6411 u28 28),Z2651,Z2651⟩,⟨Z3754,(R Z7450 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R Z810 u76 76),(R Z4919 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1897,Z5591,Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R (R Z6842 u28 28) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3967,(R Z7646 u28 28),Z3967,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4022 u76 76),(R Z7741 u28 28),(R u65 Z21 65)⟩,⟨(R u26 Z882 26),Z4964,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2007 71),(R Z5619 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3029 57),(R Z6891 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4367,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1132 7),(R Z5071 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5713 u38 38) u102 102),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3380,Z7079,Z3380,Z3380⟩⟩,⟨⟨Z436,Z4658,Z436,Z436⟩,⟨Z1427,Z5210,Z1427,Z1427⟩,⟨(R u110 Z2493 110),(R Z5801 u107 107),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3613,(R Z7274 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u110 Z685 110),(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R Z1759 u102 102),Z5453,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2744,(R Z6735 u68 68),Z2744,Z2744⟩,⟨Z3803,(R Z7512 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4083,(R Z7760 u28 28),(R u1 Z38 1)⟩,⟨Z928,Z4998,Z928,Z928⟩,⟨(R (R Z2054 u38 38) u56 56),Z5642,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6931,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4484,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R Z5120 u84 84),Z1182,Z1182⟩,⟨Z2334,(R (R Z5732 u38 38) u102 102),Z2334,Z2334⟩,⟨Z3434,Z7107,Z3434,Z3434⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4739 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u95 Z1584 95),Z5251,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u121 Z2551 121),Z5827,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3653,(R Z7328 u44 44),Z3653,Z3653⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4869 u76 76) u107 107),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1791,Z5472,Z1791,Z1791⟩,⟨Z2838,(R Z6773 u68 68),Z2838,Z2838⟩,⟨Z3858,Z7549,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4150 u84 84),Z7831,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),Z5017,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 Z2126 121),Z5665,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3234 u31 31) u64 64),Z6976,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4546 u38 38) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5143 u38 38) u84 84) u102 102),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2407,(R Z5754 u107 107),Z2407,Z2407⟩,⟨Z3475,Z7153,Z3475,Z3475⟩⟩,⟨⟨Z547,(R (R Z4762 u76 76) u84 84),Z547,Z547⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5278 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z5858,Z2632,Z2632⟩,⟨Z3713,Z7418,Z3713,Z3713⟩⟩,⟨⟨Z780,(R Z4900 u76 76),Z780,Z780⟩,⟨Z1849,Z5495,Z1849,Z1849⟩,⟨Z2865,(R Z6810 u68 68),Z2865,Z2865⟩,⟨Z3880,Z7605,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4319,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5042,Z1082,Z1082⟩,⟨Z2177,Z5686,Z2177,Z2177⟩,⟨Z3331,Z7046,Z3331,Z3331⟩⟩,⟨⟨Z387,(R Z4595 u107 107),Z387,Z387⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5163 u84 84) u107 107),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2451,Z5775,Z2451,Z2451⟩,⟨Z3528,Z7220,Z3528,Z3528⟩⟩,⟨⟨Z647,(R Z4808 u76 76),Z647,Z647⟩,⟨(R u65 Z1698 65),Z5306,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6615 u44 44),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3759,Z7465,Z3759,Z3759⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4926 u38 38) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1919 u102 102),Z5597,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2945 57),(R (R Z6847 u28 28) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z3978 u76 76) u84 84),Z7668,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3999 u76 76),(R (R Z7693 u28 28) u44 44),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4935,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,(R (R Z5602 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u121 Z2956 121),(R (R Z6874 u44 44) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4331,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1101 u30 30),Z5052,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2207,Z5696,Z2207,Z2207⟩,⟨Z3351,Z7055,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R Z4618 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,(R Z5171 u84 84),Z1370,Z1370⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5784,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3550,Z7245,Z3550,Z3550⟩⟩,⟨⟨Z663,(R Z4831 u76 76),Z663,Z663⟩,⟨Z1706,(R Z5434 u107 107),Z1706,Z1706⟩,⟨(R u116 Z2700 116),(R Z6699 u44 44),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3775,(R Z7479 u44 44),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4042 u76 76),(R Z7747 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4984,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z5627,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),(R Z6897 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4435 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z5094 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2316 u46 46),(R (R (R Z5719 u38 38) u102 102) u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3388,(R Z7085 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u26 Z456 26),Z4679,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5216,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2509 57),(R Z5807 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,Z7291,Z3619,Z3619⟩⟩,⟨⟨(R u110 Z696 110),(R (R (R Z4855 u38 38) u76 76) u102 102),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R Z1764 u102 102),(R (R Z5458 u38 38) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2764,(R Z6742 u68 68),Z2764,Z2764⟩,⟨Z3820,(R Z7524 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4107,(R Z7808 u44 44),(R u1 Z43 1)⟩,⟨Z943,(R (R Z5004 u38 38) u102 102),Z943,Z943⟩,⟨(R u120 Z2075 120),Z5652,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u116 Z3117 116),Z6939,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4510,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5127 u38 38) u84 84) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z5738 u38 38) u102 102),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3446,(R Z7129 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z506,(R Z4744 u76 76),Z506,Z506⟩,⟨(R u95 (R u93 Z1591 93) 95),(R (R Z5261 u38 38) u102 102),(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨(R (R Z2582 u52 52) u58 58),Z5838,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3670,(R Z7356 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4879 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1816 u107 107),(R Z5477 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2850 u56 56),(R Z6788 u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3863,(R Z7568 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z155,(R Z4172 u84 84),Z7847,Z155⟩,⟨(R Z1049 u29 29),(R Z5027 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5671,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6988 u44 44),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4552 u38 38) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5149 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2420,Z5761,Z2420,Z2420⟩,⟨Z3503,Z7166,Z3503,Z3503⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4774 u76 76),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5285,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2643 116),Z6031,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3722,(R Z7434 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z800,(R Z4911 u84 84),Z800,Z800⟩,⟨(R u116 Z1858 116),Z5504,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6831 u68 68),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3885,(R Z7614 u44 44),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4007 u38 38) u76 76) u102 102),(R Z7708 u44 44),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R (R Z4955 u38 38) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),(R (R Z5607 u38 38) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z6884,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z268,Z4343,Z268,Z268⟩,⟨Z1114,(R Z5060 u84 84),Z1114,Z1114⟩,⟨Z2279,Z5703,Z2279,Z2279⟩,⟨Z3357,Z7067,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),Z4642,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,(R Z5176 u84 84),Z1375,Z1375⟩,⟨(R u110 Z2481 110),(R Z5790 u107 107),(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3568,(R (R Z7253 u28 28) u44 44),Z3568,Z3568⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4836 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1726,Z5441,Z1726,Z1726⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6719 u68 68),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3782,Z7494,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4063,(R Z7751 u28 28),(R u65 Z31 65)⟩,⟨(R Z915 u90 90),Z4989,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2023 71),Z5633,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3055 121),Z6918,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4462,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),(R Z5098 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2321,(R (R (R Z5724 u38 38) u102 102) u107 107),Z2321,Z2321⟩,⟨Z3422,(R Z7091 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z473,Z4704,Z473,Z473⟩,⟨(R u95 (R u93 Z1487 93) 95),(R (R Z5236 u38 38) u102 102),(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨(R u121 Z2535 121),Z5817,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3641,Z7300,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z710 7),(R Z4860 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1770,(R (R Z5463 u38 38) u102 102),Z1770,Z1770⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6747 u68 68),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3825,(R Z7530 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4123 u84 84),Z7816,(R u65 Z68 65)⟩,⟨(R Z968 u84 84),(R (R Z5008 u38 38) u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2086 57),(R (R Z5656 u38 38) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6953,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4523 u38 38) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1217 120),(R Z5134 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R (R Z5743 u38 38) u102 102),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3454,(R (R Z7133 u28 28) u44 44),Z3454,Z3454⟩⟩,⟨⟨Z518,(R Z4749 u76 76),Z518,Z518⟩,⟨(R u95 Z1597 95),(R (R Z5266 u38 38) u102 102),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R u116 Z2589 116),Z5843,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3692,(R Z7379 u44 44),Z3692,Z3692⟩⟩,⟨⟨Z768,(R Z4885 u76 76),Z768,Z768⟩,⟨Z1822,Z5484,Z1822,Z1822⟩,⟨(R u120 Z2854 120),(R Z6798 u68 68),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3873,(R Z7589 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z160,(R Z4186 u84 84),Z160,Z160⟩,⟨(R u93 Z1060 93),Z5031,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u110 Z2163 110),(R Z5676 u107 107),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3321,Z7009,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z362 71),Z4559,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5153 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2435,Z5767,Z2435,Z2435⟩,⟨Z3509,(R Z7192 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z621,(R Z4783 u76 76),Z621,Z621⟩,⟨(R u1 Z1672 1),Z5292,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2647 116),(R Z6155 u44 44),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3738,(R Z7446 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R Z807 u76 76),(R Z4915 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1893 u38 38),Z5588,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2938 57),(R (R Z6835 u44 44) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R Z3931 u38 38) u102 102),Z7636,(R (R Z3931 u38 38) u102 102),(R (R Z3931 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4015 u76 76) u107 107),(R Z7723 u44 44),(R u1 Z18 1)⟩,⟨(R u26 Z875 26),Z4959,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u7 Z1995 7),Z5615,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),Z6888,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z287,Z4362,Z287,Z287⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5064 u84 84) u107 107),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2289 u107 107),(R (R Z5710 u38 38) u102 102),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3375,Z7075,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z428 65),Z4650,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1384 95),(R Z5186 u84 84),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2487,(R Z5796 u107 107),Z2487,Z2487⟩,⟨Z3574,(R Z7268 u44 44),Z3574,Z3574⟩⟩,⟨⟨Z680,(R Z4845 u76 76),Z680,Z680⟩,⟨Z1746,Z5447,Z1746,Z1746⟩,⟨Z2735,(R Z6732 u68 68),Z2735,Z2735⟩,⟨Z3787,(R Z7502 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4077 u38 38) u102 102),(R Z7756 u28 28),Z35⟩,⟨Z922,Z4994,Z922,Z922⟩,⟨Z2048,Z5638,Z2048,Z2048⟩,⟨Z3071,Z6925,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),Z4474,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u110 Z2326 110),(R (R Z5728 u38 38) u102 102),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3428,Z7100,Z3428,Z3428⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4733 u76 76) u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u95 (R u93 Z1581 93) 95),Z5246,(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨(R u121 Z2544 121),Z5823,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3647,(R Z7316 u44 44),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z723 7),(R Z4866 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,Z5468,Z1787,Z1787⟩,⟨(R u62 Z2790 62),(R Z6761 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3837,Z7543,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z88,(R Z4142 u84 84),Z7826,Z88⟩,⟨Z976,Z5013,Z976,Z976⟩,⟨(R u121 Z2115 121),(R (R Z5661 u38 38) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3228,(R Z6967 u44 44),Z3228,Z3228⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4535 u38 38) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2403,(R (R Z5749 u38 38) u102 102),Z2403,Z2403⟩,⟨Z3470,Z7147,Z3470,Z3470⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R (R Z4757 u38 38) u76 76) u84 84) u102 102),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5275,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2613,Z5852,Z2613,Z2613⟩,⟨Z3708,(R Z7407 u44 44),Z3708,Z3708⟩⟩,⟨⟨Z777,(R Z4890 u76 76),Z777,Z777⟩,⟨Z1845,Z5492,Z1845,Z1845⟩,⟨(R u120 Z2859 120),(R (R Z6802 u44 44) u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3877,(R (R Z7593 u28 28) u44 44),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z164,Z4230,Z164,Z164⟩,⟨Z1076,Z5037,Z1076,Z1076⟩,⟨Z2171,Z5682,Z2171,Z2171⟩,⟨Z3326,Z7039,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z369 71),Z4587,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,(R (R Z5158 u84 84) u107 107),Z1341,Z1341⟩,⟨(R Z2448 u107 107),Z5772,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3521,(R Z7205 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z632,(R (R Z4804 u76 76) u107 107),Z632,Z632⟩,⟨(R u65 Z1692 65),Z5301,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,Z6419,Z2656,Z2656⟩,⟨Z3756,Z7461,Z3756,Z3756⟩⟩,⟨⟨Z811,(R Z4920 u84 84),Z811,Z811⟩,⟨Z1909,Z5593,Z1909,Z1909⟩,⟨(R u57 Z2942 57),(R (R Z6843 u28 28) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3971,(R Z7647 u28 28),Z3971,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4023 u76 76),(R Z7742 u28 28),(R u65 Z22 65)⟩,⟨(R u26 Z884 26),Z4979,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u71 Z2010 71),(R Z5621 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3030 57),Z6893,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4422,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1135 7),(R Z5072 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5715 u38 38) u102 102),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3382,Z7081,Z3382,Z3382⟩⟩,⟨⟨Z440,Z4659,Z440,Z440⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5211 u38 38) u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u110 Z2495 110),(R Z5802 u107 107),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3614,Z7275,Z3614,Z3614⟩⟩,⟨⟨(R u110 Z687 110),(R (R (R Z4851 u38 38) u76 76) u102 102),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R Z1760 u102 102),(R (R Z5454 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2745,(R Z6737 u68 68),Z2745,Z2745⟩,⟨Z3805,Z7515,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4086 u107 107),(R (R Z7763 u28 28) u44 44),(R u1 Z39 1)⟩,⟨Z935,Z5000,Z935,Z935⟩,⟨(R Z2055 u56 56),Z5643,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6932,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4486,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1183,(R Z5121 u84 84),Z1183,Z1183⟩,⟨Z2336,(R (R Z5733 u38 38) u102 102),Z2336,Z2336⟩,⟨Z3437,(R Z7108 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z497,(R (R (R Z4740 u38 38) u76 76) u102 102),Z497,Z497⟩,⟨(R u95 Z1585 95),Z5257,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2556,Z5830,Z2556,Z2556⟩,⟨Z3661,Z7337,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4870 u76 76) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1797,(R Z5473 u107 107),Z1797,Z1797⟩,⟨Z2842,(R (R Z6775 u44 44) u68 68),Z2842,Z2842⟩,⟨Z3859,(R Z7553 u44 44),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4154 u84 84) u107 107),(R Z7833 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),Z5019,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2128 121),Z5666,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3235 u31 31) u64 64),Z6977,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4547 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z5144 u38 38) u84 84) u102 102),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2408,(R Z5755 u107 107),Z2408,Z2408⟩,⟨Z3495,(R Z7154 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z548,(R (R Z4763 u76 76) u84 84),Z548,Z548⟩,⟨(R u95 Z1637 95),(R Z5279 u107 107),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R Z2634 u52 52),Z5859,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3715,(R Z7419 u44 44),Z3715,Z3715⟩⟩,⟨⟨Z783,(R Z4904 u84 84),Z783,Z783⟩,⟨(R u116 Z1850 116),Z5497,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2866,(R Z6811 u68 68),Z2866,Z2866⟩,⟨Z3881,Z7607,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4322,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5043,Z1088,Z1088⟩,⟨(R u110 Z2180 110),Z5687,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3333,Z7048,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),(R Z4602 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5165 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2452 u107 107),Z5777,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3530,(R Z7223 u44 44),Z3530,Z3530⟩⟩,⟨⟨Z652,(R Z4812 u76 76),Z652,Z652⟩,⟨(R u65 Z1700 65),Z5308,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2694 116),Z6619,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3760,Z7469,Z3760,Z3760⟩⟩,⟨⟨(R u1 Z825 1),Z4927,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1920 u102 102),(R (R Z5598 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z2946 57),(R (R Z6859 u44 44) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z3979 u76 76) u84 84),(R Z7669 u44 44),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4002 u76 76),(R Z7694 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z4936,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),(R (R Z5603 u38 38) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),(R Z6875 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4334 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,Z5053,Z1103,Z1103⟩,⟨Z2209,Z5697,Z2209,Z2209⟩,⟨Z3352,(R Z7058 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z402 1),(R Z4619 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u95 Z1372 95),(R Z5172 u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5785,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3563,(R Z7249 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z673 u30 30),(R Z4832 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1712,Z5435,Z1712,Z1712⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6713 u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3776,(R Z7483 u44 44),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4043 u76 76),(R Z7748 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4985,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),Z5628,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3045 121),Z6898,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4443,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z5095 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2318 u46 46),(R (R (R Z5720 u38 38) u102 102) u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3390,Z7088,Z3390,Z3390⟩⟩,⟨⟨(R u26 Z459 26),Z4686,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5217,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R Z5812 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z7293,Z3620,Z3620⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4857 u38 38) u76 76) u102 102),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1765,(R (R Z5459 u38 38) u102 102),Z1765,Z1765⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6743 u68 68),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3821,(R Z7526 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4114,Z7809,(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R (R Z5005 u38 38) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u120 Z2076 120),(R (R Z5653 u38 38) u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6940,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4515 u38 38) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1206 u56 56),(R Z5128 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R (R Z5739 u38 38) u102 102),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3449,(R Z7130 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z512,(R Z4745 u76 76),Z512,Z512⟩,⟨(R u95 (R u93 Z1592 93) 95),(R (R Z5262 u38 38) u102 102),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5839,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3689,(R Z7357 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z749 71),(R Z4882 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1817 u107 107),(R Z5479 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2851,(R (R Z6789 u44 44) u68 68),Z2851,Z2851⟩,⟨Z3864,(R Z7578 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z156,(R Z4176 u84 84),Z156,Z156⟩,⟨(R u93 Z1051 93),(R Z5028 u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5672 u107 107),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3317,(R Z6993 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z342 7),(R Z4554 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5150 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2423,Z5762,Z2423,Z2423⟩,⟨Z3505,(R Z7167 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4775 u76 76) u107 107),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1659,Z5286,Z1659,Z1659⟩,⟨(R u116 Z2644 116),Z6115,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3733,Z7437,Z3733,Z3733⟩⟩,⟨⟨Z804,(R (R Z4912 u84 84) u107 107),Z804,Z804⟩,⟨(R u116 Z1861 116),Z5505,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 Z2914 120),(R Z6832 u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3886,(R Z7623 u44 44),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4010 u76 76),Z7709,(R u1 Z15 1)⟩,⟨Z859,Z4956,Z859,Z859⟩,⟨(R u7 Z1990 7),Z5610,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6885,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z269 u38 38),Z4347,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5061 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2280,Z5707,Z2280,Z2280⟩,⟨Z3359,Z7068,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z422 65),Z4643,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,(R Z5178 u84 84),Z1376,Z1376⟩,⟨(R u110 Z2482 110),(R Z5792 u107 107),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3569,(R Z7254 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4838 u38 38) u76 76) u102 102),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1732,Z5442,Z1732,Z1732⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6725 u68 68),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3783,Z7495,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4071,(R Z7753 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4991 u38 38) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2024,Z5634,Z2024,Z2024⟩,⟨(R u121 Z3057 121),Z6919,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4466,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1167 71),(R Z5100 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u110 Z2322 110),(R (R Z5725 u38 38) u102 102),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3424,Z7092,Z3424,Z3424⟩⟩,⟨⟨Z484,Z4706,Z484,Z484⟩,⟨(R u93 Z1490 93),Z5240,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2538 121),Z5819,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3642,Z7301,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z714 7),(R Z4862 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1773,(R Z5464 u107 107),Z1773,Z1773⟩,⟨(R Z2771 u125 125),(R (R Z6754 u28 28) u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3830,Z7539,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4124 u84 84),(R Z7819 u44 44),(R u65 Z69 65)⟩,⟨Z969,(R (R Z5010 u38 38) u102 102),Z969,Z969⟩,⟨(R u57 Z2089 57),(R (R Z5657 u38 38) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3181 62),(R Z6955 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4526 u38 38) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R Z5136 u84 84),Z1222,Z1222⟩,⟨(R u110 (R Z2396 u102 102) 110),(R (R Z5745 u38 38) u102 102),(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨Z3456,(R Z7134 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z519,(R Z4750 u76 76),Z519,Z519⟩,⟨(R u95 Z1598 95),(R (R Z5267 u38 38) u102 102),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R u116 Z2590 116),Z5845,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3694,Z7385,Z3694,Z3694⟩⟩,⟨⟨Z770,(R Z4887 u76 76),Z770,Z770⟩,⟨Z1825,Z5487,Z1825,Z1825⟩,⟨(R u120 Z2855 120),(R Z6799 u68 68),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3874,(R Z7590 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z161,Z4207,Z161,Z161⟩,⟨(R u93 Z1064 93),Z5032,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2164,(R Z5679 u107 107),Z2164,Z2164⟩,⟨Z3322,Z7017,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z363 71),Z4582,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5155 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2437,Z5768,Z2437,Z2437⟩,⟨Z3512,Z7195,Z3512,Z3512⟩⟩,⟨⟨(R Z625 u29 29),(R Z4800 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1674 1),Z5294,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2648 116),(R Z6279 u44 44),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3739,(R Z7448 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z808,(R Z4916 u84 84),Z808,Z808⟩,⟨(R Z1894 u38 38),(R Z5589 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2939 57),(R (R Z6840 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3939 u107 107),(R Z7639 u44 44),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4018 u76 76),(R Z7727 u44 44),(R u65 Z19 65)⟩,⟨Z877,Z4960,Z877,Z877⟩,⟨(R u7 Z1996 7),(R Z5617 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),Z6889,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z290,Z4364,Z290,Z290⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5066 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z5711 u38 38) u102 102),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3376,Z7077,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z430 65),Z4651,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1386 95),(R Z5188 u84 84),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2489,(R Z5798 u107 107),Z2489,Z2489⟩,⟨Z3575,Z7269,Z3575,Z3575⟩⟩,⟨⟨(R u110 Z682 110),(R Z4848 u76 76),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1752,Z5449,Z1752,Z1752⟩,⟨Z2740,(R Z6733 u68 68),Z2740,Z2740⟩,⟨Z3789,Z7506,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4079 u38 38) u102 102),(R Z7758 u28 28),(R u1 Z36 1)⟩,⟨Z924,Z4995,Z924,Z924⟩,⟨(R Z2052 u38 38),Z5639,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6926,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4476,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5117 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u110 Z2330 110),(R (R Z5730 u38 38) u102 102),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3430,Z7102,Z3430,Z3430⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4734 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u95 (R u93 Z1582 93) 95),(R (R Z5247 u38 38) u102 102),(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨(R u121 Z2548 121),Z5824,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,(R Z7322 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z733 71),(R Z4867 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,Z5469,Z1788,Z1788⟩,⟨Z2825,(R Z6764 u68 68),Z2825,Z2825⟩,⟨Z3840,Z7547,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4146 u38 38) u84 84) u102 102),(R Z7827 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z5015,Z982,Z982⟩,⟨(R u121 Z2117 121),(R (R Z5662 u38 38) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3232 u64 64),Z6971,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z334,(R (R Z4539 u38 38) u102 102),Z334,Z334⟩,⟨(R Z1229 u84 84),(R (R (R Z5141 u38 38) u84 84) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2404,(R (R Z5752 u38 38) u102 102),Z2404,Z2404⟩,⟨Z3471,(R Z7148 u44 44),Z3471,Z3471⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4758 u76 76) u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5276,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2625,Z5855,Z2625,Z2625⟩,⟨Z3710,(R Z7413 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z778,(R Z4893 u76 76),Z778,Z778⟩,⟨Z1846,Z5493,Z1846,Z1846⟩,⟨(R u120 Z2860 120),(R Z6803 u68 68),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3878,(R Z7594 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z166,Z4231,Z166,Z166⟩,⟨Z1077,Z5038,Z1077,Z1077⟩,⟨(R u110 Z2173 110),Z5683,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3327,Z7040,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z370 71),(R Z4590 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1355,(R (R Z5159 u84 84) u107 107),Z1355,Z1355⟩,⟨(R Z2449 u107 107),Z5773,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3524,(R Z7211 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u93 Z635 93),(R Z4806 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1694 65),Z5302,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,(R Z6435 u44 44),Z2658,Z2658⟩,⟨Z3757,Z7463,Z3757,Z3757⟩⟩,⟨⟨(R u1 Z814 1),Z4922,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1911,Z5594,Z1911,Z1911⟩,⟨(R u57 Z2943 57),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z3974 u76 76),(R (R Z7648 u28 28) u44 44),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4025 u76 76),(R Z7743 u28 28),(R u65 Z23 65)⟩,⟨Z887,(R (R Z4980 u38 38) u102 102),Z887,Z887⟩,⟨(R u71 Z2012 71),(R Z5623 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3031 57),Z6894,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4427 u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1139 7),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2294 u76 76),(R (R Z5716 u38 38) u102 102),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3384,Z7082,Z3384,Z3384⟩⟩,⟨⟨(R u26 Z446 26),Z4666,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5212,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2498,(R Z5803 u107 107),Z2498,Z2498⟩,⟨Z3615,(R Z7283 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z689,(R (R (R Z4852 u38 38) u76 76) u102 102),Z689,Z689⟩,⟨(R Z1761 u102 102),(R (R (R Z5455 u38 38) u102 102) u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2757,(R (R Z6738 u28 28) u68 68),Z2757,Z2757⟩,⟨Z3806,Z7516,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4087 u107 107),(R (R Z7765 u28 28) u44 44),(R u1 Z40 1)⟩,⟨Z938,Z5001,Z938,Z938⟩,⟨(R u120 Z2062 120),Z5645,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u116 Z3105 116),Z6933,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4494,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1187,(R Z5122 u84 84),Z1187,Z1187⟩,⟨Z2339,(R (R Z5734 u38 38) u102 102),Z2339,Z2339⟩,⟨Z3441,(R Z7118 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z499,(R Z4741 u76 76),Z499,Z499⟩,⟨(R u95 Z1586 95),(R (R Z5258 u38 38) u102 102),(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨Z2560,Z5833,Z2560,Z2560⟩,⟨Z3663,Z7347,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4875 u76 76) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1813 u107 107),(R Z5474 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2843,(R (R Z6783 u28 28) u68 68),Z2843,Z2843⟩,⟨Z3860,(R Z7557 u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4162 u84 84),(R Z7837 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z5020,Z1023,Z1023⟩,⟨(R Z2131 u107 107),Z5667,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u95 Z3255 95),(R Z6978 u44 44),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4548 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2409,(R Z5757 u107 107),Z2409,Z2409⟩,⟨Z3498,Z7155,Z3498,Z3498⟩⟩,⟨⟨Z551,(R (R Z4766 u76 76) u84 84),Z551,Z551⟩,⟨(R u95 Z1638 95),(R Z5281 u107 107),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R Z2635 u52 52),Z5862,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3716,Z7420,Z3716,Z3716⟩⟩,⟨⟨Z787,(R Z4908 u84 84),Z787,Z787⟩,⟨(R u116 Z1852 116),Z5498,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2868,(R Z6813 u68 68),Z2868,Z2868⟩,⟨Z3882,(R Z7608 u44 44),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4323,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1089,Z5045,Z1089,Z1089⟩,⟨(R Z2186 u122 122),Z5688,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3337,(R Z7049 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z392 1),(R Z4614 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R Z5166 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2453 u107 107),Z5778,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3545,Z7224,Z3545,Z3545⟩⟩,⟨⟨Z653,(R (R (R Z4827 u38 38) u76 76) u102 102),Z653,Z653⟩,⟨(R u65 Z1701 65),Z5309,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2695 116),(R Z6639 u44 44),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3762,(R Z7470 u44 44),Z3762,Z3762⟩⟩,⟨⟨(R u1 Z827 1),Z4931,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1921 u102 102),(R (R (R Z5599 u38 38) u102 102) u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2947 57),(R Z6860 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3983 u76 76),(R Z7689 u28 28),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36069 ok36069)
