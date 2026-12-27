import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s35539 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309923) (lf 882796792335859750) (lf 90117)) (node (lf 1008911880117485712) (lf 85770363125788) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 14295834821) (lf 123157785346106) (lf 14295834821) (lf 14295834821)) (node (lf 1621353597059530792) (lf 1130517868430622782) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 614411) (lf 1116978478823964700) (lf 1044949469739286608) (lf 614411)) (node (lf 837764100167843978) (lf 8456159272) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 59928551661581) (lf 13422641224) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023543) (lf 792708307113869320) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 954875276826345483) (lf 10134659219) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 8265042159511796252716) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 1035951068054077536) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 7674755338759085572108) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 7379535382582227583000) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 1035940071326974006) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357382577569822) (lf 1130514567211335702) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3506485) (lf 101165136805910) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204363) (lf 3482023) (lf 909820589123387434) (lf 1204363)) (node (lf 15235113123) (lf 105563585773596) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 918839884214009920) (lf 1646665) (lf 1646665)) (node (lf 58830516477995) (lf 138003608223832) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112711552835717) (lf 94567328989228) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511147) (lf 1117002666804314152) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062962225558880396) (lf 112158642487372) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140754200477928) (lf 936823495189987336) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5704491029) (lf 136347495645191) (lf 5704491029) (lf 5704491029)) (node (lf 12550824099) (lf 954857687458938924) (lf 12550824099) (lf 12550824099)) (node (lf 1826967) (lf 1130484879457419272) (lf 1826967) (lf 1826967)) (node (lf 3293455) (lf 828747003763834900) (lf 3293455) (lf 3293455))) (node (node (lf 51129237069837) (lf 900803496814116888) (lf 51129237069837) (lf 51129237069837)) (node (lf 105565935485086) (lf 136347495645238) (lf 105565935485086) (lf 105565935485086)) (node (lf 7181492323) (lf 1130531060154433562) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 101165405241370) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 104465953390654) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 8265096193911231774748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399305) (lf 123158187999296) (lf 14027399305) (lf 14027399305)) (node (lf 69826438324271) (lf 7010429355525432049672) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1433745) (lf 442379) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486540) (lf 123153758814248) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1827023) (lf 116555346821204) (lf 1827023) (lf 1827023)) (node (lf 2105581) (lf 8191020978444014092300) (lf 2105581) (lf 2105581))) (node (node (lf 30238650343447) (lf 9329164394) (lf 30238650343447) (lf 30238650343447)) (node (lf 136902151184537) (lf 1116987274044571692) (lf 136902151184537) (lf 136902151184537)) (node (lf 12691900407449987383320) (lf 666609718919331852) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3244315) (lf 855785094202769428) (lf 3244315) (lf 3244315))) (node (node (lf 4228112411) (lf 126454038577176) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695665) (lf 136347898544182) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906414757) (lf 1130517866820010022) (lf 15906414757) (lf 15906414757)) (node (lf 3244363) (lf 7010528450110397169700) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40134926016521) (lf 954846693215076376) (lf 130854232637528) (lf 40134926016521)) (node (lf 57727112224777) (lf 85770363551772) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385788735498) (lf 8265096218100487585864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007667) (lf 6493992579054663139336) (lf 1007667) (lf 1007667))) (node (node (lf 9731940489) (lf 12482723851) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 94566456148012) (lf 12819243183) (lf 12819243183)) (node (lf 123709085524113) (lf 1117009264277127252) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303889002688) (lf 6494001588452941152268) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1261056275853262868) (lf 10200875032) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015911276715) (lf 1035933474257109046) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321741) (lf 1130496974890811412) (lf 6510321741) (lf 6510321741)) (node (lf 3457321) (lf 1071938082557329428) (lf 3457321) (lf 3457321))) (node (node (lf 15100797085) (lf 7527046286976412385308) (lf 15100797085) (lf 15100797085)) (node (lf 1613893) (lf 900822188511789114) (lf 1613893) (lf 1613893)) (node (lf 15638257891) (lf 1130507971886301232) (lf 15638257891) (lf 15638257891)) (node (lf 3277145) (lf 1044925280483475492) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286727) (lf 3342697) (lf 8781587019075087368230) (lf 286727)) (node (lf 2886000675) (lf 837755298638151708) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 12483117114) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835915977) (lf 1130534361105285182) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1663115) (lf 112159514787880) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 102261695397928) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114897932) (lf 13422805064) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523800679) (lf 882806691161735176) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 13691347020) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 7822338316140471222316) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544200349672429731908) (lf 136354475212896) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3293449) (lf 8781587004781436207116) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897477251082) (lf 102264782405656) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823216705591) (lf 112158642372662) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1130534358420930582) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 936831191771381782) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3473779) (lf 909828291610361904) (lf 1597587)) (node (lf 3020202019) (lf 7822320292945868685340) (lf 3020202019) (lf 3020202019)) (node (lf 57730333745221) (lf 8265096213702441074752) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288167125515646877738) (lf 5460866824533992112136) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7527046280383705464964) (lf 1116987274916986924) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 116554273030184) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 9150593979034708475980) (lf 6376005711) (lf 6376005711)) (node (lf 1040507) (lf 5534689831825006821388) (lf 1040507) (lf 1040507))) (node (node (lf 117108257235091) (lf 8456454155) (lf 117108257235091) (lf 117108257235091)) (node (lf 20669939748) (lf 1116987273641672748) (lf 20669939748) (lf 20669939748)) (node (lf 66526963769429) (lf 1130494775062216712) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277077) (lf 6493992585651732906004) (lf 3277077) (lf 3277077))) (node (node (lf 10478164980977407000588) (lf 954846689926742040) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 21475369022) (lf 15033172022) (lf 21475369022) (lf 21475369022)) (node (lf 7181459491) (lf 1130500274499485732) (lf 7181459491) (lf 7181459491)) (node (lf 3473729) (lf 855768597501820954) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074084997) (lf 3473789) (lf 107764488273988) (lf 11074084997)) (node (lf 126455515504802) (lf 954848891365916700) (lf 126455515504802) (lf 126455515504802)) (node (lf 128106595131529) (lf 12885770304) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503584176538181550126) (lf 666607517547266056) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695883) (lf 136348770959414) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 8456585256) (lf 3288719403) (lf 3288719403)) (node (lf 44535523156041) (lf 8486511196778003169364) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826975227999) (lf 6272568601973985820684) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10256632912558071889926) (lf 1032203) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16644513944) (lf 954865381221548086) (lf 16644513944) (lf 16644513944)) (node (lf 52232909905947) (lf 1130493675819008012) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391773) (lf 1044936278552674324) (lf 3391773) (lf 3391773))) (node (node (lf 6375858207) (lf 10201579544) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 864793389076840506) (lf 1597507) (lf 1597507)) (node (lf 129757540286628) (lf 1130534359494672422) (lf 129757540286628) (lf 129757540286628)) (node (lf 3457357) (lf 828759099465662500) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760605864921497911300) (lf 83571339624459) (lf 8781560010671462629438) (lf 79791760605864921497911300)) (node (lf 58826892337187) (lf 837764092583575592) (lf 58826892337187) (lf 58826892337187)) (node (lf 113263322349706) (lf 954873080621727816) (lf 113263322349706) (lf 113263322349706)) (node (lf 13651140118577370775602) (lf 6494001586253917896712) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1187977) (lf 102263910547514) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 837764094731173932) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 123153758814298) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3219847) (lf 7010528436916257636364) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462613) (lf 774702704831594520) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150619963546) (lf 105561572507702) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241755165) (lf 1130507970007253012) (lf 6241755165) (lf 6241755165)) (node (lf 3260715) (lf 8191048005539336503318) (lf 3260715) (lf 3260715))) (node (node (lf 12953297049) (lf 774704904928591900) (lf 12953297049) (lf 12953297049)) (node (lf 97926090784102505085681668) (lf 918836587021303866) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257831) (lf 138000521166896) (lf 15638257831) (lf 15638257831)) (node (lf 3440987) (lf 792724799788285990) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3457387) (lf 828759099868315690) (lf 286739)) (node (lf 11208532131) (lf 837755301054070812) (lf 11208532131) (lf 11208532131)) (node (lf 1646787) (lf 12483280954) (lf 1646787) (lf 1646787)) (node (lf 61030211084363) (lf 1130517869235929162) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 42334217805837) (lf 327691) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 954868679756480552) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 954875278302806092) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040055) (lf 1044936277747367944) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 1008922874092453972) (lf 14161240211) (lf 14161240211)) (node (lf 105564995960976) (lf 9150503889449974857772) (lf 105564995960976) (lf 105564995960976)) (node (lf 117112149942421) (lf 136354877866086) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 5682272796012252938260) (lf 3244301) (lf 3244301))) (node (node (lf 6862900449933387776138) (lf 105563317338136) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96114251527134608856825886) (lf 116555346772022) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1585320401457348696) (lf 1130500273828397082) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391803) (lf 6272640667264605274138) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3408249) (lf 855780692129726512) (lf 872488965)) (node (lf 10773096719422698307588) (lf 900805695837372444) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48933703852041) (lf 9150539929242110165056) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742765) (lf 6493884492663606050824) (lf 7315742765) (lf 7315742765))) (node (node (lf 647185) (lf 112155286749191) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 116556688949288) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 13691076684) (lf 7449862223) (lf 7449862223)) (node (lf 2056379) (lf 6272559594774731063308) (lf 2056379) (lf 2056379))) (node (node (lf 117108525670533) (lf 1117015860944044039) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307680295) (lf 9150593961442522431532) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865689) (lf 1130507969201946632) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277079) (lf 7231871355800711905300) (lf 3277079) (lf 3277079))) (node (node (lf 12684861595) (lf 1008889885857890328) (lf 12684861595) (lf 12684861595)) (node (lf 12953575609) (lf 15435874358) (lf 12953575609) (lf 12953575609)) (node (lf 1859747) (lf 1130517866685792292) (lf 1859747) (lf 1859747)) (node (lf 3178821) (lf 936833390794637338) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 111063023157322) (lf 13221601413)) (node (lf 26940786663461) (lf 85770363420700) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 1116998269160849472) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407076245678) (lf 7010438362724686807048) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 927837191354318986) (lf 900822184887795723) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3154468903) (lf 864785690750533676) (lf 3154468903) (lf 3154468903)) (node (lf 12396576851988690042896) (lf 1008922873220038740) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14093884496544902529118) (lf 6272586616372495335436) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671562903) (lf 7379400274593406222360) (lf 10671562903) (lf 10671562903)) (node (lf 34638576115739) (lf 102261695397942) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357961242) (lf 1130507969470382092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227941) (lf 7453367392674450538516) (lf 3227941) (lf 3227941))) (node (node (lf 1826975) (lf 918820090991149084) (lf 1826975) (lf 1826975)) (node (lf 1614019) (lf 9150449853951027707962) (lf 1614019) (lf 1614019)) (node (lf 61029942616103) (lf 1130511270018580522) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 855785095276511268) (lf 3244369) (lf 3244369)))) (node (node (node (lf 900803498022609028) (lf 864776894657298439) (lf 1071961172301512766) (lf 900803498022609028)) (node (lf 90068884532267570048622602) (lf 11543085096) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 59928820162635) (lf 109959619231816) (lf 59928820162635) (lf 59928820162635)) (node (lf 2023603) (lf 7674593206973476683784) (lf 2023603) (lf 2023603))) (node (node (lf 1712273) (lf 12885426187) (lf 1712273) (lf 1712273)) (node (lf 8781505959783715651750) (lf 7822284272944942678060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 136347495776346) (lf 6107603027) (lf 6107603027)) (node (lf 3293443) (lf 8560081960708442816524) (lf 3293443) (lf 3293443))) (node (node (lf 10268876937) (lf 837753097467379736) (lf 10268876937) (lf 10268876937)) (node (lf 12685107373) (lf 1008916274136809526) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034719) (lf 1130534358286712852) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178801) (lf 828753600967917590) (lf 3178801) (lf 3178801))) (node (node (lf 15101075613) (lf 900805692213346332) (lf 15101075613) (lf 15101075613)) (node (lf 11953868503918762827780) (lf 116560715481146) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16040911015) (lf 138001461477438) (lf 16040911015) (lf 16040911015)) (node (lf 3244383) (lf 909828290939273254) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1138821) (lf 3260783) (lf 101166478983210) (lf 1138821)) (node (lf 11476983971) (lf 864776896402423836) (lf 11476983971) (lf 11476983971)) (node (lf 1695939) (lf 900825487046672448) (lf 1695939) (lf 1695939)) (node (lf 59930564976683) (lf 1130534361910591562) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 95118293082253) (lf 837764098019508268) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068262641749675245580) (lf 954873077803057192) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130305886822541) (lf 1008918473160212556) (lf 130305886822541) (lf 130305886822541)) (node (lf 206716307161192) (lf 8781505937789120135176) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1946361877) (lf 123154631229530) (lf 1946361877) (lf 1946361877)) (node (lf 483379) (lf 8486457131592242069548) (lf 483379) (lf 483379)) (node (lf 14295793812) (lf 1032298) (lf 14295793812) (lf 14295793812)) (node (lf 3162383) (lf 828744804740546580) (lf 3162383) (lf 3162383))) (node (node (lf 837756402512576650) (lf 900803494398197784) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864796144299262110) (lf 123151745499190) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 17248821471) (lf 1130514567479771162) (lf 17248821471) (lf 17248821471)) (node (lf 3211583) (lf 765696604954247194) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 8560226095687728234544) (lf 1409392645)) (node (lf 1368103) (lf 112160655638556) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 12885639232) (lf 14027399365) (lf 14027399365)) (node (lf 15906480301) (lf 6051198663690790535176) (lf 15906480301) (lf 15906480301))) (node (node (lf 647215) (lf 9328869430) (lf 647215) (lf 647215)) (node (lf 130303739076749) (lf 8456454184) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 13691240524) (lf 16040730831) (lf 16040730831)) (node (lf 208915397443676) (lf 7231790286609372577804) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 954846693886673028) (lf 15436177510) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512784544503578662) (lf 1116987273641803820) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426767385) (lf 137997836812296) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490073) (lf 8781397857995132813332) (lf 3490073) (lf 3490073))) (node (node (lf 12684861581) (lf 1116976278525394968) (lf 12684861581) (lf 12684861581)) (node (lf 106115557171377) (lf 136347495776310) (lf 106115557171377) (lf 106115557171377)) (node (lf 15235326117) (lf 1130500274633703462) (lf 15235326117) (lf 15235326117)) (node (lf 3342661) (lf 6494001601647080685604) (lf 3342661) (lf 3342661)))) (node (node (node (lf 73735) (lf 3539327) (lf 1044949475108126800) (lf 73735)) (node (lf 57727649128487) (lf 1008892086894460956) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979607107) (lf 918844282260521032) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007735) (lf 7674539163777948139528) (lf 1007735) (lf 1007735))) (node (node (lf 5435957261) (lf 102263910252602) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 1008900880973873196) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 1117009263874359380) (lf 123709085573325) (lf 123709085573325)) (node (lf 115457101795695841518534718) (lf 7010501415318493364236) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 48929945346069) (lf 9150287705672744402968) (lf 48929945346069) (lf 48929945346069)) (node (lf 11585104751532957909018) (lf 900825483422728246) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869909) (lf 1130534357749841932) (lf 6241869909) (lf 6241869909)) (node (lf 3227943) (lf 909808494495481876) (lf 3227943) (lf 3227943))) (node (node (lf 12819095703) (lf 85769020833820) (lf 12819095703) (lf 12819095703)) (node (lf 1663171) (lf 8265042167208377647162) (lf 1663171) (lf 1663171)) (node (lf 108203214782563847118798886) (lf 1130525563669954602) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 855774095059959844) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1138699) (lf 85771235835932) (lf 936859779073704010) (lf 1138699)) (node (lf 102816082649251) (lf 112155286749224) (lf 102816082649251) (lf 102816082649251)) (node (lf 51132727140421) (lf 1008916276150272072) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859795) (lf 828755799051681800) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 105562445430848) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 864785694911365164) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916739) (lf 136347898544218) (lf 14295916739) (lf 14295916739)) (node (lf 3449251) (lf 936849886958714892) (lf 3449251) (lf 3449251))) (node (node (lf 828746454143238280) (lf 83569997692952) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12684992669) (lf 109959619084342) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393756454942) (lf 1130496975025029142) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375413) (lf 792716003695263766) (lf 3375413) (lf 3375413))) (node (node (lf 1008893188419813520) (lf 1008892084880850972) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 14295802051) (lf 12482986042) (lf 14295802051) (lf 14295802051)) (node (lf 66527500755017) (lf 138004280049768) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408225) (lf 1044936279760633894) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 909818390100131878) (lf 155653)) (node (lf 1335331) (lf 7084387479601361141788) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 9150593969139103825978) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196222757367775272) (lf 138001460691006) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1155211) (lf 3624206347) (lf 1071971067906162768) (lf 1155211)) (node (lf 837765199679471754) (lf 864793387331960872) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100344827939109294114947140) (lf 1117002666804592712) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523817079) (lf 8560081958509419560968) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 112159514902604) (lf 10403094675) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 900814490588217388) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369429) (lf 15033253984) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211529) (lf 909804096448970764) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 7527109335172172431384) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356211743) (lf 112157300195382) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321423) (lf 1130517865746268182) (lf 15101321423) (lf 15101321423)) (node (lf 3522869) (lf 855766398478565398) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335435) (lf 3359091) (lf 999892582073565226) (lf 1335435)) (node (lf 8338730055520019054755) (lf 9150449837458353291292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 112163071557696) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261609034) (lf 138004682096728) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112711552966797) (lf 11543085063) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 1008918473160097832) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027648652) (lf 8486511192379956658252) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 140754200477880) (lf 8191291192222633558024) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5704425477) (lf 136347495645195) (lf 5704425477) (lf 5704425477)) (node (lf 12550824083) (lf 1008900880974168108) (lf 12550824083) (lf 12550824083)) (node (lf 2023575) (lf 1130485978969063432) (lf 2023575) (lf 2023575)) (node (lf 3326223) (lf 7010456383720266088468) (lf 3326223) (lf 3326223))) (node (node (lf 1279038238836817932) (lf 7822338305145354944536) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015844126878) (lf 8456454198) (lf 105015844126878) (lf 105015844126878)) (node (lf 6913024067) (lf 1130534358689366042) (lf 6913024067) (lf 6913024067)) (node (lf 3375425) (lf 7231979445490303877146) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 1071961177267748926) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 954848890023739420) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012041) (lf 1008911878103760960) (lf 15638012041) (lf 15638012041)) (node (lf 13503584176538450182190) (lf 7231790284410349322248) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1695889) (lf 1138742) (lf 1695889) (lf 1695889)) (node (lf 8707709974640019669132) (lf 15435874344) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1958095) (lf 14227816532) (lf 1958095) (lf 1958095)) (node (lf 2105533) (lf 8559955859918876213260) (lf 2105533) (lf 2105533))) (node (node (lf 30238650327059) (lf 16643981323) (lf 30238650327059) (lf 30238650327059)) (node (lf 12886417560) (lf 864793387331960886) (lf 12886417560) (lf 12886417560)) (node (lf 52233044189259) (lf 1130484879725854732) (lf 52233044189259) (lf 52233044189259)) (node (lf 3277083) (lf 909828289731313684) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 10201415704) (lf 6375596059) (lf 6375596059)) (node (lf 17248559289) (lf 7379562422871689527354) (lf 17248559289) (lf 17248559289)) (node (lf 129757943185604) (lf 137999850078246) (lf 129757943185604) (lf 129757943185604)) (node (lf 3293515) (lf 7453250307880231714852) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40134926082057) (lf 83568923705351) (lf 1071984267011932264) (lf 40134926082057)) (node (lf 57727649128457) (lf 136349911810076) (lf 57727649128457) (lf 57727649128457)) (node (lf 927853687049044106) (lf 954873079279550536) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 828752500516749320) (lf 811091) (lf 811091))) (node (node (lf 1187981) (lf 12483387450) (lf 1187981) (lf 1187981)) (node (lf 16040468655) (lf 7084387488397454164012) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322191048) (lf 123152416637018) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3162371) (lf 828753600296828940) (lf 3162371) (lf 3162371))) (node (node (lf 1261056275853246472) (lf 7084324427007554584600) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015911211163) (lf 105560230330422) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321693) (lf 1130500273425743892) (lf 6510321693) (lf 6510321693)) (node (lf 3162411) (lf 6272586621870053474326) (lf 3162411) (lf 3162411))) (node (node (lf 12953313433) (lf 7822194192156302082076) (lf 12953313433) (lf 12953313433)) (node (lf 46734412128323) (lf 918836584605384762) (lf 46734412128323) (lf 46734412128323)) (node (lf 16040927463) (lf 1130511270421233712) (lf 16040927463) (lf 16040927463)) (node (lf 3342681) (lf 828755801064947750) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155659) (lf 3359083) (lf 999890383050309670) (lf 155659)) (node (lf 3422871587) (lf 8264979100320919928860) (lf 3422871587) (lf 3422871587)) (node (lf 13758931077) (lf 1116994970223198266) (lf 13758931077) (lf 13758931077)) (node (lf 16712016073) (lf 1130514570298343492) (lf 16712016073) (lf 16712016073))) (node (node (lf 1155085) (lf 123154631229480) (lf 1155085) (lf 1155085)) (node (lf 59926672416811) (lf 12482723880) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724082885) (lf 1117002667207360584) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800631) (lf 909828288926007304) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 112159515197516) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 8265060173910305767468) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544200349672429731860) (lf 15033417824) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3326217) (lf 999876089399148556) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 837753102030815256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705583) (lf 116554273030198) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 1130493676758532122) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473719) (lf 999881586957287446) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597603) (lf 3506547) (lf 101166881636400) (lf 1597603)) (node (lf 3020234789) (lf 900805693421453340) (lf 3020234789) (lf 3020234789)) (node (lf 48933166948361) (lf 8486457142587358347328) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176132714901618730) (lf 6051162634893771505672) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 7527046286980976582794) (lf 102258474139655) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460059277) (lf 1008922871206674472) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 1008918475173527628) (lf 7449747535) (lf 7449747535)) (node (lf 1007723) (lf 5682263784414951669772) (lf 1007723) (lf 1007723))) (node (node (lf 117108525670547) (lf 9329164378) (lf 117108525670547) (lf 117108525670547)) (node (lf 20669939732) (lf 8486511174787770613804) (lf 20669939732) (lf 20669939732)) (node (lf 53332287332377) (lf 1130496974085505032) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 7674584206371291693076) (lf 3162391) (lf 3162391))) (node (node (lf 1279072873654419468) (lf 116558433779736) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 21475369008) (lf 1117015860944044086) (lf 21475369008) (lf 21475369008)) (node (lf 13060772241828601151522) (lf 138001058660388) (lf 13060772241828601151522) (lf 13060772241828601151522)) (node (lf 3506497) (lf 8191210137324945391642) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 1044942878038360132) (lf 13221568645)) (node (lf 15436406946) (lf 1008892084881145884) (lf 15436406946) (lf 15436406946)) (node (lf 128107132035209) (lf 105561572851776) (lf 128107132035209) (lf 128107132035209)) (node (lf 110621361574202983892762670) (lf 8559955857719852957704) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433759) (lf 8456159243) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 16643981352) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412365) (lf 1008922871877861460) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826975227967) (lf 6493929530858903093260) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10256632915856673923078) (lf 1138814) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 136352328261784) (lf 102260621656118) (lf 136352328261784) (lf 136352328261784)) (node (lf 52232909840411) (lf 1130494775330652172) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 7453340371076686266388) (lf 3440925) (lf 3440925))) (node (node (lf 1302683) (lf 85765531172892) (lf 1302683) (lf 1302683)) (node (lf 5033730115) (lf 8486367067296275890234) (lf 5033730115) (lf 5033730115)) (node (lf 129757942939812) (lf 1130500274902138922) (lf 129757942939812) (lf 129757942939812)) (node (lf 3490125) (lf 7010555471708161441828) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760605869319544422404) (lf 85771235426332) (lf 936853182003937342) (lf 79791760605869319544422404)) (node (lf 58827831877675) (lf 864785690750451752) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 109958277054536) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 828753600028393480) (lf 2056439) (lf 2056439))) (node (node (lf 11879456905) (lf 954868683447631936) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 837764095804915756) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322158224) (lf 15435874394) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3227907) (lf 765688908372852748) (lf 3227907) (lf 3227907))) (node (node (lf 10268893321) (lf 8486276976612030644248) (lf 10268893321) (lf 10268893321)) (node (lf 9224218816401005428890) (lf 918844280247222326) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826911) (lf 1130514567077117972) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 6272631657866327261206) (lf 3309867) (lf 3309867))) (node (node (lf 15100780697) (lf 94568469331996) (lf 15100780697) (lf 15100780697)) (node (lf 11953832472922519257092) (lf 954865381624414266) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911075) (lf 1130525564072607792) (lf 16040911075) (lf 16040911075)) (node (lf 3473755) (lf 8560081975002093977638) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548883) (lf 3539307) (lf 792726998811541546) (lf 548883)) (node (lf 11476967587) (lf 7379562406379015110684) (lf 11476967587) (lf 11476967587)) (node (lf 1695945) (lf 1116994970625966138) (lf 1695945) (lf 1695945)) (node (lf 61030211084331) (lf 138002265997386) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 80999653353768227677749252) (lf 1138728) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416805) (lf 105560230330408) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 116561923440716) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023655) (lf 1071957875511640072) (lf 2023655) (lf 2023655))) (node (node (lf 7748434236364146507923) (lf 14227767307) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995944592) (lf 918828890439909420) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295908548) (lf 15436071014) (lf 14295908548) (lf 14295908548)) (node (lf 3260685) (lf 6124994653782087483412) (lf 3260685) (lf 3260685))) (node (node (lf 711654513434574986) (lf 864774699795087384) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96114251522628260181950494) (lf 14227767350) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457348688) (lf 138001058578458) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440955) (lf 828753601236353050) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 8560145030894435418160) (lf 1409359877)) (node (lf 11611185315) (lf 7822338307344378200092) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874249) (lf 954868682575216704) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315497005) (lf 630578720528236552) (lf 7315497005) (lf 7315497005))) (node (node (lf 253963) (lf 112155286749195) (lf 253963) (lf 253963)) (node (lf 103915728511117) (lf 123151745499176) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 1117004865827848268) (lf 14027448523) (lf 14027448523)) (node (lf 1007725) (lf 6493920523659648335884) (lf 1007725) (lf 1007725))) (node (node (lf 702645114753925252) (lf 1117015860944044043) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 34638307680279) (lf 1008900882987483180) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769417) (lf 1130511267736879112) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293463) (lf 7674593213570546450452) (lf 3293463) (lf 3293463))) (node (node (lf 86322065875085) (lf 1035911484024766488) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744825) (lf 1117019159478976566) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007363) (lf 1130525563267301412) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 999883785980543002) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 1044946176573243466) (lf 11074183301)) (node (lf 22542605918217) (lf 1008892085552283676) (lf 22542605918217) (lf 22542605918217)) (node (lf 50032947060803) (lf 7822338331533634011208) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040706222) (lf 675614716802023432) (lf 16040706222) (lf 16040706222))) (node (node (lf 1187857) (lf 918836587893719098) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 900814488306368556) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292496) (lf 126458065109076) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 14093884496544902529086) (lf 7010456379322219577356) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 86871620378770) (lf 7822122132363240767512) (lf 86871620378770) (lf 86871620378770)) (node (lf 34638576050203) (lf 12482723894) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357895706) (lf 1130514566540247052) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260709) (lf 7674728321559367811092) (lf 3260709) (lf 3260709))) (node (node (lf 10671579287) (lf 954848888546983964) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 864793391492759610) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365607) (lf 1130514568553513002) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342673) (lf 101166076330020) (lf 3342673) (lf 3342673)))) (node (node (node (lf 109960827576452) (lf 864776894657298443) (lf 7674755369545411149892) (lf 109960827576452)) (node (lf 90068884532267569981440010) (lf 94566456066088) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 1008916274808094792) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 747672310840082440) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 12886040640) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 864785693569187884) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 8456585306) (lf 5704933443) (lf 5704933443)) (node (lf 3318163) (lf 855785093665898508) (lf 3318163) (lf 3318163))) (node (node (lf 12416393365) (lf 864774695634255896) (lf 12416393365) (lf 12416393365)) (node (lf 12685107357) (lf 109958276907062) (lf 12685107357) (lf 12685107357)) (node (lf 69825498701855) (lf 1130488178931875862) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211569) (lf 747680007421476886) (lf 3211569) (lf 3211569))) (node (node (lf 15100747921) (lf 918820090991263772) (lf 15100747921) (lf 15100747921)) (node (lf 13490495683) (lf 954865384040333370) (lf 13490495683) (lf 13490495683)) (node (lf 16577781927) (lf 138002266783818) (lf 16577781927) (lf 16577781927)) (node (lf 3277151) (lf 936849888703545382) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1044936280029069354) (lf 1204357)) (node (lf 12013854883) (lf 8265006121918684200988) (lf 12013854883) (lf 12013854883)) (node (lf 1892547) (lf 7822338327135587500096) (lf 1892547) (lf 1892547)) (node (lf 61030076801099) (lf 114357464399952) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 112711552868493) (lf 954857684640038923) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068532859376786292772) (lf 1008916274136809512) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1062963875027697860) (lf 112157300310092) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 206716307161176) (lf 882780299661443080) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 46731190542357) (lf 9329000538) (lf 46731190542357) (lf 46731190542357)) (node (lf 417827) (lf 954857686116761644) (lf 417827) (lf 417827)) (node (lf 1827027) (lf 136347898544234) (lf 1827027) (lf 1827027)) (node (lf 3211535) (lf 7010438369321756573716) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 8265042148516679974936) (lf 1286173) (lf 1286173)) (node (lf 105565935583406) (lf 126450683035702) (lf 105565935583406) (lf 105565935583406)) (node (lf 17248821457) (lf 1130517866014703642) (lf 17248821457) (lf 17248821457)) (node (lf 3244351) (lf 792718202718519322) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 999895880608448560) (lf 2483134469)) (node (lf 56628540153895) (lf 9150503880653881835548) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638012101) (lf 1116998268757950528) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 6124985639985762959368) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 123154631229494) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 6936768500368374268044) (lf 123152416636968) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695947) (lf 1117004866230616140) (lf 1695947) (lf 1695947)) (node (lf 2105595) (lf 7453151215494289850380) (lf 2105595) (lf 2105595))) (node (node (lf 954848892909928580) (lf 868363) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503578646) (lf 94566456573996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691792317210304249880) (lf 1130525561388253192) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3522841) (lf 7674638249566820237332) (lf 3522841) (lf 3522841))) (node (node (lf 846763051944411276) (lf 83571340165144) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559225) (lf 8456585270) (lf 12953559225) (lf 12953559225)) (node (lf 15906709701) (lf 138001058676774) (lf 15906709701) (lf 15906709701)) (node (lf 3424585) (lf 828753601907441700) (lf 3424585) (lf 3424585)))) (node (node (node (lf 188423) (lf 105562444922887) (lf 1071971072872398928) (lf 188423)) (node (lf 57727112241161) (lf 126454307012636) (lf 57727112241161) (lf 57727112241161)) (node (lf 99739700883462732043010058) (lf 112163608428616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 693629115311538184) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 1008908580441292858) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 94565113970732) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573321) (lf 116556689129556) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018081) (lf 738667310608580620) (lf 17249018081) (lf 17249018081))) (node (node (lf 48929945346057) (lf 702645113209454616) (lf 48929945346057) (lf 48929945346057)) (node (lf 11585104751532957843482) (lf 918839882200645686) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869901) (lf 1130485979774369812) (lf 6241869901) (lf 6241869901)) (node (lf 3260711) (lf 936830092259754004) (lf 3260711) (lf 3260711))) (node (node (lf 14966841503) (lf 10469310492) (lf 14966841503) (lf 14966841503)) (node (lf 1728707) (lf 900822187169611834) (lf 1728707) (lf 1728707)) (node (lf 13208400238713586335782) (lf 1130531061228175402) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3490133) (lf 8781505953182282924068) (lf 3490133) (lf 3490133)))) (node (node (node (lf 106507) (lf 1008892087766876188) (lf 999910174259609674) (lf 106507)) (node (lf 6862972516324592599178) (lf 6040240168) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928820162629) (lf 126457259802696) (lf 59928820162629) (lf 59928820162629)) (node (lf 1859763) (lf 828759097586614280) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 918844284475113544) (lf 1812127763) (lf 1812127763)) (node (lf 26941055115281) (lf 7527172396562072010796) (lf 26941055115281) (lf 26941055115281)) (node (lf 14295916691) (lf 1035951066711900256) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 101164465717260) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 10200989720) (lf 1269787) (lf 1269787)) (node (lf 864795044787617948) (lf 954875276826345526) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12913288357932669026334) (lf 1130500273559961622) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3391797) (lf 855785094336987158) (lf 3391797) (lf 3391797))) (node (node (lf 1008911880251736216) (lf 85769020948508) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 117111747322053) (lf 1116994970223067194) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500754985) (lf 138004682702958) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440993) (lf 1071957877524906022) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 936839987864404006) (lf 286725)) (node (lf 2617548835) (lf 7379535384781250838556) (lf 2617548835) (lf 2617548835)) (node (lf 13490495621) (lf 1008908579568877626) (lf 13490495621) (lf 13490495621)) (node (lf 16712016103) (lf 1130525565012131902) (lf 16712016103) (lf 16712016103))) (node (node (lf 1269899) (lf 9328574504) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 102260621656104) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 109959619362888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121147495) (lf 8781442887394336833544) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 112159515033676) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 109962706092076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51133264076821) (lf 1117015860944126048) (lf 51133264076821) (lf 51133264076821)) (node (lf 3227913) (lf 8781559983183671934988) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 7822257240352062128152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 13690830902) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321375) (lf 137998776336406) (lf 15101321375) (lf 15101321375)) (node (lf 3359031) (lf 8191210135125922136086) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3391859) (lf 855785096081817648) (lf 1597579)) (node (lf 1351717) (lf 864776898818342940) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 918839885556187200) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176133265261609002) (lf 1130534363252768862) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 6346382602072256233604) (lf 11543085067) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 13690830888) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 1008918473831350348) (lf 1695823) (lf 1695823)) (node (lf 136905708339384) (lf 999873890375893000) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 83418980732527781374738436) (lf 136348770959450) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102266595197074) (lf 94565114265644) (lf 102266595197074) (lf 102266595197074)) (node (lf 135254830104726) (lf 1130488177992351752) (lf 135254830104726) (lf 135254830104726)) (node (lf 3178773) (lf 693635712381304852) (lf 3178773) (lf 3178773))) (node (node (lf 1279072873654468628) (lf 8486421091800106762264) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1581121) (lf 1035951066443415606) (lf 1581121) (lf 1581121)) (node (lf 6913024035) (lf 1130494776941264932) (lf 6913024035) (lf 6913024035)) (node (lf 3408193) (lf 7453340374375221149722) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 909834889216999492) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 116558702215196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035269) (lf 126456722931776) (lf 128107132035269) (lf 128107132035269)) (node (lf 13503516619794991923246) (lf 7453151213295266594824) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 136347495350279) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488437388) (lf 868392) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845519) (lf 1117009263874228308) (lf 16040845519) (lf 16040845519)) (node (lf 1941693) (lf 8781316788803793485836) (lf 1941693) (lf 1941693))) (node (node (lf 84022336846697872777953286) (lf 16644137080) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16644571321) (lf 900822184887795766) (lf 16644571321) (lf 16644571321)) (node (lf 52233044189211) (lf 1130485979237498892) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293467) (lf 936849887495585812) (lf 3293467) (lf 3293467))) (node (node (lf 4228112407) (lf 83571340296216) (lf 4228112407) (lf 4228112407)) (node (lf 17248559281) (lf 7527136375461634375738) (lf 17248559281) (lf 17248559281)) (node (lf 129757943185572) (lf 1130525563401519142) (lf 129757943185572) (lf 129757943185572)) (node (lf 3342667) (lf 765702102512386084) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79790579942186610048679940) (lf 83572212580376) (lf 882809986475393086) (lf 79790579942186610048679940)) (node (lf 10920940892388331929636) (lf 10470015004) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 927853687049044106) (lf 116561655005256) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 738665111585325064) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 102263037575175) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 7379535393577343860780) (lf 11745452199) (lf 11745452199)) (node (lf 8265082710607389065360) (lf 15033172058) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3187075) (lf 747674509863337996) (lf 3187075) (lf 3187075))) (node (node (lf 10268893333) (lf 7379472332187444281368) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029098) (lf 12885426230) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241820749) (lf 101165002874900) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 7010456384819777716246) (lf 3195179) (lf 3195179))) (node (node (lf 15100797081) (lf 774704903854850076) (lf 15100797081) (lf 15100797081)) (node (lf 46734412161093) (lf 918836585679126586) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 1130514568956166192) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359067) (lf 828759099599880230) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3391851) (lf 1044926379995103270) (lf 286731)) (node (lf 3422904355) (lf 102265050841116) (lf 3422904355) (lf 3422904355)) (node (lf 14295801989) (lf 102263037968442) (lf 14295801989) (lf 14295801989)) (node (lf 136355080093896) (lf 1130525565414785092) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 24740152582149) (lf 126453166161960) (lf 24740152582149) (lf 24740152582149)) (node (lf 24741897609229) (lf 1116994970222805032) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 954875277229064268) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986798647) (lf 936849886690279432) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 116554273030155) (lf 14161207443) (lf 14161207443)) (node (lf 105564995961004) (lf 918828889097732140) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544200348022960848916) (lf 1117015861346893920) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3178765) (lf 1044912086343942156) (lf 3178765) (lf 3178765))) (node (node (lf 102815008792731) (lf 7822284261949826400280) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216705567) (lf 1008922871206674486) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332555800657) (lf 1130494776270176282) (lf 53332555800657) (lf 53332555800657)) (node (lf 3522871) (lf 6272631660065350516762) (lf 3522871) (lf 3522871)))) (node (node (node (lf 873787397950750852) (lf 3252619) (lf 1044936280431722544) (lf 873787397950750852)) (node (lf 2751766533) (lf 8265042150715703230492) (lf 2751766533) (lf 2751766533)) (node (lf 57729259970569) (lf 954868681233039424) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 6124949611188743929864) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 102263909990454) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 116555346772008) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 126457528238156) (lf 6375989323) (lf 6375989323)) (node (lf 1007707) (lf 6051198665889813790732) (lf 1007707) (lf 1007707))) (node (node (lf 117108525703317) (lf 123154631311456) (lf 117108525703317) (lf 117108525703317)) (node (lf 169328146415636) (lf 1008900881645305900) (lf 169328146415636) (lf 169328146415636)) (node (lf 66526426865737) (lf 1130500272620437512) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 6494001592850987663380) (lf 3211543) (lf 3211543))) (node (node (lf 10537361557) (lf 9150539907251877609496) (lf 10537361557) (lf 10537361557)) (node (lf 12953575613) (lf 123153758814262) (lf 12953575613) (lf 12953575613)) (node (lf 1892579) (lf 1130507971080994852) (lf 1892579) (lf 1892579)) (node (lf 3522881) (lf 7674728324857902694426) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 1071964475802632260) (lf 10000375941)) (node (lf 15436464295) (lf 10469720092) (lf 15436464295) (lf 15436464295)) (node (lf 1044949476249731208) (lf 136352327729216) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040902862) (lf 6493929528659879837704) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695903) (lf 9329164342) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 1032232) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 123159530176596) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975096895) (lf 675616915825278988) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10256632915856606773254) (lf 136348771008632) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261784) (lf 1008908577555300406) (lf 136352328261784) (lf 136352328261784)) (node (lf 50033349713947) (lf 1130496974353940492) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 7674701299961603538964) (lf 3490077) (lf 3490077))) (node (node (lf 1302679) (lf 837755296490520604) (lf 1302679) (lf 1302679)) (node (lf 5570650179) (lf 864793390150582330) (lf 5570650179) (lf 5570650179)) (node (lf 1892455) (lf 138001058709546) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 792723700276658212) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760605869320014209030) (lf 85771235541020) (lf 8781587032269226901566) (lf 79791760605869320014209030)) (node (lf 90067113590792198824411146) (lf 94564040146984) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 13422510152) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 7010510420318724866056) (lf 2023651) (lf 2023651))) (node (node (lf 14026940553) (lf 105559156588555) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 102266124582956) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229187940496) (lf 1117019159478976602) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3252619) (lf 8560054939110678544396) (lf 3252619) (lf 3252619))) (node (node (lf 12416393367) (lf 94568200896536) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 954873077803057206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034767) (lf 1130517865612050452) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326251) (lf 6493992586751244533782) (lf 3326251) (lf 3326251))) (node (node (lf 12953297041) (lf 837755296490635292) (lf 12953297041) (lf 12953297041)) (node (lf 11953868501719538221060) (lf 8265096210403906191418) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504007335) (lf 1130531061630828592) (lf 15504007335) (lf 15504007335)) (node (lf 3490139) (lf 855785095410728998) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548899) (lf 3162479) (lf 8560081977201117233194) (lf 548899)) (node (lf 12013838499) (lf 7527136358968959959068) (lf 12013838499) (lf 12013838499)) (node (lf 15503843529) (lf 109964048269376) (lf 15503843529) (lf 15503843529)) (node (lf 59930565173323) (lf 1130525565817438282) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 81000833945388945089052676) (lf 8456044555) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416781) (lf 12885426216) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724033677) (lf 9150539935839179931724) (lf 114912724033677) (lf 114912724033677)) (node (lf 2039929) (lf 855758701897170952) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 116556688949259) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 954857685043019820) (lf 1466419) (lf 1466419)) (node (lf 14295908500) (lf 1117019159881777254) (lf 14295908500) (lf 14295908500)) (node (lf 3293453) (lf 6272568606372032331796) (lf 3293453) (lf 3293453))) (node (node (lf 837756402579759242) (lf 7527172385566955733016) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115691405487) (lf 1117009263874179126) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401323098192) (lf 1130507970409906202) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3506491) (lf 6494019610548032061466) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 909823887658270768) (lf 2483101701)) (node (lf 11611185285) (lf 8265060165114212745244) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745161) (lf 1008911876090445888) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941709) (lf 8559919828922833928200) (lf 1941709) (lf 1941709))) (node (node (lf 647175) (lf 112159514787894) (lf 647175) (lf 647175)) (node (lf 130304007577741) (lf 7114276904) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712335) (lf 112158642618444) (lf 1712335) (lf 1712335)) (node (lf 1007709) (lf 828743704692031500) (lf 1007709) (lf 1007709))) (node (node (lf 7822122132367603810436) (lf 123153758814219) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638307581975) (lf 126455380754476) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287234073) (lf 1130514566271811592) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326231) (lf 747678907909849108) (lf 3326231) (lf 3326231))) (node (node (lf 10537312397) (lf 83569997987864) (lf 10537312397) (lf 10537312397)) (node (lf 12953575601) (lf 126452293746742) (lf 12953575601) (lf 12953575601)) (node (lf 15504007331) (lf 1130534359360454692) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 1071941381092212762) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 114361558040656) (lf 13221666949)) (node (lf 57727112241189) (lf 123155772080156) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979623499) (lf 918844281186779208) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 6272586614173472079880) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1140957193) (lf 954865381221548043) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 918828887084285996) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502259728) (lf 1035944470984310868) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 14093884496544902398014) (lf 7453178237092054122508) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1253401) (lf 8486204919017992585240) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 1116994970222805046) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584816600607743361050) (lf 1130517865075179532) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162407) (lf 882786896731209748) (lf 3162407) (lf 3162407))) (node (node (lf 12819095707) (lf 85767947091996) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 7822320309438543102010) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780391) (lf 1130517867088445482) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375445) (lf 1044936279626416164) (lf 3375445) (lf 3375445)))) (node (node (node (lf 109961364447364) (lf 864776899690758172) (lf 8191291225207982391364) (lf 109961364447364)) (node (lf 102816082665643) (lf 102258474139688) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928551710789) (lf 123158724870216) (lf 59928551710789) (lf 59928551710789)) (node (lf 2056403) (lf 8560036922513145774088) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 1116998270033264704) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 105564659515436) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704933395) (lf 16643981402) (lf 5704933395) (lf 5704933395)) (node (lf 3350935) (lf 882806691430170636) (lf 3350935) (lf 3350935))) (node (node (lf 101715094446217) (lf 918817891968008216) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 13422362678) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 1130493676490096662) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244337) (lf 6494019608349008805910) (lf 3244337) (lf 3244337))) (node (node (lf 15101075609) (lf 954848888547098652) (lf 15101075609) (lf 15101075609)) (node (lf 117111747289283) (lf 1008908577555562554) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394278) (lf 138002669437008) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 101166210547750) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 855777393594843178) (lf 1335429)) (node (lf 15235080355) (lf 8486367050803601473564) (lf 15235080355) (lf 15235080355)) (node (lf 1892559) (lf 8265060184905422045248) (lf 1892559) (lf 1892559)) (node (lf 61030076801067) (lf 1130525566220091472) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 95118293049477) (lf 94567328858156) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532857727317475340) (lf 109958276907048) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 936861435992506508) (lf 13690945612) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 206716307046488) (lf 7674755336560062316552) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5704458261) (lf 737291) (lf 5704458261) (lf 5704458261)) (node (lf 417811) (lf 116559775957036) (lf 417811) (lf 417811)) (node (lf 1728663) (lf 16644030584) (lf 1728663) (lf 1728663)) (node (lf 3244303) (lf 675621313871790100) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 900803495471939608) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935583390) (lf 7114276918) (lf 105565935583390) (lf 105565935583390)) (node (lf 140752589668560) (lf 137999044771866) (lf 140752589668560) (lf 140752589668560)) (node (lf 3277119) (lf 855785094605422618) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 1044931877553242160) (lf 4630618117)) (node (lf 56628540203047) (lf 918820094346887196) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495625) (lf 105561572720704) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324327) (lf 6493920521460625080328) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187979) (lf 7113981963) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486564) (lf 15033172008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972619) (lf 1008922871206723668) (lf 14966972619) (lf 14966972619)) (node (lf 2056429) (lf 7674512144379207122956) (lf 2056429) (lf 2056429))) (node (node (lf 954848893111279748) (lf 1138794) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11437512780695877238806) (lf 136350985551916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691900407449987481624) (lf 1130531058946473992) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3162395) (lf 792714904183635988) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 1008889886529028120) (lf 1302559) (lf 1302559)) (node (lf 12953559217) (lf 16643981366) (lf 12953559217) (lf 12953559217)) (node (lf 15906709669) (lf 1130507971215212582) (lf 15906709669) (lf 15906709669)) (node (lf 3162443) (lf 747687704002871332) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 702645114081869848) (lf 122058139484248) (lf 319495)) (node (lf 26940786647049) (lf 10469851164) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 9150503904843137646664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 6125057697579801018376) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 102263910383674) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 11543167020) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556937) (lf 136353669906516) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018049) (lf 8560027917512914272268) (lf 17249018049) (lf 17249018049))) (node (node (lf 48929945329673) (lf 837753097467265048) (lf 48929945329673) (lf 48929945329673)) (node (lf 11585104749883086422042) (lf 954868679756480566) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869853) (lf 1130488178797658132) (lf 6241869853) (lf 6241869853)) (node (lf 3309863) (lf 8560226080294565445652) (lf 3309863) (lf 3309863))) (node (node (lf 10671595673) (lf 85770363011100) (lf 10671595673) (lf 10671595673)) (node (lf 1859779) (lf 109963645616186) (lf 1859779) (lf 1859779)) (node (lf 13208400242012188368934) (lf 1130534359763107882) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3539285) (lf 909817290588504100) (lf 3539285) (lf 3539285)))) (node (node (node (lf 221195) (lf 85771235967004) (lf 1044946171204403274) (lf 221195)) (node (lf 783720904639398026) (lf 7113981992) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 9150620998433449492552) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 7010555456314998652936) (lf 1728691) (lf 1728691))) (node (node (lf 3422773267) (lf 109960491647048) (lf 3422773267) (lf 3422773267)) (node (lf 35737416605713) (lf 7822320301741961707564) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728707) (lf 126458870415456) (lf 1728707) (lf 1728707)) (node (lf 3547567) (lf 7453340366678639755276) (lf 3547567) (lf 3547567))) (node (node (lf 50029859676187) (lf 83571339870232) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 112156226453558) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 138001058545686) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424565) (lf 909828289865531414) (lf 3424565) (lf 3424565))) (node (node (lf 1008911880251736208) (lf 10469425180) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13758963909) (lf 102263037837370) (lf 13758963909) (lf 13758963909)) (node (lf 57731273269289) (lf 1130511271360757822) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490145) (lf 8560145025396877279270) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 8560226090190170095654) (lf 548869)) (node (lf 2885984291) (lf 7822257242551085383708) (lf 2885984291) (lf 2885984291)) (node (lf 14295867589) (lf 1035930177333149754) (lf 14295867589) (lf 14295867589)) (node (lf 15638257865) (lf 1130531062570352702) (lf 15638257865) (lf 15638257865))) (node (node (lf 1400971) (lf 102263909990440) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 1008908577555300392) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939107644646129676) (lf 136352864600136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121147447) (lf 855785093397463048) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 13690830859) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681310224) (lf 9150485875051465343020) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48933972254741) (lf 123153758896224) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 936825694213242892) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 837753099614896152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 1117004865827602486) (lf 69823350956063) (lf 69823350956063)) (node (lf 123160269275294) (lf 1130525562327777302) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408183) (lf 909809594007109654) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3424627) (lf 882806693846089776) (lf 1335443)) (node (lf 2751766563) (lf 7527172387765978988572) (lf 2751766563) (lf 2751766563)) (node (lf 44535120437257) (lf 954868680159297600) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261412394) (lf 1130534363923857512) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7526974222789667537028) (lf 11543863340) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460059301) (lf 1117004865827602472) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465227) (lf 123158993305676) (lf 5436465227) (lf 5436465227)) (node (lf 2056315) (lf 1044909887320686600) (lf 2056315) (lf 2056315))) (node (node (lf 86321931657363) (lf 8456454151) (lf 86321931657363) (lf 86321931657363)) (node (lf 3422855189) (lf 11543461932) (lf 3422855189) (lf 3422855189)) (node (lf 53332287332425) (lf 1130493675550572552) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195157) (lf 6125057704176870785044) (lf 3195157) (lf 3195157))) (node (node (lf 1279072873654468620) (lf 112160387203096) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 175926223028272) (lf 123152416636982) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181459523) (lf 1130496975964553252) (lf 7181459523) (lf 7181459523)) (node (lf 3440961) (lf 7674701303260138422298) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 936856486981271620) (lf 10000343173)) (node (lf 11678310562) (lf 9150539909450900865052) (lf 11678310562) (lf 11678310562)) (node (lf 114912455598217) (lf 1035933475868033088) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503584176538449985582) (lf 7674512142180183867400) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433739) (lf 136347495350283) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 136347495776296) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 116556688998484) (lf 1712209) (lf 1712209)) (node (lf 140754267504828) (lf 6051207673089068548108) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10256524826167014998022) (lf 1032199) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136352328261784) (lf 918836583665713206) (lf 136352328261784) (lf 136352328261784)) (node (lf 51133398212635) (lf 1130488178260787212) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375389) (lf 101165002588180) (lf 3375389) (lf 3375389))) (node (node (lf 6375596055) (lf 136349643374616) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595545776) (lf 7822284280641524072506) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 127558517031076) (lf 1130531060959739942) (lf 127558517031076) (lf 127558517031076)) (node (lf 3375437) (lf 8560054952304818077732) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79791760533807327459983364) (lf 10200743947) (lf 909831584239665214) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 1116978477951549468) (lf 1400875) (lf 1400875)) (node (lf 113263389532298) (lf 9150539933640156676168) (lf 113263389532298) (lf 113263389532298)) (node (lf 679987) (lf 8560027915313891016712) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 102263037575179) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 7527109346167288709164) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 1117015860944044122) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195139) (lf 8560036924712169029644) (lf 3195139) (lf 3195139))) (node (node (lf 84122774184073) (lf 7822194189957278826520) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029082) (lf 1116998268757737526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820701) (lf 138001058529300) (lf 6241820701) (lf 6241820701)) (node (lf 3244331) (lf 693636811892932630) (lf 3244331) (lf 3244331))) (node (node (lf 10537345169) (lf 8264916049926136627228) (lf 10537345169) (lf 10537345169)) (node (lf 46734412128261) (lf 112162668904506) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577798375) (lf 1130517867491098672) (lf 16577798375) (lf 16577798375)) (node (lf 3391835) (lf 7010555472807673069606) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3441003) (lf 8781695105466144456742) (lf 548875)) (node (lf 6644129827) (lf 9150422815860589019164) (lf 6644129827) (lf 6644129827)) (node (lf 7822338331541218279556) (lf 136351925076026) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030211084387) (lf 1130534361507938372) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 42334217707533) (lf 9329000488) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403964965) (lf 102263037575208) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 8265096220299510841420) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130791) (lf 101164197281800) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 116557561413716) (lf 12013756563) (lf 12013756563)) (node (lf 97318457409680) (lf 112161729380396) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544200349672429617172) (lf 15435907174) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3195149) (lf 1071933684510818316) (lf 3195149) (lf 3195149))) (node (node (lf 102814874558611) (lf 864774697379168280) (lf 102814874558611) (lf 102814874558611)) (node (lf 96111964126363120197550110) (lf 1035944469373550646) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12986944728738600517712) (lf 1130496975293464602) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359035) (lf 6493992588950267789338) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3375481) (lf 1071957878195994672) (lf 1089541)) (node (lf 3020201989) (lf 109961632350236) (lf 3020201989) (lf 3020201989)) (node (lf 57730333810761) (lf 116561118134336) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742797) (lf 6272523563778688778248) (lf 7315742797) (lf 7315742797))) (node (node (lf 253969) (lf 105562444922934) (lf 253969) (lf 253969)) (node (lf 103915728511141) (lf 14227767336) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731147) (lf 1035940072937799756) (lf 7449731147) (lf 7449731147)) (node (lf 1007675) (lf 6124985642184786214924) (lf 1007675) (lf 1007675))) (node (node (lf 117108257235077) (lf 15033171979) (lf 117108257235077) (lf 117108257235077)) (node (lf 20669825044) (lf 123156845821996) (lf 20669825044) (lf 20669825044)) (node (lf 48933972287513) (lf 138001058430984) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227927) (lf 828753600833699860) (lf 3227927) (lf 3227927))) (node (node (lf 10537361549) (lf 954846692342661144) (lf 10537361549) (lf 10537361549)) (node (lf 106115691389105) (lf 126450951569462) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859779) (lf 1130514568150859812) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 909811793030365210) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 936859785516154954) (lf 11074117765)) (node (lf 126455515504802) (lf 1116978477548650524) (lf 126455515504802) (lf 126455515504802)) (node (lf 1663051) (lf 12885934144) (lf 1663051) (lf 1663051)) (node (lf 16040902830) (lf 828744803935240200) (lf 16040902830) (lf 16040902830))) (node (node (lf 1695919) (lf 864793392365174842) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 837764092583657516) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 9150593983432754987092) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438225983) (lf 6051225687487578062860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10268893331) (lf 6862891440528599253016) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 1035930175722176566) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 1130500272888872972) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522845) (lf 855765298966937620) (lf 3522845) (lf 3522845))) (node (node (lf 1564831) (lf 864776894657396764) (lf 1564831) (lf 1564831)) (node (lf 6644392003) (lf 105565599039546) (lf 6644392003) (lf 6644392003)) (node (lf 61029942616163) (lf 1130507971483648042) (lf 61029942616163) (lf 61029942616163)) (node (lf 3211601) (lf 8560081973902582349860) (lf 3211601) (lf 3211601)))) (node (node (node (lf 83572548509828) (lf 837755301926486044) (lf 999903577189843006) (lf 83572548509828)) (node (lf 90068884478223274941366282) (lf 94565113888808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132727140427) (lf 1117002666804461640) (lf 51132727140427) (lf 51132727140427)) (node (lf 2023635) (lf 7231871349203642138632) (lf 2023635) (lf 2023635))) (node (node (lf 1450129) (lf 105562445135936) (lf 1450129) (lf 1450129)) (node (lf 16040583343) (lf 837764097147093036) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 868442) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 792710506137124876) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462601) (lf 774702707247513624) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559227) (lf 109957203165238) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701915) (lf 1130525562193559572) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457325) (lf 738672808166719510) (lf 3457325) (lf 3457325))) (node (node (lf 15100780689) (lf 864776894657511452) (lf 15100780689) (lf 15100780689)) (node (lf 11953868503918561476612) (lf 954865382698156090) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577847527) (lf 1130534360165761072) (lf 16577847527) (lf 16577847527)) (node (lf 3211615) (lf 882806693175001126) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244399) (lf 855785095679164458) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 7822284264148849655836) (lf 15235063971) (lf 15235063971)) (node (lf 1892553) (lf 9150485886046581620800) (lf 1892553) (lf 1892553)) (node (lf 59930565173291) (lf 1130531063375659082) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 81000834017446539126980612) (lf 837764092583575559) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 105561572507688) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 954875279644983372) (lf 130306155323533) (lf 130306155323533)) (node (lf 1693419988264484952) (lf 8560145008904202862600) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5704425491) (lf 116557561708628) (lf 5704425491) (lf 5704425491)) (node (lf 450611) (lf 8265096202707324796972) (lf 450611) (lf 450611)) (node (lf 117112082825364) (lf 16643981418) (lf 117112082825364) (lf 117112082825364)) (node (lf 3326221) (lf 6493929535256949604372) (lf 3326221) (lf 3326221))) (node (node (lf 837755303000948874) (lf 7822320290746845429784) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691405471) (lf 116556688949302) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321425) (lf 1130511268944838682) (lf 15101321425) (lf 15101321425)) (node (lf 3522875) (lf 7010528444612839030810) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 936845485422542896) (lf 4630585349)) (node (lf 94569074278532) (lf 918820093004709916) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101532535098593320968) (lf 105560230543424) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1941677) (lf 5534689829625983565832) (lf 1941677) (lf 1941677))) (node (node (lf 647199) (lf 116557561364534) (lf 647199) (lf 647199)) (node (lf 103915460010125) (lf 737320) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 136353133035596) (lf 14966989007) (lf 14966989007)) (node (lf 893021) (lf 7010429357724455305228) (lf 893021) (lf 893021))) (node (node (lf 954848893111279762) (lf 15435874315) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 65425170161687) (lf 11543593004) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526963769369) (lf 1130517864806744072) (lf 66526963769369) (lf 66526963769369)) (node (lf 3408153) (lf 8560036929110215540756) (lf 3408153) (lf 3408153))) (node (node (lf 12684861589) (lf 10201284632) (lf 12684861589) (lf 12684861589)) (node (lf 17248559295) (lf 868406) (lf 17248559295) (lf 17248559295)) (node (lf 15638225093) (lf 1130496976098770982) (lf 15638225093) (lf 15638225093)) (node (lf 3260741) (lf 6272640672762163413028) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 999913478834339920) (lf 13221798021)) (node (lf 26940786663433) (lf 9150593952646429409308) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979639883) (lf 8265060189303468556360) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 7010456377123196321800) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288473613) (lf 102260621656075) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 94564040228908) (lf 4228243495) (lf 4228243495)) (node (lf 114912858317001) (lf 14227947604) (lf 114912858317001) (lf 114912858317001)) (node (lf 14093884496544365527102) (lf 693631314334793740) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 13745439023113) (lf 85772107743256) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104751532957909034) (lf 102263037575222) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321755) (lf 1130525561656688652) (lf 6510321755) (lf 6510321755)) (node (lf 3211559) (lf 7674755343157132083220) (lf 3211559) (lf 3211559))) (node (node (lf 14966579355) (lf 1008892084880736284) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 900822186095870010) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012188368994) (lf 138000118513706) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3391829) (lf 7453340379872779288612) (lf 3391829) (lf 3391829)))) (node (node (node (lf 109961364504713) (lf 954848892238331932) (lf 1044942872669519940) (lf 109961364504713)) (node (lf 102815948431523) (lf 105557411676200) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 9150593976835685220424) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 6494019600652427411464) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 105561572507659) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622121) (lf 9150449846254446313516) (lf 35737416622121) (lf 35737416622121)) (node (lf 1745107) (lf 1032282) (lf 1745107) (lf 1745107)) (node (lf 3416479) (lf 909828289194442764) (lf 3416479) (lf 3416479))) (node (node (lf 12416393353) (lf 83568923951128) (lf 12416393353) (lf 12416393353)) (node (lf 12953559197) (lf 1117002666804314166) (lf 12953559197) (lf 12953559197)) (node (lf 69825364451359) (lf 1130494776001740822) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309873) (lf 765694405930991638) (lf 3309873) (lf 3309873))) (node (node (lf 864778000343957648) (lf 85767947206684) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 13758931139) (lf 102261695660090) (lf 13758931139) (lf 13758931139)) (node (lf 1908841) (lf 138003608961118) (lf 1908841) (lf 1908841)) (node (lf 3342687) (lf 999900283486847014) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 8781505956480817807402) (lf 1597573)) (node (lf 12013887651) (lf 864776897476165660) (lf 12013887651) (lf 12013887651)) (node (lf 126457663258818) (lf 8486421113790339317824) (lf 126457663258818) (lf 126457663258818)) (node (lf 61030076604459) (lf 1130534362313244752) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479093893) (lf 1008900883859898412) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 13422362664) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697804) (lf 1117004865827717196) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 141303956185273) (lf 909801897425715208) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946329093) (lf 1138778) (lf 1946329093) (lf 1946329093)) (node (lf 3959873587) (lf 9150539918246993887276) (lf 3959873587) (lf 3959873587)) (node (lf 2023647) (lf 1130480481410842632) (lf 2023647) (lf 2023647)) (node (lf 3260687) (lf 6125012668180596998164) (lf 3260687) (lf 3260687))) (node (node (lf 51129237069845) (lf 109961363914776) (lf 51129237069845) (lf 51129237069845)) (node (lf 864796144299262110) (lf 737334) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1859683) (lf 1130525562596212762) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 936849887898239002) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 909831590682116158) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 954848888949997596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638077641) (lf 1008911876761583680) (lf 15638077641) (lf 15638077641)) (node (lf 69826438324303) (lf 828743704423596040) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302673) (lf 9329000502) (lf 1302673) (lf 1302673)) (node (lf 8707655931444491223180) (lf 1117015860944044072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714443) (lf 1035944469373599828) (lf 16040714443) (lf 16040714443)) (node (lf 2056381) (lf 666609716570521612) (lf 2056381) (lf 2056381))) (node (node (lf 1237015) (lf 136348770959466) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 11543756844) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900403601361141784) (lf 1130534357481406472) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3195163) (lf 8560081965106489327636) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 123155503644696) (lf 2080595991) (lf 2080595991)) (node (lf 12953526449) (lf 1032246) (lf 12953526449) (lf 12953526449)) (node (lf 15637979301) (lf 1130514568285077542) (lf 15637979301) (lf 15637979301)) (node (lf 3195211) (lf 8560036937906308562980) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 837753102903230488) (lf 127555697705048) (lf 1122313)) (node (lf 57727649128485) (lf 1116978477548781596) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291233317385855918090) (lf 954873078205808712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1007699) (lf 6272631650169745866760) (lf 1007699) (lf 1007699))) (node (node (lf 5436219409) (lf 12482723847) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 1116987273641377836) (lf 11879702695) (lf 11879702695)) (node (lf 114912724066449) (lf 14228111444) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248821441) (lf 6272640659568023879692) (lf 17248821441) (lf 17248821441))) (node (node (lf 1261021641035644936) (lf 83569997578264) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105016045559979) (lf 105559156588598) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321749) (lf 1130494775867523092) (lf 6510321749) (lf 6510321749)) (node (lf 3326247) (lf 999880487445659668) (lf 3326247) (lf 3326247))) (node (node (lf 12953313437) (lf 7084324429206577840156) (lf 12953313437) (lf 12953313437)) (node (lf 14161633475) (lf 9150485882748046737466) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 138001058758704) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178841) (lf 999889283538681892) (lf 3178841) (lf 3178841)))) (node (node (node (lf 352267) (lf 10469212171) (lf 1071967769371279434) (lf 352267)) (node (lf 837765199746654346) (lf 442408) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 59928820162573) (lf 1035937873914544200) (lf 59928820162573) (lf 59928820162573)) (node (lf 1126035161941164210) (lf 7674638242969750470664) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5570256915) (lf 13422911560) (lf 5570256915) (lf 5570256915)) (node (lf 35737416572945) (lf 900814489514475564) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728659) (lf 9150621011627589025888) (lf 1728659) (lf 1728659)) (node (lf 3383707) (lf 855760900920426508) (lf 3383707) (lf 3383707))) (node (node (lf 50029725442067) (lf 7084387477402337886232) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 1008918473160097846) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357932668928030) (lf 1130507970141470742) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3473717) (lf 936849887629803542) (lf 3473717) (lf 3473717))) (node (node (lf 1008911880251703440) (lf 1116978477548355612) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 112713432342661) (lf 1008908578226700346) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500509225) (lf 1130514569895690302) (lf 66527500509225) (lf 66527500509225)) (node (lf 3514795) (lf 7674728331454972461094) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p35539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa1c6a45101808e4402912c03300c9488e41f870ea4434634181516b81be42e46e0509f8cd21ae484f88228dab45ac36a46ff8dfe213c89e521f8a42387290dc5211aad484607391a9809e0292376c081242201742908dd90d62070c37691a8a423034c06f80db01ae3754695921b1a991bb60ec85211bb2152c0e1808100ba464414286e90176034c06f80db01ae37546958d4d2426110490846e9850a020402e86b10e361c7437486ed0e7e1efc3ac8241002200548be83a3030e116c063819b08d602440558d4ca43b20fc3b2521b82d601148d351eba3d61d6290cc05d2411485e6df8d352412036c88552158e3220f43865213810601140525211a41e05ac038520f8d7e011402381baa34712cc8d146f581761bd4391520d8e3a02ea905c6f3060548261048240a347020c8d15207836a07da902c0270505480e1738282a4031ac41cd83b11bbd47fe25791fda21e37928c8c085232147ee4e089c90c7a270a8fcd10f1b3147de562826b151547d603280030289436602490d8860b037c25583048eef1ddc2558d368ee720fc3b951f3811212cc06851f1a3da02ea8f4d1e9017547be416872ea3db1cbc8f5c82d0e3947a638f90ff0289479e05d871d0dda1cbc0a64777859e478c182c0bb0e420c14379c6f30eed479603e807f1b1d478e06f80db1a6d47866c781bf1af1461e04181b5230d477e41e872aa377016c8dd51dd80ca462e05d918b0e01476e40d8742a3b30bac8c051d78d620ebc1cd51d585ce0e8a8d4d18f074a0e6a3aad1a90ea9474e0d791c0a3a320f43aa51cfa38a47228e6c83f0e7d472635f86bd0d620b04162808705ce47228e5c2c52393084c14151c781761cfc41f871aa38b073c35891c385c20ed41cf51c18d6246fe0428194a37b1b943808064a37703ec8dcc0bb236f1c74376872f028d46d635883a2a36707548b251b18202054a8d7c73110361d6a8d6c14500ca46ae39591a9907a1c02393c83f0e4d469e2208070a34b11ac22d519b8d62021c8cd51a3891e119a8d0c6f30eb9467e429880d908a20328cec75d01761bcc39051918d6246428cdc2e704fd46666fd91978d6246561d8839aa327082411f5191821206628c7c301231b02ec3b8918b907a1c628c4c0df06021dc437287190176129c8c15187809a02928c2c4ad2307443c70c51818d620e8c0ed81d922ff19d4863517d8d6245ee05f80c1074545e617591778422091a8bac6bd0ce6012402585c8a2e7007c0158236a2e3012c223516f8d1245b6369916b909e1bfc420c8410d7145a6074806ea2cf100428951658d62458e0428198a12b1a0c84a51618cea19ac8afc41f098214921cec4c10b390e6e1ce80cb07351e361fd85128dfb1bf43c646f786b21e3c3c886ff0dee1de4417878706521a6412a8338a27344e43c7515d8436087433f46098c121a8237dc50b0fb61a6c37d8838a2b7158c2c85159830206928abc683227944b6896878ea2ab20c43bdc8450ef51be641986f90f4e0e9a8a0c6b90b26450442151538ffa1bec3d583a8a2a3085c016514f8dfe1e8a8a6c68b0da9452e37f91498f460ea28a3c3a9067645163d1878590a21e128a1c7d7228321143fc513f89ee04b428a513d8d521b523bec77d07521be43d3513b909e44e64288778a26f0cac87ac6b921ea1df289ac31704760ce2413c8270cd144ce3a587d9906a1f623f2c7e510a21d1a39cc6fb0e7144c63f687ff0f2944be42887e4a25b2144417512b8df21e2419d51298e96449e41a877ca24b0b9c13d51238c6a101c24d47fb8b1e13b641988350ff5138e27180c309d9448634583850671447e00d8029081d447610a82132211446e1b39109010e084c173827ca233084c153827aa22f148428d8112a22b03ac0375113820a04ca888c3d908c5443e04484bb07b211a2886c165020204ca885c3030eaa20f43b8436b8d620dc41b551098d620daa883c6910d4944161ba86c6a2071a4c20f510181d205c403850ff90361cc287ec41f21f717842f3867ea1f307442c350f7819200b287ac835108d085e10a82170cfd43ce0448d3b097a11a2878c6910d4143be59e90ed86e2303a875c0e9039a05ac0fb50e9898a0342873c66d0cf21492872c68f0d49438e25384d2a1c315bc2c950df81d207340b581f8a1bb03a486dc17700dd08060b9813c826b0594080813483f7080405f81fa95ef2bdc1b88bd0a1b3112c03950d78b2e12dc27550d58622434e06581fca1a31ac460650cf81d601ca866c44900e5432e07783bf0621432641e87cc88c7022425d8462a18f19ac29250c58b361b1a861cd350a9634ea860c6df0d8d42fe2928693217942ce04483d3216542f625a843921770f4420f50b1896a42c2223c0ed088e01ca85cc1d10b2e12dc2c350b7896a110420f50b581da111c03850b3891612cc23150b1888213aa857c6b9074e210c42287a4a15b1a1c29b869aa15718e433a90a986f21b1a853c3770d8d42962ad86ad08aa18bc851c54f21431ae43f2909f90a22102313c6ad0c5e1154313429b85361ae43b788211091427633a909b8c721b1a84cc6ad0ab611542aa424f8be2093a84bc5570aa1425634c86d3212720bc848c851109d423e1768246a11b17fc299869ca1171a1c34d44fb89f213ec01650898d36421e32e8328a10b1abc18f837f06ad093e10c82e5049d) (ReplayFast.packedGroup 6 0x46128f5d1eb04854b263588ba307022d2a963c81b0f394b1605f80cb06214b0e6f083351af54b068f78740a57f43445e652bd8e4209b495dc7f50ed54ae695c8da2a543084c95052b986a637723dac82d0f694ade16e8db6a56b040492952b381061ac4151827ea5630b8c32952afa42a02ea956c04f05524aae1098236a5531c6c05d50c9817613548648718a54f372c1a98de0a54b021c5dd52a398160eaa950c6b1010e0a7c140529f80b203540498067253748f4388529786a609b2949c07f04d94a2e17082bca50f05740ad8d5aa50b0be41d5528387020e9a8d4c6bf0d7a1ac416282c322d30b741414bbb8d622eea3c8c8450f21453e40d8768938b03944e250c781de0c426d3c7d30f421c5a38ac76b0fea1c526b3c2df0621357604180e5056246a2605c8330f4d1bd637a87d297ff483c9264bbb84320b9414149c585620c3a45ec2df048d1d8634c86f78d7220c4422884287171dfc4108760832b06545ff86f721a24a1c35f86bd071635748c881cb22ca474c6ad80271a860cd46b38d5f077e091c1728d631ac20b04144928487174a2437b838917fe19d494d86f7251243449438bff07120e2c08e89c4871719d40f48a610a2a048466d41958dee434494386b117762e7445f838b03d2078c0fa8195174e15bc6cf838d8982161a1c5c38b117e2e745dd8bff0dee43449438ac50d620e346ae81cb22ca065401381f11ace2e9c1df856f1ac635bc12b85871abe033c123438d8dee4a244e2838b21a24a1c562815702ba4a2c1df8d9d117e2e745dd86b12322072c8b28d7b032a009c12b81f11aee2e9c123856f019e161c6c3438b98161bdc9448bbb071a0e2c45f8b9d117a434494386b11a4a46440e5916523a6348c0ca80f51a3e07c45d3856f1a5e34ec1df85871a5a129406b91e6981722fc5ff86f721a24a1c358867501d2302c0f481e313f6065428a8d5d02422e42605d17500dd2ffe5ff9191229d2ffe37b90d1250e0df435f86bb17fe302c0b983c698171bdc868928717fe05c469281651ae604546c9834125122b146058bbb17720c6419587830f5e20ec94e826104b6362c3c78d8c98174a2437b8ac5063e0e2419b83351a363634195878f0f06362c3d782611b4d2ffe94486f717fe35cc4e28c0b1a4a011c8b44c0b82b636724e2c979071227125ffc10116c707340a946fb89e214c42ac86fa8f1f0b7c8bb46f7958a1bdc3c7928d1b2a37c45ff8343077e2d8a5ffc6b111ba04fc8a78d69218e065433a8e030a2a2fbc2838dfd181607ac5ff4c0b8cd61aec35885290a4e302c5ed843b0d41431e09f8675218d453e33a810322ca431e0eb90c696c71ac435f86bd1bc24a4c0e591d31b5a0b141158aea8f1f1ac4562839b0f1e07541d182eb05c2465c94b8dbb1bbe09446d5478f8762364a37bd29f229e1bdc3c783b116c51e3e37b86a706320d643c788510ef220bc950928317714a865dd86730d7a1a0c34c83290bee08942e2529f9be24a348a786f716c62eec33986a70d7a0c641ac878f10a21de44178329065608942e285f7253a2ee41a0897902b2380a94ec6830d314a5e6c981cf238a46cc8e980270036472411b5293810a1afc35e86b105e6072c0cc819523a6009c00d81e903da08dc03782c11a620a0c12b82e51b79312e42987e7908a1f9a37bc6f725261a9c6258786a5270c7c34586a7067604fc949914d10a6312e422879124dd1bde18f8ac50d4e312c68d86870ded312e18f914f18962b1435386b106b21e3c4288779253a37c46c981d507460bac1708dbb252e377a94ec675068227141958115023a4a6e28a8cdaa29f2edc68c86a7063e0d643c988350f121e3c4288779158a453c94cd121252f094419452958d0e1a6419c8259074d4a4e33586750ad61492948d1ef0ecd452e8a5878e906720d4419528f8e4202ea946cd95232235fa945cd7d2322364a3ebc8450fad4a0e33586bb0d454a0618c832aa1a30e94358928325024342943c6b1250d4a263588c08a50f4a0c5e652858d622bac59d838915b54a0e941837f0712312a941cbbb07022d8a8a7d26f074e453c3c75281870a2d4293fc2730ece20b43ac920924fb1734326527b86320ca293ccdff095e382293bc0850d620a0413f80270196459293ac203050149ce0e591d2a323074c8c841b3810a1ac40d95271810a1ac401880331aa235a40d9c1030366065a937c31f07120d628c3c0e3230d49b6177926b8972194a427c851109e455a6fccdf914e149a66c7861f1b3137e68ec91971b76094412b82591b5634bc6fc80e924cf0124932c44300e5498e074816b00dd430e8618d24a4c3060c2bb8d9ea4bf1314329525d89720342919c4ad2465496e0ea83a2a4b309746d2525785de194a92ac6b106820e6a8c0c2ef2301494e0ec8152a4a30334329524f894a194a90bd10f242d1d8e41e87629b4f20ec34c4d499b4e35246a6524d81c201ba925d10f1ba51b9602e82cf01761c6437287710d620e6c924c3a5060d491e4168758a48b35e46b08d2b2487055c0a2524181b6035c68f523f84a2095c6934da785220a246d3523d905a1c1291dd10f1a69489602e8257244948e602d8146a46f187c6df5235895e48ce8878dbea3cf016c8f3523181be02ea917c8510f1d48b606683a2a4570ca4914d1550d31489e26e81fe8ee71d943b983029a93)) (q (ReplayFast.packedGroup 6 0x3546f58d57238a38142298dd90c3e0d4c944445385ba4aca138d27f0666389470a84af04e238141988dd90c3e114c8ec8dc488a749fc1998e2500fa05ec358930b1bd6095c56486e524c22a22198d17f0d624752138d27f06663894257807d00b2070416d80bb0e3620fc39f87650f7e0cc49528dd90c3e0d4c138827300220612198d27f06663894257807d0382016416d80bb0e3620fc3b28dc50662376430f8353041209ca198c3331b8a49fc71284af00fa070402c82db0176151c2a684531bd6095c19845d38c36427a198c08705b602ec38e882d0eb21a9c3589221050a0a041018213233a08fc6d985d50ba60cc4149909e88a7021c38d883f0dce1c6441e870d066601f402c86b105ba4acc13f82831aae0a14101803106a2024c229817f002d382601a8068981b465c6dd46138112184a3cec3d30c3b03942514613896603cc0684391a3323822199d10f06650d4601880968667152c93f9185038601f470c92ef066637fc17582e126764d32199c54b06a2374c97782c7018249fc70c85450a9246140e1807d22fe016435386b106a61b3c60686130c3a4d2c16f8de501b602ec38f881b0f3a1fcc1c98391074a37cc199932502da07fc2c4857ea69749fc2a58e190d9e0d446e9835322fe1ac46df934b066a4c946f9816d1316054c0808e1302ba35aa9a5c6b116ad0d4693f918500fa070c97782c700b2152c16e8de501b602ec38c883d0e02031c5dd8dbf04ae38641738dff0d9e0d449a185cd217a382c01b80690856384a9a1c0bb0e421fd440e8648a5df0d4493f854b1c3245fc35892ef26864d449a5533b81b64cea9a8cdd30d620d4c36788e9269f03c40685347877e37ca9a1c4b506a14cd60618310a5df49fc2a58e19230a070c03e9343266a4bba9a1c0db01aa37949598d5286a349fc2a58e190a8a15248c281c300fa384406e934306a2374c9a38dff05d60b849a6cdbf1bca4d2612b86e486a3461403e81c31c22037402c82c701761c843fa881d018e386435386b105ce2eec16e8dff1b7e379436782570c8e3044324922106a217542e98631213d4d0e2a58e1101ba49fc70c9185038601f48bf86b126924bbc6e9934326970e8c6ff52ef80b21ac40438bbb050636fc015820304260b646d780bb04a600d438c919d107a173497753498a96384406e927f22fe1ac499a8dd3268e0e8c98d53478a964d0e70c83530d9e1ac46085335819249fc2a58e19230a070c03e917f00b21ac45dd82831b7e009c101821305b236bc05d8253006a1c6438e883d105a1c043ac8065047e05540a983a3264a0cd46ff527fa21e4d0c99a807d00b238549a384b926920b1c17182ed05de0ba46f58dc51c0a376406d820904ae07049a5845724fd4d2e25c805926814d269359347a686385403e80591c3a0374253933d019e0b1c17182ed05de0ba46f58dc51c0a376412b820903824d02997c0590d622eec1418dc504260b5c9978db2a6874cf42a581c3266a01f48879342a68b036c06a8d4ea6870ba417682e3058e033c02c8dd31bca36fc06d825704121ac432685cd233a15d4608532da65a02ea9a0d27d23394cf62618652a67747146f253398d7e1af4358808704fe0a0c068821326754cd60c19335267a0bbc99c8e04a67b45fc35893390746381299ad335267a0bbc98d533da67a4cd42a5917f0d6237fc99fc2ef07454ce603e86b106a637640438bbb05d24ce41418dc51c2a080c10982d71b66094c99f926b1c394cfe02c80dd094e46742e684c30cad4cf625f8652a66b152c0c1807d0d620d4c98c808717760ba4141820304264ce49359334a677039c16253398d624cde04382e9050600ac25f8468a66b01647088dbf1b5e130c06e84a905ae094c32b85cd23394cce1638652a6630ba4329532f8176094c01a932d8e3a48f4034532b9b12382407d835303154ca66bf8d81264f4c2423052cf8d9e4b3a365c723017509c62ae83530d4e1ac430f854d26120836606827104e61174365820ca64b361c2a58d80a64738942a59182a64336242578d80a5a34a94968931ca63f4c7c16982d525a2382298fd2a51b9e4b44965531da49612bc6ee5317a5964c5a98dce05221e152c6ff5319a496152c6ec53179b9e0b5470445818d9e160298ac6cf07254c4e0ab8146a62302fc987c0cb061d4c360ca92691b45118630f8460a5970b4c965530ba3ae37da107d23d0fa10836107820d0c66427a984c2d306a6004c00a818b08b209ca19bc28715dd0cce19b8333213d4c1e38c80baa60b4b4c1668dcea60712b48fc53018bc637b297fc4ad25fb443c6ff52fba5f60b6416d8dbca5f7372416b8e08a5f3443c70a52f7850a0c0a977c70125dd4bd6367854b0b014bce30f8bf6a2ff07340e8917ea33b46741204dab9b9a4a846d552f18c3e373a977c41f084201a2412c845104a19a2976c75d0fea1ccc0a652eb870229d2974c1d11b3d4b2635892c906fe0e145fe52e78d622d7c61e838917914b9602c8253006a0192971c353071d4b8606680cb0ca54b7e91e8774a5bb462c03652db8856380a96cc4311c054b5e6ee92a11b694b5603f808124954b4e16982c91bc14b462f88656a59f187c70a41b3806200cc6a581b31abd4b3602c8037085a019a965c2db1bb946b602c91f50fea1d7411f8011000a46b28fac0590e121ccc8fa51858962) (q (ReplayFast.packedGroup 6 0x37fc95892fb072202ec38c871b107a20fc38087bf270e4b649c24dab8952129c97c457da5ba08348bf86b125624bec2be8dc51b921b3c5fe892b06a636dc16e934a8afb443c03e81c100b202ec38d883f0f7e08343588dab086248042be835317fa4e0c711457d8e3e206c3f9871b107e1efc0e0820d00fa15f496b520180fa070402c80bb0e3e206c3f9871b107e1cfc106801303160d4c9c092d69b57443c38d883f0f7e1cfc38c883d0e020704106807d00b21ac46d5932f06a62ff40c4818b0336000c033815524024e0e2309382a40345fc9008dfaa65f443c38d883f0f7e083403e92d727164cba6d5c71b107e1cfc38c883d0e020704106807d22fe0164003801300ce01a40c5818702aa094c1a9819b1b5648060779200a7171b3c67b538980b202ec38c883d0e0201a4002919ca5bb083403e80590d4e032406784a525ba38140e1910f098637fc97d839101761c6438d883d107e1c3439f87650f7e4e1c0038013002a0f341e7818b2712373c1aa861f19e609bc22f86c90c6611bc84f53898d62114c13f8d51050a11cc04b538788c2116c6e7847308a635429c2d10f1bfe016400383cb00d237f412d82531c0e16fc6d653838d9e38522bec4c70d7a4cbc367857d099a116c650924b08a6127a997ce151bb2116c22984731aad4b7602c820d0986129403e81c125f602ec9ba871f10361fcc99792dd0862070425293818b0238829bac71b107e1d9439f81c100fa460c96b930926e94cbe0e084a51b8a16046e452dda5ba4cba9bac71b107e1efc39f81c1094a030c064820d00fa460c96b845b06a611ac23684730312383c6ac819b00a2029a997d10f0e3e206c3f9871b107e1efc10686b1265e4b5c1a9841317ad4cbe0e084a5019e0324106807d0b024cbc70a84611bb14b7638d883f0e7e1c6441e87010382030c106807d22fe0164003801300ce01a40c5818702aa094c1a9819b1b5648061df81f68dcb36dc2298d4a84e335442298dce841b09c410686e501b603749be91c526d51b9637291d925b91b9690082710ad64dd49c09383217201f46e08de7243e095c88781bf1c2212bc3725383a38a4e069ba863b041a4e049bfd10f24f14dd69ba820d0722495c96e5349a4ae0e4296ec271041a4df4900d375041a4804959839109564b748ec8de1059e4dfa96ed20105be4714106937524024acc1c884ab263e4dfa900c271041a1ac496e839109564e048e2936d0a4248049a481bf030635dc12b8a8aa69312ac03e805901761c74416872f2692370a9c0d2fb26ff09c4106807d00b24cce2908d7f1c0603ec0df815b23714b769ba9333041a4dd4958925725ba443c2538dfea5bb09c4106807d00b236f46f082570a4235fc70181bf02b610c496e537da17238029bdd0b9238a38029bcc08908d14dde3e684d4a6eb1304138537195862b1431e8acca6db0b3c16c8db8841b09c48bf820d01a6036c06a80dd26d64da41a9936d010613049b7910f21724dc29b9c3350c3e2d429b8c4c10ad61ac4708921f1b820cd49588b510c3e387a9b7c2df01a14db685c8d54a6d742e46f35369a1724d9e6aa84531ba94d966ee84531ab10836887820ca6b712ac8b0d2b3230535d621384ce8c3b022423483d308ce1af416f86130c3a0342106cd7506a60704138807d00b20834252935b0a42360470980fb02b6051c398881b0ed24d949598e19095645829b2cd81094a0b4c3588dbf04120cd41398b57235a18fc12b8e19256237929adcd75041a0d4c3588457181108366ba82d3038209c403e805901761c6c38e883f105a1cfc3b287bf0e5e4d6c10685211b0203ec0a3815b1c254d6e6ba82d300fa070402c80bb0e3a20b4397827109824d74959935aa6bb01649ae80fb028e056c711536385be194a9adc271098235d4169807d0382016405d871d105a1cbc1a98dc304120ccc9ae935b26c34d7c326521fa43e360a9afc0590b9a467412b825b26014d6e171935aa6bb14846c44333838201f4199535b898245fc35886530a424d346c4833511594d4606180cf061d08361a982d3038201f435386b10a9a151c984861f04194bde26292b2a5df12dc2628e1e9aeb443c13892ef1aea12ac2579161a17238426bad2ef05b60704138807d00b202ec38e882d0e5e35d49528dd78a4235e407d814702b6375a6bad2ef04e236cc9a8827103820b6c03e805901761c74416872f1aea370e02c85211aee03ec0a3815b1b8535d604382db00b202ec38e882d0e5e1c6441e877106fa1ac4290935904ae35d4704d2f7050135d638e882d0eb21c6441e870100b200ac1018213048208fc2e6833522c235d42108e08a6b301649618de91af6056c0a5535782aa054a9aac0e301a14d4e12b8302a6a3021c138917f05ba4d36260934b81de03426d9c2db00fa07046db85211b654bbe13892891c324bbc253930ba172387a977cddd010e2eec6e4837d25f6070403e85210666362296bc71d105a1d6438c883d0e0237740438bbb1b920df497d917f00b21ac496b82dd04a608149728283047e0554013833502a63622944c4c525124ace1768652a51313140e085d524c214849988db71bae372c6bc815b04ae49fe19a91aca4c30b3416b8db8a32f13140e0807d0a424cc46db8db3866635e22eac4c525610cce07d833523cd09c6887927f0666389470a827101b6) (ReplayFast.packedGroup 6 0x3fc106917f0d62379c90092f11bde47646dc91fd096a4c2c6e5861f17ee33cc55a835504b6094c6f68ddf087e31ac03189b524aa33c498fc329262f1a0c914530b85ce4ce2978d20106fa36ac07f8de70c7612e49a4520181fe083403e80591bc207049bd8def05b602ec38d871d0e3e20fc416881b0e7e1d943df872f0fe647f490092a5264e372a900cde11bde07041068db926b216046f54dab841a1ac490084a50956129c6d5918326b6495c88785211bfe36fc9448d81256f0d4c93ac33516954806106920123b249d455b8c0d84ae303293ac0ff26da48048cc917f0d6249d48ea8dcaa4eb443c6f2820d261548069b6820d00fa01643589201254a4c5c98f81c101761c74416872f24ea4e2c5fc86c906a6375a93ad36d24024a94106931f02f64ada900cd7f26da4bec900820d00fa016435892f1072236f498f91b504ae021c2e69221233a0a1493a52f1a6da4bec03e805901761c74416872f0e3220f43b89201041a1ac4978938b19ee2fe41c0830704ae370c6e252f1a5e2021c9b692fb00fa016405d8719107a1c0490091831b92095c99480690862388a994c07d00b202ec38d883f0f7e1cfc106802f000e000c018845b030e4e146ac846b03360a1405652f1a6da4bec03e805901761c74416872f0e3620fc3df87650e7e083488792f11b864d746d9852106664ca298fc3911b9e443c98f538580fa016410682572592463a978d36d041a05ec364938b256f4ae4978520181fe4db4106807d00b237846f792b703820b6c0438bbb017636e438e882d0e5e4d649008deaa6b314849ac5201838201f402c82db01761c7c40d87f324014db68bf86b1267e4db49c1c4c325654db69b68d7f838206fc6bf536da6f6130c07f807d26da36f499882cb26ea373a9b6d37b059a4db49bd84c30c9a194c174927d0bc610cc6ed537b81fe01f46f081c109864cc49598dcb1b7249849bac20926c14db61a992f0a4fb01f46db825724fa4e2298fcdff2617187c67752f1841a4b463588bf8a56f1ac49538bf8a36b33dc677863d19d545866f093631bdd187697d936d23310f3606791b481ff08348bf80ff254a0b7c1e684a522c24b4432992b7072212bc30e80f301a224ac31f891aa56f4614106917f0d624adc364461d8c3a38428b0c4a50956129c8b043cd879a4bc40e091c526f6470a978c0ff05be45fc35883a3079a03fc16f92a5041a01f48bf80592642194c98f80bb0e3a20b439792f325e24c2c99952f39c020e44079861325e60342985c6b126154cce6ee8dcf1baa1b3c079892b01a14c8626084c326424ccc36686c926c71ac41a986cf17f94cce26184b51c3d4c8625a8dd4a6170d4c5fe88d90d9e03440798e1e879b0f340e081bf238a35fe8e1846f8a4235fa1e6c3cd01fe45fc16f91b4879b11bc07f82df041a01f48bf8059263e02ec38e882d0e5e0f3495992f107223814887934d25e74b3c6ff52f185be4a94106917f0d621b246eb92b786a623649a64dd780b2375a364c6b11bb23894887835325e638521e6c07d00b211bc07f82df263e02ec38d883f0f7e4a9410686a70d621b2495b8dcf0722443c1e68dfea56f11bc07f82df254a08340bd917f0d6203bc06888d912561b3c95c46c988de4d8c07f447188e6240a237c0ff05be45fc35883a308de13048e1446f81fe4a942619317041a01f402c86a70d6202ec38d883f0f7e4adc6e78391221e13046ff8e05079b187c9c38bf719e6117c1e683cf06aa1b242378471213d4ade07f92a509864c5c03e805901761c7c40d87f3041a1ac49ba8581256e0d4c5fc52b7898237628e1c1c10386381207fd17f0d62470c07f51eba3d602ea2bec2d1232503fe07f857d094a4ac49bf457d8afa03fc95b92d7a6fa381295bc57d01fe38040798dbd041a01f48bf80590d4e1ac40e192b725624bec1c880bb0e3620fc39f87650f7e443c6ff92cf01a20b746e782090c3e11845fb8cf304de117c00983cd079e0d543648633030e15a484f52cf810e4bc448d52b78afa03fc366c4b51c0103fe2be820d01fe129436692b1221e1484990930b246a0cd45d1863f17391b3636691851c4a12bc97c46cd894a4ac207fc1c100fa016407f84c125624bec05d871d105a1cbc6e180ff0afa130495892fb0ad60ccc85c921e81ff15f4106917f0d6203fc95886cd1b8a37046e486cf01e62ff449580d106a64ada366c1c100fa01642be80ff25624bec05d871f10361fcc10686b1221e1b3496b835317ee4b3c5fe52d7a2fe4b5c997ce1d1bb203cc96e52d78382480610685808d9b070403e805901761c6c41f87bf0eca1cfc10686b11c3e4b5c8c180f306a60824984845b11b20624136846b0122066c14280ab1ab103fe0e0857d041a01f402c86b10192033c26192fb01761c6441e870d0e0212d470e8dc11c3e1b3c5fe83531baa4d9c950828304fe00c46d8801d004e0a14972809302aa04640cd81331ad903f65fe81890316116c30c86210d9a15a407f80fd213d15f699792010afa01f402c84c125624bec9995381907e1efa900d201265f129425584a72562460a900c1c10afa083403e917f00b2480495892fb01761c6c38e883f105a1cfc3b287bf0e5e4d746e1910f0a420ccc9948db301de4b7604382dd01a14b660448466a40313042bec20d00fa016496e8dab0afa38146de81c3221e)))) (q (q (ReplayFast.packedGroup 6 0x35c45eb8dc8841b129406780c900b2017c1068db71af2020419a80bb23da49126d9c0dd094a033c0648013032a01643588da3221e49a46cc92a108a609fc0408d8b1a8e0a1405d803508e6485404b4dab838a36246c08c718c3e35e25ebc33524852eee171933c8dd31af404280830112351c24f84711b311b9616b8db68d9b02149a5461d802645fc06a80dd1aaa474c6cd43cd83320d5601388bc84e312e49584189802645fc3588d951b9e02140c4420d802645fc3588d991ba60626902819880c307140e48d872322367a009d17f041a004c06980db01ba062413893451bce020c8d1933b066246648ec8db9096a4c2c6e5861f156a018412d835518d50cc6177925c84e347140c4c01301ba036c106818904e20cc49b591611bd50cc6106801303120cc406e917f079a0b7c36692f2866309c41a9917f041a004c06d80d501ba062419880d3079a1ac446c84b526dd0f36138820d0026036c06a80dd03120cc41e68d51072236f48d18dff0c3e2ad413881890722083400980db01aa03741988d51234637fc30f806104b631ac21f8e06879b09c4133820d0026036c06a80dd03120cc41e6936321721b221e6c6b1041a09c41a981891b922a14106801301b6035406e818906621ac4030825b17ae10fc7134271841a004c06d80d501ba06241988271268a4dac6f08def1b96020c6f58bbb0d9e36e455c801301b60834030825b06aa31c2138d17f041a004c06d80d501ba0624198936904e20f3495282df1bb212d499943cd8026035437280dd26d206249b2917f041a036c19880d3079a4cbc367892b01a20b7455c8013041a018412d8c71087e376a1e6c20d0026036c06a80dd031212d4198c6b11bce380470f936706a62fdc30f861c8313004c06e80db01a608348bf86b1066212e49588189268a3784041835301a20bb46dc8a850026036c10686b100c2096c5eb8355887e37b2198c01301ba035406d80d322fe379c6aa82e3010603fe26180d0802708348bf80ff0026129405c83311b5646648ec83550dd248d4985931d04ae0f326d5c3310026129492b4c0d9bca12b46f54331802608343588331181a46143748dab06a62fdc5fe863f0dd936ae009937f181b004c60682ed249d30360098dab181a4bfc96b4c0d9b6642e46eb86b1041a0cc41a98c0d1b8a095c5424dd780263034919825706620d4c358820d1509370e1448ae89b670cc400984a51b5608343588e0125660d4c6e0910f1c2212b493a921e981b03fc6d58de7002647f425690b91bd526d696492e68663004c19891850dd21bb425790b925f11bb685c8e248dd3004c6d58e1f095e18768878e1086ab47fc6f7433180260cc46e7924b095a4a246ec4331894a4cc20c4cde71b960ba499c401381fe08341aa8013031246648ec861d066230341e6c05900be1ac45428ab9156a18f4135861f242d0cc607f80130312476430e919906aa36ac106807d02f645fc02c8331079a4c2c6db825715722ad431e924b0dda478405d86e924410f368bf83cd00250cc61988dd483134604009c3551b5603fc106807d00b249544da92a5260a02ec38d883f0e7e1d943df81891b66370c7008391221e37fc967861f08c2117c009801508d6061c137819b050a0a246a880e70155370e1a992d09b6706246d5925500fa01641aa80ff136a4a9498280bb0e3e206c3f9871d105a1cbc6e78ddd041a375c2c086c8831336ac92a807d00b20d5407f89b5254a4c1405d871b107e1d9439f8dc3031236cc700418985da36ac106807d0d620d4c46c818b0312004407c819b04da0a14144828724d635b46aa8db12566014c06180a49b874a946ea8db389724aca4dacdab24aa0d54106807d00b226d497d80bb0e321c6c38e883d107e20b438087710e7e1efc3ac8db31b8638046de8391221e095c6ff920908c217341e590bd1bf9370e10692fb0d620d4c5fb910f1b8648dc6e44dc39b56495403e820d06a6062c00180f50d622ff48bf805904ae4824032932102aa054c9954db39b56495403e8059136a4bec05d8719107a1c041aa80ff041a45fc6d98e010d9a36f46e7910f2672095c6ff80c11b8642f46fe803725b601a26e1c0bb0e3620fc3df86730cd617342fa919d087e46926d9cdab24aa01f402c89b525f602ec38f881b0fe61c74416872f041a36cc6e48dc3242136ce6d5925500fa01644da92fb01761c6441e877106aa083412b92f11b66021c96985cd23062ae4990c6b10c7a2fdc1c08306a3070d5412b807d00b202ec38c883d0e02460c99490bd00d2383c2158e229b6726d46d580ff041a45fc1788ddd264236cc36486cf12564d3a978cdd51c3e4b4c2e691b4a5a7021c05d8719107a1dc4358919d04064b241408285060149f61018281050a4882908c5811b8926d66d5925501fe01f426189b525a649f490893751b79484603e805901761c6c41f87650e7e130c1aa80ff041a1ac41a988d903160624008819b04da0a14144828726c2484293ecdab24aa01f407f89b525a6130c9ba8dc0936b130c4da93311b9d26d64da8dab24aa130c1aa82cd2662492c6db927d084201f402c80bb0e3620fc3df84c301fe0834329864d01824d7c8d2c4e7002a469292ac1c126fa470a908cd4b24223692900c46b09cd26d61aa8dab0d6237046ea8e0105ae021c174827f03820a149c243559b56) (ReplayFast.packedGroup 6 0x1cfc2a580130d4e1ac46948d3104120d4c98480fd04e518760d991e5002634ac6e98db700ba2eec6ee84af02d61b3405d861d002634ac0b580eb0d76498c03b920f0882167486f46cd8e3e206c3f986cd0a423762366cdd31bba12bc3668d8e8c3b42e430e8dd48dcb059c03746cda5ea373a30ec0d91a9a119e022924c836706cc16982d11b7906ce3728dce831337cc2a58df6828f0b8c18840b384da0044104818b1b7e152c6e24013a21e02cc8bf86b1031202140cc802724061ac40c4808522fe066400d8027028e02cc009819503660f348e991c91bf208dc6a4420d90361ca20d9d18101650626059917f0d624754059917f0d624cfc6d94147a38a02ce05992fd002602cc6ca86b1010a45fc0cc8027032a051c6de92a51b9e187c8478390828f020400980b3251a3654358808522fe06640818d6902ae47040cd818908ce49c46f092250e0620fc3878147038e38149be91d31aa211cc04a4147831202cc6f08013251a3654358808522fe06640818d6902ae119c9128701107a1cac07a8059028d02ce8878013032a02cc0d992a51b6646446d580b303664a946d986b1010a45fc0cc810301ea06242339191259601641068d811ad6374c0ab807f0c3a02ec252935b230a384485c8e148c3b01648db420d816606cc9528db30d6202148bf8199020603d40c4846723224b2c02c8081041a1bb405d420d80260654952846900b21c74416872f041a187c366420d8e3a20b439780590e4906ce0598189002645fc35e86b125f61d6404291912382066408181b3038a01846c084c10b0e42e48e981eb1b06127c6a28d8508e64a1c4d341b3831202cc97d87590d6202148bf81990206119c8c881b30c3a47f20d9c0b325f606243ac80852322119c358917f0332009c07a8103041a29ac0d986ed895a12bc25386ed1c3d06ce93b828501021ac4042917f0332040c07a91c10336119c8c8805901761c6438e883d105a1c34380872f14e62f5c0d98d771abe024c0ab8d4b00ca0aa492c4bd78102016405d8719107a1dc4142935294e701646bd8d6317ae36e2535c6b1010a45fc0cc810301ea00a48e0819b2322460c6eb47598026368c6d98d911b32363404084af0eb20714030879d8a4235ca3acc25701b6021c00980590d6202ec38c871d107a20b438087710eb21e746b9833524fa08fa3cec25701b6021c358879d004e38223cec087002601643ce92e500ca362c0178037042600b41e88d968f3b45fc9ab4725a62635c2366d3131ac111a66388d88879b37946e5861f1bdd083635880cf05060832059c4c32566130c0c4801322fe1ac43668085232247040cc819b0206194c17483cd016607140e480611af6356c6bc803323a642e46c28d45243e4a1c1448431253d0f360c484c30d9a02148c8917f08ce1ac40cc81030ca60ba407a926100b211a43928db71aee357c6df807f02ae051c3958731107a206c380871f079a02ea392c4c30e4a19323aeca6b14d20e045394725898645fc23481890d9a02148c884670d620664081865305d203d493080590b9a1e7412b8725241201fc104875d26be1fd43848733079a360419a814c879b062425390b907991e760c492c31af6358c980815704b646b2234c18909861b34042919122fe119c35881990206194c174926100b211a46dc8db7036635dc6af8dc500fe19340ab92330bc602ec6e3871904c646f2234c18909861b34042919122fe119c35881990206194c17480f524c21e7412b87250c9a30346c084691ad53036104807f00b217349af9209095a1d746c38d6f0fea0cd40ab91f48f3b06246f292c31af6303404091e68e4b35842348d788d9b49840098d911b32363406d82570d9a14846b98d9d038a0cd40ad91ac8d9b004c9988d8f041202046c880db00c2367c98193608c3b36fc6c08d6b04ae11a619a81572359119e8bf91d326890f3630e8dc11b0635b46f3815724490626009819517760f341c881890c3e4bf20c4c3cd03120b746e743cd977645fc35e83cd0e4a4a9416f86cd22c236cc263808908ce11a43ce936e8e4b443c5dd92fb079a004c0ca917f00b21ac46ed8085232247040cc86cd033600a407a810305ba375c707861f1b7e36046b58209066a00cc0ab8e1302921cac398883d10361c943ad8125048a141c2e685d11c16107c21d8e169c1f46446e98d79038a460a6ebc0591b1235c46ee8dc9038a0cd401981570412375c711872b0e6220f440d87250eb6049412291930a0e173412d8e0f083e10ec71351838d6202148bf8199020603d48c88013032a016404084af0c3e36dc6b08d7902ae0cd40a2873110361c7c05d80d523a635326edc01322fe368c6c68db3010e4a8416e934d1b16367c12986cf159936ce009930c879b36cc6ed80cf17764a948b086b1019245fc1e65161802606548bf8d9b1b46184c9344ddb802636cc6ed8061019e03245dd917f0d624bec6f691910332009c07a81030506443c10684b50c3937b625a8d9a9bb7033c0648013032a45fc35884b725de12f46cd8e110332187c01382831ba936ce0648bbb002645fc35884c100c2376c95292cb079a36ca6edc013098201845dd92fb01ba033c064917f0d6236cc8c88199004e03d40818283221e08362528013032a0164106807f01761c74416872f1bae187c6df8d8117ae35aa6ebc0591b12)) (q (ReplayFast.packedGroup 6 0x5dc8d34451a1723884358867508ae11445f28441092a440470685171ade141c5f740b380fa1cfc3b28a6b016503f685c808d24c2070403e80131a521cac8618d3b00ba082436484ad01fa05b441f871b01760d4c0e0807d0d62054c07a818b0e86206c3b4826d05f62a12392c353011a49840e0807d0d7e1af435882c117fe1c9414480d715d2225c575854b08ae371405d820925792ffe00986b12186370c68f48d986a603c485c80130d7e1af435886751a5a37ac2a586c911b205dc37482bd1b522ba41468d4f008a02a48c38071216a1e346b18de31bd2141c5f54bd7a17249840e080131a56372c6db8dd900ba12b42a586c917ae2f8e02290dc97af004c695817721723764078807d1a9a035c05d871f10361fcc5eb81f90b1215e25ebd20f21b929ce38f80ba8e43152c4da4391811a0e443908db706a629cc02290dd1b7529ce6dc8db71b821afc35e86b10582127c6a5847305122b9a3b5cbd71b891c86046839124c2070403e805d0c3a13142c38be3008a29cc1a9820918e20a145ff826d21ba1dac3fa87211bea32be253923098e3011404180e90d7a484c05481eb093610f40384bffa1ba377a539d2611b96375406f8a7297c713142c385890ad6498435f86bd0d620b0424f8be306a62ffc6f38d5505122bac5748c0d88aa2b9a5ffc4a717fe353c06f8333243635125ffc4a706a603a402e81c100fa1ac406c847301760ccc573871905120a3441e8d7b1b521f340b58049099e10840384be3a4c2372c6a68dd501ae29ce25391968c3b017493081c108a618741a9820917ae38742538a7297af114c022854b177743743644a7381d201f46f580df01761c6c41f873f0eca09b4535c2852426461c0cd8d6f11bb03e40c2461d808a37642a586c902ee4932229c6bf0d7a1ac4160849f08a60d4c392861d1bce3874144854b15d11c9635f86bd05821ac46a78d570a962ba46a486c90dd3012486e46c98d7e1aec1e389b48c3b1ac42398ae717c60a242a58dea88a71ac46a68dd91baa152c30e4391a4c2070403e80131a5234dc6958d2d00ba037c2538353041202ec38d883f0e7e1d94136828505120a1c68f8d270106013c8c380e31a42029407c819b030902363358675011a0e44974856b039a14921c8c391002634c46f88177077e0d0a1c8c08d0196031400986730cd61ac446e84531a6a36fc70c83911b020cd43648dd305062f5c2fa8e170ba22ec2364c6b106a62d4a229c08d03a2114a2eac61f257d114e335839111ba02340de80cb018a19cc35886c904ce4a84229827f05060a1401585d50cae2f5c2fa90b68caf004c6948d231a7e430c69d83350cad175603e86730cd617545eb85f50e491b2637483530d9229aa374cddd1b6e35e419a86e894d71ac45a88b4b11d3187c99148dda5c20232455c6b116a22d2c22a8b4687230734046c0130d7a1ac4046808708a60b74141801d11560e446ca8d991a4a36346d18d4701d603449a688fb17ae2eec6f68d9f093e368423986cf0ba232ba1c8c8ab0d62023404382dd0506007400988dd1a620e4407580d1269a2eec98d91b491bb01f445586b1011a021c16e827f050a114c95081c111f623a453547258d7a127c3928a7311ba11648da48dd91ba2edc31e8bbe94e7372419a8a7297af03ac00e9264977703ac20a807294e7387c9b2932308e62df2535c0130baa34d247dc0f3096a0342474c08d010e1ac416e8283003a03ac068841300e517560098d3f095e34a402e85d491bb2e6c5d78455170122d607984b7896e0342455c08d09860b74329475981b2479a392c6bd093e1ac49928d831a8a18762398be319420e245be45d5802634a469b8d271a3e0b5c01d847301b211c69578096811b02342388d7f261911c62388d950baa0182238c5d5238502368f280130c3a11c49868725011a34c46f880eb077e1cc60bb81f70e5f483c037408d83661ac41a9808d1b7e360470c805d041203ec19a8b5716a218f49768244811b06cc1a9875901d6023435887311b92187c868872f1b751cc61a986b1066a11a46be90d10e5f0efc5e646c988b21b244da9363077e37ea22cc54b264a0cd46e2408d86a61ac445588ad16962d4422b84690c3e116407d8dc904120ccc0a687310e5e206c41686ef0ed21d0400b826d030a00bc0468285033602946ac47bf93da0e14501475980261ac46948d2326e634fa392c471261a18740d98dcf1ba636dc6bc8ddd066a12bc3748333217213042c380131a5603ac35e8dd501b23534022872509361ca621e80728e4b011404180eb014e07ac5ff46e99bb24c6432bc6cf174511c630e80130d7a0b8c1388471032a36546cc8d251b1a35cc6cd80eb066a130c06880830e4a1ba2238c27105c6187435e87290986195c2f18471269a020c20b849f0eb237fc9be8e071aa2380c239842f11f51d663588353115a23a446c88dd11a60e1422a9347119d11c613882e30d7a1cac07580d10106127c3ac8dff263638042388d508eb31ac41a988ad11b22374469932508aa0cd46df472b80261ac46948d231a62430c95b472984e20b8c00986bd1a56373c6e98db71af203ac19a84c301a2020c45f88b90e4b127c22a88b48c3b18745dd930d0dda1a9e0b586a68e3b187c60446ed80261ac46988d351a7e0d4c30f8bf70a42430a353c1530036498a07ec7bf0eca) (q (ReplayFast.packedGroup 6 0xc160e680d085fb004c1df8d2e84db023495280131a5645d400992a51a5603bc03781771b9902ce05d871f10361fcc2bc408d811a02cc6cc826d05fa4c346c980130aea349217ecd912172366c0098d2501d2363402e80811b2a498417e8305195e07146b9816b0e5e43aa182d0b91b36037c25381d10026349438c883d0f9a364c0bb830485fb074426285871b2242e46cd80df094e004c69280e900ba02046ca86bf0d760e941e381f10dd2362c12882fd038a1e7217ec0131a4a463c37682852426351a136c0b31b3202040468d951b1a49841368d931b22004c69286bf0d7a1ac437485751b16363c15e8251050e1d72136cd9500c2364402e8d9f2606004c69286bf0d760e941e386e91b1609443768be31a8d02ce046807d016637fc6de8de105fa49e4136937d01be0cdc6f880131a621ba46d682510596017491082870aea373a17ecdbd1bc2004c698826d26fa0bf46d686e91be10bf6262807d05fa0cde0df846e85fb094410280df094e0b2c02e934084db36f4702854b1be237840098d310dd236b412885751bc236b435f86bd1b9e0af41438a6c81fb012403940b380fa023400981c124c203f405981d1217209b469a8dbf1bca3864708805d0956037c05d8719107a1dc43e682fd07220c1607481f703fe483c2c4833685fb37940098d350d7e1aec1d283c7060e1ba41288dae84db03f404680b32172074493081c100fa0c142a682fd04da1b2422c90d11b7637d422a805d01be32bc38c883d0f9a438c2c4838c88b31ac45e78c4f07122d92136c08d01fa02cc0e890b9060a09b42a682fd095e49840e0807d00261ac422c84c91a5245ac6e080e902ee07dc0ff920f0b1201c421084d50fa61e843918caf11be0e044a344c980fa0704046926101fa02cc85c830503a209b4257854d05fa116426480130d621484691833516a60e045df44598aea116217ec2fd1bbd187645583811711153604680fd016642e4182826d0a9a37342eac6b106a617522a6d0b903a209b422984c981d21cc2136d261038201f46f78dc91c3e017425380df01761c6c41f873f0eca09b46fd80130aea34fa19bc07108421352136c0131a7e03a40e0807d1bba4ae4104826d050a0a246ac9213230e066c46e8d70860b1aec85c9261038201f435f83a5078e0cdc257830505fa11640bb84670dd205dc07480870d7e1af4358872488b3021c00986b11a52478c02e80bb0eee1c64142883d05021dc4109923f060d0f362a68547213d0c1603e81c124c21aec35f83c7066e1af435883cd08a61ba415e83051b6e36941a9828715d90c1685c84530dd205dc25783a5038201f4233805d1a920c146aa8db104a21bb2229c0130d6234ac1a9871c879b1ac41e692a718110cde1d290b903a2004c69f8def1b92387c07486e9094e037c6da861d099235641428287242637740f884530b0d02ce07e808d002602cc69a8e191c2a1b3c19b85751be50cde0098d35066e1ba46f940b38166004c22c87211a7637dc2bac0e9010e1ac40bb86e90aea01ba22cc0fd0166195c3668dd906a6187c86884588d9b02cc39046578e423892059c0fd011a49840e0807d00261afc35d83a5078e02cc69a8dbf1bca3854374805d230a36bc12886ed17c6354a19bcdaf1bca1afc35e86b11ba60af41a9833681671aec04686bf078e03f400980b30cae1cac6948dc50a961b3c4938be30d991cae32b82fd00ba1b345f18013218634ec3678ab9255a48fa366c4af05fa021c93081c100fa1afc35e86b108a2030436681770dd21c961628281003a01ba376c29101ae463a366c013218634ec92080bb0e3e206c3f985808caf0bf41d29261038201f40098d3f1c4a05dc37491850c3a119c6ac461d9b6a035c14884c885fb021c00986b11a5a03a40bb86e905fa15d600e804523520a0217ec01300de34b2059c6bb011a1afc1e380fd002615d439582fd0c3a34a46db8dc50ed61c94059936285fb1aec04686bf078e03f435e80bf039a077c17e86570dd20af4909461d811a03f42ba872b095e1b3430e8be30cad187625786cd01c6020c07e808d05e21ac406887690dda0d4c30f861d01662fda3b4c0131a5612d430e46cd80ba02342ba80fd24c2070403e82fd0e4a353406b86cd01751cae00986bf0d7a1ac469f8ddd25723894374854b057a36d41438ae88aeb004c6968db91b96236430e44c99b9236d402e8251231d11663588bc911d22f32229c05d010e1ac406792ef04fe0a14154918904a236d2228c0870d7e1af435891cb04fd03f622880fd05d24942228c6bd0d7e023407e808705d21ac413f828304260b1407180fe81fb4b8407e42fd811a0bf4392872b11b2114a17ec6bf0d7a0b040098d2b1b9636dc6ec8d790a960cd43648ad70dd2352207ec08d24c2070403e801301fa34d46df8dd300ba08241a982fd008a43746f9439182ee37ca17ecdd31bca004c69a86bf0d7a1ac41608d530512035c574826d15de1d9441f871b017615d470a90b91c22127c57384c908fa2b9421e8e0a81fb02341c890b917ae236439280fd008a2eec059c04511b20d4c07890b924c2070403e86bf0d7a1ac42a58dc500ba02cc41f871b0eae1e6422880bb0ed2116417e82ff1bee464c3748385057a2bba22cc35301e242e40e086b1179a4b8c22a8459178a05ac91380708ed303c435f86bb078e) (ReplayFast.packedGroup 6 0x1ec1a8481f8d5e49ba40ec6a922990806029820080d30164034406580b20192035c05900d5019e02c806680db0164036462b8d5618aa314c6ab0c51189635586248c471aac31145538d5a154a2a7c6ad0a9d061603e8184847f017411f409780f6025a137c07f04dd061e03e8186831701f40c5409380f6024a22ec08108b9091602e824484830174120424380ba090a0a6c05b0299052602d81488297016c0a5414580b6051222dc08108b5117e040845e812b01ec04a427380fe09ca368c6a90da10d5e35783568aab1ab42aa45518d5a154240ac6ad212d0d76357835c86b71abc1ad43598d5e0d62369c6a90da51b6635486d88daf1aa436b4811906a209a402c83510091eee41a87ba8f1320d43c44801908a20023a4c8450e911bae41686ea8ea320b43a847ff907a4c1a371c83d0dc51ef641e88148f5f20f43de47ad8f5e1eb23cbc7af0f2d1e0e3d787828e9f1ebc3a7473b8f5e1cea3fec7ff0ff91fb63ff87ec8fb71ffc3ed47cb8ffe1f2a3a6c7ff0e99202e4108810900f208440347c990421f22378c8510de12026428880a9007214440147a18f42207a3fbc7a110111fd63d087f68fc71e843f147d38f421f4a3dcc7a10f7116ae3fa85aa90371fd440e47f390361fca3f0c81b0fc11b9e41f86e68f6720fc3d946b9909a1ae2411c84b0d71200642186b88f8b212435c479f908e1ae2334c82b0cd11e7641486688de3208c33445ab900216aa00bc6f1002d1bbe37780168dd71bac00b46e78dce005a371c6e3002d1e661a981c105a60e3a2bec05d0af91dde34886a28edf021c892476b80a6444a3b4c08722311d9607690b08ebb03c486b40ad810602b2054c0830151119604484648507021c141427b810e09ea13ec08704f909fe043827e8503021c14043678d620d9a053c083014d029604180a48157020c055436d8d620db21b4c6b106d10d963588364832702140c94191810a06420cbc085032d1d66227826c8313021c0c44743802648ea39fc049219d1cf607690d88e63004c69f472f802634ea395c0131a711c960098d368e47004c69a4721802634ca38fc0131a591c760098d2a8e37004c69447198026349a387c0131a411c160098d1e8ddb004c69246e5802634f2366c1cd02da054a364c1cd02ca46c2353c705105a1dd4183465790421dba30ec0db2449182624b90c48bab18d4363454d81c6020c05380a503ee153431c8375057915d636f91048a9b038c04180a7014a07e40fb8639056e4302264c639057911a60e686a688b31b7c1ba909a88a70a148c344478c72126a1e3c07d031609cc1c8d14f0e850cde3fa879e85fb3fc419a8f7c84e307148d6426da38a01820ccc7a10f89065602491148177011c372408d907a1cf2030c0bb1be6018405d8df080c3023405d81cb02f6065403092a50d6202140cc8027048e0bb42344061811a05ec33591910176065435d80610d7e0f1c0e591d30d7a19d41c88453093e42e429240bb80c2023404280130d62072c0cc801b21ba34d46988081039647040d6819b23a646440098d2d1a46490468f8d21059a016c0e2803904da024c387883f0e3632bc05d8d37095a42e469d426d80260a1414492771a5506ce16180e506210186030808d232219ac33a88bd004e0bf48b24061811a021435881cb0332009c03081898d6245a2030c6b1011a02140e58199003603bc00981b300c209b469840618d6202140e5819901ea006c8e080ef23a605ec0ca91910ce61af419b846f00e601bc0aa81e9072201840c484470896170a0c4c1890d7a127c22c8dd31c3236047088d5300fe07140a284ab01b247c2030c6b1010a066407a817b032a464435e82e304e2034424f84a5098a01842298dd31b0238446a9807f0eb1114e22989b487230e446be446f802634ba19bc0ef077e436c4da80130d7a34a469a8d231a560cd422a861f066e34fc138849e88d3373430f8dfa88b326d42348455066e0cd46db861f1b91114e22a833687230cd46dd43378c3a2d6a17ec1d70a49062602d805d1aed023604692a503124e0c9864189831237c40c4808d066e37840098d3101d24a946e78dff0d7e1af40bb86e900de36b415e8047008a483c02582871ad2354417e8dfc866f004c69880e9254a1afc35e878f07220b0c022826d80de05dc6f84189866e0234229826d08b206242378dfa83130bb44da925f03111166074866b0d7605dc03b806f241e07ec0fb834d03a21a84225859c84db114c074808d04da1afc35d83c702ee01dc037801d0cd61aec1a486090495114e19b835304da023495280130d7e1af43588d2d08a611642648a8517920be457482bd0422423a264c01325ee430a22cc08d211e007422c4453802634d42298d3e88b34a9422c80e30106004c69686bf0d7a1ac4176908f0422349c15e8287014a2ba40ef90e9218511660098d2d1a6a1afc35e86b10582347c5ff828921722bac574849f18190cde04692a504da37340098d2b01d2374c6e586bf0d7a05dc374806f057a011c022920f009635846a68d491ba20bf6250819d08ee2782136c08d254a1afc35e80ef066e09b417e878f07220b0c022806f02ee37ec22c846f8baa37ca22cc08d254a0bf435f878f0d7a0e44161804501de01bc16f824d00e6020c0f1841526dd0e4607782df061d0bf607782df05fa0c4219bd3830119))))) (q (q (q (ReplayFast.packedGroup 6 0x21dc43a84f10ab20dfc19d87870f22209440090850c2e21f248bc687063e04fc48b887506fe42d248bc0210d9a3df243dc0c50042054c0fa887a922344ac42a487b80421b246d888a911c604fc04180850d9a21ec4888fab1ec92446010813f1b621b3443d89110d0e0c7c0c0813f212e00843668db107123df4294891690f721b443d88770a5242dc1be893ea16f1a1c18f90b49223021443d89110302048479050b586761a6c858c6fd1075425e1ac912b0f2522fe31888bea12b0e2447c509389d6127a83dc319226d40662b7855092330e2449548f38062019c94d83509153238c01080c502a604fc47988a8921f243c294891891e707a44794fab916e14a445d48f3918623d4479493f810e02147d0901906a6410247ac687063e0dfc8a348a9804203140a9816d11c6031c7d586c306f20ddc1cc80870eee232447a88a906fe405c135893e9f57020c04286c903753e9640888549b4336843cf4f859b7a14227bec083010a3d927b4c6910dba1a8a779cf9d1de606747a04f659e8e3e840ce8efa9e13014405442978ef6200414b832e9e0b1aa4318863d22dd087e10f82210cfd3c0603f82c9251d3bf610882489a8b0f446a24e85810212b43ff4e2784c63fe2712c58b0afd06460ea83630321388e34486d29c4303bc70fc1cf01a1387607781d101a1386625a84e684f70b7414f821304f529ae0748a6a909f213c4174e1788e611b475c4e158dee422a709cebf02b63aa2708c6db0d220d0c3514e0f81e2038c75e4d3f9a7e3c242578f009c1b187c3b94e0b8a96116a38ac2890e2934fe2538d3e9c13014c09c471581261c549494e078be20922702c1bf01f60612700c4f1214937fe94d80929bfb1ff44114dfb81ba129c6f24be380822f8a6fbc61f0c8d37ce04382e701a137be06e843100cd37b607b80fb1d55125e24b84e89bd7073c1d04de98f4a0ea26f3c1cf01820e826f2c05b237123a60df88e90e8206126f1c057005937860618ddf8182194a6eec5c90c6a18dc0564ddb8592081c143826e9bb3033c0618249003a01ca6e0c4bb1b81366e0ea83631b35375e1b1876e9bab18946e9c37d04ce0d92189c0e501510c3618980c10619374689387a69b9f0e24845909322793736236858e9b971b74363413d8206064209bc13d003604da6e4c60b21e1371e1f085089b8b144c33c85c29b870b9c1d04dc187b2107a6dfc3170f060ca26dec7db104536e618b838525320e9a2c8c56f0aae16421adc38106b536de20085189b6b0c5c1c2833a9b671f1440586289b6313dc28a4daf880e17226d6c793224e4a026d5c5b1005936a62b785529b4b01f40408d7d09e2368e3f48da18fb2142a6cfc66706b93676341869a9b370b9c1cf4d9990621a6a6cacd950655365e2d885af005936062b18d809b2b197434d4d938a5214241f084a3098e16526c8c3710d8d35f62ac8d7c9b1f302c1d441a9824206a26c6d22f0e8d362e35c86590d35362637b86969b0f0c641ae4d85842609f26c1c6f70d35360603e807b034d35fe3f488330d3535f627885549af70b9c1b1925a9af3020425787fe9aef020c9aa4d75803608da3cec8070f3935ce02880a69ae34b649bc83d3094535be6b881bf1add35c66b88f65038e3eaa6b8c1c5038207247b44d3181e234c26b7c1c303823e126b5cd6b1cfa0b6c7424d6d806e036c131842d00d135ae16782cd1d3135a67d28f4b033a3bf26b1c639094135860758d5f809643320a2c1c5066a05126adc103039606b40c84d5981b200f423e80968ee70a1c3b942b581de0ad490345ef81e60c3a2f5c5eb0bde19fa15ad187056a35521eec2e107410f6e1ee83db0cfd1d563aa824085fb0bf481f4d5785c20ebc6a34d519aa235561e283bd0d8d35460dc90c506220c4c06780a309d1353e25a841e9a9713dc2894d33836a34ca6a4d29104e5351e07983109a8b10ec20f4d3f89563c1269ec0bf07310ee61dc86c69a7700c4213847d1a73019c69bd29b012905a60808169026534d60ec82e1075e0e62574c2d1041201fc02e928f25762ba2699c16503ed0ed61da82e1218d34c62cb81fc811b0d4c169808d0ec634c400882729a630d4c0e081849a5f0ebc17083109a5b0e5c06848b585c2076c45a4d2783b6349a3c6c4f70f190cc60ec83309a57159435c4d29859617443224d2785de43a2692d07f096241ea691c31906ad348623e80949a3f05b41a14caf8e02477c4da4c7186521dec3d283a6981b48e487f86ee89cb12d427242b985720adc3634bff87a2103a5fbc43100d92fbe16585d1221609025f2c2ef0ca92f8e283812497af447411b4bcd82e60d0a5ddc1bf01f6210a574c273069e0e62572d23d00d12a1626190ba912f036c218889694db1bc43bc4a6b809201ba4dac1bf01f648e215fc2ef01fd0aee15f86c50575251e22080fc924f0d3c1d2839891d347bc91c48dd87620d0a3b9c2c9040e1dcc13743d78d721eb41d443d587ae0f5433f48d983861ffa455c69f0689225e25584d090a30bbc1d0484d8e02212e8ef9238909303a4423c171008e01ba422c75b21fe05322a6c04d036a1532421d1ef029920fe07d814c88e301ec238483d80ba467241ac05d23d51b5635486d4905b01fc94b482b81ba35d2230c08108c11606258858086670b5c19948298d524252413c6b12235208607790d486a3) (ReplayFast.packedGroup 6 0x36c23b4cdfd0b290d7e1af8768a28f03dc91c48ab878622aa871c2570596438a895c1c521851b9e0dc86c68a9b01fc10486e6856b19e428b42ad856a461c156854ca24b0a4404b511b8b5a170a88cc57907831fd439a43b987820ee288ac6f509a5444e1359084a2171e0c19751058d324554195400381b6095c16587ff1bca1c040018064a1ef082441e50e985a24862871c1c524fd437e427929ca1b70a4491050d9a48e090286bc2511e251d663ac872290c315644304885910a4a0286ac65d0655434641890cf8ef6151a7c7c5ad0b8939d67c78e74a19b18342d685c8a1870b5c93f50c18ef60cba85bc6830da142d60b98db0a12f18e405184a2a12b0e048ab5043837e46ea7e5c8310ef60ca2436c86d0d393f0e01b80671f830fac7dbc7b30e0508f69728701047a1ffa638c31718e13eae12882531d01393672681591c793e763d983e8908b21141224f97870a20747cac3a71f231eb442c4f8f84a23a0a7c6c77b06553cfe79f8e3d04b63cb27bec88125013d8e12b82531f913c7e0378f15803a091a789c2cb10793c460df81c1228d3bf633c867d04453bce1b883669dd3081416c82409dbf144c09c4ae595ca1f4276cc04501c201c2769c7b50f813b3e87b841e9cab130c20f4d698bd23bf24a6c3d308c91c568ae824681270d4c1448093030a000c008871481271d148ed92bb0e2620b4002809292970dcc363493f8a96062a49ec1c905b64c5238ac2c90e2920fe0df883e925b016c0e3928e924b0b44122414d838a053248cc0e100e5245e137876d0f421912487c40d00a617223f5c80b0fd523e6124802301a11f963f281a691c71ac41b786c691b718cc24148cd808e01d2464c65b0cba2322461c1cf1be522fe3418696911716b444548bb8c660244244c7c50f92122245cc02d09f61454095812903ed22de2ab856f0a9d22b61bc863901460b021f9c3f3080a00b2453c385075102b602880ac913f3f8c7f8861f1ff5227611d8ff887471b7487842fd91c6057c19f80c7018a0e8c0638023048e032404480871186252c17e8389202e24f4329861f208522663cf912706511d563aa80689117181c2e148898d1a168484f46698cd21f6c284486d90621dec940415f82be21b44534887865622163c1883b0d3521b61df886c90fb18dc363486d86ea217e04180870c6e0b0242dc31702320caa2a3c3170655057e0af88e2877712bc9a1415f867e057c43a8019077e0ec486e83bb0a8e09ac49e4547818e008c1238087010a3d8c7c88f951f2e395419a885a8777151c1dd81f50691216e12b888487770eec1e183b1077e031c011824710b621f442f886c90fb1abc44288bb117e158c1158877a1ea49ea436c2850032008c11b8083010e21dc363863510fa024476f8ec9066a3ba242fc26b10bd21ae418877b24f5216e1428019004608dc06382470106021c436886b0456216c43b83531db20a247e5487d8456222243ac0c7018a02241d1806090bf21d443e454783d20d220afc6dd02be0ddc1d881f110be02241bb83b100c207c41df86dd0106021436381bb0c5a04542a386371132227444f86af2502155c87a45478c5a0c5c00c8023050a08dc1958783123e1ab42a386b890f7115431148779f823dac19a8fb68a8f0224043855711b6222c115885b125a151c1358fc290df14ac430c4f10a15217e45688bb0632217c19587830d5e022403086c7117218b4466485f8106021408a81ba82bf0d040af8021003221760998db082bf0d0442e815f115a22dc18c832b0f021d344368567034a060445c485d90ba0464090886090bb217408e887682bf031c0118247067e217c437831f06561e0439c834110ba008400c8133017a01bc04380850762057c47c890e90bf00841a080190266031c0118247017a01bc19f887b10be221c18b832b0f021ce41df83b102be23e478982571e2d23e648c815b066a3cd20afc15f1c820cd471d487b80420d0400c8133067e031c0118247068223e405e801900de0cfc06380c5010e02141d1887b121f243c78d487b810a246419a891710f52466720815b1e9d245e0c08f1e921f3c541a98f1091f30c7c0428865065606043bc8f111e3e48bc19a835891df15843cf48cd8aae1ae2464c50b11530cac440c7830fb9216e0418087010a3b3c7c682891f1d16ae00c8399804608da19fc0c7018a22a419f885b07320e8c01080c502a605b47b488810d9216aa1ccc85b067e22a44718021018a054c063839902da23244408085124a06047ce48c9818a02f43bb86db03f9216e471885b067e238c46686dd11912336062802102a622bc19f8944919323241c4894c915f0d043bb485b90b623341c088ae90f724ac1c488b890f30b0406380bd062121d60c0891a8b57020c0428ef2802f16ac00b433f818a22a447180c70d920cfc43c88750746031401088b91b62054c48c808310f607d448788eb9e9e067477f487b810a3ea40fa890e90eb238c45c813f11ea23ba19fc0c500421b246d888a911c6031c042887b07320cfc43688af030223341c086cd1f390cfe01080c502a6055448b833f10b70dfc84a433f827e21d40c0855d0d0e0c7c044808300f2021c0428d6906b23c8c7cb8ed30f261e5401c87890fda23d419f88eb10b643ac16884f10a5a395c2a888f901aa019c2568577231521d6343831f0d5e)) (q (ReplayFast.packedGroup 6 0x342c62088a717512ee635486ad19e52b1e5dc8ac726c308ac97853098d5a4c229afc7a507554d0e9a181aa975f1a143438baea6bb08942d6935b8bee171a660c55f0aae33028c0c6b1005a0c848c0535985220cba9aaccb10c662cda9a9c5630ac228da9a7c4070a254d361e98462a64b4c9432c8661110d4d262038d4aa68f0134052531f862e101c31a8daf0b8608942fb931ea183430434e4c9b8ac2155c64d5345825a14629a1c74b0e9e449c35c866106554d062b08d82a67f158c0d2533d82324b4299dd33b0ab6155c654533b99ce158464f53398ade4c2a52bd33919ce157452b53398aae158c5275333a2120d9c173827ca6574cac2ab856119414cbe18b8886a65732ac2ad8ce8a65328642ab8a1aa64f0df41b44b33822a151a560cb3304562b02992cd8323eb1e7c32e91f4a6470ea47c8881c942b285460e8569143528562b085631429275e2b489d6a33f18f4976919f1c454c86663855b192d4c7658a8557162d290698e85570aba290298eccbd0ac628fa37cc6f90d314c6e1c28c70a6334bb48cf930a9497159c5255317823a142a98ac783210d292e2ac855f14954c4e2ac856519414c3642b930b8c7a1a24368530989e23e126ccc317104a366264cc5590aca157c64c5307823a4902982c19d090d4c0e07180a4a6030c548844f1f81d63c7a97fc8a90a1d4bf600e88bca5f708ac5564a6d8d1a29b297cc3170d1a1bc26d5c5cb0b8a102c6d552f78cf6209a97ac7ad25093f2e06581f692973f2c845473b8d62252a0b0c7dd0e760582979c6ab16122c6431792eea5e30c5c194510ba2161ae2977c7c510164bb62d0863d0c4536fe6df86b8a5d312fc06852e78122208c3e58486946b14a40909240946728d49738a330ac22902973c5630ad2323a51ac5650abe159c51a52e5809e029a971ca470ad23252970c31725954b6e1c283d6a5af0bcc15e52d38a5249064649240a5a30e1491a52cf8cce14328aad1550d2d4b2e1128328a5931e043c187db0d72197c28652c3a37a14326d9c62f1b654afe31e8e22a57b2e2c1c28cc6a57313c491852b786ca07540c94fcb862e3f2a959c5ad25631a4c33f52af891612cc28984f926f136463588d90a54f430434d52a5a6f212cc25152a3819a0e82950c65b22794a7e0149378a5370dd46e5529986fe480a94bc38524054a4686685caa51b0b741415289804e00a414180cf26f1495606580cd24a94a1e0768072a4fb00a400f81389b2714a46c9869ca4f30df419c5275862e0cb2938d08b176d137e26f80d0a4df0474195526b8db61b1a934c4fd0059498e17983aaa4c34a8c34d46fb823a1bea92fc68b070a1b4a92dc1dd01a1364e41888390fae1ff46c952318d561684342882524614966357907aa4af4c5c94042218442084c2e25255850600ac9bc4d7f8d0614a46bf9216a4a714a42968c72a4a314a4927c52d18e929b618b8a6d0a8d49361fe888aa4970f842e1524583a6490e0848192a4831a6c8e0c8310ef61f5c8e0523b844a0f842e4523781e213aa91ac77d0a8d48ce35491eaa46320c434c50a19a3633c435490a0a1ab20043cf8831224e435434c511b8c0a446a6decdbd0a1942868509216a44f05ec1be8811062a3bca912ca5d0242335a90fc63d18f5486e31e8cfca43318f4669495b824204744ad4db38b4236ca860d0c11061485e27888b6a42b00b4191921389fe19fa605c3ab18161a6267dccfb174e341444e8abaa42314a4287520986160b12903c317111148166c3913924f5213e427869a8c57168431e862aa1a3434484552039b1e422a8ffc40b23fb08d42e451f994c6048466e51f5a24e0caa8f8c1cb01a147b6112832ea3d72004418929c9b671aac6d948bf8d52200441888bea3cb149c2948c82a3c70b7418851e18d2618328e9d129065d472e10c82e505054716081813aa387072c0fe51c18a1646f6333832aa3771aa43418d828def1bdc34e4093859a024a45dc5691175373e3458dce855b1af4156489d8bf622728dcc0df060d38962548e2497df09645f75125807644922a6c05d0a993c7e16f8f1e90df1564437493f838624fa24bc0e7092d348606c8d20a2eb03cc70c4e2185c23882474c0fb11d136a62ab8da89a77036469d482d85a620b2230c4af08c116060e48580a1c3155c870445b894e116a0ebc1d722e946de0eb8192a1970b8c86551b5870a2072879c1db10a136962ac8da49a630744698435181aa0d42009c01321e546b603e808123f1065e3588197005246fc066937903aa01821afc2e706bd46a636d87769233011448c51a786823da243ac6b110e9224603e807f1b0d0a7649d86370d5618b445287c500f601fc32b829d045622428d2c6050d41467616f824ca32f084412551938652199c284519183b6161a492c2091249414e029813aa037414c831861f203523ae4758fa892a3254c4a8852d12b1462e07583109bff00c46ff5189a35e052a8c2c20505ae08fa09ec1d70279460e06c84ab08e145662ae9158a30319fc1ea85b58b6a00b222dc3cb08da116a8bfc5e31ca937fe06a8dff00c934ce0e680e31a6545d625e85868c9f0424929464d8c9a033c32750c9859a037c864516f80961124038516b83f215d40fb5169862e427a3a8c7110ea208c28b0c1af014d453e0d78192a29b15642788508a1af081486b4dfd822a) (q (ReplayFast.packedGroup 6 0x317e5dc924f1932208c3ed8e1516fe2dc45cc83e5229922665dc8c8d113231846348cc718be331434185331b0531a66308c688ff71fec34d4c69992a325c2998cfb18d1325666c8c9511fa338264bcbb9192e38545c888fd172d325e67d8c9698c33184319862f163531866488631161122666468bb9191e333c5c68cd118c232f4665889908aa1a1c6c1882324661f2c2149366a733115490b5395a6664e4e00e931ca71b0f94984538789e220529bacca926fa339c84c8d04a63b06ec07180a8a3cb31f46be8cbb08aa346a88ec4f12131406600e802b081d338e35686ab19c5323680c85610aae323280ccc8f0ab632f26bfd38f104e171267dd1bb0a66314c62f88fd18c533b6629856118c133a622a8d7e97731aac5dc499993421e0c4cc832898fb13c480c489d913a18bc3188b0a913b32943198b2c9133323c3178cca90530dcc9c786350b8617141fb911d19e5197e66b8631163914263438685171d0ece31a939307660dcc9c79327013e2f5c2e483f7076e4e121d9c6352726027c9cc88990b8617141b993a722f20e5444e837d07fa0f842a183b326da2c4c66e938d157e33b427893870a4e479463e8b071e0a322a1d9c6352726027c9cc88990b8617141b993a722f20e5444e932707660df41fe83e110524a9467485290abe1a6c41887d7229a14249b9865f1b0533a667d8ce919ff2af42ff8c7499d3193483193a3243613c467448298b8a08942a18829113b1a4c2fa841d0ca520a69528829113a33fc42988550ef620cc194869b062e4dd244ecb971562227466a4cff99ae4864369409f8c6a007c04f840b12812afe5898bab19fe4df49038d0491334e549cc93a907fa17dc306808507ee1a4c0c7918109de0ff41f08543263a4db45898cdd271a4e1c9d288990a4e321a44cc317157e2cc41158898a70f4e347c2531d810a0fdc349818f23020ff42a1931d24a24e1c9c5ccd10a6631a29c3d387253a20c43bd8ccd0a664bc45b6531d89de0f849d0869d10621dec66f8b93062e0ca498e91bb27162c729c3d3870a664e729d4c63506e617249d3d2ab046e0c841b253a59756149c5bb4ced99f233c45948f0519d94e8e92893a18d3a20c43eb85090abe4e7e2ac8ce4a73b2a641158afca7370c5c3438338a73302149cbc5b10b5e33ca9cad327076e4e4e3709326a7231b2485f538f8cf616c4999482990523344664863d19954e362af855919cd4e2e31892faa70f2aac1158b16a63b4c741158aa90aae2aaa9c2c37306ce4d541908cf2a7070be41d3482999a2332463085f910514df667384f1199d4dee6738ccf0ab214329bac53316d94d965c6852d16e1424e0418089017a03248495355810a4502908c55f24214cae65a8364a5db088c13c80d084e30b5c19a815701b609c2952c68324e31a1c3428bb4a3c3478433f514186ce0da40438cb49bf7021404383689b1702f406281fe99e70dcc65a802d031e4cca65ac321064600b264dc085010606ea5a0c0811bf52c4e35686ab19e1268641d8d8a9333198432e8d8292834a94250492b8942039c275491b8d562e649b28b7f12172104897909892131a0c44348fd88aa18a23b4c6b1064216c433f45438ed21f242a148db91b618bc3188b1291b72cec3198cb48f9334643188b3e8a871da42a188fd1a96101c99587c912564bb467c47c98d5a100420383e10f8a1f2448d88db1212101c48592ec91b732ec5a08c8b08aa133446d491b92824bb468d48fd91fa352c203932b19ee1aac3e287c90802101c1f08cb91213115424184cd1911241689f89a092071e3427548fd977233cc2ab879f1066352c200937524e11da66a584070ed221969aa862f0c622c3a3b4cd4b0a86266448289090ed210044328c6f11fa4bb2432c535123644fc43292ec8ed3240c20087691373133463647698d52240c2b087689207101c64f890325d924261b9862908aa101c48492ed196d246e89f89b8920b26646a584070a86326c4828cf112364bb2482c4010d5215bc482937b228146f68de8550a6f713346404905880e24149768cb29333352c20084070a864dec9be8c9d133215848dd49998a6e14cc89f8998a6ff168431e8dd51c454df62ab83730c5211548dd85370a6644fc4ca537b8d061aa464d879f10661a6c9bac5370a6644fc4ce537399de18c4593536d9a2e18c459e536ba6d618bc3188b10a6d72ce43198cb2a6d34d543178c9ca6c718c456e45438a86342a98fc315065142de0bd83668a87150c6724f959f2a1b4a559c32904562aca2a1cd4b1a06150c1b990b6a5ef08ac19452ed881a10041fc86b109ee36c409592ed0d2200b4190867ea5db16c42d68ecea16f101c40686a90d62329c85b8d0908aa156c6e586dd0f8a16ec40592ed19fa1a3c35051ed8b864bdc2e54543901a150c1f08407080220343548ca718ea11549b450b7965e329c2ad9362901b18c45974543a3da1a0c31a936b0d5220c4417880d100242442a185ad263e2ea22a1d21b19fa42dc2a192eca3db1aa48f6855b194d47b635c92330a261e0c2fb86790a32171c08a91eca6d71a642fb8dc4a6d3156c3e291bb24661f249b3c42f0905493631a924ca64f18d439d48b7a4be0e147ca46298aae1aac420912f0f8a202c2b78da9116e05ec331865b0c521b541339326a6cb2e642ad8b7ea6c71aac31886b90f5a) (ReplayFast.packedGroup 6 0xf8c1e6cd7f0b8a0c54965418d80721a3c2d683730c6a027c926840b0b8a170c849818d07ee33cc9d3821110a217d21d9c54319822ee41d9886507990ece2a1840b02f60ecc660865f0f924dcc2b78c7d189612121d9ccc11772208c3f68cd719de31f468c4269807209a443283b30d561814047854303360d3c24486b90f0615c418a88c700fa190459f92f71599190635588651002214c36886ab0d721e0c89b88db161e2b7459388a30d1613c432048db8652231411584f10ade429455248c78d56219441187ed118e22bc66f48c78d56208c3f686b90f06200442986050da21b8c63e88c5a5ee2ada368d219185e497c5c9457186e615c40bd882906cd15c6355886510461fb43688571115f32e488e8cf68ae315c459046d18d56208c3f688af0da21b8a457c57125e62c2422a8b14913b44246e1836684d300e4993869f0c1618d484983b30c0a023c2a18373013e22740bd82690cf60c8411b85c907ee32d244ec09f0072182c31a909306e64e3c5eb85c907ee4e1465a8373105344241738dea84d309a4312c6b70cbe1f249b9863118fa15bc59a87ed261909a635586250abe208c3f68269167e1b8e2af8c7d164d09a618686d1189e2b341348c888da31aac2af88411012208c3f6889918fa33aa312c4f5163a15c666f86ab1082202444c8cd289eb155c66143b3876621940478543177212241e6c8011a32214c1e68485976e46d462443b3811e150c01c93270d3e335c30583b2879b15bc67743b3861a2cdc6248ac5190209a617c85272055023e01c854304d21b74993889d011e33446558d07175a159435586b90f060c5c5608328811f1aa401c82690dba4c9c44e83b30d721e0c5978ba9062e023a134cd0b079a2274354826910021e946208b2f250a2af2134c54304d233321e6cd0b079a102c04f8039079a0ecc68186ab06e618d4406880110a64e3c3028bd7243617241fb938506fa388c67e440b8c6a0dcc8f683fd0816424c41443cd8072150c67183cd0dba4c9c44e8489090a33340bd8ce510461fb436e84f12132246c18b88891946121e34891a4890b1b746718ccb174e0c5c45789bd023a44da1f3c6c121e10f8e36086a0879b0ecc27a8d0319c6203441187ed1002214c0bd8ce51a1631042788d7d17521a2c92f861b22d10ece9cf84f4867b200442986d084d315946534229897a11920c2c11d10dd023e194822b157900e61d98039011e33d4589936b0a86122441187cb045213c419e8269079a0f8c22a90a50b16120c2428507082e0c740c28ade863b0c5c89b418587ce11549b58b130f3e449c0c28bb3063a36cc146832c87c74dac3cf912716222e1c18b92f7154d0f362a1848926d6105c55f4269a6d60f320c2c4f116264dac41187ed03360d3c5c388c5118e42641f18455214a15c420b818517661d046d982690dd50f363cf9127158e2ce219ec2290a861224589936b10461f6c278850b022a210484887ed06e6121c68491e502f60cf418a83cd08aa485c5e08889082e3452243d3091626208c3fe8d051a3632cc850856f1b9908a62a18cdc811f0ecc01c808f0a8612249b48229090e14a431286ab1c2a360c3428417173518969b48b9d164a0c5c4d08783065208ac55a45a98cb6360a243c543198508be29893068453338c591879f224e2e6418b8ab2811f0ecc01c8625045e14a427886ad0a8612242108373011e208c3cf8e1526121f6c3f6912710660f842858115022e048c11485a902f64e3c19e83150d3a121c19445a98a5213c484c869b0d3a42249ae8bae8b4f16b42e3422987c214a41b98ad5045205ec9c79089090e1a72114c8b1116614a46be83cb07d61ec437182292111023e356808e867b0dcc9ca422f9a06227427886ad0a8612241b9882310821fb46538455213205ec19e88db045e105c595433d8d0e1a14490422f8d5a208c3f684f1213201f40bd84550f3e449c420878506e6066c1a786fb11d2236c4908317213e0ca489b833d0b5208bc02e85a69243105c5d248db8b4236cc378826726012266782863d0b423752320c6ad0f3e449c978803f062e208c3f691690b52169a312c62509ea150c63086ad0912226422a864116422e5c18b879f224e0ca41158ab091331ab458d8b91062e1e7c89392fb065119061b986288c4b150c64945a78d5a429440890990386169c07c8c6889eb150c66644899932323201cc3b30071121e112935a811f18b445f8687126100e62a183731132326401c8bb906e6121c9b588230d7221043e587db0ffa1e0c40488db18de2e84678892112462ca464f8cf90a4e0f9426683171f0a143c244858f0906198c27984f50246023c2568573065208a414686eb0c4a190490648db9082424441187ed23ca0f3446d89338a4e4e3246dcc8b2732320a1e6ccb319762e1c314868b0ade0c5c1e6861b0da1121e5dc8529090e18b446d93690d0624c445fc8bf0c6618bc56d493189e20c5c34d88310ef61f5c4128329229a167c91d48bf970618c456a44878a522ee470a848723762e8a243c8230ffa14a470a9309090e0f945bc8ce916e5121e5c48b6b117e15bc212858e80730dcc2a188990336227464c8bb9069e208c3e587db0fda317c5d58ca918ee3434499893126fa339c6829375062e0f9434590a5213e1154243937b038616a42d38039022e31a60c291db0ddd)))) (q (q (ReplayFast.packedGroup 6 0x46ce07384b3091e029c00f8464a23b44743d251a581b601a28cdc70700cd45d63da83eaa2d3157c96950cfa19e214a89dc38526453e468da8f9116d944ce1bf90a0a24b0dcc1b3511d8f22428285bc1210a8d428618c8358a13f0c7c19c50898ace143a821d25f15824482819c31f06fe0ce2809c6371ffb0ad42e44fc5859e46e2525c0a31ac529065258a409ec718e48ff4daf8c6a36ba782c0d722493bae21f917499e718dc6794cd98d523362625c6b1189508f602e823c877702041dd4edb80b647a26a8c0e71aa13a5e213803700cd1ace3ad870700ca0014120430b80fa410a14bc30b052b1acc14a829726bd0c2e400879f0f4a449c9ac83aa86130c2c18480d09cf7156c3cf4dff808e01c26fcc121250137ae078925c9bab45646e6d1292501363e6c786989b871574278811b0a1644cc8ac4db585c638722b8c57116d936ce2ff8ac498c7494c63185331995369e68b862f196d36667a38e8f02ae3e026bfc2c505860c241414d758ade207204cc099241134f602580749a5b020c04484a09a430c641c08bd09a3719c41c64bbb97761d0268ac373018a031c1d093549a0b03840544ced8b5e0fe42e1409381ae024a4b8c38112e12e0e676855f0aca315a594cb29170533ee231806099e716c411985c499e308841414c518396458a5b8cb7118a133a6016818f22812e567478fd3172a094c7fa4c978e3e325c3824ce3863232a2116c22d24f5336e14383a699b31ab43578bfc99a30fe427c8516998318cc3188c20997f1a4c9094b1f839e2c7c0ff4cbb810a021c8844c7d811231f2659ccb320263bbc1468fcc996732cc14382911dd532ce76d82891f8932ae1c28381159d32a61c08358993f09ac1ab4c9980ae170a64bd19b1bf20a2438e4c95807a3482047c67b042a023a0e9c1d30212054a646c0271ae931fe8018e9f04ae40d263ec3d300592e9e5d38bd90a5a2fb25d3c529174d31de23185af07a61722634c2e70505317e30f826e989700ac013916323660334615d37900c1307e1ef846497ab18bc8cf4b29a6ca14cc5944bd18efa0ca22a4c791104a15241ac4bb38982107a5bbc68b1b692dc6609837f17812db61c083a896532db45b8852916ed2b6e5948f4e952f2b6c5d94a8f87022d12540ca81151e0dfc54b4a7797a24bac53b4b25964a398c7b18fba84cb08ac1324ba78a662f52598c22b24f52c7e0608d3c95fb2c042948afc960f2c1c5988527163d2c965d38b2497af40cc74b82571ff92f461c283891505000e02e8002975f15845d74bb397a20e245b34baf899a16525d3c25d04a239aa5cece91205a095c7fc4b8189f600b4095851496732e0459c938a9737028c24f4b959d1e37fc77d4b83a74a2e525c0cc8b19c2149c6864b398a5a14a463c4b2996523e0a595c37f13152ca60ab8e94964b3f947b18e7a96230c941ea4b0980aa04e256fcbc707122d7256dc38507022d52563cc89099a32e2560c78910a92afe08281070cfd2ace06180cd03fd2a9e0f3925a926724cc7f2825b1cf521ae435929c937b08ec89049a18efa49ea4b3c38116a525965df837f182124ce12c82631cd50e561ca8d2c92634c4c9904923924614b4298896492472bf429c8966864f0c9c28649218d2617d248dc6830d0e2efa485c1ad1b6123f63418cf691d31aa43558cda91b7330c2ad8c9289a7369c26948c783e200e2462cf910da516d627b83170b6a1452457c6ab0ab6242a2dac115226d16ce2d985b491530df485b8550909f1a0c4274811862e1a2c40848a389e221ba44cc0df09a1222606f82cf244121be3438d988ff3486c68547eb862e49ba371c1571ef11b468da913b25e119068fa86d489eb157c27a46258d5a1aac592458f875215c66e8832a89bf08ec2ec44d789ae137a2a1cd7d0fd6188a241c455090512162c584828817047418e43a381d201da1c6c38d0a4906360268138811f170c02b8236807300e40c683a30072063404785430dba4c9c244860b0c0a0dcc4328bb91002214c20584850b1e15c463688fd191115c629385708b1f337c47e8cc28ae3133435c878310021fe42c7857107ca4c247c28b27156e199c97b457199be15bc661448599ae32044998cee881732c465c8c9d267232b21f3c4cd18c90f8e98e83cd80a206ea1d9c11d115221ba134cb9f164e0c5c462418d84d2023c01c85430766102c0c684890b5a1a3c1f183731772219441187ed0d721e0c66f88af02f60f9c1e643e3977221941f188010f4a2e7c4538c3887c7219441187ed1002214c1b9848502f60f8a205c3b31772023c2a1840b091215c466f8cf710ca13c46898625062e2efa312c889177d15c65dc88650a861224400885306e615c4312462987e6170a312cceb0c7a30e492f8b9e8ae318a42b784552616307c8da8b8088170ecc134808f0c6a027c20580850ae20ff436845718a86102c0bd8625010a2ee445183e1118e33dc2a18bb9013e102c0bd8625010a228c1f088c707ee063c3208571196a2ee4420880910461fb431a83731b5608943718dbf11322e6a463c5571002208c42987ed118e337c27893090a4e2de49038c7e918f155c2b78c7d261648645c7925f1855228e04f86350da34e5c2e146418a86157c6614571962a32fc61392bd1e0912163148c7d0ade115460d91b516f50ece13483b3011d0f8e35c878306e6) (ReplayFast.packedGroup 6 0x378a10ec21101d200740398443043a10f42e35383818601ca999d0c725fb0efc75a52c18d9e3892924c0dd00d1488603b90f782ee3ad22a0c7e30a81435e06f84d49c6b4bf4039491785aa245a6ebc3cb1d722fbe21e92ce8fef01fc87b476f9d62190e6cd8eaa86c302bc2e8825921d21d7c3d083610c07187c25bd10f1d750d861be85d104b21a941658d290c8612ac2588ebd1d82076c1b0800504123ac417384b71c5201a438486f324920e821b0c5d104b20b2c120875f0fee180c8ab88590f5a491c3ba83a9060d0d7e165805d107a435c910820304123ab41428eb106be375c3b7836126651d562e887551c69251e25d85d104b237cc758820921d22fbc8e882870e023ab4888848b1d7235b44a38e28a4ff14847604755800200343aa4fe18102129c9c44fd59d52384c93f4f6d9d523d5e7658eb49e7f09747564f379d6a1ba47564ecb8d9a05b40848eab0382237475b4e0585b612ac20f85210b9a3b0475f86cf0392192471287f31031370e6d690a0995720fc9608e04976b10ec8bf4b61a706374497b4b4f98662f4c61e8dc314492be6131825d1fc12b8e5b08c0706fe2ed2570cb61070a0e045a74ad195c22b44571838915f12b866558ae106fe2bba595c51b0a3e45724bec9711656264a4b8c97112f92dc654b8b7086d70dc41b54ec79d8e0a341438eca9d8f3b1c1448f6c943714a40908a1a9dcf30c40908a22935f256c4d74ee182a205e270bce171ea539de73b8f5708ee3af273bc47d08da3aea572c0dd15ca3982734c01f083d1d4e396921d10590836106875291e70354479413b809a04ea733c7cf27021172731c0550275398623692529c6b0b6412d93889c63037421884d5041e019a6fbc2d51bed38b67168fd51ff2094c7484e2d9c5a096c12a8e629c5b3eec1308e6a86d70dac0ea8364973b2e7471a8e3104b238b271ac25b04c63b825cecef11dce38d24b9c933173925c64b889729b4713c46d1854e969b0e041c28b4c9c973cfc7308e4b04ae3cda730d39504b238ea72ece671cd239dc72e8e671cd239dc7304a8f870a2a3a9cecb9717e60dfc6194e699cce097c13082551cd1397612c8e5ca73303ac967c04b00e54ac609092cf226d22be31788ae927313dc95848ff8872170a352c8ff082e1a9444985fb127123fe47f93990d494d6e090935a9a5b18d4696512da11644b48424d2d880e34b29ccc5ff11254e3e2008d4a8d4b25149c780c5017a17dc87886dd03fa1b743488d8b0d421a94361817319354e5e04180870d821b0c161539584b6098c796538f8bee493c4a2538d86de32ea849c63921513ee612385f48ae30c642b84e7784b6098c1308fb89c5f18d484983fd1a5938ae7178e771c560a1c7184e7785120a347304e5f810e02141b783689c5f38bc72f82911ced36ae31a8daaa71737046a7849e864b00ac0148324a65318d42e142b5880e0ad46d74bf58d5618bc2b4880097d72fac2ae8559140d2fae504856717d5282e5058bf50ac62822505c55d0aae282a61ad3290ac6157461a51fd8c6e10348fe538585860394053537d8b6208cc6d752af880e425c9578a4a918b0e044628b6ca6f70e0488e8b6ca1e70ec48795375a6de17d2105c20504160ca29b9c68724524bc29b4c4951ae54d9e9118094a6cb07148a3535f81ba3a5a9aec3851b1d490e921889c9b1f1a1c6c7518d823a291a26fc0df23190d7618c826b06b90e2e34684de84cb0e2c13245d9862e1a3411d92f70bb2200c3bc52d786fe42141d3826725ad4d6e2b39136a6b311542319072a16309dc1b5509f8c6e17127f5c0e903f136d62628db49f7f0e2434385fb1cea42c494e4e758476427a733cfbf1cea399a7dfcfbf04ae094c7e74fbf9f7e09747f5431b86360caa9aac0db04c64bea7e2c05901b60b245394ed38056008c00e837326550c06984825d06010fae1e5845d1da60faa682c0451a0937ae61583d300c105a627b8db10a2601540b4447b9b620154289447987120c7c1ab438380aa04ca007c00701ba01a438587d30e121bcc00784ab1f8a22648f6838308f611e41eb4c478c6a172a5e5c08705d237aa121c2d704852d866238bcb07122d827e0c037079611dc7e0903381aa01a2816c68d047640ca7e4cfc91faa40b41288ff89f933f2412f82551fc93f267e482591f754ce6078859ca65b159c400475180760a443a88f049dcf095c7735309806a4c22991c26300d94c8601a8066a63b3234099531384ae1aca986c02702654c2e2ad8a4ca5bf03ec0c34301a5be0c02984c25d00c91bb60cb86eca60f00c40335301863e0d62320c6a90c813b4603f807d1da14636167918d1f892c46015802916214bee1648306a5e7012411b84a18c6e170a225c0ed089613ac48c84e309661282975c5ad0c0a1712965c21905ca091a6b3c0eb1acd4af607481fe8c031744774875f0fee1802937c3d30451496e09085672481494e25384d0a49f1b6c8784fa59f4a44f2338c67d0ce214923f7c579030e47343f7479d8f3a175a91dc55d1001486e02b8c7ca4271b6c3505131a2621542904d141021200b2903cac523ff18bc55249118d16244440e51f58c720c32377c3cb00861bba8f6c059265947a68ae824aa3cb17a46a251bb838e451a25bc0ed03b612da8dcc08705ca034269cc42b08ee34e28dbc109236d0eb61db83ad0d8d)) (q (ReplayFast.packedGroup 6 0x107c88b843f1d823b0c36785d1180d355e0848eab033234d475982e11d6e0b74758835305be3abc10480cf21ee00a490e82730c3e4c2269ac10d0216009c6a18d351d5e17b41254d358332030400d8d3504ae096471492651d8534d653485211d8212c4147827d02123aac03e90f70332033c086810b0052350c1e38581884243f4262cec308c310d475f43c7a71247b478985cd006e3b0c6a28eb884fb042413e8eaa83330424755819904fb070c93f4199804203140cc80d11c1e1184762857f1d6612ac1e380d304fa3adc8c28eaf02123aac03e835f08c23b140cc91851d5e0424755807d021643dc01485cd0ba2107c76191170842351421f84431d7e3b0475c8ebd18d638a2230c1990ca50f1e01080c50332034413e8eb7230a3abc086810b0052350c92e8ec321fa110c71482571d663ad41d78de68333355c8c28eaf0b0213147588209094a030c13e8eb700ba0424755807d21ee03d426084bb09863b0475d8ec50386152c30f86cb078e06641a784611bae38a412b8eb51a6a3aca6abc581098a3ac40848eab098212ec2618ec11d763b142a5861f156916062f7858089af355c75a44c59eae12ec0848eab00fa43dc25291851d5e017453991db01ea009c75d8283069e24fc2608ec084fb0424755810b01ea009c1be84d7234a476c91084c5097e3b0475d893f06a609f2910c4d7021a042c6a185eb24414c269bc8ebaa4bb031412c825b1d664e7c71452218caa135a8d2c4d7234a042475581c1230a3abc02e807d21ee00840628a73094a034493f84a91c1d469601080c501a617bc06884b91d79135e01080c509ae034c2f780d10b0312d475e427d84fa3ac226bcec502123aac0e091851d5e017403e90f7234a462453987f302123aac0e08029004203142908ec11d7e1b3c2c08e250a963af475d8d4f09ae44428d2c693021a042c6a185ad0cfd462608581090962445c760427d85063bcc13e45ed8bda17cc33f50f7a1ee0b1c8c2c027048d43de75782d71d6e0b2c75980211c423abc16c84c31d89399e25f937891bb055446e8eb49c6310842c584a90fa6435a6f6c20f21ad193e0e381c303923aa47558eb71bda05543274ded806e32162c584a91c6131ae02c858b095217bc3ff87cd105637b4422c46b222115de6a18b2b1d823afc2c58ec504323ac4015801d0aee107c8f284211d72443c37ac4ab098e3aec73b8ded0c3e0f2c73345779d8a3ac416a807f0bde030c25d84131d76187c2bb80731c5115de2c584ab00b210c46428c6b09aa15dc37a475f8ba20b6412d82410ebe1f4c3d088448c2712ac2578ebd0c263aea16dc4ab05b64832861c05d1d6201fc38087ff1e3f3ad478aceb7038a3b2c7544edb84ae46926f6c5ef098e3aec73b84a7099d34a6171925c98bf0b5462f4a83a33a3aba121c3352312090a0cac4311d7d052e74b8eb8818b052c75e80c509522a0a062c14b1d7a17bc0628eaf037a06540e681cb039e38a47548eab1bda3adc03e82d7066a34a476d45ef81ba0a3a0a5c28f1e3e3c5469480c51d5e0cd40de814b018a3abc0658733234217bc12b93331d6517be0628eaf066a06f406590c3230a15f406d8ead1d623acc14f85ee9e3f073c75b4f1384b60b643aa4aa7843e0a0a543c48b09cd2a0e0e88ec083c710cc0f14a6981b60a3a4e6c2cf060d257606d9308851f087471440c5843a38a469480c4843717a412441e3895247b2062c0cb048e073c75b81cb1d563c4c06680cb018a350410d821104323ab4758836d06a625740f28aa703c62a1c4e68a830ac606ac3a7874d0d721eac1478a6924c60aea789c21d1e253c560e68ea89e2738a405f80cb048e0844756825d1d660c447148eb504ba0efc7594e05848e3aba694c1cd1c25251e965807f1d610d8614f830e857f1a940688df3058e0bac1708eb11d5e3acc03f8209057e090406d8f130ebe0d843d084331a523af430f89471d75211616c825b094a130425a84bb0c923b0475e8ebb086603747f0857309a920660778eb28c031e3c756457f81de0c1210ec195108a3b0c10e8eb502ee1ba4756825f1e3e3aca10ec4691d6a2114761819501d2087476081d10d4a13049b78eb323723ac437493a8843b18042bf85cd032a08741254601832a0874847457f9d8a065478a8eb71d52071475f84b1032a3c5475b86cf05b62114074864910321fcc712857f1d7a1624220917109ca03f462341959d5e211476180e91c0a3b149108eb321ee065403b8ead084209543005221a1ee2114761825901d201dc53584210c023ab2702ceaf108a3b0c9108eb304b2381475890f714d64ea675682bb050e29c2910c2e301d24bf41884f159d6a0bac78a90dc908b110c4224f37884210b420f83d11d71381626180e9010e230c1748eb701a20c1416b81cb1d523aac19a883f0e66468479b8205047e094475a90cb1d6521160749220857f1a942e882bf1d89191676284ab01be173416380cf082e3814754805b038a002c75782e51d623c0440d86038c061912005c1c500b60cd4005920d23ce491c00882448017002c00688449c0b106c70253a79d8a12bc25b53a585920a1c18151d5840e0b441298240924f054c754430185920a1c18089272525076e1b181db23a94e8e8bc8eaca743110c2f48dd9083d4e7e07580d0a72b01fc169920c9bc705b475a43d587aa) (q (ReplayFast.packedGroup 6 0x7147ea428f88563ae425a8d44848b3b0c75a82451d6612e4062821d01e238a414782571d5e0bb42f288f8851f3afc53484b906aa0db4758870106be3abc176828e86db087471484b900020db4036838f8d9a384a1b6c42b1d72178c6a2435f80024744874857d0b9a1b34754833517ca3ada1aac0c517950a3e2f2865084fb0f445da4245a1963ad2121c6a514d23acc2f78ebd018a017c47d80af9c5202bc0edcde3033300040628152815f3aa47098a691d660b7c75782e11d6e096c1718ec50ba202bc121414ba2c63aaa0a2c0c523723ac438486f30e021ef402c86a501a24dbc17682eb1d663b1475b8a6904c612bc6bc89cd070e37da086c0f31a5102de0008023003200943528ec30bc610fc7674001843a38a400085cd028a043475490f7005200846a1814b1d5e0cd475b8eb5016e02bc0e381bf02823b0475584c10762043c0888d9b1c423ac4759820904ae09048e887010b0201b205bc10d1d5205140a58eaf1d6a0cd475b821d1c5202dc00085cd21ee03140cc81db1d660ebc1d041dba1ee29a405b80010b9a087471482570fee3ac40868ea9028a0cd475b835f03b601f41d2864283b729a41af8307001a43643ba419985c20b9c7598eb114d2095c3fb414b843a38a405b8001028a0434754805b004e17a445e92cb048e3b0c7598eb105d629a41318eb7038a0664780837f0de64bea05bc28f021a052c70980b6829712940008145021a3aa40108027018a052c06081db1d86098c12d8eb326de3aba0edc5e90bc63abc762833504ae12ac75b8eb309ae3af20a5c0c5048e3abc12d82571d863acc2f186131d8902de0a580b1016e00042e6810d1d5243dc07a806d247243fc3598eaf0bd213120a5c0b7021a3aa407a884c82933adc6f98eb08003043475480f50052052420f814b1d7a11047148e13000202dc058923923560db2000c0290292107c0a58ebd088238a421c8eb9006e0434709843f1d86108475480f5004203140ed8ec1038e48e400090ff01a6036c38380d11d6601ac16f825b1d5d076e0a58ebd029205140868ea9004203140ed8eb3116a03cc75b936f066a3aba0edc0290292107c0a58ebd088238a421f8ec3021a3aa401080c514d2098c00081c51d6e383c69382bf1d89052e0148149083e10840868ea921ee008426385ef02963b0410e8e291c26091405b81c5037e3adc7558e211d66076c758827d08763ae474b870b0fa6134423591111ced0cde01b85ef15ca13444228eba84fb38a475f85ef08423504761932304c61c2438586f30fa64d5418184d509a218cc2c683d6848b00a40a4810d043a38a470985ef083e108475480f52472000487f84ab0e0e3b1413e8e9700da3abc75c825b176a3b0a0a5c5ef021a3aa40e384a9051e00060148149083e10840868ea921ee03d40a592391bca43fc000919a829704347094149821a3aa487b80f5094a130425d84b51d823aec75e81c7010217bc6f2821d1c2638a20a2c10d1d5243dc07a8145094a130425d84b51d823aec75e81c7010217bc8f341458036052c1228ebd028a4a1c7144145828a3acc53480290296107c2e6810d21ee3afc709814921fe1c1c9898eaf0bd23b0c21a9322828b091475e8021018a05140798d29274d0916014814b083e173408690f70bde3afc10e8e29066e052470984311d661ccc87f835523421c1c7578067000a091219bcebf021a43dc0a4873321fe384c8d084310e0e11a41c78eae82970434210833721fe1c1c10e8e2902963abc1aa8eb314d20db475e8e1308d329a474b93231d72115e8f28ec286db10fc21c8e131d864b3475c427d804e12ac13e4355804e03140a282df06d9052e10e8e29066e43fc38387332342108487b838f02963acc05881448297108408690f706aa096c761843f0876384c0a58ebc86ab0d54034438f84ae3b6c1aac005047d0cde10e8e290293043475480f51c2605220a2c10d1d52016c87b80f500520cdc17182df05c20b747628eaf1d6e3ac40e2807f108648342f78ebd06aa10fc76185d1124a468422087331c52384c0a24355883e17340a691af12490cde01080c5269506660cc8eb3066e0d54757436d8c26381c7624337821a3aa40e2807f00b643dc19a8337094a13042618a731d823b14963893c866f043475483350412066475981c500fe016c87b80f50042031442187670f36483413983930c7e3b14171934a84fb423c762419983323aac088810f1a8609f475785ed066d09f60868ea9038a43dc07a8209066a210c3b3879b25260e3c17c857d0eb643fc0a64199896e03d40868ea9038a06640c590f700fe09f475783350412479c41f84571a9109f687b810d1d52071402d827d1e02206c013908f1d8a0cdc2e68602866f009c1254199821a3aa40e2807f00b643dc8ed8a7303323abc13ec27d05da4e9a13ec4a50042009c06280d1049217c476284ab1c1d06663a2833725761d049238209066a20b411f82f90f31043687b80f500520424755807d033209f40868ec505c60bbc17482ed1d663adc7588eaf14d20d4c02e85211d82399c75d893f095a471a086c199021a042c6a18d351d660b7416f8eb11d5e355c3ab836d0b9a43a42348e2904b643ec761436d833234d475982df1d5e017413e81091d5601f487b8d5723124aa42f78ebd05c23adc16e8eb106a6042c1b680cf0052) (ReplayFast.packedGroup 6 0x129c7628ebb0112349a05bd3a7028a3b04057808d1d5e0b2c534821d1c52095c0ed83551d6e02dc6934145815e023475782cb14d20874714825703b60d5475b80c5095212c42568ebd1d8a3aec17791f28283000406281550282249a07fc1c51ed902360a2808d1d7a03fc1728eb105da3b14067821d1c52057c8f285e91d7237041218eba82bf0514057808d1d7a08747148ec304c610cc54f414581fe0bb476280af011a3af425582e51d6201fc1758eb7058e031c534821d1c5210840af8ead042206640a28ec303ae3b0420b836c83af08747148059000207240f187ff005e1f342624199843a38a405780ff058e0b94758808d1d7a01fc1318ec3028b17a40cc836d1d81023607f80af043a38a40a2808d04c610fc761408d858e0b9475882eb1d6e10840678a69043a38a4000808d03ae1c04036838f1d69075e03f8a69043a38a402c80c50ffe072476085970b0d023616382ed1d8a0b9475882eb1d6e086410e8e2914d212bc2588ebb1d8210fc21c8ec31d7235b438087090de60c1c1d285971a62066c04681d71d55086610e8e2914d2108403f80590002187c75d90b31d7200dc03487010e121bcc1818307050a09ac75a83a50d9a3aa40e287ff09623b042cb8d3100722a2a0afc03504ba01a438486f32749051607f82e51d620bb476280af14d20874714815f1d86098c0a28ead0ee64e9430f87751d7648f48598d6d1d710516057815f1d8608747148263000208440a2921b1d7210b454f4145842202bc10e8e2901fe0b1c06780c700023aec0a28d6d1d72015c1e8802c82bf03fc1728eb105da3b1405785e91b823aec30f91971d620bcc10e8e291d5a0aec12e828714dd03fe07f8ebd018a12d406880250d4a3b0c2f4843f1a9d051e2348eb481ff02bc17980c501fe3b0c35280d1043208747148ec3086602bc1318415153d03fe2f4821b0bd2031426188f8815f3acc0578ec301fe3abc2f4919c81ff09ec75e8eb3018a123407f84ab094e3b1475d82e30112034207fc48d1d6a3acc06280ff1d8a0b8c0a380d102be0ebc72f40ff9d6603fc1b08eb105a209ec75e85ef043a38a402c84b700fe483492389250d961fd424680c5089a3aec04480d105c23adc19a8ea90a423afc9608ec0889b3acc07f83611d620b4413d8ebd0bde08747148059096e01fc9069247124a4a3c95d86cb0f420824226861f05c2192c13983891d6d12de75a8eb31a5e3c52246c3611d620824168821d1c523ad413d8ebd0bde3acc02c80cf094a130425d84c31d823aec762844d08d33b2c0e38ea8889b01fc94792bb08990d8610e8e2906c2094c234436184f63af42f78eb301fe031475a848d25ba0d8425284c10976130c7568ec11d763b1410280811dd20b648d084d71079123675a827b1d7a17bc75980ff015e3b0c10e8e2900b20314758807f05a243a492391a1096e123406884a509824a3c76084d79d9624b4754448d9d620224446848d1d7512de758807f0bde0874714805905c60b847628eb71e2a0b6a246c5e31d8a187c447436186c23aca13dceb3018a02bc76184b5091a3abc13d92dd1d62082421f84eb048a3b1477580ff061a47d414284d70eae487462f84b689af0c3410e8e291a86475475682af1d6a49ac1a2448d85be17a447c427b815e3b0c25a843f1a8611841228ec5018a4b7475882d51dd611ac07f8209061e0b8413d8eb7091a124c75d8eb9095e187c1e5845d0f821f0c92392bb1036249413983890c951186273845909d50ee62228a8684f7350c1dc8eb481ff17340578ec325fa03fc6e0827b1d7a3bac85e8d63061909ee97e91e3015e3b0c97e81471d8a173407f8dc11d7608747148eb104863ae46a280cf0621090e30f84c7095e00dc2138e7707d503fe21080ff1d5e02bc76192fd028e3b1416c80c5087e10ec75e8eb904864b7413d8eb11d8201fc0cc427b818a4b74758821d1c5200dc75e85ef01fe3abc255827b0112034429082e11c26430c033427b9d7a12ac2f7821d1c52031475d8e770dea0f2c30f858908ba1f040ff923d02aa3a5a121c4c109763b0475d8081033310ec75c8ebf08420874714864f18d503fe2e6919c815f02bc2e68a83015e1a9406285d101fe3b12057c21d1c5202bc12d82610c023aba057c4d71d8a1a9410e8e29018a09ec757824325ba034475880af21d247443808199043a1184714427b84f61a94062841d26dd09ee54184d71d8a1a9410e80c504864b740688eb1015e43a48e88701043a38a479b821d1c52066603681550332384a121c2d90d4a087471480c5019e090c47d84c109763af47608ebb08663f843af81c3039208247558eb71d620d8c13d82051d59090e10e82431c51135e35280c501ff0b8c07f44d1809601ba262c02d07a20f6475c8ebb084a398225cc0731bb239a2234ceb31d5a0d8616e8360889b0c3c1428c5e84333acc53484c309763b1475d8249042208647568eb104be383210dc57704350db66a18b2b04950d7e2158ebe8287095c5348001018a48f4036815502a6384a02fca6909a9003e75c80370862131c12b805f15ca3aec007844d1b81003e38587090de6095c1658a69018a12ec6e08d451d7238c476085211d520d5475b8307074a0e8401b870123a21c0c2188257059629a402c8d4105ce0bbc7588ec500fe15f425587ff001e050c2a643559d52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2475882cf1d8a0b2c1278eae8003076c00280d3043a38a400080031c1e12a4255800d1d823b1475783551d6a43cc75b4003815e3acc10e8e2904ae3abc0578eb30002087471480031e7d003625484ab1d823b142f8836c8007084400280c1043a38a412480031d66098c6b48ec28007001406080c50c2617c47624001801a000c7578001000a087471491791d5a097440c4001801a23740028011016e1c043b181db1d5206fc755800d00063abc0578eb301a6030410e8e29000203140468eb1005e4e8a046c19103da366a017c2070601004600680031d5e004400280d3043a38a402c808d23b9004603f807d1d623aac1b191ca8007003475a83b1043a38a406280031d5a081400280d30182003401780ff0e02474411f81410ec602bc75983011d6209040ed8ea90022366c11e81bf1d5505060018ead040a00bc07f870123a208fc75a800d000a034c10e8e2900b205043ff83b1002103fe0018ead043a38a401a802f03b600140698e1300c9000e0ed821d1c52384c017800501a602bc7598003074a1a9c01780b6800700bc0068011000602dc38587d3000a076c7548e0f038e3b0401780bd043a38a40008d430a3603fc0a183371d71050e02b83d1005a147c10b40ff800a383c10e81951c5102de0028e0f01a60874714819500d9000e0578eb303b63aa410e80031c5102be0778004805f001410e8e2904ae2062008c07f00fa1dba006c00510320874714800d04ba095c0578ead04223aba006c00501a60874714805903b63aa475b81c5001a483492391ef005e3abc19a80b700220532017c21d1c5200bc046c0351d5a0844002805f8182091a017c1db1d523adc0e2821d1c52016400280d3001a1ffc380808d1d7203047079177005e3ab2006ceb703b63aa400280c1000201fc040800d1d623aec02f8ead0426486c75c80af011a1c048e880b722ee3aba05bc335047d02be00280c1043a38a412b8e04811b001410e8e290016383a02fc1db1d523adc10e8e2904ba251c7578335110500be10e8e2904ba001406980c300d210cc22b400f84220f52002c02f000a13040a38ec0800b001475e821d1c5202bc0468eaf04ae29a406280ff1d6e37cc758800f0b9a43a48e887011d7e23745fb400f81fe3adc01780051d7a02dc10e8e29015e0234757825714d2031402f8ea9037e071c7558ec1010a349c75f8e131d8a10c415f806d1d863514007405f800a3af405b808d1d5e02bc10e8e290a423afc76084310b16050c3e8805e81ff03fc017c0051d7a02dc057808d1d5e0b2c10e8e2904ae29a400080c5028a3ac40178eb9006e109c00591ed0e02020400691d11d7608fc25d8df31d6e0cd475a86cd1d5100be0a28eb1010e001475e80b7015e023475782cb043a38a45348059018a0f44017920d01023aec25d8df301a23adc1748ec50c8a020475d84bb011a3abc6a289370ba23b0a017c1451d62021c0028ebd015e03140178149083e37cc0688eb705d219120a4c21d1c5201640578a69011a3abc16584bb1d76095c2608ec11d0a1dc418383a5019e03140a483a11d6d0526057808d1d5e0b2c534821d1c52016405b84bb1d76020436587f509823b040028ebd09863b143678e251d7d05160028ebd016e02bc0468eaf05960874714825714d20164062807f04121fdc780920d0b9a4aec40d923d00163ae41e8802f1b82395420f8ebb1d8a033c30f84df04e6191c1d2838115d23ada017c21d1c5202bc0468eaf0842050a005c037084e4922002c0b7015e023475782cb043a38a412b8a6900b2031425a8005048a1a9406882e91d6201fc005920d0fee48f42e68d6d217a3ae2005c005096a031412286a501a20bbc78f4005896a087471480af011a3abc12b8a69018a001478f8df31d6205142e690bd1d7200dc00587c1247a491c03281410af9002e01784b5028a173420f83c900163aec76280c5000a3c7c6f98eb10c3e02dc900845c828b002c75d8ec5096a031401780051e3e37cc758861f011a3abc10480b7015e0b2c10e8e2904ae00048748757243a4e04139834f09ce11ac22f8183029500160058ebb010212d405b80af011a3abc165821d1c52095c53480c5028a1fdc0028148828b02bc0468eaf059629a40058ebb0102087471480b71d8a12d412b83c7028a3b0c2e6828f1d7d001605b80af011a3abc165821d1c52095c53480590002031441e8835000a0cd48ee93571d5105160058ebb01023b1425a80b7015e023475782cb043a38a412b8a6900b203142e882bf1d6e3c7c1dd8d79106a0e143b889cc805f002c75d80811d8a12d405b80af011a3abc165821d1c52095c53480c5084210fc0a183c71d861dd440b85d1057e273432483871d6d002e76280b7015e023475782cb043a38a412b8a69028a3adc0058dc1084210fc76183550eaa14840e48ec08017173420b808d018a47cc05782f31d8a05141788eb707b2022425a80b71d5e0b2c53480011a86440c0058ea90a3a087c016802f028a3adc05b80af14d2023475782cb00163aa42908ec10d9e072410e8e2904ae01640af889523b9057e00080c526ad051625a80b7043a38a4057808d1d5e095c0628df3057e3ac4761843f1b8217341dc90e91d72474401b870106be3b6a05bc145016e3af20a2c1451d8202bc0468eaf059629a410e8e2904ae076c1aa8eb70956) (ReplayFast.packedGroup 6 0x6f603e8059006248340a491ef1f1241ac81b9081107e098c1c2918e82c342e4408400d801a14841b8837507360dc41bc800d0b0a46fc2c18137023605841ba86bf0d8a0a1485c916b01a603a407180ef11d60f047928f1d1e7a39240de82cd1e6a0cd412b86f5107d0f063aa838102321d6a0dec6bf1e4a3c7479e8f5b1c9200040e0805b059a00c40a48f59037a460c7b08b2b211d06f6235847d129a3d520a4c4730ee900361bc8137023605841b883750d861e6c2ce8287039a073c0a481bd00fa00347c188eb00b603ec4da91b305560adc2f290ff20ce40747ec9065040e1bba006c37506e2046c3cd837902c2052400641bd801a3ea20a4c1370292046479241498d860a1c0e681cf037a04dc0a4818103323d3c1c0838916bd052608c8f4f1e3a052407d8bc903160e145dd41499ebe152c8878f58823705842c4837906e20dd4361811b0f36167414381bd039a073c0a48119102204dc5a78f251e9e3c747af83c117fa2fcc43087dd0f061a021e0c37f030220fc1e0857a829326ec4c5818112fa3ea208dc37119b20de42c291bf0ad605841ba86bf0d8a0a14130859722d60e7c06980e901c603bc0a488e513162ff408c843702fa142c6d88f5b1c9223ac0008f3d17e600c416684f10236193c23f8775894e11c2285c16106e21b1435f837506f216148b580e30292262c08c8583026e13dc289847b026604143ba878310762d5c845850b18251dd61b886818a8e2d5a21bc55d034a1d2c3a39127225e46f20a4c58504c20e7c2cb8cd9237e160c0a48c3d132615740c08119034337340d24149863210dc09b87751eb600047928dd50342331c89b814908fe0f842518ca0886f13dc289847b1b6204cc08a8105086e3ea40c087c119f2142e348924f103219fa21bcdb1022a0dfc6ea8ba2850f4ce40fb416186e20dd41cd837106f210dc2c291bf0ad61b0c35f83750d02255c36282850b2e45ac07480ef0f7604dc0b0828706322db41c0937b0ae21e8c5e8906b1d2a40c403e81992122097402c81830afa1b5a0b0ca0917d6281c3aa880509e2142c09f81608f77160c27b851308f636c408a8133020a13dc35f86c30a3e19fc40c90f1141a0c642b88909144510de36186bf06ea0dc41bc868112ae1b143cd859d267245ac0e681cf102204dc4028437050f286450b82870f7910de26382e516da0e042b887f70f4e3e0c08e924f0f76055c2fb843f086e28a2402ca030eaa3c747a78f25070a32aa340ca5114220c6440b8583100a292427b851308f636c408a8133065604143c1883b0d0219fc40c90f114ce422c50048198bc23512340c6810d221a6c53348178b3a4ce40fb81cd100a2924408c4f7217e144a402c95b0f791fde5278799148e1ef450747c187521e943d3877b106636523decf7d10c11e6e1bc86bf0d861b1499c81cb22d51e663cc811923191e664d6812112b1067e0cf937a8eeb04644d7477386fe2eb2089c1130b651d5e1c087568ee315842b48a548edf0e041bf8a008ec7159c090907a8a1f12c4287475f9b9a0eba3adc12113191d5e1c28b528eab1d54503811d129d1d56090811913091d165f8812114191d062e4843b0b891cce18b837f0b1d1bd690587328d9742dc51c42d785ae0b4c7f146b3969a3102196c88106591a9e1c0884e8ca304a4097802c8c9f15646d1464b80fe3f12324c0db26451916255889881330ddc04c46438d5220420d4c5670351069e2b181a681270704049463f84ae389a309c0eb1c69180e8e48c968c03035498345ef806240ca2bbc159237500960128576843706d410d421d835a08722f6c07b1da111ee27b847a8bcb039c9b445498d5e15222c6c32125d9161e1b98ce88b030dd46bf457d895622222bbc0191a2915362b38a348a1f44648a344df81c635ca26bc43909c913160719160896f014c8a8448d9242107a234c0d721b50ba61748d8488af18d426e844d87fa126a1f6c3ed007110563c4833887db18e439d43d58d1a39d21e4c5ad1b5d0f1e6d884f706aa144a1ddd33909ce16721dcc12121110ebe090856703490e4609092d0871f33dc0c08a64870f33e40c08a6686db344431e8d1686c305dc03b435f98660484512427384e63b1c7644355a722167219bc0ef03fd0c9619283da864f0c641964307863e3e92180d14506710bbe343876085db20141c542eb8fae0c9c41242e59b3a0afc41d42cb8a6e367215fc7ad16d90a3e2998d9c850f046408e8a1684f70ff4623427381163b1c7b582911ee909860608fca849f009c0158dab203102ae07180aa848f1b7c471424586fe0e2460c424384c201ac7db83ec848312b4705423f820e49a211ec1030325087608181cb0325086e07180a7809a029a10cca97178108162948d8883c7012403a411b8ace046c6d041db8052007c09941d7823a04645224199823a046451f419581120bb49744005800a3bc476e82871dd9061e26e84a282bf072c7f5414d9b32053478c815d1c9d05360ad81591c7d052e31c84e68293159c0908f7d0a1d051e31992e6828b18dc2e441438cde459a0a0d0f526c103fe23c881f04de0e440c340c584d611e205bc639007102be31c8b9a811b12a40e487fe805f0bbc70f401189224d32006c97112fa0e141c4897e800b001480a828d1f9d001614882891f8d000e31c84a2800300140778eb30002)) (q (ReplayFast.packedGroup 6 0x60408c843682fb28840ca8bce8247288c2968a12802f165c2b5837906e20dd40de837506e205542b583790d8a0a140be82ab235205cc0b68177002e280c5e48beb178e0a8409084f10ef21e04897874d0fb6153c0d5850d089e022c23b849f1789005e142837506f2003415583710b0a0e6c66c91bf0ad6162436282b70236286443989ef10e2285c4e782b309e2156434581170246005c23c82d5044e153c3f491270f1249ec73a822525d6287216ac68b060d089e3108a1e802f1a2c3c987950f2e449c3c486430fda216493d8e750a9e1b6411383cf0c36005a169d13126010ade15b8adf184e14f415981810fc2047c7d38e570e0e37ba15bc2b716be06560908194856f0e2409082b39e463d3478d8e41136a10c42a0873485572bdc5118c3b18622d9c0c083af1b1a207a150d0b7168505f61ba837106f215ac5e78a21054205f456f42a1a2ae214c3c890a102fa060461341bd944a2f4c61e835f032b060421b417d82424a043c080938e9a456461c406586f20dc43a2400d801a1b0c04981f30b3a160c2b5837106f207948df815506ea0a141cd8195249e46a40b9816d02ee36c4032817d037a3c947248f4f1e3a3d6c03e81c100b203744da91ef21fe0b6c3838f6126be178c6a28f54837b06f489d826193da04845a441bd942204845f9417d8ad605f40de817f06fe3ea48358f831d2a26d487f870726be41943028d44837b0e045b68fa920d63e0c74a87a50f4601f407c857b01ba1e4484886d7227a12ac32e8de505aa0d5a0bfca0102422e5a0becf251e9e046c1c0837f03022e8a032d1bf02fa06f403289ef16be2d7409087bc80cb0e247d4906b1e9e3a5401980dd07121a2c18f8911227a03ec0df89b510a6215487f87910f121c1c1ab833900ca4d7c168825320ca443c5a085bf1fad05f68df8bc71406233c5e4812101a23c947248f1d1eb6193c163817f02fa2d020cac6c303ca0e6c2ce856b237e06541508a0316862bdc5e983170d0e098442742a196a644ec6098a11062e480c3438887022a0aaa0cac19505420dfc9018fa91f220e1a150c19505422e8c50081811f523e8421b8173055704846d8939c85431a9c1c089ff174206047d44195832a2da45b389ef0d06213c18c8261910e04540908db115bd06560ca81731b6206f41c48dcf1dce3d3a0decc3d18660d7c3de41959f42410408d8389030230f2059c11b0f7d024e1b88379001a07948df80931f420dc41ba839b012600341b8837903ca46fc0ca82a11f323ea416982b30bda3b5c0aa83751a6205cc0b681771f663c947b38d6f1cb64d9402d910f01aa47bc0598fae832b00341b8837903ca46fc0498f9b02aa0dd41cd8fa9059a3e84698817302da05dc7d98d6f1e4a3d9c72d910f228e016c06d8faf23de0204059c4ad2419024e0068093016605b4815800d016605b40b586c902f605541ba8d47055e0acc14282df1eca2e52059c2ab012600343618597267205542c48375050a12d488780b305420acc1578311058e06f40ca844122e2358c1dd41bd873e419a0cac17b1ade06542858207037a26d47c58ecd1ca6035413041bd8e5a1cd490e87f5105a06f483742ab86e20dd41cd40b3a07640d40598f7881270dc41ba839b012506568118f770167070c2694093801a165c0aa858906f20dd4142809323660aac15b8195038202cc1cf850b0782408c2698f768a173f7c7b784d38a9612b488c89b487830554103882d0ece48f48f7895d136a394c0bb8f80873f40847ee8f87040e1d4c4da40b382da05ac82882cd03823a3c02c80db20ba01f42a584ad016506568379067203a070c2a584ad0af21fc43f991ef0c9626d474a90eb1f05024e006859702aa1624049906f038606547c189b5221e1cd483387f5037b152c2568578832b05b48204093801a1b0c2cb81e5267205ec0aa837906e20dd40ca80d7012606f41cf8f810d9241747b2854b023628221cfc2cd061612b482e41bd8126443c828409381ae0b340e082f3001a1b0c2cb81e5267205542c4817302da05dc25a8093037a09848878c7f1f0e3a7c8959002837b3e2c75290e32015024e06b82cd03820bcc8dc82bb0422423c88781bd04c23d7c811819d0125098603e854b095a02cc18580591ca506f67c38d250615065616681551e163bec0b9816d02ee00047668e33136a036c87f830b0e0e12b4258861d1e063c3c0ca8ee482371dbc08d8a2482c3447c731411b871227ba006c37906e20dd435f86c3050a003423d8db10266076c013802102020414081811b1ece058402d8d4b08f613dc2ce8fb10b0a160c13088b91aee0e7c70e80d301d23b5c7d48f9b1cb60b340e2803102923ebc4a6846b0f1a460c7da85eb083d046e0068db106f211ec09981050202352c35f86c302c216742c1811b1a8a178449c411b86ea0de4142800d1b620984361811b08f604cc08081610b3a160c2c28d7706e20e7c2bd802703b6008445c80e91c3a01f40828d4b09ee16240de850b07824d244a641bd81a63784227857b00fa06f47838ecd1c663c347778eff1a7e016c21990c8837b06f405c8d6b0d0211cc26983508d0341ac1669036878340d474f907f20f241f413180590af906f62bd83c1094e06f22bdc1c1037e3e0a0decf891d42420c0df84af0379142e35f85eb0ca90f0603e81bd1d42394c239805b2229) (q (ReplayFast.packedGroup 6 0xde40068a0b002e0dd49698bc683430dd41b88bcf06e20de400b81a1055e14cc9c78a04855f0b4c418877b055e0caa169d08b13d90abe18b89ec83430dc41bc800d1416005c0d0800980120eac93087a50cba3e32004c371055e002495386831821002699287c1059a097c169869b0cba0cac3c0874d0ffa06940d58d8122b616540e084a908fe11a4004875085a720c441c87490ef61ff40d5831b0b2a11fc3a842af8f820b349928371050a1a74860883110721d243fe81a50356456c2ca81c10076035c254847f11be11c20d0c3710a66005c15783a90f4a1dec0d042af86e24e3c155ca8f17c106862a3938f16890666294886082ff45c4225414981d203f200bc1151b620dd400b8c2f06ea0de400b8121143213c40068a1b186a068418c86af0d8a0524112817f0bee1a7441887d7229a0f840a285ad143e48c450e417f8b963e3c2e283e1143a167c342866882930dd41bc8017024228640068a1b034249ec3c087830fb620ec8a6869d0d360f840bf86850332287200bc149024204546d8801717250a9e3038f8e850f335c3178c92833f3f4c81582511fe90666362888a829304540068379029236c40cc8a590a5229220ccc1151b6206841bc8381033214a44d089d3033e15bc51f419f8702425486f88590f5a097c9414199801a0de400b89f882930684006837902920b9452c414986f206840cc814914c906661728a5082ff05fc1bc8a2e82ff0de42ff89da829315bc353412381b20522032d11d0751005e08a8db1002e019207fc5a10715005e006837506f2005c08a80ff1b62286c61740ff801a0dd41bc8017186a1abc34380ff02422864278894b10de1a6c112859f10621f5c6e3814481ff0dd400b8dfd185d005e1bf920306fe0c7c3578687022a00341bc82851b62290400b877b0f22200484293011b1e0ea447a87a70f4605644da87890e5a0ce490e82d1041209bc30b86f10a0603fc12a92f081ff03fc0c08aa881ff0de44e9401786fe37a2006c37906e20dd41428589001a005c0cf8cd902fe048c18f837f055604546d882af0d0e0a1c6f4877b0f224bc48429301040e03e47888199054e3e443f78a3f01721414281850705d603fc30b8800854f0dfc6f4879126021dec9789085040e1a1c18f8b6d22761eb42a285490d72185c343837f118a363c89d84b10b9e245a143c6c3022a36c4157837f07360a9c52882871492256c28284f10a0e07948df838f05a63e8c2b584390b390a9e08a8db106fe0c7c15381210f0e1e94418929515610b6e8a5930083330c7c3438f1103020664462913b0a1e23d2157c1151b6233641578ce10242299a157c37f063e1a2c5b6937b118a44ec3d287ad055e293c2a285490d72183c52f42ab82fe005c399812284c30dfc6c7412382fe0dc436180170342048c6d884f71a960d542b582608247005c0bf86c306e20de4006819f06ea0684183839b19b21b145f582df024604dc16d82f10ad616740b981710d92363c1d483d71d0e439c3d18435221e424481f82ab24bd0b6e5f5868719b22ff416d8bf285e3005c0bf81a105e10c1e9688c128247068400b817f024615ac178c37104c3304486791b482470dd40cf83710d8600341cd81a1002e05fc7a0834704c20de45f58cd90d8a1674091817721ce363c1eb8e41221e10d47a582ab832a18445ed4261833e0de41b881a1002e0dd40bf86c50556098416fc68717d633641c2939d17fa0b6e18b84f10a8e44143bc87810bee1bc43ed859f24961432155cc13219e497a130c19f06e206841ba839b068a3d020d0c37106f204546d8874482ff005c1bc817f06e22d4a0bfc17f0ae204546d889fd02422e2c0c0937a833f0de41b8819f04c22d5c0bfcba3140215740c081a1022a36c40bf4261833e005c1bc8261063e0aac4ee8ab9030244cc3c99127065637e408a8db115610aae532837f063e493c1538787205a33dc0c091330f26449c1958df9022a36c43028cd4854f0c7c3bd879106564c0408a81811b620aaa130c19f06e230420cfd1a9249e1a441bc83750d86067c2b5859d024610fc29284fd054d067e1ba91a9033e2f346d8419f802e44ec00b837112ce0dc400b837905b6098418c82df13ea2e2c0cf818119521e543cb87ed10b24a842a842df824227f216dc371002e0de416d8b4b16922fac27886412292424489786d70a9e18445a842db8ae2005a16ac4a706650ade720815b1e350ace36184b507390abe0c0812119890aae0908cc6850f29242968a30837b00840994093981218bc5f34017802e0dd41b883791b6204545e792810f02024c510417d91fa4412091c16d039a0a1a00bc375185e003400b86c30b3a0de41b883750d8a0a1461c81bd026e1e6c14381cd21ce05f470881950246060409083471e4105f64bf85310a5e2bdc0be8bc2837b005c361859d0d7e06f4348924f235205b4338843f07b60a9e3028d4e837b0dd41b88379001a30e414281bd02460a9c57b8ee722b21d2c8938df8854f14b45e182a1830204843af41bd86ea0dc400b81bd029e0e6c20b86c30b3a136c99c8371037a0cfc18286c30b3a1b1432682a1087e10e46cb82350b950a86361859d0d8a089c2228145055e0a9c8cb82f0844f33cc31441bd8d86167436290e7032b10fc47f417d887e493a00bc37906e20dd42b58017187205f45e38a17131a) (ReplayFast.packedGroup 6 0x9161558b59055609145e142ab85560dfc5478b788c8f087c14046418fca1552314c55d0ad23152310c55b144d187630e85690ac6315a30eca2d0ac2289a30dc0c121a507de06180cd03ed185e30b861b08e611b477a461ba08a11f477b46179df2413c23b90468c2731440dd4611a5e2183e1129263090917861bc85e0836706cc15e45f38ace159451345f1874e099c17988ac8b5316a47c245ed8c724a6a2f5cba717bd178e8d3899e8bc318e405182c28b9f002436345a5881a243c28b45858d5232222bdd1530b2915c635690a28adb072c0d681f68aa30d8c8df454f81de478a2a4c6dd1b91151618b81152209150608e88848a7b18bc43d444d8c6a1132287c1192209094e7968e3d04a63ca2285c6e31e7913f60ae815b1e2d09ce7158cb302b609ca269d2130cde145225fc637215112f631b90c489730dfc66d908489631ab473d42d3862e0b4a242c379014618e4162448186f218dc9354475995e1802234c25d1ce50f3602a83cc88972f742668be6886f089413d43eba5920cac33086671b790f3e30584010d421b046e243c18d621da490a4355957e144425b42118b6208442e242bb808e01ca124c61f205105d604291f0809734249288ccc800b0b9402f804b087a0f44002807300ea030c0ba83c1083d001621e83d105ca017c1e78005083e03240678249049e05c46d84005879e10f4309804b05ca017c9c183d106aa17cc2f884f7078204a41f5915d005a31f404380830d4a0aec002901b11410fae8ec8dea879f10f469e43c19b620d521dcc00905890d5620786351f1d017e024821106aa017a196c3b902420cb21ddc07b01023b521d7c4bd183d0e7e59f82f9189d0e761b88364871f13ec28b438787122f3a1aad19706aa181c8cb435f8ca2145a1acd1cb05810d5e2948aae86ab10f410885ad25e5044e33c8112830f18e40c3433394ba18bc51c432789561352079cd47019e03ca18fc1d10b390c6e8298e630b910b462b089d684df2f7429c898884130824168826e8623159c090910a8603182c88342f78ff2340a178c7711472158c65342eb897e1192172c443274217a401584b90182092216fd0e71241046e03e88d8816702cc08d8a1085432ecc873422d8a5a14a4580405f80be01ca10cc5690aca28a20d0d2e30ace159451d416983ae04844ab40f381e613aa05ac36d1a39019605186391281010e9a786791b5d005e0bd8064801b429422a8484801300241bc801714c60034004801706220dc40218c03016a0bac08a82de816b339c0c0812105c9010e004801719ea010c0c08009002e43b2021c0b5024200340048379002e295c1b883af0e961d1c3a791270fb244bc917854702d21ab435c8b55064e010c6c341699bf22fea05ac0b502d236c408a8371002e0024178831082d3005c0048cf506220604004801706e20dd4147821900c902d60048cdd002f0c4400b800d06f20dc41ba86bf0d860a140b48a410636068405a822d05422fc216dc30107510a86361837506e20de4006801706221afc0b4831b034202d41428a41045a060416d422d85420484278822d0d5a0bdc3c087830ef61d343ed86b90f4a06ac1d788610a1a0eac06b8527007a12043bb809711e61c448f789b503f605cc18381771c6d0bde090854716a508b60aa81fa816b0684188831b06f21b0c35f8371002e05a487885f7148a27f44ed8a5b141a0dfc27883170d5a1a34816823b0f0e1e2c37e87890ef61e44412880710b21e9c978832b045a224484285a50b4616846ba83a7022e376c17b87670eda1bac3d080b50c8e17720d0c379149a1b0c35f837106f2005c0b48cc306220dc45fc8df90ef61e940d083a8863700341bc8371002e0c4467286c30d7e05a46008a5503020a846648b8d22661e4c555878920590c46188837518710c46004831106ea3132188c6c30d7e0dd41b88379002e0c440b48c2e86230dd41bc8371179e0a845104169a1e21a446a58169162210ec5d941698d2205a2183c16d03f506663c887e706b2199c40a401786ea002400b819918990bc61838b5485d7339c0c082e59756151c89c9132808713c443093871afa1434293856d0c3211d402183ea83330b940068009002e066414290ef25021de43c0922f0e9a0bac0c08cf485d7338c99f8d0c85cb002400b8199024237f466e42df9b62333a16dc28f172505a627b877702d21492147c37f05b506861bf8b9e83330de40048a63002f1b0c2434009851e06640048017034214cc43685ff06ea2a52169c68722090a3e0cc800906321abc00b800d06f24a043bc912f245e0b4c14782df24ae441432d88fd0aba060489b8d870aaa186468342df86f2005c004819905a60a3c00685ff15790a3e940878310761e043a6828f071e4cfa169c01700121ccc006837913f2005c00492810f0620ec0cc8733211a0de44e541998012005c1bc81990e660b4c16f938f13e10b7e94087810e9a45649c78b6e85a7005c0d0800d06f22904969800925021e043a68a4522b2330a0ccc00d06ea0de461a81a10012005c0cc82afa71e30520ccd2d3184e4a043c087db0e9a06648ac8a16834300341ba8c41002e00249408779245e00341bc8a550342060467241a1a2662ea2004c371001a30041b881a1002e0de40068a0b055e00242948bf080130de41b892410012281a157c1a106e2)))) (q (q (ReplayFast.packedGroup 6 0x2982301cae115c517e666a85291a0117ce5d28529171d16d64f9862f13f516a62d48b7f0aca2e322d4c5610abe2dea1acc3590ac615a45bf42d185a22a8c2b189d0872b0dbc1ca435993e615844fc4347a6a6294a056c0ad0bf1087e2c28e1482c3053c37740c58e9e0af2056c0c5015a1a942fb81610c6e33cc3368ced17010586062869502c20d142fb85ad213e02b467986a523fa13ec31b85c319da1b640f1846f0d260d546d84161815a17dc0628cf30d4a16b48fe84fb0c6e33b484f8603043e0d1c30e86a5015a031431b85f719e616b484f8ced23fa13ec1a381610d621a021a3c6950db215d4137c34903c611ba0b0c0c506ea0582122c0e30581058606285f70b5a427c11280ad0c06087c2c2824525e21e0c35c86d50bee03142d6909f044a4bc43c1883b0ef2424410f8687015a47f467986a50c6e33b427d86030d2a09bc0b0834903c60e2423786d30c760d62137c6a5055509162c28b7316d62d143178876818b031410f86950be602b4352869309ee0f0489f839b048a0d1c6f886470eea405a062c5f303e2087c2fb80ad0b6a17cc2d48603062e1a9c01c913f0d36193c6d8811506561de43c1922f10760584062826e8be7087c2fb80ad0c0617cc2dac5a9015a087c2c287d90b6916a610f8b7486bb0d7457d862f16050d76318863318b109be57d855b15fd087e05686a50bee17fc10f87150a7218dc6798ced0556258210fc21f015a1a941e0426b84d64c2c51c426b8ad2157464e421f8b5202b434a86a506ba14e43b6913f04de26444b689c312f609ac34984f71b6211ec6a5837f068e0e6c09583f9202e37c410f802c86bb0d742d4c0ad0d4a0f042d481f10edb336438a842f085217fc05685f70c062a9453888bb13b51c562ff871514fd0f062d6869309ee11ec6a583f907811c56056869b9bfa4342301c5ad0f4516a62ff80ad0bee16b43d18a7f158a1e8467f8aa50d0e47fc299934086bb17fc53f8775152a44b454543598d2624843c7871506b2030497242ab8ca236c210cc5690aba2df2056c5ad015a086463285ad015a17dc10c909f044a0aac60a8b75153e0c5c97887790f061dec3c2883b0f4a4a541c28c88855716b405685f7043216b431b85c307c2427c1128b75055628bc3f4894a8557159c09090b70f021f6c28684f118d908662fb909f044a17fc3b6894b14fd02b60568c65015a17fc557416197b22d148568980815b02b40b0855918d9058610c80ad0fb216142fb8b75182a0c5c1558c88815b08642fb80ad0a5a17fc0b0432d8b5226620b0c5f712362ee40b0855f0aca0cb453f894b265e089408e8f8f0c6a07ac4d3432d988200e45d492991801058634d88310fae1dec2d68d830c5a170c7c783e1044a464a056c52d0b5a0cb411285a71f1e18b431a87fb015a05841ae86028b5308942d483e10b4d180e56e89fd10222e12196c94b0c060cb42f5c6ab176d0d763438e15265e1aac0908a5c84331dbc29685f704322dd42f592e106b917ae2968779245e07c434a8c6316722bf401c80c50bd51fa60f892508fb332043188b0486bb14b42d38f8f0c5a18d41ae81f117050d761f083770a5a161435c879f0f061e5c3ec92c3022a0f8c0bd81f115fa1a54631803906ba17aa10cc76f0bee14b410c82250b0a320458287e9145d086629685850b4e3e3c1f0862d0c6a08643cf87d9256228ba3b7c7f70ede08944a58b748edf246c3fb82250fe61dbc4a581e912f5180e1f083e52652252c5c2432d865a252c3338bb715ba27f431885670c051fde2fb85a71f1e18d43168bb9100a17dc7c786350c5a169c1f08bb903e21fda402c3e110090cb64a5832d13f920460488121000120162d487fb8ace159451c47f7891216a23f9c91b0bfe29fc4ed8121265d1fc63bc878522411fa6318831083332b2455d8a8913b2066455a47e784d644b23f2c687062e047429888868b6716cc2fa42ab870a0aaa3eec6af0d562baa3e0c3f726511efe55785fb19a51ef63dd85fb240d1eee687862f19591e8e20393288f431aac6d985848f371b7c85347958c6e15d23c9c9c30c6225b23c5c4fb0db11e1e2b28c9c8eeb1dd42ff8c8117ba09ac5824775a3ee29c222bd10f08ad1dbe08e8531254d1db62968aae8ecf1d9c1abc35715791bfe3ad86fe8ecf17ec67e852919a5089e31b82268ebf17ec67e8a5b0a9a334a37fc6ff155d1d6e3ad85fb19a6157c67e475b957a157c55747559a1e18c459a46ff957a28d44ed45f98bf22a7c2fd8c7a8bf317fc2fc8ac28dab34643178cb8809714cc025466d8036103437f85f719da1a942e186790ce619b436a44f989f201823a9c40126891d3e97282c08dff1a942fb85cb0b8a10346cb46f58cf6023c2e246f1829205e2377c5af05411bae06180cd03f91b8e317845525dd180e0908da089f31d643014409808e145a1fac4090a2a144c1fa8650881313e427d86510812146236cc6510a291b5e34185570ade1fea36ac4b70a2d18a693d8dd125051886354916c8be718a43108a2a843317cc10c8c528d4f31cc2b08c58872b0e549954681996a24e2337c77b166636c20ccc3891aea15bc0c0819910a506966d881150349193e3278c788cd30c5c195856b0dfe1de2327c5371209150629885408c97048488242ab8d16200436a878710a615ac19c833b0da608e409f863b05bd) (ReplayFast.packedGroup 6 0x1a644198c8f0c5e12c465e4207815a0984092913f0d0e1a6441886ab0a5212241438800824b081c09286ab0d0e02b434d8a330ea6362492d86fb0c622782092c261227e081c01c819b0fce1aac0aa80ad024a1fcc318929915cd0496355862f0df60bbc2b0812517d9081e10386870d3628cc3084207815a098489f87f70df64dcc11286370d561a1c34a848918ee362410388a319391fde05686ab050e1fce24482ee8df71aac37d47e78fe628543558687015a1f9a3f9c261227e1aac34380ad0d2e20c43f987f7100208142b28c1c8fe71aac6148c1b0c5e15843b047e78fee36223b6c8650ec11d4e0568c610ec11bee317856505dd1b2e36582868df31a5430646159d163a4c30f8e788c231aac6c1862f050e496c51c423192323584162420d8c1a33ca103c615068a4142092d3730d0e1a64418877b0a8e00fc18b882f0f0a1e443f3837f226644b437c833b01f6081c118820d024908f60968371197608f4328455f944242dc61743f59a5a4df41fa4539a65a4d844e7436b93be42dc578423d864209dc884836b047914c631a90cd188d143e1f9814488af028c2af42618df6098422b89790a7214c45b9938f1721115e13089c30df614c4130873919ad098637d82610eda098422b86ab015a4d244ba862f269225d46d8811521aa156c4bb44578df609843b680ad0df6098429c938f26922dac5bc862f2466156c5b742af8d0e1aac3b0426184c21ce415786870d561bec05684570d3220c4417877b212226ac287863105de14142a3450f924625bc92f863d082e25aa22bc2610e720abc4b18631131a1a1c35580ad131e15643b04261815a1bec39c82610c22143a130c6fb0a6214e439c8c65015a143c37d82af0e7214c43438699105e424429b82610ea61fcc31886ab0ec21a1c0568699105e1e14418877b0df6115c498854702b22dda3f9c9231642497c31e841716311d4e01c8bec8a1f1bec2988739055e1a1c0568af10d3220c43bd884c855f0abc37d80ad0a1e1ce4343869910621dec18b93730a8e089431b88530d2a25444a982a70a0648c44aa450f855e1bec05687390a1e184629886870d3220bc3c288310ef60c5c882885b02b22ddc524450f8a621a1c50b83170a1d0abe05686fb055e1d4c40286870d3220c43bd854710761eb430888330d5621b428287f305dd21b64d18287096226a2402c687015a1a6441d87ad105e1e1441887910ef620cc1bc831725e2151c3088225022a326c28a85190c6e103496b839d1306261c3d0c62f09610e7627d867d0f4209dc11c927907391d4e37d82af0e721aac2988687015a1a6441d87ad105e1e14418877b0a8e18440ac828716ee24c41774739815a19be343866f0d310abe4c886fb0a6230bc37d8539055d1bee37d8805176d12e697880ad09721be49b08752897329bc25c8a888df720144bd86fb100a02b45b28a7f15ba1a7497a883a8df702b443686fb100a1a7441d87ad10721ce44fe8a7f07560464860825d02c51bee40286fb100a21c4317886e90e3201443780ad0d3a20cc40284b1173d21be9578b8490db20145b24853a16e26aa427c5ad127120562df9096900b2014056899112c21a1c34b882f0f0a20c43bd89c9070a1be634392f10df209449cd4805900a1a6c05686870d2e20c43bd87eb1029201634d8687100a30ba426d36115212116242854f0bc1210e31b86e10e7519be3378830907f0b0c94682c4907b04c40958d96906b0ad46d78131025634b46cb482da12e31f4057481f96a62ec45df8381257d1bee4bd891b17261bec5cf481b965a2ebc58648178aba156c51e416982d2075c4d54815a52e337a408c63115e920164c886fb18711fde3178c228fe718bc4d347ef8c5e2e123f4c6310c5e2b523ecc5a125f11e8627d82771df90c9e06a87a081bf037c193424f8046093a3e0c7bd1b5515460ea85508f7f03ac1b047bd8b5e1f021ddc07d07750116022920e83131afc35e82c503120b0a022c01b032e1afc3588045008e184a2afc55f1b251e8e02c91dc84871ac490a4035806a090a0a3c569028d08162af82048f4300f469c478f83861fba2c6c0230b191d9e6fd92088eb71abc43b422d845a2c1a3a9c37f15d508b657e822d0a662c5a37fc0ad0ec1012e34a804a8ddf2ea42af8b92886f332c2b18a42868f0d1c2b3855913ed0d1e5c5855d13e90cb69a983470ad23292056c437176e1aac3d08ba90f1e02b42fb86ef249a2e142b0862f0dfe1d4c5c9876f065917ee294855f1c2910de0568417015a1e3c37f87530f4217ec3558687015a17dc3b3875b129610dc3de475b8eb61d9c6c147878ab21e1a3d0c78f03d61bfa3c7c0ad271e02b420b878e86270ac4189478f8f7e1bbc3f287a08bf72b142fd8d0e8edb2e4c298897a8e9f2c748898bf08dff1e3c3b686ff0f7e159c3a747a1938217ec4b046ff8eda1bfc05687bf0e9e1bbc85b87830f42115c3de47a197721ae23c7d38f01591dd614385291a0618bc653476f975214a45c9476d882e02b23afc75f1486159451b475f8ace15a464846818ff61a023a7c9db0bf6296a377c6ef14fd1bfe0568417271e1d7c37f47158a9a27f2377c5fb17611b661b8889c8dab0c5c5a946a79ef6056c7434681992615a4522466da16e2ea2327c6a90c9d0fee1fd84a28807100c02985188c9f1aac2f588e9216e)) (q (ReplayFast.packedGroup 6 0x2dd22a7c54f05890b6616c91828ea71a4c121474f9fa23fb412890248e2b08ac9b946fb98b614cc65342198a8e0862377cb2f0a662c121cac1eb0dc109e613c83948db34d8c5db46d384b63fa2189c04f062517ce37b85f30ec1044e33d81128d9729c43198aa487c7093472e4207840e15742b38aa8817f184c05f83e2847f00b411f81010a491ace8a68c928d4f1a9c2b3855d162917ce34286870be502fe02880be8d4f278c2ac89e489eb13d467285591999192e359864a8d37320c62e845518dd0d9e42c8e2283b3074c44e81d906cd07561b281d52211197677081fc8cb7196c1c483851789196e5a3838116b502fe30980a9017e458a32ac0cf2545193e66f921919ad192e60287731885189606080c30ca9105634586d3082a215219ec6a9067918569c282bc8c234e7456f8381070a2d22307ca1117d2024457745fb8d4e41022f0c6db0d4516d65d986708b53337c2948d0a87271af40308deb07250926124889e8b2b2ecc20f85098a12149222bc975047626921e9c45707a5157e1e891028aaf39dc70b8f508a1738e41288e3a8a1303348d84503957a133455244b9897226fa276c5131a5a13ea1aec35d190112e626689a688d33fd40ad8f7088af115c738842b1ffd115e21884231cdd10de21b8fab1cca095c7e644379fd211a47de415782ae095c28541579e6a055c7b943d39ce640042139004851b3eec771828d1fc506660cc8a7c8493092412b861484934044124902e8727128c96c438fa61e07e2109c213071e10cc2128e88871f3a44213904a86d7101c271435da43e3222196c4cd196d0986067922c84274164746842d208d012e928804b18c9039e3c388da814b0ad469684070c6a33444a0804f071e4df405280c301ce4de4891420793aa15644e941a7890a178416e8aa680af12144569097015e084c043805707a6486c2c39288824b14cc5d784ed21190036092800d176d047e31e8bb0801b003409281a7040e0d1a006c125034e1aac056800d26c6081c08f400d824a069c0068261015a081c1ae89fd17260cb45ba435d828e49341fe92a5030e079434c808b106220bc4fe8b9316ca1d2484881210352441440f817b062a1b620a3c6ab0fde051a103c20700190cb6296925a834f0984092913f0d5602b49a48db1022a069c10cc21913e6156c4fb42ff972e159c500411fa4661d8432e811e828f246c3b0411f94024d6c5cb400d801a049413086ef227e047c4fc855d1731047e2ab8563227e27da006c1251752047c00681250d5602b434a814705fe1bdc3b08b290a52493428442ff824a4d8a0a3c11f024a1dbc0568125001a047c5b281470e2a2e4a0a3c69d10761eb4418877b0c6a2e4c22b86670c1e0ca208fd349001b0494130832d001a047c092876e823f02b409286ab0fde1bda006c0ad04c2049489f86ab023e1fa43b086f70cb6435408a8db70a320f840068b6b0a662dfa006c6ab001a27e456c8b9908aa051a08fc0ad04c2049489f811f05fe0d745bf85331b6e2daa1aec6ab0c5e208c3b090d50f96196c6db851907c200344fc8b9908aa4c14457400d8d5618bc41187cb0a6600345b742ff8d5604540d3c7ef21a9047e14280ad04c2049489f86ab0dee1a7431785b5106220e441d8b5b16fe22cc45887490ffa1eb48ad83a9075616542548a7903920b3417f8a73011a4b1c386835d023e11c40d38b7d030216441c9435d8d3a20c43a490c11e0a06aa196c5a9227e0d62092c125015a4dcc1ae822b0d0e0c5c882832d0e7227640908aac86bb049418b80ad0d0e0dac8828115065a27a4090855e865b09840f5832d024a0dac34380ad0d3220c43bd883b0f5a20bc3c2879109722bcc9b08a92865b04941b58687015a1a64418877b25e2089418b9105022a00e41ae86b70d6a0cb415a8437216e17ec529435d824a0dac34380ad0d3220cc18b9105022a20c43bd92f1044a00e430888390ffa18941ae8293015a302a1aec62d165a27a42a68b1b056a140c1ae8533103518963438125015a1a64418877b06d60bbc31293610d5a2ad2308caf3187e287c2a68c2d056a308466084b1186d157e6d88b1a8a73021c1fac08310f10dae29c836b024a1a1c13080ad062e0fd491291048a731a1c056869910621dec1b581250e721d7c29c90b7050e1a1c056869910621dec32782ee8a7304941b58a5c8a0710047fe436b84c207ac31b812506d61a1c0568699106220ec3d6879106f21a549b9822525ae210c604436b989204961b581252692140c05685388a07081c09293490a060dac30880390abe18c44068aed0a524a62308c0390d0e02b434c88310f221d3a2afc687015a1a6441887910d561d3c1028c0122262cba281c0ad06d604949a485030a7314e4343869910621dec85b935d14c914e69ae8cde86d70494056855f0c224d2440886ab0d0e1a64418877b06d614e461746118abe098489f80ad185e1a1c40886ab0ec2156461c455f824a02b49a485030d0e1a64418877b0abd140e09280ad0d0e1a64418877b25e20894422438b8b4218f41c541258d0e02b434c88310ef61aac09287390d020bbc31786ca89130c5c3254125824a081e0f58260824b081c09286ab015a1ce4519877505dd081e130913f024a1aac34380ad0d3220c4417877b040e122429686fb18ae105c2a38ca30a061f62244c687015a) (q (ReplayFast.packedGroup 6 0x1bf44cf882916ea49d408e859518c9026637e8343105231ec5ba8a9f0476267c4218b050c6e32242c28c810c9a0d742d085df10b628bc2ca809918ca31b403b84f10e624be424087d5030a31d22efc5a10d161dfc40385de8dfb20a463d8b75062e32241a08a9f182a26f437e885906ba497a421cb751912210c4cf8341153e305417c822b2635210e5ba831702aa2134632884310a631d40f8834290a70ecc636484396ea210c3bf88070d2220a46448a2f267a305436e8c7b16ea2a7c64486a10bee0e2c640484d82aa20a42cac4f70d22352c28a83f90b29210e3f585471bfa319241ec23b153d20a6347860516ea1a8464486c10dba1b6c9758c1518ea089436888258ade31b2132c23b26c20be4132437b8ef61f5c1bd481f8c0a493a1eac38907a90dee1958667262d0a6e6e9829a836f06dc1bd465b81d2357a307cc8b182e0e045ef428f8f822b440598b9d0122196c5c4860f051e309240dc235046600b2408cbd71022098c12d8fe6902339f412c8e6c900b038c97247f784b22b2a251c6c1094511262248d3c8fe71b0c360830d258a4b7416147ef8c0a427a3f4c0830112127a3f3c0ad23d516962ad85a48dbf0e6c03044dd8dbe17521fdc4dd07f5147e28f851b042d1f7655f8e088fb3129c236882a8f972c7417c8c2e8f8329dc54042b7819e4cd20accadb056e05740ac8e50866f4b1419b47a184b23a023c8c8291de51e2e360869f0b95072e36181bb03964af23c3cb0f099a2cba204c407188d01c6038916f08111dd627d82450a25153e2a782c28ee3144c1fc86508edb33cc01682350f8113ee31b85b104661722122c67923fa13ea062c24501891d7e48c849c8df716448a1886085df101c17746ef8f1613ec371c3f90a251b5e6888d1d19ea32dc2d28d168dab101c29844458b6e11121ffc81118910f3689481aa826304c41e68516865b34241968c8684ef09dc769418781420ffc0c346b3a53e458a320c1d302a60c8c892461d862e0e145e84209a576082230ac3750dbe427428945a98d5236fa2d3c3190da913b620384ec8287050c1e745a58d561b8a2b4c55d0c8115162359358852b1adc14a41618b5a058201ac42d006914de18b831914e90d7e27b835e88f3193c296835c888b19e441e851687cf1a6494e9270873b2afc18d43338b8a19cc363404b815a012c1738333170a2ea45df856124650b9e3f78bb6840b1b8425f404b80960ccc34380ad1772051c9038760828f2af42b08aa481cf11142ce404b8d0e051c056804b001a0ccc07382e70c6e026463b8699105e1e142d380ad05ce12fc9cb82ef08021a1c34c8833040a14dc299913f133d0b9e34382e70a8a36da173c6870b4a1bba073c333028e003402583170d0e02b434a8697105e1e140738637013231dc2d384bf272e0bbc173847885df051441e901285cf12fc9cb840107f2103465a839d05ce16dc8f042e7a72e33cc5c042059a0633943d08ca681cf1a1c34b883305ce00e43ee8865165e23bc587404b9772039c1f382050c6e051c0068317015a07c402582a70ad20a1c17745698a52340c67292b919f90f9e0a3800d040a18dc63b8099015a1a1c34b882f0f0a169c3cd8bb9015a1a1c34b88310c6e0c5c2b483e1028a167c2d683e7104915a605686870d2e20c43eb85690b510f9e05686870d2e20dc403861509e2337c1f38c928c2b33dc677838b19d516a63598c9c8ad302b4343869710621f5c2b48837100e0f9c8a68ce519de0e2c67582a7024a31b21f3c0ad0d0e1a5c41b880719ae3334661838b0dae334c15383e68b4f19cc0308145213e0df46af939b08de48fc8eb871e8ad333dc8a68cde88f30de41e281e9058a0af423391cb08f112263178d1888f30f141e18b24840b02b4199820526c211e41734205866612244328687015a1f7458e8205165d12260a382af007111e63c1883b253a16a2199c147055f07c40064219824223248e08696828f08640568681055e051c5db42af84321a04056833319ae0a1c15743338d0e02b423c869910621dec85b833288f308643408479015a122223cc47914b91226343848888f302b415742d1963a42dc4f54219a71e086210fc6070b4d086610c821f0ebe087c10c86fb015a087c10c861d0ee20b44299858505dd0b4605686870eda1a6210fc21f170a087c168800d043215a423c82f11c2a1aac6584479815a1a744188837100e1e4431b83750d2a4a442068615010e099c1fc8cb119720e2c23c87bb17ce1ac465a884e843f15a410c821f175204945ba421f8ad218743ba8561024a087a3bac219015a1a743b6c83114aa2fd4681461d843215a43178d03024a32022b4c569153e14cc53f80ad0d0e1a642b48aa510721ff45d78a9e8ad3086455e42e78d0e45549b042d185a20864056886505ce15a438a875e8b4b48a49b045698ad214cc2c2861d05de2b4a2b4c9e715b22c2c2b482ef0d5a2c8a173c4e30d3a20c43bd82e705e22cbc5828b0f0dee133470d42e784564d841ac899885a3086416880ad09c61b2c55e8a9f14fe14cc2818e1b05dd086605682190802144c48d826b0cf22ee40a2876c8433003436f821906ea18dc43e86750ce631dc2d281450b8a018430a823122fa0b9c6b9875908a10866056891b10ca36c408a8bb904311dce31b82c484331a64418877b04321d823afcba90a66) (ReplayFast.packedGroup 6 0x38e0aa800b088601da05ec1550179038639b816281bf12ac2548ffb1b6a3fda05ec00b00dd026e0058076812f05747fa403188d205743648f2e8017025c01880bd0186002c0608e1d1fca03a47358191013623cc142829105123eec6c28fe281a7129c7f8409b801603a4735852108d100c6235800b01e23fcc2398ff108fa49bc7f7400b81e23fcc7fb8031001501a67fb80318b163fd2005c0f11fe63fdc254803101a63fc41ec80df1dc603840728e6b1fca0b3c16480691ff63f8c3e882eb247a026c24882e91fde2c9400540df9fee03c47f984a901be1c5c3e9806901c5037e7fb8031031e034c7f880f11fe612a407183d903220b3c0348ffb0fa20bac91e846b0bde0bd41a840d381e23fcc25480d30fa21f3c91e93812446037c071c0ef1fc9037e0c880f11fe60b3416782c91fda3fec7f180e31dc604247f7827d01be063a084c45b192a152c0cd85511f25037e31f85ee81a706440788ff301a6133c2398ee301ca435c7f240318062025e0718ee280d3064407890d71fe500c60788ff31fee12a40c880d300f600c47b8805b038e0772018c07b01e23fcc7fb84a90322034c06180c1017a03a42bf8e6b1fca01640188231023602347c98fed012e37b40344097821239ac0188fe5032203c47f980d30c7e09b430087030e16488c3e9809701be0822136c15503a508c6018819101e23fcc06987010f9a01a426780df0c7e082623e8ffb04fa3fba0eec7ff0f9a133c0ddc46b08e6060a0c8c0f11fe63fd4218818f81d239aa0c1d1111fe105164798f05050a0a247dd80af85d23f8a04bc097012a0a240cd81911fc5027e1bf801680cb13ec679860b203100ee2fa84c32661004e0a89242802319cc7b186370022170c1fe8013092a246439286e5013210bc39540138d7e004c0399399018211441604013a21e13e2008c011002616fc154809e80271ac400891cb00ae065c8d686bf0cee19cc335867508d618dc14285e307fa0fdc11886ed0e321c6c02e8065058a1c143ac803b09164cdc00987250e62070c16c40658d62472c38d805d050a125415187250e3e0944032917f0e6101962be8ab703062a2a008c6731ec61afc02b863700ca0b0c6ee84c9002235843ac40658b7e019404fd10f1ac501962df805708d60a1403291a30e7a42e403087210dda1c74391872f24da47641e5824123321c6c3e1861f041101962df8637221e126a02bc26d01460de431b805703ba019484b849f0fd20fdc04f81bb108a206c0c786b32512033c86388ac813f015c31b8065212e0fdc3f48127053d0196136809f015e027c02b81eb1c5e33cc3b68057013e028c1bc8637024e06ec084818f107e01941fe86f100ae07ac717826d01460de431b81730376211440d83ad031e01941fe923701e6033c67888ac815f0eb4422409f80ae07ac13680a306f200a43de83f70b5e292c0a284b30e7a027c2ea82ef0729027e358861302e611ba02bc0a306f218dc04f8057005600a400f83f7105a292c86283df0d620eda02bc09f01460de431b805709b243148e78c2a80af028c31b849f013e02bc06781e104da0adc1d08056815f18dc6b8409f84da2acc05780a306f20c2437083ed212642ac58f9379013e37ac01483b79dbe184a184c26d156602bc17787bd061102be05780f10be10c261368ab326f10bbe136860b246e2054422429f84da206c422426d81460de414f826d05de08d42df8a4b212e12cc0f481ed03be0c2406888ad04ea1acc0dd83b700520f7c76f43b785de09b41d6c5bf00c90cce358925522c90bbe14f80a3090a0bbc1bc863703d2355433a866b0ce619dc0c48c4b0bc6009c58481ba84db0a7c05183790c6e33cc3de876d04da006c2c08333076e161a14fc089017a03240f885f084db18dc0ef829f115a355418484bb04d90a7e0f680a30f7a07c411a8cf30c6e0a7c1d680cf26f217c60578a4b07fa13aa1d6c45119e20eb42c34017802e045494087790ef648bc3d285f11a45005e0518379002e06ea1e6c56302320f3442d46338c661e7a2f1c5c90d7a19fa1b0c0e906c1177e34686891781167e802903704ae3a821a6c34d1e8d163e00e930c8a83365c994444f81f20e4e2a5878e86bb007c0c2846f003e0614358835d232a01821aec44f0e850616358891900e6030c076917b0725026604c8c87015a322404c8c87253a20c43bd8185044a4bc45ba41858b1e30540c28a2f0132321c341804b06ba2f7492b8115056a31942a085de86bb0264643858f182a4a7441b880710621f5c34185e30b3e16b463d835d0bad178e0c28a2f0132321c0258635048e31d46d785c918ca0f84908811d0bbf07a44cf458f8132321c94e883110761eb441787850ef62a7c6dc8b748a631ae498a8760830b0264643818500960894298937316e9061604c8c87269231942b381210a62322494e88310ef61f5c961832f07c20612298c099015a321a0c2c2250a6102665ba8099030a161630290e4830b061460a8c7b0b0a163c64486db104a31d22c7c0990eed16166448385062e16120c2c1850bc5161641e8338830b02646448b750b0a163c1c281848b1f0c5c7b484f7182a145408a858e8b0b2dd4644809918ca0474968818486731a2c19c8ac1103906167b48c14813320a463d8b75153e08ec04c8225030a0d745ba8c89105231ec2ef8c80830b))))) (q (q (q (ReplayFast.packedGroup 6 0x34c2674071909201c47f7819b009a06b47c98083002a06fc05885971fee26d439691cd25be152c8598ff0816303ec0df801510963fcc73580150e02180404ac4311fe901c603880d5109239aa038c07101071b247b84071807a066c0388713012a11ac23b818280e3005405e404d802a020c21080b101723fbc026807103360364235848f1dc600f407184411cd502f60d690ff0179038e30080d51a6d036605880e3009901c602680b1001601c424780a680e3002c03880bb908e39aa038cee300e2040c7c9808308420054300870123be0404077407181620134259808300e2414c2108ee3002a1804381922300163eec274846b11e63c14142828d1fca4c4496e404d8176013477140bb8016036405d80b9010639ac7f78ff10796108400a80d508ee3f0a026c1b5009a01c409a80d98162020c21f8ff101723fbc04184211fea0364026804700a63b8c7358e2d1f810366058808308823dc47f880b91fde020c2108071002a39ac01b811b02ce1c048ef89b501b1059e735801500d618044b98e2d1aba3b8a08dc0b91fde00540cd8327021306d477140b9816210e404140b180e204247f7805502ce04247f7808301621a9421d8ff881633dc40418ff302123fbc0c7811b0842005405c80b10956132c06f8ffb1fca10ec21e8ff912e639ac32487030e12488c37981450606114c771418f82123fbc7f9808300e2063c7b8811b094e3fc421d843d0112037c4b98abc831f01540b3c10102cd046e08d8ff703a204247f780551fe6020c00a800b07a210ec21e84c11ff239ac35280dd01a20b1c1858f93020606b46ad91c304f200b208dc07102363dc408081091fde01540b3c1650271046e7f98ff50106063c735811b02cd063e0848fef087a020a0b3c42102cd046e00a811a82cf0374254858b26ed0426084818f1fee3fd47f981671ee212a42c58015038626d439a87f50af2152c8878ff082cf002c0b281cd017607e40b38e6a831f21242908f711fe600540c78e6a831727147164167802a066c0da8d3b1dc5058e18b87f10a8d020e04181631fde3fd4735815f88560262093c2bb1cd503668e28f92810701540388dbb07a2103c23580831f260364731802701ea04140808f71024e16b465f4127837e0f4400a8dc1083e2ecc5428ff1019e12947fb89b50a961cb48e693810316117c1a78283113d0366038805507a2103c717807100aa0f44207805701b23234093413d913e2672093c00b024e37fc013807100aa0f442078057002a04f42db85ad1c5a00e41408dc1150a227c4af413d80aa0f4420786351b762afc2e285e704fa3fec3488ff508f202d206cc07100aa0f4420780831f26002c0168d9700e6015c06c824f04fa3fec7fa8203027a093c7dd8ff500160c3c06580cf05ba0b842c68d451fc63fb42c28353045a2e9c1158a8c827b39ac7dd846b002a3f94592895d0ea21c2c77187d3092a225c7f940d99fea0f4400585bf1ff24b3c735843501b225cc54c8a9b0a52441c55040d9861e033c171848c810701c402a83d1081e18d404281031b2e040c0d6831a80e3045400a850101b23fcc7fa938f00e23dc40af81671cd60374041899b025a28b429d87df0fc2477c38389b50c024c848e981a2810706441e8851101b23fcc0b38e6b01ba3fd49c780711ee2057c00a800b1b76162c7fb84c103a22ecc881813d1f2626d487f87070c024c847718fbb010606d428f82ab03f104f602a8085035a040c8c0813c8323059c73580d91fe601c47b880151fde063e9af87010237477c08d4167a71e058e00582ba82bf002c21184311fde39ac02a807280e34e3c7fa80d91fe6002c0af8423085e10c47f78ff91cd614440b3807082bf3fd406c8ff3271e00542908ff70b1605944cd411b936a042610e8f9281df26d47b840e5a6be11b41e58f9d0e05036606c8d4a81c7002c25984e881b3036400584d681b3002c25a8902817b26d47c9403186163dc200ac031002a3fcc22080ee812f04dc09981070a25005600a815508ce005405e8f2f230e01340da821b1cd6025c0aa800b01b2073469981350c2a07e204bc015001636ec07180971e5d038e0aa821b036a461c24c80e322d503662348e6a817b025c7354015802a3fbc0aa800b09a200c673580311fe902be0318098811b10cc04c401582aa002c00a8421084e01dc73540159dc611f41f084c7002a02bc04680c7076a02f4863408d81be39ac02c847d02aa0ed404682851ab21c5c3e9882b0b12036419b40e3839a11a206cc3bd078a0a146ac870d1fda037c6dd80d905ae0a9436340d99fda036403d815501c502360aa83b51fda037c735805901b201ec005808d03363254386830f058e038e3ff81c503823dc40e98f92811b05541da8fed01be39ac02c847d01b201ec00580e30f9a0c3c16387ff011a07140e08ff71ee246dc7c940e3905616241c740bd9fda021404380891cbe3e4c7f1849d06a6234a057c0151cd63f9477180bd08fa1c443e883511e0a191414282891f7602bc7fd40bd9cd60f840aa923d0bde2c9404b8f2f00a602f4234851d1dbd02f6797810108d10056771847d007a02f400c8049008e3eec79780e301ca3f947e48f050ea21c4400a917481cb11f401e80df01ca1ed41f885071fe903be0aa809a81cb11f406c81550e221f4464a84cf033606742c4815f1f25) (ReplayFast.packedGroup 6 0xf3c8838035006608943a0830721cd00d687886dd073500ce66c864d03324dc47ed9069006647fc30c83fd12824ab480f403389ea0f5c4e78311152100c6209924f21f100562d88740801703041719374800f002c0038ff6801700d47f78037087201040384007800e11ac01a8fef006e10e47f9910f1fe211cc7718051002a010473580dd098a3e4c21d8ff90d4a129c00581d10982034429082c70061001e00a80411cd600dc21080071e5e00cc01a8fef08723fcc06e80670e161f4c88792531fe100d67fa80370842001c79780411cd600cc8878ff1002a36ec1e5850701ca3fcc25a843f1ff200d47dd804d0e06180403581671dc625cc0dc8d510626182424b404d800e3cbc7fa8507002a0104735910f1fe20f2c01b8033084203947f9843f1ff200d47dd800b0f661c9c1f4846b08ee3b8c972819b035e029c5f14037808239ac01b8fef017200dc7f78041221e3fc40038f2f002a002c7fa85190a0e265c0bc8523009a11ac23b8ee300b211b42728ff280b311ac2f081eb18ce2014025404d802a001c01b85191e5e3fbc7fa8507132e01040bc814f1dc2443c7f8804d1fee0f2c735803307d21ec43dc87af0e1609043008f93229e3b8a026c0371fde010473580071e5e0054290851b02f23fd428b85070856265a01bc06d00d2016c7f9910f1fe2016413e8ffb095e0f440208e6b002a3fd421880831fee162c62b899b006e44fc026408380b63fcc0208e6b1fea10c403683d1221e3fc400380150a42146c0bc89950a2a0132036c0411cd6016c7f980dd221e3fc402c827d1ff612bc0038f2f00660054005846b1fea10c4033870b0fa619142678fe50b163fdc0e88521098205e496e813c80d301a402d8059221e01b42dd849e80db001c034858900b63fcc8878ff100b209f47fd84af1e5e36ec24c806d03361b9c0d785991f26113c7fb406d8b1201047358095006d01a602d8ff300b20f448878ff1000e36c48d4804d0b7e012c65b405b801612d42738dbb0016022477184b5221e3fc402c827d1ff612bc0038f2f08d6124c02d8f710a423fdc2758589218a01a47c981b1248901a607c819d0725016e00580891dc612d48878ff100b209f47fd84af0106010473580d5000e3cbc0198015038e016c8a38f930e5a06749b34059808239ac0058ff900b23fcc0368f7101123b8c05880071e5e03dc7fc86a5008239ac00a86010e02477c91c89b526ca071c7c98fed1fee22d404280688113125470c406da17a12d47fc86a5000e3cbc0208e6b0066443c7f88081002a002c0e6852101620c147fb82c7095a01b47f681c9011204347f2897301b61e8a044c5ad124101b625a8ff90d4a0104887800b0662230c710889f00d325cc54e40599ff2001c79780411cd600cc8878ff1002a129c06e843300ce1c2c3e980591ee2148403484d480b300540208e6b1ff210cc0038f2f00660374033870123be48f426386a5001604fc8a389b5038e3e4c7fb84c102ea05e402c404180da3fd40448ff3221e3fc40038f2f002a3fbc02083cb084611b428383e90f6e1f8404d84431ff202b429f409b800e3cbc7f7910f1fe202247f9846d1fea141c211809b0ebe314a04dc0070a3102268b88ff50882001c79780151fde141c04d80891ee205ac76c85191dc6254c922819d1f2502267fa8fef088202248878ff1079611dc0038f2f0a0e01041f780071e5e1ec48ef85770105026e04d81eb0ec9026e220809a806f443c7f880071e5e005401980dd006e019c7f7870b0fa6133c235847309be3b8a05dc36318d1021600580851a4e443c6bd889e816310d47fa40a781f23e4a044c9191dc501660658ff31cd6037402c800b014e3fb40e2808901be4b749ca8fe28113005404440a7802a3884044c97312c1020e3ae8ff680e339ac7fa8ff3000e3cbc00a8033190901b60058bee80b701ec0038f2f002a002c07b81c71bca0b1c0ba404d88d611cc20780511dc500de9af820f0fb1001e04180071fde01c400a8dbb009a00a4082810702063e4c036805b1cd600dc0448ff3014e32bc0b340a7896a10fc87e408980b639ac02681031f26001c7f78015195e4d7a036c107020a00a40038fef1fea36ec2108423085202f2026c0071fde3fd4005804d084210ac093404d843a3e4c7fa804d0b12005400589b50e6a43fc3f187070a76140405d8071002a180409d8ee280b7002c4234007800e39ac21e9100800f016c03880071fe6398c288934f087212d400584e6800f001c77181bb002a3fd421886010e161f4c381922301aa01342c484cf0956129c7fd8ff10112051406f8fe4800f3fd4038801500164d1c05385e5092211ac7f98ff1094e034c73580dd086202c43e887cf247a4e04990806700da3eec0038d5d055211744b9827d0491034e02a800b0e51016e038804d0b12005400580f50202040c7b88f9300b601f40df80d31dc6029c2f28ff301b248e439a87d301624b3c73540b180e217947f9800b014e3fd4026858901ba10c405840d989223fc42538015084210f421d8e6b1ff2037405887d10f9a48f43ff806d058e062c49940d382023dc40818f9307a200540698421087a11d473540d382023dc40818f93037e041c08280f51fea00546dd923921fe1c1c8808e6b0c0210c421a80bd9fe63fe425a90fc817310ac7fa407180e20422058c46b0922)) (q (ReplayFast.packedGroup 6 0x200c2ed410d9ed2443c1d88060820304041508abe82130e8c39540458e3601140c240838c1e020a083c1071c9a3a02083c4fd02ad040e129850b04ba095c79340e585f22cba06dc3170da20e147cb82510671029675088cd1eb5014e08e83ea8087101c052804300a6036a06fc0ad0d31036e04b851881b3010c02540d58a6a14bc66640b1964a022a048c1430b29022e05b804d234e29fc0458a71006e276c06a80b1157a258409b83cd01224d2455240b7959629fc04fc0d5022a0362045c0d5022a040c026803701aa04540588abd01162abc05b8136811700dc4ed80d5022a02c455e85630f021d340d5808b009a037c072809f003a04bc0c489610bda036a072c78100962b2c0588abd0ffa050c04c8ab70a06438456640df81aa045401b89db01622af42b187810e9a06ac3fe8053013e2a9406f847f0b262adc2b78acc81bf2a9489384b1156d027e9be84ec809b03945664037959a1aa4058809f028e035408a80370d96037a01bc09f006e2a2c56291ff0c6e2b3435480b106e6051c06a8115226e1f9c3e288410f3e0c54565880b2122449c9bf832f009a2b0a01bc03714fd02de8b491a7159500de08c834f01aa045401b8779212202c455e81091599027e06a811501622af405b8a8b14fe027c4b080370ef21e0c917883b215a2b2c3998a9506ee0434557810702330e24566410781aa04544b08733152a2b1436e81070632327c5388d4b21e2426c224872a821b027c4b080b1157a02dc545831907662ada04fc0b1157a035408a80b7025a2abc8b48acb09ea29fc54586af006e1de43bd922f0f4a469c54a837f013e421418e83a7051629c2083c0b1157a14ac29a8107155d02de06a811501622af405b8a95159a29fc2a383850ef24244084cd75156d041e3c68098816f02c405b83730d62372c5658acd02120d5c0838d9c821302c405b86b106e6372c56580d5157a04b44b082cb020f20c43bd80d5022a040a082c6c10a9d03566d880d51596003453f80d5159602c455e8aaf0a9a276c0f487e512c1035600980d48207151c53f40d5959a03548d380e5952a02c455e8ab70ade44ec53f40d581322584557811d01622af42938acd0df62ada058c0bf020602c454a8a7f1596276c56680d5072204540724103959a02c454a8a7f0d160e1436d80bf13b60e445578db1078e045433440958db6025207dc4010ee903d62ad80f481f316b43f740f781e2386207ac62f090503be08a92d081cb36c455740d594fe0c5c2a382d30ef242443c291b501aa497a05fc0bf159903562fb856b0c761a2c1c29121067608e409f85d105be2b0a05fc0b1152a29fc05f81eb12c102c60f880b103ea2582058c9db01b6035408a8155026e29fc2a387810e9a076c4498691249e11ec6a580b10266160c55b8819004e157412181a503022a2a071c3e50131037e18e8a7e81bb158c14882932685036e4ed8acb023229fc06cc0ad05a5035653f8db1155e075c2a387810fb62adc430852f01a7004c04c40bf81a602fc55e40d3870a034c5578db1022a48d2069cab702aa1564060822f159503061d28e10817f44ec2b78ab6817b16b431b8cf300da106c3a940b983da01da059c35d19f502c627b8db108f607c488685248157168429e40a7873e2b3204dc7bd0ed9025636e864a811334741c08c4c810b36bc02540138c16004a041cc8318ba1a6c5ea8c8a80e3014c98e406d99321712035c6a7040e1c541a340698d123e52033c5af0b91016e2b3821880b307d400640078476001a026c22525d501064068d02806f14dc19540318ef61e944534003800605dc00983490007000c018843d0b9500c6001827b0096004c31b8d05087a171c2d7841308ca1104018403580121dca001c43d0006012401180870732002431b83f525e619ec9c682fc8007110400140338d0a177a001c0130092105c00185411b2e089c2e1938f08221b0435e8049005a147c2ce84f5044a2ee401986d710ca1a1437f403389ea219468880ad100220c494e84f50bf22662001c43d14d600a4013802106be1ba420b80130882000c056864d20c6417c825864f0a0e05c47a44003991a02d4326805f0082000c83182b10fee40ba001cc8d00064444018c617196d005673987a11d4d004e018841721e21b0c3608691079e1b74927910f0026005402c852521ce13bc27f81950b8a170c02d844d087a0c3443284f50c22465c3e083e11772208c3ed850d022a02fc05580b3051e06745ce4013a1e21b74883834321e21b0401884110d861b74883924f00661e2c2e1867b21ce32ec009814f103600e2019d0f10062104436186dd0d221014019851d02a2053c3b483f30ece031c1d04033a1e21b0c36086dd0d22493c292867121ce13fc2e2805b104e4aac01c92b6802b00c420b841121e21b0c35d86c10dba1a448838033006a0d0c026843d080a005429290e709fe171402d9197006d0056208851d067e053c01682170029013636086dd220e1e2c2e1919721ce0cfc0a7816f103600de1868810806700c487886c10dba441c019804d006e170a026c04d044a1a441e790f10dba33643608031249e13d436183fd0b72016429284ff00b602fc36581152215016e29c822680b343c436e8d1f220d013601890f10d821b748838741006f347c8734033a1e21b743608417221e00c4208924f0d22) (q (ReplayFast.packedGroup 6 0x5603c8014820f33b432885b10b860d542e241038e7e4e642e5410193d2016c58d40f18c623022073c0110f29037e29886590cc248aa06bc533199900060008c0c81ab112c600403da32e00f205dc2450ee2145204fc387189d020608c877880ff04840be406b80d61d8203ec37324d501ee08e837a80f301e412b8263201901e6369903c80c3042c3664051a13e143c306404d8a5e0262000c001009a246c06f404d90621dec3a48001118201344529361013d0136000807d00f64bc42a38225022a012c02b82b510fe06a4489400181e223c402680011149013602880f10099014611582f900f601fc14c86570f524a12000c94300a2018449a86db0002040c06a406180a224bc31b89430db60184409879701e2364405d40619276250c040807f0c56207c49b405181ae158c0788943000201e403e808100f60a74073892911ee36043a587470e9a15a4893912f00c21eac27784f10aa60dc448a856b0d2214944659245079a151c97883ab10d2045411282f30a32053c16283d100a201da073c07d010236043a3912f1b52247206bc00110fd02ee03e807f11c20d6c4784001928603c400080ba817f047496840bb80fa020449788f1129224746d4856f0fda215c8da88c080c301f403f922f00c223b4494835b11ad0186917912f00fa020403f8da90aaa367c473400180020de403086db01ae0432030c08100f601fc35891ad00c2353408d8d5280c346b462586b101464b5405d828300c2033c96c400180f601fc00091ad24ee49cc6a6400181e21b6c05f810102560a7407381eb0b3a0c7c0f780010ada0ab41dd83af24de08a4289927c800307bc36d859d000214640834001810201ec784926f00023c0c28281430245039e0958101017e1b6c27084db03c207ac2cb812d024e146407384d2824f04ac14e8101120e15943628126825b15b415692d9077504ae080926b0db61b9c0d891110775040631a86db017e07ac03d926b0e761b9c0db886707f6000408e8912817f1b6c05f926b053a493c2ea85bb1a96041a05fc1eb06e6219c05f811d020223442978da511ad02fe1b9807d00fe04ac44d80bf11a904ae1b981b71b6102fe902822b017d049e935829d0db61754091c9010ab6243208dd289066504369359093053a041e4898565120d040e0cb91ac820336b444840f18036250a077c0ef1b61006600c81bc8107352c1fc93491b6201d49c784f7001a040408191010d92149407886710d2607dc32a84c3047a02d46888b7101063a64836843120e1040e9a48d4b269a03dc00484bc820300249a48d4b269a03dc2cc887c81ef1ac436f40f18abe149203ac4f70a2a03dc9c7913f2202035c03a834b001a271c1cd8b710d9217ea03ac4f70a260fe407b82fd19b213dc078812b022a035c08084b7034e1e54025804f00e9040634984f70012242c098812b01ee0bf4016938f01ae083207bc4f70a2604ac004890b026244fc07b8101228201dc95a839703e2346c65d410189ee1b8a07bc02507a201da078d13f09ee19ac358910f00c24ad41cd82610a4a07c48c840d78036035c358839b221e018206bcd4b227e36c427b869107a204ac00d80d50db6362c25b80f901210356004887c817333f411d8ba880c70d2482c40218046008403140758b4e01d203bc02d196a42c203ad33b226d018e6c5802c80bb197c117879280ab09dc01c404f9b4e015c9b6403da596467415e401b8116018c2a4801b007a3da41a081151b6205a201ec03d0496093401580cf083d00f6348801b1ed20d0402780750079013e0ed8137083e2ecc27b8508807b3da401e804f00123da4027870f0dba21f2027c6cd0052323420f9351020500f6387801b00aa01dc02e86dd1ed202e41d883bf02b2040c08382cd04ae392471b8335038a00f402782b9260500f66e08e451c86000406b803d08ee03548b98d4f093a391c2118b6a81ab1c3c14284710246129472380f108c102e6387801b00aa370403b8f6906820efc08180d50172353c25a80f108c245ca06ac04f260617b440240b98aae127422b40558dba1a443508f69068235141e880c9098201542df83bf020501562c78055047d01de348801b1ed20d0403b8d3d0e3642f41e880b902020e0a05ccf69068234f471d8f351e660296218809880ef006c7b48341014a01d603b8075018639a2052c09907a6353c0ed8f311c7610ac79a401b8036018e36e84868037006c7b48341017215242ca8099176227046698cad0a5e0f9418b811d0aca4bfa00dc5490b9a3da41a086910b2a049c05280630172006c93e81df176646c429240b986ee1b7408685d4803707c47b485cd0d2204348f483410dba1a841d883bf03be07b405c811b01aa054c320801b191a02a408184370c8e057471540d583be1a441c640638a92049c05285cd1ed20d0436e86910d4216541bb86750cf213fc2ea910f025a0ec41df81f1118e03dc62880b9025e018c9c9824a80c7046c0ac810705f6026403180d51cb639cc7508e9f05aa394a097c5cd0d221a843ee8139031a0074125828104e6046a096c4ff1ed20d040ef8152824f1b7408684be8237026427184b9023608ec4bd411b813217341e9827d23f64022052cf69068225b404c85cd014a3da41a08595163902960318f6906821b741bb852f023a04242ea81f109c61e1c05241198d1a) (ReplayFast.packedGroup 6 0x1420bac0ed063905c682b854b1f3d05be200836a82d72ec40b4c157011505760ae81678b2e166c1e3415da0b234f474880a520bd0266213809882b310bc04c41578bfa02620aac4250131054e216809882a310a404c4147886a0262065c5270131002e065800a828b1a3489a400b818e002a09fc3710f2102ae2d086890d5202ac22a84f1101e150c913919e827b00042ae80d6815b0c6418b80ac8237133404c400d801a046a09cc00d138d02260068088825b003499d412b801a3442093c00d23f1045e006832c820300349b540ff801a1e6205ac00d016903ee006836c81e300345b840ef801a2c4a076c00d26d9039e006894481bf003462640dd801a2e1a06cc00d196d035e0068a6281a7003468440bf801a347205ec00d181d02b60068b54812f003466e4093801a369a03fd12f212222a440e406b823a4962027c00d009d016e0068d16809700345de4041801a2cf201bc56f1999006659a82f91889003606c800d0032010431b8037044a13d405680df26e60b9c5c9876f00ae01aa01bc2a7006d010600c800d082e00dc11284f5015a034c06f4019801a13d4056804119b2012c00c87550be5006600c800d015a016a025c01900820034056808b0096016e02b805a809702b41f38837105e201c3c2807f166e012c56e83d5167d01fe66c92a509ea02b403f8c090ec21f247df8bb680ff13d403f40198082003400c407f8c6217ca025caef07162b3a00cc0ad07ce20c466c84f50ef60062020c00d09ea02b4020807f00ae012c112809326e60b9a03fc0ad001a016e1f388310ef601fc056805b0a5202fa020c00d015a022c1f388310ef600e427a80ad012e2004020810101a5025e3bd86a901ad024e05680de80ff02b41f38837100e022c3278b9319ae03fc6694019809608940498800801b0abc04b9349003200343e48097011602f403f88310ef6200406bc6610d564bdc59d407f815a0f9c34e924d00fd02f605680bd10621a6434382fe817b1ad43e48a65265a337a006c09701ce003204bc04b044a00640008bb9001a07c440b8cb90032122405685308033003407682af015a4a74418877b0d52022c00c8097246603c459880d724ae02f409089ea812f0abc00086b7015a4a74418877b0ab204b406e401981da0abc34186a9015a1ac41b784dd10ca1d843408097003103b631b800d048e0034073804b044a0abc056929d10621dec354809300960894135853081bb283406b8a4481b34e3c00c40d7a4f6089406c40d38082049a060ccd504762ac205fc66d14a9021635485710ba60cf202ec05d052e4d0a02ec6b7052a06ac3a5874d224e1eac19780dd075501660908dc2808712d491b40318132170c10985af0b5a353a00cc0370032078c018803700321cfc024800d046e0dd442f80ba8063010c01b8019009201741128099005608cc0188073018603b49bc912305e2219406f404380b200dc0f18019810a017401b8019191a352c206885c80331a54042834908de0034021805d006e03ec05f85bf0c1a0064427867d0a2d006611980190ed6091487d40bf89c602b404c8e9120b210c405f4043810a01740214085a69242d404240bf806e0894056869d10621dec4a590870bd60d641738760810b00dc6a585bf00b202b427180991d224164218905e80bb01d49a48865015a246c34c88330e722e142588000806f012c01b805d010a1024696844480bb012c01b8057015a026415784f50072035c66c800d0dee07a402e40bd8cbe200203fc0990a5a337a01bc04b006e0f2437c840880b74a9434b8837100e016c52e8a5b14ca168431e85d680d7496c4fe40378096026401b852d0d2a18d494883e1015a1a7441887d7229a000201bc08b17260264056804b006e1aac00686870d3220c43bd807f01ae039c095806a80ff02b402586870d3220e43fe88310ef6003466f9361163a039c6668591000100de66b80ad0a5a016c52e40318bfe022a000c001003602f2000cc3900fe000489f80bd01a62e7c67b8031070a0c5c03f84211986149c01b8b61164e015c08b8c9c8063339400081eb00fd00065cf800101de33da000ccc3000200c41158a7b136e02fc67b4031936e047467b832f00622e7a000c001018202f2000ccf700022b5c0778138800333dc03f8b9f00ea000208bc9b90ac215ea01fcb610115000627a8385027a04fc4d48de90d521dec4008547022e4bc401f82250c5a218c1c2868b062e02f489d82db075215cc10587a70f122ddc00084f30c86168c97589b2827f4b4408e8cc2827b0e1466689b10efa1faa09ccad7162a02fc4b4412584560be414d90ae817b33d40068cf519ee02b494e88310ef609a467a8cf700fe00dc0568cef00ae3274025822510d62fe494e8837100e04e467586370d621e6c672891f024a02f404c413987162e7a05ec607017901fe67b8b9f149a01fc61c92d1022a04846d88cc281f708d411986370aea21d407d86ef04dd025e6db840101b2100c0fa809680ff006c67a8b9f149a02b418b866f00fe330a09ac423013104ce131808a80fb1ac403e803882630afc1b340d78a5a035a078c0f115d904be93d8745065d024e93d809280830104294865e820304ac1158100825b1ab491d412b8c620b449b1412792961b62091d3611ba24a1208dc4f524d60682086c69f1d4d01e689b86671b41)))) (q (q (ReplayFast.packedGroup 6 0x942fa8f3305c6462c723825b0115009600d80131ace0092009c013000501de0018013003601dc0818637061901de00d8f5d1c8e054c7a982b7217501d67ad815f1a8a3d4a02dcb93003630bc1c2805b011501be00d8343000d019e8359037200a3d6c7508f890b3e09c2023d24f0005001e0018301000d007e8838002800f000c2c2800320aa01bc6fa8dc1003e3a340af8147208e416485d85bf019a1304348800102e2011c27f814f021e001a023c00300361ddc36191a90326458c0d781050071007e023801f00061ddc36080c3083e42ec033404780063704010905523521ddc88386c124ce16fc24d89190c4a185c82d864f01961fe4652401f804241549678073208e007c0238e551e8a416c283864e80df000c00d806f00ea3a3476c91a90eee44040e540758006006c038905502be411c85d80c3019a46a40ff40718b0a000a037c01b000646a40fd406b82ae344a02cc08b00b2337a02dc01b000630bc0918b1d0c6e0c5c1d48bd10f4e08943c492eb028a334a02cc01b172630bc1c280db00b2334c11d803080b3000c40f804b1999014e1158adc80a346a4001404b8ade000200dc01b0005010608d8b2e807f24ac271403781223962019d0730a963eb200bc11d00f60382004c68b062e0e1430e825505b5001e1ed90fb22bd000e01080bf0d52025c00b84f50006034c4208009000e0dbc025868b000215bc278807f062a021402d4007817a025c00380d70d5e000c3b140078006001c05e801709ea015c357806e802f00240f8813d0012025c03880bd000607d40358138800f005c0048285012e03642b28003017e1aa401980f5017a01ac0034033800600ca00bc09701b2159400180bf0d5205ec0204009806e005c09e8003024e49640044037802e049c09e800324b2014200bc017006e014a00bc09701e202b400b80df007e010200bc0df01e202f4001801701b2159435783d6809f08ec20a400783d204e2001c093000e013c06b80970002000c05e818101120162001c0ed000e000a004c0030179001e076801108b2002402781270c5a001c2d6924d0d2601d41ce887d07863d1a003c0bf0012013c093862d0c9a03ec095804b011600f411d80071e7205cc1a440758156034a037c79f224e0104598808a80c7008427a405180a602f2019c13d0096049c18e400380c61ac41b8887d0dc201c41a2806f00e200cc03b81e500a6014401b80210126061c8e28075029e05e4221800280eb00dc0c94051882e014c09f80e700a619ec191832100ea007c028407780a62ee401b813d01ae048406e4075882232d2019c053001200cc2cc86b110f900ce0008053006e01bc0f2807100121ac435684f100ea053c0c9889d006601e41b48de707420f7406380830b3a1b0406282c1014201dc1ec83d1088d020e0a590c480f3021c13a81f301a100ce33d83150192107425a8419196a016c09580b50b3a00cc2d086c10f3a17dc03640758d5a014c01b80090d6200848738671113a064c65f812b00b616840938a6d009501be0298037004201c407f8137027201bc026834c80df014c01b802100e203fc09b834b02720024037814d03b2042c5b1406f8696359409c8053006e04f4074806f003e061c000809308c6016c20580831e8501c6358879500a5018e010809680a7008404b8063017e00e4000855900a607ac09c4053823a016c3558373009e210489b8053221601e48488809062a0f84112804d26fe087c095406380960084093813d01de05d2018c3170d160b6a012ce471eb6051c7ae40219b624d246a5803100420404012938f0b7e170405b807100c6059c0b7406380c623341a48e8d028e4152038c021271e045c0f8834b073603c40ae8159208100c60128031020201c2018c021020204e4012938f09ee18dc03a876b0d9223341a4846f256604ac3068169006205740834101804a00840948d4b07f20404073881a82030084012913f2692089408a80ef020100969c780210daa0084012813d022a024c07780dc820f138c08b8142804b00840278025020e20d408a812c82873dfc82a815b22023a32083c1f100424e3c364913f004a04e41cd834b01e223342fd402580ea00e408381f10049041e01080b71a9616ec9c7913f078204ac1a4816902b9024674e854b1d45008601081070121008608386910036121c30285ad08361b0435d86db1b62243c2e185c500420d52083c6910036050c24386050b5a1b0435d86c31b62041c2e285390b55050e6a583f909ee36c4348814302ca457a0becc230c5e3122096c12d02f9037618e804a816f1ac405b879b01b905ee0258141011502de06f80f5017e012c1c2831716c202da07ac0370081037601b80388157032c04b408388aa037201bc6b1006e0814000803700b61aac02b804f06e602ac06c855b0d721eb405f80df0106060c36783a8815718dc06c855b08aa1aac25888231082449c3f688090c46189c331866504ce4264194817b044a0da494581b2806f000403a805703e200dc08b805b01560f8407a40ab822e138c02d80d9012e038c0c24037806e105c09540378b9a02d40f8805b00ae013c06c80bf08aa02ac01b9318830b11542a283d920e503d606c845501ea1f1c89780bf01a6485c04b417182e2413a0c1ce01012d005e00b80de82fb496405e4101820204f488540519036) (ReplayFast.packedGroup 6 0xbc01c8add0b4e01045b0402f976e003407c80571762047c173868900960cf200ec021011613d400686a9003a00ac07c8cf301221934125823b0062403a015c0f5028201ea00ec029011600740064029811600340198ba900f20c5c5b08b2f01f20bdc05c84148047022c011800b019203b401783e2801b2ee4023808b00160144009805519e6002c1258bbf0052004405f8055177e002c6798023049600a402b8637018e1b0c078809b02c20032014c0211a16045c2719081200e032c060400d8042015484f82250c6e01b42508bbf018e1b0c679800b049613d404592f10f061ae40308029001a016c06480ed0056450406f4061804218dc06386c301e2342c04d811709c64204065828680b7008488f802912324e2a02ac021177e022c02384f5167e1f240a04051802601aa024c0751a26099459f404180821d5c4b240178ace005a021c0471751007e00f80788083027c043403f80422e4a01dc2f915b900c6018863d176d00c631e808b0476024c1c28030800b1ba4002403784020012017c177000900b6455800480170224005402b839e025a005c0bd018e031400580ed01de00ac32980bd19e616b47dc400b817a00b408080ff0b5a002a016c0bd018e008c361802b0d8203c4016809d014600bc10880bb006b036420b8bfe805f00140118173005602f406386c30d8203c40b6802d035e027408980a303ce17d4261802f004202f406386bb0d861b04078811300760da419280d9082e103a016c0bd018e1b0c01586c105824b2c2d6803a8057008420b80bd018e031402180bd000a031c062808506c200ac01a808b01f600b406580c70116021435d86c1002a00dc3528155011a097c74d8e650dea32340074037800a031c35d86c10216026457c9077191a16ac047800e806b021401580a700b600b4065908102663a82016cb2f011601e40918ba8805700ac0169039028e39fa016c0a502b23a0a015ce81206e023481e402785f2022a011c0830009007e08d80b480330064045400781fa16ac8b98c8d0092030c0164005800e034c360801f00a2008407385e9049600d4002401d8096036a003c0e7006e0074013800700a2010a00ec037003a034c3608919004605241dc40238042014406986c1003e05fc003802b02360104011807901160be4813402b80e2014406986c1003e05fc00389190946193401f802a806f007c32d801f003a16fc058401d81a6014408080e701e6001c01b8071003900de0808036806b42f401a403f996232e431e8cac806f03ac39f8919020500d625a8dc1007d00ce03c8385175100ae83081352099009e0138135014a3a22013d04901323a3a011c0e30236333200ec01d1d1e026485d9048803b04d405290bb1d110036088810f0cfd001601580d1003a008c0028cb5042a16d420f80cf019a025c12680bf0202018404a807e800b00ac068841f019e2ecc066809701860014006805501410036062859c800b00ac06885b11b8203dc05f867f0002107c066851d019e2ecc04b824d0202030c00e8073004e458c082803500fe019413f8223044a16fc2de808300de21940028033056607ac00686ad0d721e0c097403389ea0472002c005006600dc08a815f00cd01be6e0849a80cb019431c85ce806b0414068802b083e033c12681011b82030c00e8073004e008c06288ab09ea02a440d8065006a015c09d807d00dd02a645580070d8216c400e827f044616fc24d80a901a9041601580d1083e033c0668097049a0404061801d00e6049c01240d18186007403985b1004e008c05e8089020a33cc36086c3010a08442e282210b6608540688365024d034636180ab03aa034204ac08b033e02543a740d5803a008c0138d97018a1b042e484a3044a0354432875a8187030c6ef810c824f022c06fc811002a025604a80cb01bd043601580c3083e0224086411d8eb6035208bcac71a15043601580c32206107c0138023003a00942d986c1042101be126808301610016037800702e60012019c03320e9006e00d817c80fb006c32e401980360062001c07d0005042e0868002820f207c001409f8036027a082c487000503de00d80f6814f006c0534095812a000a07cc0f90005019603280028207006c3f9410180360ada07fc01b218d03ee00d87ca81e7006c07940f580360ffa078c01b0a7103be00d86ea81db006c30d40e98902000a073c3010005038600d860281bf006c30840dda426000a06cd11b0005035e935800281a71ddc00140d180362142064c01b1041031e3508002818b1b6c00140bf8d22000a05ec68f000502de00d8c2e816b006c61140ad80362882055c01b0735028600d81fc812f006c1d0409380363122048c01b188902263028002810f006c5b2408580360c32041c01b068501fe351800280f7006c57a40798036310203bc01b16d101d600d8c4e80bf006c5e74025a1e2000a002c003000a182c7ae808b004a0964131825f1e66391c02f8f2a800b006c03b80051eba196c723807900ea16fc795808b04ba0adc79d4079800600143028f5c80ef001c7ad8f5302be391c86e80771e7600147ae8f5b1ea6057c72382e51e6601247958251011501de7a980071eb6057c3df8e46800b17dc0028025804a3cea002c0771ea6022c13182591c8e0014799407782a23d6a012c00300363d7403b868f0b5a)) (q (ReplayFast.packedGroup 5 0x42dc2d08080801b021c003c00b011600340038a650012002c1bc808b002618dc2e6803d002208ec022887c802b032c80240118016022c0068bbf000f0024009800706f2015c00880ab016621f2008c0090c6e3642003c0030bee001c4fe400f809a003a006c08b001618dc0068011177e00c4020813116a500460048d90801b008400185f700b2048411d90b702c61de468c85a10231002e045800b001a02b400880030bee0994006800b13f90036010801104560164090832f0ef61e9494280210022016400a800d00ed00561158121065e1dfc40380030bee1a24018808704761772008c07b15ba000c2fb85cd000e0122007c0af002d002e005808b177e003600185f70b9a0122005c08b001e003401d800d00a600c40078069001a002c00a801115b900560048565170a4c9c3ab401180121aa43ab932706e62e1445f8633024a449c98f400f810e003601883170476410c00185f7001a17642d08092801b00c418b823b208601ea005c021006202dc045803f062e0e140274009805a000a003c03104760e1492f841510aa1994176400580420162001c0050042022c0048085001e011c00580030c5a001c63040038042011c27a8003001208942d4800c801f00840048635010a022c02c80470016001e04785ab191a02fc01280130d76001c0658015001e03648cb400b8006022c0048225001a00cc03c80e518e1000e010800d0d52021c5c98add000627f4090856700ba010a001c009001618d41128087001a2b74013862900062d4a005c02100120894043800d15ba009c3148b531726022c35488bf170a0c44695856513fa1e0c1b98329062a0492002c009001a00140088b8500162ec45db85a500010046002801d0022037433580e88023008427a8009044a003435492f10f061ae4008801a803b008400280590ff60044056812100120894008800d0d52006c88540118012089430e800c8017008411a863700690016010805700b218e400487bd044a001404380ad062e4bc409085670ef242443c2800b01b2041c92683e100f2032c97f400b8042021c004823519e6022c0068091049600c411d83d51c46017c1be8371228219348e28f38800b008402b801119e6016431c808b00120894006800b006e001430e8d21049627f45a9812106e2392c06b80c88013008c00e8009005e0242004c009004200a400e800d176e05ac5d8811f172609ec34482e7170a15943104009801a022c004801c805300740148021001a1aa40458087005e024408380f909ea00aa017c01302d100a60068385003a008c009816a80473e3c3608024803b011c010802309ea022c014801d010e) (q (ReplayFast.packedGroup 3 0x22c00380af001601340078a5b02120e8c0748019010a3a02000c0030112001c5d88017001a02ac0018089000e038400880031c060224003809100060224003800100320024002401780060224003800b019633f2000c0030112022c45b80db000215bc17b400d80221aa403180030112001c5d88017001a1eec96d8090802f001c0018089176200440018089000e0244002c005002b0e4452d4011800602240038d128013002425f400d80124c9a005c02119a5001e010800b001a0de400380b701161734009863700ae00f4043823b008a03a400f84e3002a01e2006c08b001a001c00185f70476008405b80ad0126) (ReplayFast.packedGroup 1 0x4c00380030112000400280910016344c5d881eb002900160018089000e270400080030112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35539 : (runProg 6 (evenMask 217) (s35539,get4 s35539 0) p35539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h80 h84 h90 h91 h99 h107 h108 h109 h110 h114 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s35539 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R Z7608 u108 108),(R u1 Z4 1)⟩,⟨(R u80 Z810 80),(R (R Z4965 u91 91) u127 127),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u114 Z1752 114),(R (R Z5569 u56 56) u120 120),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R (R Z2689 u50 50) u56 56),Z6584,(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4116,(R Z7844 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u117 117),(R (R (R Z5101 u84 84) u91 91) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1943,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1943,Z1943⟩,⟨Z3018,(R Z6835 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),Z4515,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1203,Z5251,Z1203,Z1203⟩,⟨Z2136,(R Z5846 u127 127),Z2136,Z2136⟩,⟨Z3351,Z7022,Z3351,Z3351⟩⟩,⟨⟨Z609,Z4814,Z609,Z609⟩,⟨Z1557,(R Z5459 u91 91),Z1557,Z1557⟩,⟨(R Z2427 u43 43),Z6212,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3569,(R (R Z7253 u28 28) u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R Z7674 u108 108),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R (R Z4988 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R Z5604 u117 117),Z1818,Z1818⟩,⟨Z2738,(R Z6692 u108 108),Z2738,Z2738⟩⟩,⟨⟨Z292,(R Z4240 u117 117),Z292,Z292⟩,⟨Z1104,(R Z5136 u84 84),Z1104,Z1104⟩,⟨(R Z1975 u110 110),(R (R Z5731 u109 109) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6874 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4641 u109 109),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u121 Z1279 121),(R Z5276 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z5960,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3388,(R Z7058 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z661,(R Z4848 u127 127),Z661,Z661⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5486 u91 91) u109 109),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u57 Z2518 57),Z6288,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,(R (R Z7358 u28 28) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R (R Z7737 u28 28) u108 108),(R u1 Z44 1)⟩,⟨Z940,Z5014,Z940,Z940⟩,⟨(R u99 Z1851 99),(R (R Z5635 u56 56) u120 120),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2840,Z6739,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1126,(R (R Z5177 u84 84) u127 127),Z1126,Z1126⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5764 u109 109) u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 Z3201 126),Z6898,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z499,(R (R Z4720 u117 117) u127 127),Z499,Z499⟩,⟨Z1439,(R Z5312 u127 127),Z1439,Z1439⟩,⟨(R Z2267 u43 43),Z6031,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3445,(R Z7128 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4895 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1650,(R (R Z5508 u91 91) u127 127),Z1650,Z1650⟩,⟨(R u114 Z2605 114),Z6432,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3665,Z7503,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z160,Z4012,(R (R Z7765 u28 28) u108 108),Z160⟩,⟨Z986,(R (R Z5053 u117 117) u127 127),Z986,Z986⟩,⟨Z1897,Z5665,Z1897,Z1897⟩,⟨(R u57 Z2944 57),Z6795,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4411 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),(R (R Z5221 u91 91) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2074,(R Z5788 u127 127),Z2074,Z2074⟩,⟨(R (R Z3315 u120 120) u127 127),Z6960,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z4765 u56 56) u84 84) u120 120),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1484,(R Z5438 u91 91),Z1484,Z1484⟩,⟨(R u62 Z2362 62),Z6124,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3512,(R Z7169 u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u80 Z788 80),Z4926,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1712,(R Z5531 u127 127),Z1712,Z1712⟩,⟨(R u99 Z2642 99),Z6500,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3729,(R Z7562 u108 108),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3800,Z7626,(R u1 Z10 1)⟩,⟨(R u1 Z823 1),(R Z4971 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1756,Z1756⟩,⟨Z2700,Z6600,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4148 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R (R Z5111 u84 84) u117 117),Z1079,Z1079⟩,⟨Z1950,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1950,Z1950⟩,⟨(R u57 Z3029 57),(R Z6840 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4544 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,Z5258,Z1210,Z1210⟩,⟨(R Z2157 u58 58),(R (R Z5850 u56 56) u120 120),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3357,Z7030,Z3357,Z3357⟩⟩,⟨⟨Z623,(R (R Z4823 u56 56) u120 120),Z623,Z623⟩,⟨Z1566,(R (R Z5463 u91 91) u127 127),Z1566,Z1566⟩,⟨Z2454,Z6232,Z2454,Z2454⟩,⟨Z3575,(R Z7283 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,(R Z7691 u28 28),(R u65 Z32 65)⟩,⟨(R u26 Z869 26),Z4992,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1832,Z5610,Z1832,Z1832⟩,⟨Z2744,Z6713,Z2744,Z2744⟩⟩,⟨⟨Z296,Z4248,Z296,Z296⟩,⟨Z1108,(R (R Z5149 u84 84) u109 109),Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z5736,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6884,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z470,(R (R Z4647 u109 109) u127 127),Z470,Z470⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5290 u109 109),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2254,Z5980,Z2254,Z2254⟩,⟨Z3417,Z7084,Z3417,Z3417⟩⟩,⟨⟨(R Z677 u30 30),(R Z4860 u109 109),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5491 u56 56) u91 91) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2525 57),Z6360,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3617,(R Z7366 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R (R Z7744 u28 28) u108 108),(R u65 Z64 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5020 u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1860,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1860,Z1860⟩,⟨(R Z2850 u56 56),(R Z6744 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4364 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2031,Z5769,Z2031,Z2031⟩,⟨Z3228,Z6905,Z3228,Z3228⟩⟩,⟨⟨(R Z517 u43 43),(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5421 u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2308,Z6048,Z2308,Z2308⟩,⟨Z3452,(R Z7135 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R Z5513 u109 109),Z1659,Z1659⟩,⟨(R (R u114 Z2611 114) u122 122),Z6448,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3675,(R Z7512 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z164,(R Z4047 u127 127),Z7786,Z164⟩,⟨Z1030,(R Z5059 u84 84),Z1030,Z1030⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5671 u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6807,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4420 u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1171 71),(R Z5227 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u120 120),(R (R Z5822 u109 109) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3320,Z6973,Z3320,Z3320⟩⟩,⟨⟨Z575,(R Z4776 u109 109),Z575,Z575⟩,⟨Z1497,(R (R Z5442 u91 91) u127 127),Z1497,Z1497⟩,⟨(R u62 Z2368 62),Z6136,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3522,Z7185,Z3522,Z3522⟩⟩,⟨⟨(R u80 Z796 80),(R Z4933 u117 117),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1734,(R Z5541 u127 127),Z1734,Z1734⟩,⟨(R u99 Z2649 99),(R Z6520 u108 108),(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3737,(R Z7584 u108 108),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R Z7633 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4978 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2722,Z6656,Z2722,Z2722⟩⟩,⟨⟨Z267,(R (R (R Z4179 u56 56) u84 84) u120 120),Z267,Z267⟩,⟨Z1088,(R Z5117 u84 84),Z1088,Z1088⟩,⟨Z1957,(R Z5713 u117 117),Z1957,Z1957⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6846 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4564,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5266,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2171,(R (R Z5866 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3375,Z7037,Z3375,Z3375⟩⟩,⟨⟨Z646,(R (R Z4835 u56 56) u120 120),Z646,Z646⟩,⟨Z1577,(R (R Z5469 u91 91) u117 117),Z1577,Z1577⟩,⟨(R (R Z2477 u16 16) u64 64),Z6252,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3591,Z7320,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R Z7701 u108 108),(R u1 Z36 1)⟩,⟨(R Z887 u50 50),(R Z5001 u127 127),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1836,Z5615,Z1836,Z1836⟩,⟨(R u62 Z2781 62),Z6720,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4325 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,(R (R Z5156 u84 84) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6889,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z484,Z4665,Z484,Z484⟩,⟨Z1352,Z5296,Z1352,Z1352⟩,⟨Z2258,Z5996,Z2258,Z2258⟩,⟨Z3427,Z7099,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z681 80),(R Z4876 u109 109),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u80 Z1638 80),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6384,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3632,(R Z7388 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R (R Z7755 u28 28) u108 108),(R u65 Z68 65)⟩,⟨Z971,(R (R Z5035 u109 109) u127 127),Z971,Z971⟩,⟨Z1873,(R Z5652 u127 127),Z1873,Z1873⟩,⟨(R (R Z2874 u117 117) u120 120),Z6755,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4375,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1141 7),(R Z5209 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2053 u56 56),(R Z5773 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3232 u64 64),Z6920,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u107 Z526 107),Z4739,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1459,(R (R Z5427 u91 91) u117 117),Z1459,Z1459⟩,⟨Z2318,Z6068,Z2318,Z2318⟩,⟨Z3491,Z7146,Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4910 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5519,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2620,Z6464,Z2620,Z2620⟩,⟨Z3691,(R Z7522 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4069,(R Z7793 u108 108),(R Z189 u67 67)⟩,⟨Z1047,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1047,Z1047⟩,⟨Z1927,(R (R Z5686 u109 109) u127 127),Z1927,Z1927⟩,⟨(R u121 Z2957 121),Z6813,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4459 u56 56) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1177,Z5237,Z1177,Z1177⟩,⟨(R u57 Z2089 57),(R (R Z5833 u109 109) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3325,Z6990,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z583 80),(R Z4799 u91 91),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u126 Z1535 126),(R Z5447 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2405,Z6168,Z2405,Z2405⟩,⟨Z3545,(R Z7217 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z800 80),(R Z4954 u91 91),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1738 u50 50),(R (R Z5548 u56 56) u120 120),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u99 Z2658 99),(R Z6536 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3753,(R Z7591 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3822,(R (R Z7648 u28 28) u108 108),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z4983 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z5597 u127 127),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨Z2729,Z6672,Z2729,Z2729⟩⟩,⟨⟨Z287,Z4200,Z287,Z287⟩,⟨(R Z1097 u30 30),(R Z5128 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1969,(R Z5725 u109 109),Z1969,Z1969⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6855,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4624 u109 109),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5272,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3382,(R Z7043 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z651 u109 109),(R Z4841 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1600 u91 91),(R (R Z5481 u91 91) u109 109),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u80 Z2490 80),Z6272,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3608,(R Z7339 u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,Z7725,(R u1 Z40 1)⟩,⟨Z917,(R (R Z5009 u56 56) u120 120),Z917,Z917⟩,⟨(R u99 Z1845 99),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u126 Z2818 126),Z6734,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4340 u91 91) u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1121,(R (R (R Z5171 u84 84) u109 109) u127 127),Z1121,Z1121⟩,⟨(R u71 Z2013 71),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6893,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4700 u56 56) u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1363 u28 28),(R Z5308 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2262,(R Z6016 u108 108),Z2262,Z2262⟩,⟨Z3437,Z7106,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z692 80),(R Z4881 u109 109),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1643,(R (R Z5504 u91 91) u117 117),Z1643,Z1643⟩,⟨(R u114 Z2596 114),Z6408,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3641,Z7490,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R Z7761 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z977,(R Z5041 u127 127),Z977,Z977⟩,⟨Z1888,(R Z5659 u117 117),Z1888,Z1888⟩,⟨(R u57 Z2938 57),Z6774,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4392 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5215 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,(R Z5784 u117 117),Z2058,Z2058⟩,⟨Z3237,Z6950,Z3237,Z3237⟩⟩,⟨⟨Z550,Z4749,Z550,Z550⟩,⟨(R Z1470 u30 30),(R Z5431 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2354 62),Z6100,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3501,(R Z7159 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4917 u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5525,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2635,Z6484,Z2635,Z2635⟩,⟨Z3710,(R Z7535 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z194,(R Z4092 u109 109),(R Z7833 u108 108),Z194⟩,⟨Z1060,(R (R Z5091 u84 84) u91 91),Z1060,Z1060⟩,⟨Z1935,(R Z5692 u127 127),Z1935,Z1935⟩,⟨(R u121 Z2961 121),(R Z6819 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4468 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1193,(R Z5246 u127 127),Z1193,Z1193⟩,⟨(R u121 Z2117 121),(R (R Z5837 u109 109) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3333,(R Z6996 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4809 u91 91) u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 Z1546 126),(R (R Z5453 u91 91) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2423 u43 43),Z6188,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3563,(R Z7244 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u80 Z806 80),(R Z4959 u91 91),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u114 Z1746 114),(R (R (R Z5563 u56 56) u109 109) u120 120),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2674,(R Z6564 u28 28),Z2674,Z2674⟩,⟨Z3759,(R Z7595 u28 28),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R Z7619 u108 108),(R u1 Z5 1)⟩,⟨Z811,Z4966,Z811,Z811⟩,⟨Z1753,Z5570,Z1753,Z1753⟩,⟨(R Z2691 u56 56),(R Z6588 u108 108),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4131 u84 84) u91 91),(R Z7845 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1075 u117 117),(R Z5102 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1945,(R Z5703 u117 117),Z1945,Z1945⟩,⟨(R u57 Z3019 57),Z6837,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4524 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u56 56),(R Z5254 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2140,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2140,Z2140⟩,⟨Z3352,(R Z7023 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z615,Z4815,Z615,Z615⟩,⟨Z1559,(R (R Z5460 u91 91) u117 117),Z1559,Z1559⟩,⟨(R u107 Z2432 107),Z6216,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3570,(R Z7261 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R Z7682 u108 108),(R u65 Z29 65)⟩,⟨Z859,Z4989,Z859,Z859⟩,⟨Z1829,(R (R Z5605 u56 56) u120 120),Z1829,Z1829⟩,⟨Z2740,(R Z6700 u108 108),Z2740,Z2740⟩⟩,⟨⟨Z293,(R (R Z4241 u56 56) u120 120),Z293,Z293⟩,⟨Z1105,(R Z5141 u84 84),Z1105,Z1105⟩,⟨(R Z1976 u110 110),Z5733,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6875,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4643 u109 109),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u121 Z1280 121),(R Z5285 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 (R u99 Z2235 99) 107),Z5964,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3390,Z7059,Z3390,Z3390⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4849,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5487 u91 91) u109 109) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u57 Z2521 57),Z6292,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3614,Z7362,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R Z7740 u28 28),(R u1 Z45 1)⟩,⟨Z942,(R Z5017 u117 117),Z942,Z942⟩,⟨(R u99 Z1854 99),(R Z5637 u127 127),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2847 u56 56),Z6740,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1127,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1127,Z1127⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 Z3203 126),Z6899,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z505,(R (R Z4723 u56 56) u120 120),Z505,Z505⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5418 u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2297,Z6032,Z2297,Z2297⟩,⟨Z3446,(R Z7131 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1651 80),Z5509,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z6436 u108 108),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3668,Z7506,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z161,(R Z4017 u109 109),(R Z7768 u28 28),Z161⟩,⟨Z989,(R (R Z5054 u56 56) u120 120),Z989,Z989⟩,⟨(R Z1919 u109 109),(R Z5668 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2945 57),(R Z6796 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4412 u56 56) u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1165 71),Z5222,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2077 u120 120),(R (R Z5819 u109 109) u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3317,(R Z6961 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4771,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1487,(R (R Z5439 u91 91) u117 117),Z1487,Z1487⟩,⟨(R u62 Z2364 62),Z6128,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3517,Z7176,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z790 80),Z4927,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1717,(R Z5534 u109 109),Z1717,Z1717⟩,⟨(R u99 Z2645 99),Z6504,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3732,(R Z7568 u28 28),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R Z7627 u108 108),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),Z4972,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u114 Z1757 114),(R Z5582 u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u114 Z2706 114),Z6608,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z247,(R Z4164 u84 84),Z247,Z247⟩,⟨Z1080,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1080,Z1080⟩,⟨Z1951,(R Z5707 u127 127),Z1951,Z1951⟩,⟨(R u57 Z3031 57),(R Z6842 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4552 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,Z5261,Z1222,Z1222⟩,⟨(R Z2159 u58 58),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3359,(R Z7031 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z625,(R Z4825 u127 127),Z625,Z625⟩,⟨Z1568,(R (R Z5465 u91 91) u109 109),Z1568,Z1568⟩,⟨Z2459,Z6240,Z2459,Z2459⟩,⟨Z3577,(R Z7287 u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,(R (R Z7693 u28 28) u108 108),(R u65 Z33 65)⟩,⟨(R u26 Z875 26),(R Z4994 u109 109),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1833,Z5612,Z1833,Z1833⟩,⟨Z2745,Z6717,Z2745,Z2745⟩⟩,⟨⟨Z297,(R Z4313 u91 91),Z297,Z297⟩,⟨Z1110,(R Z5150 u84 84),Z1110,Z1110⟩,⟨(R u7 Z1987 7),(R Z5737 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6885,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z473,(R (R Z4648 u109 109) u127 127),Z473,Z473⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5293,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2255,Z5984,Z2255,Z2255⟩,⟨Z3422,Z7090,Z3422,Z3422⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4865 u56 56) u120 120),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5492 u91 91),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2530 u50 50),(R Z6364 u28 28),(R Z2530 u50 50),(R Z2530 u50 50)⟩,⟨Z3618,Z7367,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R Z7746 u28 28),(R u65 Z65 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5029 u109 109),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1863,(R (R Z5649 u117 117) u127 127),Z1863,Z1863⟩,⟨Z2851,Z6746,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4367 u91 91) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2032,(R Z5770 u117 117),Z2032,Z2032⟩,⟨Z3229,Z6906,Z3229,Z3229⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4728 u56 56) u120 120) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5423 u91 91) u109 109),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2310,Z6052,Z2310,Z2310⟩,⟨Z3454,Z7139,Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4906 u84 84) u91 91),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1666 1),Z5516,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6452,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3677,Z7513,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z165,(R Z4052 u84 84),(R Z7787 u108 108),Z165⟩,⟨Z1032,(R Z5060 u84 84),Z1032,Z1032⟩,⟨Z1924,(R (R Z5683 u109 109) u117 117),Z1924,Z1924⟩,⟨(R u121 Z2954 121),(R Z6808 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4432,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R Z5231 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u120 120),(R (R (R Z5829 u56 56) u109 109) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3321,(R Z6978 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z577 80),Z4779,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1498,(R Z5443 u91 91),Z1498,Z1498⟩,⟨Z2401,Z6148,Z2401,Z2401⟩,⟨Z3524,Z7203,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z797 80),(R (R Z4934 u56 56) u120 120),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R Z1735 u50 50),(R Z5543 u109 109),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u99 Z2651 99),Z6524,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3738,Z7586,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,(R Z7639 u108 108),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4979,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z5586 u127 127),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2723,(R Z6660 u108 108),Z2723,Z2723⟩⟩,⟨⟨Z268,(R (R (R Z4180 u56 56) u84 84) u120 120),Z268,Z268⟩,⟨Z1089,(R (R Z5123 u84 84) u117 117),Z1089,Z1089⟩,⟨Z1962,(R (R Z5714 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6847 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z436,(R (R Z4579 u56 56) u120 120),Z436,Z436⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5267 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z5867 u56 56) u120 120) u127 127),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3376,Z7040,Z3376,Z3376⟩⟩,⟨⟨(R Z647 u109 109),(R Z4837 u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1579,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1579,Z1579⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6256 u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3593,(R Z7322 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,Z7703,(R u1 Z37 1)⟩,⟨(R u114 Z897 114),Z5002,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1837,(R Z5616 u127 127),Z1837,Z1837⟩,⟨(R u62 Z2792 62),(R Z6727 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4327 u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1116,(R (R Z5165 u84 84) u109 109),Z1116,Z1116⟩,⟨(R u71 Z2007 71),(R Z5748 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z3181 62),Z6890,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z487 u90 90),Z4667,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1353,(R Z5297 u127 127),Z1353,Z1353⟩,⟨Z2259,Z6000,Z2259,Z2259⟩,⟨Z3428,Z7102,Z3428,Z3428⟩⟩,⟨⟨Z683,(R Z4878 u109 109),Z683,Z683⟩,⟨Z1639,(R Z5501 u91 91),Z1639,Z1639⟩,⟨(R u121 Z2547 121),Z6392,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,(R Z7392 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R Z7757 u28 28),(R u65 Z69 65)⟩,⟨Z973,(R Z5038 u117 117),Z973,Z973⟩,⟨Z1876,Z5653,Z1876,Z1876⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6760 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z334,Z4380,Z334,Z334⟩,⟨(R u7 Z1143 7),(R Z5210 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2054 u56 56),(R (R Z5780 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3233 u64 64),Z6923,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z4741,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1461,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1461,Z1461⟩,⟨Z2319,Z6080,Z2319,Z2319⟩,⟨Z3493,Z7147,Z3493,Z3493⟩⟩,⟨⟨(R u71 Z742 71),(R Z4911 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5520 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2626,Z6472,Z2626,Z2626⟩,⟨Z3696,(R (R Z7527 u28 28) u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4071,Z7803,(R (R Z190 u67 67) u84 84)⟩,⟨Z1049,(R (R Z5072 u84 84) u127 127),Z1049,Z1049⟩,⟨Z1928,(R Z5689 u117 117),Z1928,Z1928⟩,⟨(R u121 Z2958 121),(R Z6814 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4460 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R Z5243 u117 117),Z1182,Z1182⟩,⟨(R u57 Z2091 57),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3326,(R Z6992 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z584 80),(R Z4800 u91 91),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u126 Z1536 126),(R (R Z5450 u91 91) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2411,Z6172,Z2411,Z2411⟩,⟨Z3546,(R Z7223 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u80 Z802 80),(R Z4955 u91 91),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u114 Z1741 114),(R Z5550 u127 127),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u99 Z2659 99),(R Z6548 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3754,(R Z7592 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7650 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z4984,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z5598,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2731,(R Z6675 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z289,Z4215,Z289,Z289⟩,⟨(R Z1098 u30 30),(R Z5131 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1971 u110 110),(R (R Z5728 u109 109) u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6859 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z453,(R (R Z4636 u109 109) u117 117),Z453,Z453⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5273 u117 117),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R (R Z5871 u117 117) u127 127),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3384,Z7044,Z3384,Z3384⟩⟩,⟨⟨Z652,Z4842,Z652,Z652⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5483 u91 91) u109 109),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u80 Z2500 80),Z6276,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3609,(R Z7349 u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R Z7727 u108 108),(R u1 Z41 1)⟩,⟨Z926,Z5010,Z926,Z926⟩,⟨(R u99 Z1847 99),(R Z5630 u109 109),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2825,Z6735,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R Z4344 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1123,(R (R Z5174 u84 84) u117 117),Z1123,Z1123⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5752 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 Z3195 126),Z6895,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1364 u28 28),(R (R Z5309 u117 117) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2264 u43 43),Z6020,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3439,Z7123,Z3439,Z3439⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4882 u109 109) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u80 Z1644 80),(R (R (R Z5505 u91 91) u117 117) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u114 Z2598 114),(R Z6412 u28 28),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3654,(R Z7491 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3922,(R Z7762 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,(R (R Z5048 u56 56) u120 120),Z980,Z980⟩,⟨Z1893,(R (R Z5660 u56 56) u120 120),Z1893,Z1893⟩,⟨(R u57 Z2940 57),(R Z6775 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4396,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R (R Z5218 u91 91) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2061,(R (R Z5785 u117 117) u127 127),Z2061,Z2061⟩,⟨(R u126 Z3302 126),(R Z6955 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z555,(R Z4750 u127 127),Z555,Z555⟩,⟨(R Z1471 u30 30),(R Z5432 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2356 62),Z6104,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3503,(R Z7163 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5528 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2637 u35 35),Z6488,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3713,Z7538,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4096,(R Z7837 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R (R (R Z5094 u84 84) u91 91) u109 109),Z1070,Z1070⟩,⟨Z1936,(R (R Z5699 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u121 Z2962 121),(R Z6829 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4472,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1194,Z5247,Z1194,Z1194⟩,⟨(R u121 Z2119 121),(R Z5843 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,(R (R Z6997 u28 28) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z599,(R (R (R Z4810 u56 56) u91 91) u120 120),Z599,Z599⟩,⟨(R Z1547 u90 90),(R Z5454 u91 91),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2424 u43 43),Z6192,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3564,(R Z7248 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4962 u91 91) u117 117),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1749,(R Z5564 u109 109),Z1749,Z1749⟩,⟨Z2675,(R Z6568 u28 28),Z2675,Z2675⟩,⟨Z3760,(R Z7596 u28 28),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R Z7623 u108 108),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4967,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1754 114),(R Z5571 u127 127),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u114 Z2694 114),Z6592,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4132 u84 84) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R (R Z5107 u84 84) u109 109),Z1076,Z1076⟩,⟨Z1948,(R (R Z5704 u117 117) u127 127),Z1948,Z1948⟩,⟨(R u57 Z3020 57),Z6838,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4540 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1206 u56 56),(R (R Z5255 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2149,(R Z5848 u117 117),Z2149,Z2149⟩,⟨Z3353,Z7026,Z3353,Z3353⟩⟩,⟨⟨Z620,Z4816,Z620,Z620⟩,⟨Z1560,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1560,Z1560⟩,⟨(R u107 Z2434 107),(R Z6220 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3572,Z7262,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R Z7688 u28 28),(R u65 Z30 65)⟩,⟨Z864,(R Z4990 u127 127),Z864,Z864⟩,⟨Z1830,(R Z5607 u127 127),Z1830,Z1830⟩,⟨Z2741,Z6708,Z2741,Z2741⟩⟩,⟨⟨Z294,(R (R Z4243 u56 56) u120 120),Z294,Z294⟩,⟨Z1106,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1106,Z1106⟩,⟨Z1977,(R Z5734 u117 117),Z1977,Z1977⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6878 u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z462,(R Z4644 u109 109),Z462,Z462⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5288 u109 109) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R u107 Z2238 107) u108 108),Z5968,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3412,(R Z7064 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4854,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1606,(R Z5489 u91 91),Z1606,Z1606⟩,⟨(R u57 Z2522 57),Z6352,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3615,Z7364,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R Z7742 u28 28),(R u65 Z62 65)⟩,⟨Z943,(R (R Z5018 u56 56) u120 120),Z943,Z943⟩,⟨Z1856,(R (R Z5644 u56 56) u120 120),Z1856,Z1856⟩,⟨(R Z2848 u56 56),Z6742,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4361 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1128,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1128,Z1128⟩,⟨(R u71 Z2023 71),(R Z5766 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3208 126),Z6900,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z514,(R (R Z4724 u56 56) u120 120),Z514,Z514⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5419 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2299,Z6036,Z2299,Z2299⟩,⟨Z3447,(R Z7132 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4900 u117 117) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1652 80),Z5510,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6440,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3670,(R Z7508 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z162,(R Z4020 u109 109),(R Z7772 u108 108),Z162⟩,⟨(R Z992 u28 28),(R (R (R Z5055 u56 56) u120 120) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1920 u117 117),(R (R Z5669 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2946 57),(R Z6802 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4417 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),Z5223,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2078,(R (R (R Z5820 u56 56) u109 109) u120 120),Z2078,Z2078⟩,⟨Z3318,(R Z6967 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z573 80),Z4772,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1495,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1495,Z1495⟩,⟨(R u62 Z2365 62),(R Z6131 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3519,Z7179,Z3519,Z3519⟩⟩,⟨⟨(R u80 Z791 80),(R Z4929 u109 109),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1723,(R Z5538 u117 117),Z1723,Z1723⟩,⟨Z2646,Z6512,Z2646,Z2646⟩,⟨Z3733,(R Z7578 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R Z7628 u108 108),(R u1 Z13 1)⟩,⟨(R u1 Z828 1),(R (R Z4976 u56 56) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u114 Z1758 114),(R (R Z5583 u117 117) u127 127),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6620,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z259,(R Z4172 u84 84),Z259,Z259⟩,⟨Z1082,(R Z5113 u84 84),Z1082,Z1082⟩,⟨Z1953,(R Z5709 u109 109),Z1953,Z1953⟩,⟨(R u57 Z3033 57),(R Z6843 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4559 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5264 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2161 u58 58),(R Z5852 u127 127),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3372,(R Z7032 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z628,Z4828,Z628,Z628⟩,⟨Z1569,(R Z5466 u91 91),Z1569,Z1569⟩,⟨Z2465,Z6244,Z2465,Z2465⟩,⟨Z3579,Z7308,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3854,(R Z7695 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨(R u26 Z878 26),Z4995,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1834,(R Z5613 u117 117),Z1834,Z1834⟩,⟨Z2772,Z6718,Z2772,Z2772⟩⟩,⟨⟨Z298,(R Z4316 u91 91),Z298,Z298⟩,⟨Z1112,(R (R Z5153 u84 84) u117 117),Z1112,Z1112⟩,⟨(R u7 Z1992 7),(R (R Z5744 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6887,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z479,(R Z4660 u117 117),Z479,Z479⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5294 u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2256,Z5988,Z2256,Z2256⟩,⟨Z3424,Z7096,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z679 80),Z4866,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1635 80),(R (R Z5493 u91 91) u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6368,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3619,Z7372,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R Z7747 u28 28),(R u65 Z66 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z5033 u56 56) u109 109) u120 120),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R Z1870 u108 108),(R (R Z5650 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6753,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4368 u91 91) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,(R (R Z5771 u56 56) u120 120),Z2041,Z2041⟩,⟨Z3230,(R Z6913 u108 108),Z3230,Z3230⟩⟩,⟨⟨(R Z519 u43 43),(R Z4732 u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5424 u91 91),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2313,Z6056,Z2313,Z2313⟩,⟨Z3456,Z7140,Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4907 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1677 1),(R Z5517 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2613,(R Z6456 u28 28),Z2613,Z2613⟩,⟨Z3689,(R Z7518 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z166,(R Z4064 u91 91),Z7790,Z166⟩,⟨Z1044,(R (R Z5065 u84 84) u109 109),Z1044,Z1044⟩,⟨Z1925,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1925,Z1925⟩,⟨(R u121 Z2955 121),Z6809,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4439 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),(R (R Z5232 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u120 120),(R Z5830 u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3322,Z6980,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4781 u56 56) u120 120),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1499,(R Z5444 u91 91),Z1499,Z1499⟩,⟨Z2403,Z6152,Z2403,Z2403⟩,⟨Z3525,Z7204,Z3525,Z3525⟩⟩,⟨⟨(R u80 Z798 80),(R Z4952 u91 91),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1736 u50 50),Z5544,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u99 Z2655 99),Z6528,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3739,(R Z7588 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3818,Z7641,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4980,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1797 99),(R (R Z5595 u56 56) u120 120),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2725,Z6664,Z2725,Z2725⟩⟩,⟨⟨Z269,(R (R Z4187 u84 84) u127 127),Z269,Z269⟩,⟨Z1092,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1092,Z1092⟩,⟨Z1963,Z5715,Z1963,Z1963⟩,⟨Z3071,(R Z6852 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z440,(R Z4587 u127 127),Z440,Z440⟩,⟨Z1235,(R Z5269 u109 109),Z1235,Z1235⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5868 u127 127),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3378,Z7041,Z3378,Z3378⟩⟩,⟨⟨(R Z649 u109 109),Z4838,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1581,(R Z5471 u91 91),Z1581,Z1581⟩,⟨(R (R Z2480 u16 16) u64 64),Z6260,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3595,Z7332,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R Z7719 u108 108),(R u1 Z38 1)⟩,⟨(R u114 Z909 114),Z5005,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1838,(R Z5625 u109 109),Z1838,Z1838⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6729,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4328 u91 91),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1118,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1118,Z1118⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5749 u117 117) u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u62 Z3182 62),(R Z6891 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z488,(R Z4671 u127 127),Z488,Z488⟩,⟨Z1358,(R (R Z5304 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2260,Z6008,Z2260,Z2260⟩,⟨Z3430,(R Z7103 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4879 u109 109) u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1640 80),(R (R Z5502 u91 91) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2548 121),Z6400,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,(R Z7394 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R (R Z7759 u28 28) u108 108),(R u65 Z70 65)⟩,⟨Z974,(R (R Z5039 u56 56) u120 120),Z974,Z974⟩,⟨Z1879,(R Z5655 u109 109),Z1879,Z1879⟩,⟨(R (R Z2876 u120 120) u127 127),Z6767,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4383,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z5211 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2055 u56 56),(R Z5782 u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3234 u64 64),Z6926,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z546,Z4746,Z546,Z546⟩,⟨Z1464,(R Z5429 u91 91),Z1464,Z1464⟩,⟨Z2320,Z6084,Z2320,Z2320⟩,⟨Z3498,(R Z7148 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4913 u84 84) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5522,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2631,Z6476,Z2631,Z2631⟩,⟨Z3707,(R Z7529 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4072,Z7809,(R (R Z191 u67 67) u84 84)⟩,⟨Z1051,(R (R Z5088 u84 84) u91 91),Z1051,Z1051⟩,⟨Z1930,(R (R Z5690 u56 56) u120 120),Z1930,Z1930⟩,⟨(R u121 Z2959 121),Z6816,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z387,Z4464,Z387,Z387⟩,⟨Z1183,(R (R Z5244 u56 56) u120 120),Z1183,Z1183⟩,⟨(R u57 Z2093 57),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3328,(R Z6993 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z586,(R Z4802 u91 91),Z586,Z586⟩,⟨(R u126 Z1541 126),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2415,Z6180,Z2415,Z2415⟩,⟨Z3547,Z7227,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z803 80),(R Z4956 u91 91),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1743,(R Z5559 u109 109),Z1743,Z1743⟩,⟨Z2661,(R Z6552 u28 28),Z2661,Z2661⟩,⟨Z3756,(R (R Z7593 u28 28) u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R Z7656 u108 108),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z4986,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5601,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2732,Z6680,Z2732,Z2732⟩⟩,⟨⟨Z290,(R Z4224 u109 109),Z290,Z290⟩,⟨(R Z1101 u30 30),(R (R Z5134 u84 84) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1972 u110 110),(R (R (R Z5729 u56 56) u109 109) u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6869,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5274 u56 56) u120 120),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u107 (R u99 Z2230 99) 107),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3385,(R Z7049 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z657,(R Z4845 u117 117),Z657,Z657⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z5484 u91 91) u109 109) u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6280 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3610,(R Z7353 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R Z7728 u108 108),(R u1 Z42 1)⟩,⟨Z935,(R Z5011 u127 127),Z935,Z935⟩,⟨(R u99 Z1848 99),(R (R Z5631 u109 109) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2836,Z6737,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4355 u91 91) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1124,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1124,Z1124⟩,⟨(R u71 Z2018 71),(R Z5761 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3197 126),Z6896,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z492 u90 90),(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R Z1365 u28 28),(R (R Z5310 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2265 u43 43),Z6024,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3441,(R Z7124 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z705,(R Z4885 u117 117),Z705,Z705⟩,⟨(R u80 Z1646 80),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u114 Z2599 114),Z6416,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3661,(R Z7497 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3976,(R (R Z7763 u28 28) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R (R (R Z5051 u56 56) u117 117) u120 120),Z982,Z982⟩,⟨Z1894,Z5661,Z1894,Z1894⟩,⟨(R u57 Z2941 57),Z6793,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4408 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2067,(R (R Z5786 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u126 Z3303 126),Z6957,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z561,(R Z4754 u84 84),Z561,Z561⟩,⟨(R Z1472 u30 30),(R Z5433 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2358 62),Z6108,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3505,Z7165,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z785 80),(R (R Z4920 u84 84) u127 127),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5529 u56 56) u120 120),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2638 u35 35),Z6492,(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3715,(R Z7553 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4108 u117 117),(R Z7838 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z5098 u84 84) u91 91) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1937,Z5700,Z1937,Z1937⟩,⟨(R u121 Z2963 121),Z6830,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4484 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1196,Z5248,Z1196,Z1196⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5844 u56 56) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3339,Z7003,Z3339,Z3339⟩⟩,⟨⟨Z603,(R (R Z4812 u91 91) u127 127),Z603,Z603⟩,⟨Z1553,(R (R Z5456 u91 91) u109 109),Z1553,Z1553⟩,⟨Z2425,(R Z6196 u28 28),Z2425,Z2425⟩,⟨Z3566,(R Z7251 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u80 Z808 80),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u114 Z1750 114),(R (R Z5565 u109 109) u127 127),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2676,Z6572,Z2676,Z2676⟩,⟨Z3762,Z7603,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,Z7625,(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4969,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u114 Z1755 114),(R Z5580 u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 Z2695 114),Z6596,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4136 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z5108 u84 84),Z1077,Z1077⟩,⟨Z1949,(R (R Z5705 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u57 Z3022 57),(R Z6839 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4543 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u56 56),Z5256,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2151,(R (R Z5849 u117 117) u127 127),Z2151,Z2151⟩,⟨Z3355,(R Z7027 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z621,(R Z4818 u109 109),Z621,Z621⟩,⟨Z1563,(R Z5462 u91 91),Z1563,Z1563⟩,⟨(R (R Z2451 u109 109) u127 127),Z6224,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3574,(R Z7279 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R Z7689 u28 28),(R u65 Z31 65)⟩,⟨(R u26 Z866 26),Z4991,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1831,(R Z5609 u109 109),Z1831,Z1831⟩,⟨Z2743,Z6712,Z2743,Z2743⟩⟩,⟨⟨Z295,(R (R Z4244 u56 56) u120 120),Z295,Z295⟩,⟨Z1107,(R Z5146 u84 84),Z1107,Z1107⟩,⟨(R u7 Z1981 7),(R (R Z5735 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3124,(R Z6879 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z467,(R (R Z4645 u109 109) u127 127),Z467,Z467⟩,⟨(R u26 Z1296 26),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2253,Z5976,Z2253,Z2253⟩,⟨Z3413,Z7082,Z3413,Z3413⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4856 u56 56) u120 120),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5490 u91 91) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),Z6356,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3616,Z7365,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R Z7743 u28 28),(R u65 Z63 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z5019,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1857,(R Z5646 u127 127),Z1857,Z1857⟩,⟨(R Z2849 u56 56),Z6743,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4363 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,(R (R Z5188 u84 84) u117 117),Z1129,Z1129⟩,⟨Z2030,(R (R Z5767 u109 109) u127 127),Z2030,Z2030⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6903,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4725 u56 56) u120 120) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5420 u91 91),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2304,Z6040,Z2304,Z2304⟩,⟨Z3451,(R (R Z7133 u28 28) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4901 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1654,Z5511,Z1654,Z1654⟩,⟨(R (R u114 Z2610 114) u122 122),Z6444,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3671,Z7510,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4039 u56 56) u120 120),(R Z7783 u108 108),Z163⟩,⟨Z1023,(R Z5056 u127 127),Z1023,Z1023⟩,⟨(R (R Z1921 u109 109) u117 117),Z5670,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2947 57),Z6804,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4419 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),Z5224,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u120 120),(R Z5821 u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3319,Z6969,Z3319,Z3319⟩⟩,⟨⟨Z574,Z4774,Z574,Z574⟩,⟨Z1496,(R Z5441 u91 91),Z1496,Z1496⟩,⟨(R u62 Z2367 62),(R Z6132 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3521,(R Z7184 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u80 Z795 80),Z4930,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1730,(R (R Z5539 u56 56) u120 120),Z1730,Z1730⟩,⟨(R u99 Z2647 99),Z6516,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3735,Z7579,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3805,Z7632,(R u1 Z14 1)⟩,⟨(R u1 Z830 1),Z4977,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1760,(R (R Z5584 u56 56) u120 120),Z1760,Z1760⟩,⟨Z2720,Z6628,Z2720,Z2720⟩⟩,⟨⟨Z263,(R (R Z4176 u84 84) u117 117),Z263,Z263⟩,⟨Z1083,(R (R Z5114 u84 84) u127 127),Z1083,Z1083⟩,⟨Z1954,Z5710,Z1954,Z1954⟩,⟨(R u121 Z3046 121),(R (R Z6844 u28 28) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4560 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5265 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2162 u58 58),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3373,(R Z7033 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z631,(R Z4830 u109 109),Z631,Z631⟩,⟨Z1574,(R Z5468 u91 91),Z1574,Z1574⟩,⟨(R Z2475 u64 64),Z6248,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3589,Z7309,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R Z7696 u28 28),Z35⟩,⟨(R u26 Z881 26),(R (R Z4999 u56 56) u120 120),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1835,(R (R Z5614 u56 56) u120 120),Z1835,Z1835⟩,⟨(R u62 Z2780 62),Z6719,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4320 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1113,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1113,Z1113⟩,⟨(R u7 Z1993 7),(R Z5746 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6888,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z481,(R (R Z4663 u56 56) u120 120),Z481,Z481⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5295 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2257,(R Z5992 u28 28),Z2257,Z2257⟩,⟨Z3425,(R Z7097 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u80 Z680 80),(R Z4867 u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1637,(R (R Z5499 u91 91) u117 117),Z1637,Z1637⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6380,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3620,(R Z7384 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R Z7754 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5034 u109 109),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1871,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1871,Z1871⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6754 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4372,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R Z5208 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,Z5772,Z2052,Z2052⟩,⟨Z3231,Z6918,Z3231,Z3231⟩⟩,⟨⟨(R u107 Z523 107),Z4737,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1447,(R Z5426 u91 91),Z1447,Z1447⟩,⟨Z2316,Z6060,Z2316,Z2316⟩,⟨Z3458,(R Z7141 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4908 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1678 1),(R (R Z5518 u56 56) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2614,Z6460,Z2614,Z2614⟩,⟨Z3690,Z7520,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4068,(R Z7791 u108 108),(R (R Z188 u67 67) u84 84)⟩,⟨Z1046,(R (R Z5069 u84 84) u117 117),Z1046,Z1046⟩,⟨Z1926,(R Z5685 u109 109),Z1926,Z1926⟩,⟨(R u121 Z2956 121),Z6810,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4440 u109 109),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1175 71),(R Z5234 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z2083,Z2083⟩,⟨Z3323,(R Z6988 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z580,(R Z4783 u127 127),Z580,Z580⟩,⟨(R u126 Z1530 126),(R (R Z5446 u91 91) u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2404,Z6160,Z2404,Z2404⟩,⟨Z3531,(R Z7211 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u80 Z799 80),(R Z4953 u91 91),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1737 u50 50),(R Z5547 u117 117),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u99 Z2656 99),Z6532,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3752,(R Z7589 u28 28),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3821,(R Z7643 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z4981,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5596,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2726,Z6668,Z2726,Z2726⟩⟩,⟨⟨Z270,Z4197,Z270,Z270⟩,⟨Z1095,(R (R Z5126 u84 84) u127 127),Z1095,Z1095⟩,⟨Z1966,(R Z5716 u127 127),Z1966,Z1966⟩,⟨(R (R Z3092 u58 58) u64 64),Z6854,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4588 u127 127),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5270,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3380,Z7042,Z3380,Z3380⟩⟩,⟨⟨(R Z650 u109 109),Z4839,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1582,(R (R Z5472 u91 91) u127 127),Z1582,Z1582⟩,⟨(R u80 Z2489 80),Z6264,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3596,Z7334,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R Z7723 u108 108),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5008 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1843 u35 35),(R (R Z5628 u109 109) u117 117),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6731,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4332 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1119,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z1119,Z1119⟩,⟨(R u71 Z2012 71),(R (R Z5750 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z3191 62),Z6892,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4699 u56 56) u120 120),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1360,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1360,Z1360⟩,⟨Z2261,Z6012,Z2261,Z2261⟩,⟨Z3433,Z7105,Z3433,Z3433⟩⟩,⟨⟨(R u80 Z690 80),(R (R (R Z4880 u56 56) u109 109) u120 120),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u80 Z1642 80),(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u114 Z2589 114),Z6404,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3637,Z7489,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R Z7760 u28 28),(R u65 Z71 65)⟩,⟨Z976,Z5040,Z976,Z976⟩,⟨Z1885,Z5656,Z1885,Z1885⟩,⟨(R (R Z2877 u117 117) u127 127),Z6770,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4391 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R (R Z5214 u91 91) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2057,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2057,Z2057⟩,⟨(R Z3235 u64 64),(R Z6928 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z548,(R (R Z4748 u56 56) u120 120),Z548,Z548⟩,⟨(R Z1469 u30 30),(R (R Z5430 u91 91) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2351 62),Z6092,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3500,Z7158,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z746 71),(R Z4914 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5524 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u35 35),(R Z6480 u108 108),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3708,Z7533,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4084,(R Z7813 u108 108),(R (R Z192 u67 67) u84 84)⟩,⟨Z1054,(R (R Z5089 u84 84) u91 91),Z1054,Z1054⟩,⟨Z1931,Z5691,Z1931,Z1931⟩,⟨(R u121 Z2960 121),Z6818,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4467 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1187,Z5245,Z1187,Z1187⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3331,(R Z6995 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u80 Z589 80),(R (R Z4805 u91 91) u109 109),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u126 Z1542 126),(R Z5452 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2417,Z6184,Z2417,Z2417⟩,⟨Z3550,(R Z7234 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u80 Z805 80),(R (R Z4958 u91 91) u109 109),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u114 Z1744 114),(R (R Z5562 u109 109) u117 117),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2666,(R Z6560 u28 28),Z2666,Z2666⟩,⟨Z3757,(R Z7594 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,Z7659,(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z4987 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5603,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2735,Z6688,Z2735,Z2735⟩⟩,⟨⟨Z291,Z4228,Z291,Z291⟩,⟨Z1103,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1103,Z1103⟩,⟨(R Z1974 u110 110),(R Z5730 u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3115,(R Z6870 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u26 Z457 26),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u57 Z1248 57),Z5275,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z5956,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3386,Z7055,Z3386,Z3386⟩⟩,⟨⟨Z659,(R (R Z4846 u56 56) u120 120),Z659,Z659⟩,⟨(R Z1603 u127 127),(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2507,Z6284,Z2507,Z2507⟩,⟨Z3611,(R Z7357 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R Z7735 u28 28),(R u1 Z43 1)⟩,⟨Z938,(R Z5013 u109 109),Z938,Z938⟩,⟨(R u99 Z1850 99),(R Z5634 u117 117),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2839,(R Z6738 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4356 u91 91) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1125,(R Z5176 u84 84),Z1125,Z1125⟩,⟨(R u71 Z2019 71),(R Z5763 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3199 126),(R Z6897 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z493,(R Z4716 u117 117),Z493,Z493⟩,⟨Z1367,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1367,Z1367⟩,⟨(R Z2266 u43 43),Z6028,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3443,Z7126,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4886 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1649 80),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u114 Z2602 114),Z6428,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3663,Z7499,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,Z3996,(R (R Z7764 u28 28) u108 108),Z141⟩,⟨Z983,(R Z5052 u117 117),Z983,Z983⟩,⟨Z1895,(R Z5664 u109 109),Z1895,Z1895⟩,⟨(R u57 Z2943 57),Z6794,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4409 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R Z5220 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2069,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2069,Z2069⟩,⟨(R u126 Z3306 126),Z6959,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R (R Z4764 u84 84) u117 117),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨Z1475,(R (R Z5435 u91 91) u109 109),Z1475,Z1475⟩,⟨(R u62 Z2360 62),Z6120,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3506,(R Z7167 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u80 Z787 80),Z4924,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1703 65),Z5530,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2639 u35 35),(R Z6496 u28 28),(R Z2639 u35 35),(R Z2639 u35 35)⟩,⟨Z3725,(R Z7561 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4111 u56 56) u120 120),(R Z7839 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1073 u117 117),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1940,(R Z5701 u127 127),Z1940,Z1940⟩,⟨(R (R u121 Z2964 121) u122 122),Z6834,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4504 u56 56) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1199,(R Z5250 u109 109),Z1199,Z1199⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5845,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3341,(R Z7005 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z606,Z4813,Z606,Z606⟩,⟨Z1554,(R Z5457 u91 91),Z1554,Z1554⟩,⟨(R Z2426 u43 43),Z6200,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3568,(R Z7252 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u80 Z809 80),(R Z4964 u91 91),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1751,(R Z5568 u117 117),Z1751,Z1751⟩,⟨Z2686,Z6580,Z2686,Z2686⟩,⟨Z3763,Z7607,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35539 ok35539)
