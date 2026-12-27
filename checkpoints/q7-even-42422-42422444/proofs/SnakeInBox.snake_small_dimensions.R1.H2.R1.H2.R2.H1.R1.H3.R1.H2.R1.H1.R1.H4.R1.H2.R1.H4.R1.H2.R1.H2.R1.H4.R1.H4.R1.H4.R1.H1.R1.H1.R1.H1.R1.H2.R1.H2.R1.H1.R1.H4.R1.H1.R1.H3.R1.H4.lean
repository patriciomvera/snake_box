import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s38801 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342687) (lf 7674728331454972461094) (lf 155653)) (node (lf 12013854883) (lf 1008916274136809524) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 1130525562327777302) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355938164705535475786) (lf 765688908372852748) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 9887797112474035109892) (lf 981870490002604060) (lf 936853182003937342) (lf 9887797112474035109892)) (node (lf 8707709974640019669132) (lf 125356808634426) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 138002266783818) (lf 1728707) (lf 1728707)) (node (lf 991349) (lf 765693306419363860) (lf 991349) (lf 991349))) (node (node (lf 14295474325) (lf 1008900885000749084) (lf 14295474325) (lf 14295474325)) (node (lf 9224218816401005428890) (lf 9150503904843137646664) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832738461) (lf 6124994647185017716744) (lf 14832738461) (lf 14832738461)) (node (lf 3187075) (lf 936831191771381782) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 13691617356) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670170696942895236) (lf 1130488177992351752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909316706469) (lf 8781532959386884407304) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195179) (lf 909828290536620064) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3457383) (lf 8781695105466144456742) (lf 1204363)) (node (lf 1026915284114751620) (lf 1008926169741606964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 1130525562596212762) (lf 1695823) (lf 1695823)) (node (lf 7449960551) (lf 909804096448970764) (lf 7449960551) (lf 7449960551))) (node (node (lf 647199) (lf 136348770959412) (lf 999906875724726340) (lf 647199)) (node (lf 12550824099) (lf 9150566947541339553850) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269653364884) (lf 1130514570298343492) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130743) (lf 909808494495481876) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805764245) (lf 112160655638556) (lf 10805764245) (lf 10805764245)) (node (lf 105015575691422) (lf 1117002666804592712) (lf 105015575691422) (lf 105015575691422)) (node (lf 1843297) (lf 8781343808202534502408) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 8191075029336124031002) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 1008918478260535372) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 137997836812296) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407277777063) (lf 5903624713299868942348) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440955) (lf 8191291205416773091360) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3473779) (lf 999892582073565226) (lf 4630683653)) (node (lf 319497) (lf 109963377180726) (lf 319497) (lf 319497)) (node (lf 16040845519) (lf 1130496975964553252) (lf 16040845519) (lf 16040845519)) (node (lf 7449944145) (lf 8559964871516177481748) (lf 7449944145) (lf 7449944145))) (node (node (lf 10805715081) (lf 15033171975) (lf 8781650092559614853200) (lf 10805715081)) (node (lf 105015777091751) (lf 116561923440716) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549291054346960968) (lf 138004682096728) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1153058410315284664) (lf 7453205264187376533526) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 8412697168098940895260) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 981901274113589332) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 8781388844198808289288) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178773) (lf 7453340374375221149722) (lf 3178773) (lf 3178773))) (node (node (lf 12819095707) (lf 1035951071141085280) (lf 12819095707) (lf 12819095707)) (node (lf 128107132035209) (lf 1130514566540247052) (lf 128107132035209) (lf 128107132035209)) (node (lf 860263) (lf 7231799293808627335180) (lf 860263) (lf 860263)) (node (lf 3195211) (lf 936849888569327652) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 3473789) (lf 114361558040656) (lf 1122313)) (node (lf 102815948431523) (lf 9150539923744552026166) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085524113) (lf 1130507971215212582) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056437) (lf 7453205263087864905748) (lf 2056437) (lf 2056437))) (node (node (lf 7748434236364146507923) (lf 1026940571136852058) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 14630600794) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245001371) (lf 8781280757807751200776) (lf 122610245001371) (lf 122610245001371)) (node (lf 2007229) (lf 8781415873493153955862) (lf 2007229) (lf 2007229))) (node (node (lf 6862900449933387776138) (lf 11543593012) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111747289283) (lf 1026943867457142880) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 882806691161735176) (lf 15369789635) (lf 15369789635)) (node (lf 3375389) (lf 8781695098869074690074) (lf 3375389) (lf 3375389))) (node (node (lf 10805813393) (lf 1035927976698888244) (lf 10805813393) (lf 10805813393)) (node (lf 981897982089117834) (lf 1130525562193559572) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835899593) (lf 6272613637970259607564) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178841) (lf 8560289139485441769508) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286727) (lf 3473761) (lf 909818390100131878) (lf 286727)) (node (lf 8338730055520019054755) (lf 954875276826345524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306155323589) (lf 1103469879971020826) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 936849886958714892) (lf 1941613) (lf 1941613))) (node (node (lf 112710479126669) (lf 85771235967004) (lf 999903577189843006) (lf 112710479126669)) (node (lf 16040452267) (lf 7527172404258653405242) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 138003608961118) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 101165002588180) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 10469408796) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 954873079279550536) (lf 12684992669) (lf 12684992669)) (node (lf 6510338139) (lf 675614716802023432) (lf 6510338139) (lf 6510338139)) (node (lf 3252619) (lf 1071939182068957206) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230805) (lf 15302230116) (lf 121506572230805) (lf 121506572230805)) (node (lf 15503794371) (lf 1103473177297993736) (lf 15503794371) (lf 15503794371)) (node (lf 130307497435301) (lf 8560199052099731406856) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375413) (lf 855771896036704288) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3457387) (lf 1044936280029069354) (lf 1597587)) (node (lf 10847144912192639614982) (lf 1117012562409111604) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6375989323) (lf 1130493677161185312) (lf 6375989323) (lf 6375989323)) (node (lf 7449960551) (lf 999876089399148556) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433745) (lf 12482723847) (lf 8781695121958818873412) (lf 1433745)) (node (lf 1387172460461703204) (lf 1026922976736215098) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1827027) (lf 1130517869235929162) (lf 1827027) (lf 1827027)) (node (lf 2039929) (lf 936830092259754004) (lf 2039929) (lf 2039929))) (node (node (lf 12416458903) (lf 125354795368476) (lf 12416458903) (lf 12416458903)) (node (lf 5570601027) (lf 981896876067078220) (lf 5570601027) (lf 5570601027)) (node (lf 53332287299617) (lf 7674566185375712411656) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178765) (lf 828753601236353050) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 1117004869317623884) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745161) (lf 1130534357481406472) (lf 57730333745161) (lf 57730333745161)) (node (lf 15504007335) (lf 828743704692031500) (lf 15504007335) (lf 15504007335)) (node (lf 3277119) (lf 8560289137286418513952) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 104465953390654) (lf 11074084997)) (node (lf 860197) (lf 123157516910646) (lf 860197) (lf 860197)) (node (lf 6510223439) (lf 1103489671851704356) (lf 6510223439) (lf 6510223439)) (node (lf 860241) (lf 6272586620770541846548) (lf 860241) (lf 860241))) (node (node (lf 1204243) (lf 868359) (lf 1071984262045827160) (lf 1204243)) (node (lf 105015642841255) (lf 126457528238156) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691900407449987481672) (lf 1130534363923857512) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2056379) (lf 6125057705276382412822) (lf 2056379) (lf 2056379))) (node (node (lf 50031738740763) (lf 9150593952646429409308) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505183301) (lf 9150593983432754987092) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214564843680) (lf 7453232278088559411208) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326229) (lf 8781505947684724785178) (lf 3326229) (lf 3326229))) (node (node (lf 14966841503) (lf 125355869159524) (lf 14966841503) (lf 14966841503)) (node (lf 58829979639883) (lf 1130485979774369812) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032805) (lf 8781325796003048243212) (lf 8121032805) (lf 8121032805)) (node (lf 3457357) (lf 7453340379872779288612) (lf 3457357) (lf 3457357)))) (node (node (node (lf 109960827576452) (lf 3383707) (lf 122058139484248) (lf 109960827576452)) (node (lf 837764100167843978) (lf 8486511180285328752694) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1008921229322190992) (lf 1130525563401519142) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056439) (lf 8560009907512451268628) (lf 2056439) (lf 2056439))) (node (node (lf 46732801122323) (lf 1035951068926492768) (lf 46732801122323) (lf 46732801122323)) (node (lf 1414164371814629402) (lf 15033253984) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029609626) (lf 6051198663690790535176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445858999802391134396) (lf 7231979443291280621590) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 8043618172539877081226) (lf 900819992575541302) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840344261) (lf 1035953265735155812) (lf 125907840344261) (lf 125907840344261)) (node (lf 1035953273856082082) (lf 1044936277747367944) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211553) (lf 738678305724858400) (lf 3211553) (lf 3211553))) (node (node (lf 1008894837821505680) (lf 13422362676) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535388921869) (lf 1130488178931875862) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117020816129425608) (lf 7453205258689818394636) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342681) (lf 855785095410728998) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286739) (lf 3375461) (lf 936839987864404006) (lf 286739)) (node (lf 3557072901) (lf 1035940071326974004) (lf 3557072901) (lf 3557072901)) (node (lf 121509793800333) (lf 1130496975293464602) (lf 121509793800333) (lf 121509793800333)) (node (lf 893029) (lf 7453340366678639755276) (lf 893029) (lf 893029))) (node (node (lf 112711552835717) (lf 119858311290970) (lf 8781695118660283990078) (lf 112711552835717)) (node (lf 1071961176664260774) (lf 9150485882748046737466) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 1130511271360757822) (lf 48933972254741) (lf 48933972254741)) (node (lf 991351) (lf 855765298966937620) (lf 991351) (lf 991351))) (node (node (lf 1252030385236402182) (lf 100066027552796) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 4228309023) (lf 9150566955237920948296) (lf 4228309023) (lf 4228309023)) (node (lf 15101321435) (lf 6125012661583527231496) (lf 15101321435) (lf 15101321435)) (node (lf 3318163) (lf 6125039693076896153626) (lf 3318163) (lf 3318163))) (node (node (lf 103914386137229) (lf 918844286689706056) (lf 103914386137229) (lf 103914386137229)) (node (lf 1892559) (lf 138001058430984) (lf 1892559) (lf 1892559)) (node (lf 9003074083391570215076) (lf 8560226073697495678984) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506485) (lf 7674728328156437577760) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 3408241) (lf 7674755355251759988778) (lf 872488965)) (node (lf 100067236438178) (lf 1117018059967332404) (lf 100067236438178) (lf 100067236438178)) (node (lf 1712335) (lf 1103489671583268896) (lf 1712335) (lf 1712335)) (node (lf 16040902830) (lf 8781695091172493295628) (lf 16040902830) (lf 16040902830))) (node (node (lf 1695883) (lf 102263910383674) (lf 999910174259609674) (lf 1695883)) (node (lf 1499191) (lf 112163608428616) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 1130534361910591562) (lf 1826967) (lf 1826967)) (node (lf 1693419988264583256) (lf 999880487445659668) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416360585) (lf 7822320292945868685340) (lf 12416360585) (lf 12416360585)) (node (lf 13624713411) (lf 8486529206778466173004) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401054597152) (lf 6125057697579801018376) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293453) (lf 8781397861293667696666) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 1035944474071318612) (lf 4228112407) (lf 4228112407)) (node (lf 15638012101) (lf 1103466580496564236) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 7674512144379207122956) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178821) (lf 7674593222366639472676) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 936856486981271620) (lf 13221601413)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 6510223433) (lf 134701180977188) (lf 6510223433) (lf 6510223433)) (node (lf 974947) (lf 7453178241490100633620) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 918844280247222279) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 123159530176596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 5903588682303826657288) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056413) (lf 6272640665065582018582) (lf 2056413) (lf 2056413))) (node (node (lf 85232590957989897477251082) (lf 100067101294644) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97926090784102505085681668) (lf 1117009263874359380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 8560036922513145774088) (lf 7181475939) (lf 7181475939)) (node (lf 3277079) (lf 909811793030365210) (lf 3277079) (lf 3277079))) (node (node (lf 1297089471455674396) (lf 837769590141796404) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 99740291233317385788735498) (lf 1130493676355878932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121032805) (lf 828747003226963980) (lf 8121032805) (lf 8121032805)) (node (lf 3244369) (lf 7674728330355460833316) (lf 3244369) (lf 3244369)))) (node (node (node (lf 352267) (lf 3506559) (lf 1071978769453793374) (lf 352267)) (node (lf 103915460059277) (lf 9150611981338590085174) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107603027) (lf 1130507971483648042) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 8781388850795878055956) (lf 2056419) (lf 2056419))) (node (node (lf 46732801122309) (lf 125353654567012) (lf 46732801122309) (lf 46732801122309)) (node (lf 103916399648923) (lf 136354743648356) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853205) (lf 7453151213295266594824) (lf 14832853205) (lf 14832853205)) (node (lf 210014640652382) (lf 7453367393773962166294) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 15944730714125) (lf 1116992774689718326) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571875973) (lf 137997837049864) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930162274341) (lf 855758701897170952) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326241) (lf 7453232291282698944544) (lf 3326241) (lf 3326241))) (node (node (lf 3422871587) (lf 15033172020) (lf 3422871587) (lf 3422871587)) (node (lf 59928820162629) (lf 1130494776001740822) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030211084363) (lf 7453223273088327909388) (lf 61030211084363) (lf 61030211084363)) (node (lf 3473755) (lf 101166210547750) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 999890383050309670) (lf 1138821)) (node (lf 94569074278532) (lf 1026937269984591924) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707800064226900869260) (lf 1130511268944838682) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 8191237151226128269324) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046280383705464964) (lf 425995) (lf 936856480538820676) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 9150503897146556252218) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486509076) (lf 1130525565012131902) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974903) (lf 882786896731209748) (lf 974903) (lf 974903))) (node (node (lf 1302679) (lf 8264979100320919928860) (lf 1302679) (lf 1302679)) (node (lf 860289795624386718) (lf 8486529204579442917448) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321375) (lf 7453178234893030866952) (lf 15101321375) (lf 15101321375)) (node (lf 3514795) (lf 7231844337501482516506) (lf 3514795) (lf 3514795))) (node (node (lf 8117414157133615939732) (lf 1026930677746794568) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57729796874309) (lf 1130514566271811592) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798886) (lf 8560289124092278980616) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424567) (lf 7674755349754201849888) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3506545) (lf 8781559999676346351658) (lf 1409392645)) (node (lf 1035927981531652258) (lf 7822257256844736544822) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14966972619) (lf 1130525562998865952) (lf 14966972619) (lf 14966972619)) (node (lf 131407076245678) (lf 7010438369321756573716) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 927837191354318986) (lf 14227767307) (lf 999913472794493008) (lf 927837191354318986)) (node (lf 11437512784544503578646) (lf 125357748158536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332425) (lf 1071971068376105040) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775456441) (lf 5903651740395191353366) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101165808402580) (lf 8265060165114212745244) (lf 101165808402580) (lf 101165808402580)) (node (lf 1728707) (lf 9150621000632472748108) (lf 1728707) (lf 1728707)) (node (lf 123710025113761) (lf 7674584199774221926408) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244303) (lf 909828290133966874) (lf 3244303) (lf 3244303))) (node (node (lf 10805829783) (lf 1026940573351444570) (lf 10805829783) (lf 10805829783)) (node (lf 15638012041) (lf 1103472078054785036) (lf 15638012041) (lf 15638012041)) (node (lf 57731273498697) (lf 8781316788803793485836) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342661) (lf 8781397866791225835556) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 936859785516154954) (lf 7231862348606289805445)) (node (lf 1342130966965346314) (lf 8265060179407863906358) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 123709085573321) (lf 1130496976098770982) (lf 123709085573321) (lf 123709085573321)) (node (lf 811059) (lf 6272613642368306118676) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 1035940073810214988) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 136353669906516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558295504352788506) (lf 7453115184498247565320) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2105565) (lf 747680007421476886) (lf 2105565) (lf 2105565))) (node (node (lf 102814874558611) (lf 116559775957044) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926681115943860034904068) (lf 9150612001129799385178) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181459523) (lf 7674611221371986198536) (lf 7181459523) (lf 7181459523)) (node (lf 3195163) (lf 8191291202118238208026) (lf 3195163) (lf 3195163))) (node (node (lf 158336117121052) (lf 954863182198259764) (lf 158336117121052) (lf 158336117121052)) (node (lf 8043708269824413548682) (lf 1103492969312894996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121032777) (lf 7674539165976971395084) (lf 8121032777) (lf 8121032777)) (node (lf 3424597) (lf 8560226089090658467876) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1400971) (lf 85771235524636) (lf 8560172060188781084734) (lf 1400971)) (node (lf 846771849111306380) (lf 112162668904506) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698586323) (lf 1130531061228175402) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 7674593213570546450452) (lf 1859763) (lf 1859763))) (node (node (lf 10537312403) (lf 94568469397532) (lf 10537312403) (lf 10537312403)) (node (lf 102816351084699) (lf 7822338331533634011208) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305037) (lf 8781316786604770230280) (lf 15101305037) (lf 15101305037)) (node (lf 1720439936224313406) (lf 8560172038198548529174) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1279039888305635340) (lf 1026922981165400122) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125908377182341) (lf 138004682154094) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076771388835266596) (lf 7674728314962298044424) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408169) (lf 8781397864592202580000) (lf 3408169) (lf 3408169))) (node (node (lf 11476967587) (lf 16643981364) (lf 11476967587) (lf 11476967587)) (node (lf 12249124497688531386436) (lf 1130511268676403222) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 59930564976683) (lf 7674593209172499939340) (lf 59930564976683) (lf 59930564976683)) (node (lf 3211615) (lf 7231979452087373643814) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 882796792335859750) (lf 286725)) (node (lf 15235080355) (lf 1026930672914726964) (lf 15235080355) (lf 15235080355)) (node (lf 112713566560397) (lf 1103509462121775126) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355938164705535475754) (lf 855785093665898508) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1207006482449645572) (lf 1008892087766876188) (lf 8191291221909447508030) (lf 1207006482449645572)) (node (lf 1062952877763625100) (lf 126456320278586) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728659) (lf 134704134553680) (lf 1728659) (lf 1728659)) (node (lf 958565) (lf 8781415872393642328084) (lf 958565) (lf 958565))) (node (node (lf 14295408773) (lf 1026915283510263836) (lf 14295408773) (lf 14295408773)) (node (lf 9224227823600260169882) (lf 8043735289215570313288) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8265136760400524181660) (lf 6272568599774962565128) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195139) (lf 8191291199919214952470) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638235) (lf 14228488276) (lf 103914654638235) (lf 103914654638235)) (node (lf 8412670172895966150788) (lf 1130491476527284232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132933) (lf 7674755336560062316552) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244331) (lf 101165807894560) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3359083) (lf 909828291207708714) (lf 1335435)) (node (lf 125355869642884) (lf 1026940568519524404) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465227) (lf 1130531060154433562) (lf 5436465227) (lf 5436465227)) (node (lf 909419) (lf 8560199054298754662412) (lf 909419) (lf 909419))) (node (node (lf 1216014782356865030) (lf 12214951990) (lf 1044942872669519940) (lf 1216014782356865030)) (node (lf 12550824083) (lf 8412724206189379584058) (lf 12550824083) (lf 12550824083)) (node (lf 1098995421161226388) (lf 134703328460868) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023655) (lf 8191264177221939052564) (lf 2023655) (lf 2023655))) (node (node (lf 10134659209) (lf 116558702215196) (lf 10134659209) (lf 10134659209)) (node (lf 860289795624386718) (lf 8265096220299510841420) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690018385) (lf 6051252706886319079432) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227913) (lf 6125057707475405668378) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 1026932876770050124) (lf 2214846491) (lf 2214846491)) (node (lf 57730333810761) (lf 1130525561388253192) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 6051198665889813790732) (lf 16577798375) (lf 16577798375)) (node (lf 3506491) (lf 8560226086891635212320) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3506547) (lf 1044928579018358826) (lf 4630814725)) (node (lf 860199) (lf 112162400469046) (lf 860199) (lf 860199)) (node (lf 1712209) (lf 134702523777060) (lf 1712209) (lf 1712209)) (node (lf 909417) (lf 8781325800401094754324) (lf 909417) (lf 909417))) (node (node (lf 14026940553) (lf 15033524320) (lf 8781695128555888640080) (lf 14026940553)) (node (lf 105015777091735) (lf 119860458373196) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549304248956297300) (lf 1130534363252768862) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 1121531563521933496) (lf 7674566193072293806102) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 50029859676187) (lf 981870487788011548) (lf 50029859676187) (lf 50029859676187)) (node (lf 42336097181763) (lf 9150566961834990714964) (lf 42336097181763) (lf 42336097181763)) (node (lf 1013431976714698912) (lf 828753600028393480) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195157) (lf 7674701303260138422298) (lf 3195157) (lf 3195157))) (node (node (lf 14966579355) (lf 123156845903968) (lf 14966579355) (lf 14966579355)) (node (lf 1044949476249731208) (lf 1130525561656688652) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500755017) (lf 7453160222693544607756) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244363) (lf 101166076330020) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188989884648439812) (lf 3506557) (lf 999913478834339920) (lf 1188989884648439812)) (node (lf 102816082649251) (lf 8265123229802647207990) (lf 102816082649251) (lf 102816082649251)) (node (lf 1008921229322191048) (lf 1103492970520854566) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007267) (lf 7674566191972782178324) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 1035947770391609434) (lf 1220629) (lf 1220629)) (node (lf 34638576115739) (lf 136354072559706) (lf 34638576115739) (lf 34638576115739)) (node (lf 120410684874907) (lf 5534689829625983565832) (lf 120410684874907) (lf 120410684874907)) (node (lf 1941725) (lf 909828289865531414) (lf 1941725) (lf 1941725))) (node (node (lf 8043492070650799079562) (lf 136350985551924) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907840311491) (lf 9150612004428334268512) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 909828288926007304) (lf 15369789603) (lf 15369789603)) (node (lf 3440925) (lf 6125057710773940551712) (lf 3440925) (lf 3440925))) (node (node (lf 15100813469) (lf 100062672109620) (lf 15100813469) (lf 15100813469)) (node (lf 1679437) (lf 1103509461987557396) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 828750301761896460) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211609) (lf 8781695104366632828964) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548871) (lf 3490145) (lf 8191264187117543702566) (lf 548871)) (node (lf 1351717) (lf 981896874993221684) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 1130491477735243802) (lf 114912724033677) (lf 114912724033677)) (node (lf 893035) (lf 101164465717260) (lf 893035) (lf 893035))) (node (node (lf 112711552868493) (lf 1116978478823964700) (lf 1044939574134636606) (lf 112711552868493)) (node (lf 12819226791) (lf 7822320309438543102010) (lf 12819226791) (lf 12819226791)) (node (lf 48933972369477) (lf 134705745166440) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007269) (lf 1044936278552674324) (lf 2007269) (lf 2007269))) (node (node (lf 10256632915856606773254) (lf 918820090991247388) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103916332482716) (lf 9150539933640156676168) (lf 103916332482716) (lf 103916332482716)) (node (lf 53332690034719) (lf 8781325793804024987656) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260675) (lf 8560289131788860375062) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 15436447846) (lf 88521223348365) (lf 88521223348365)) (node (lf 1695945) (lf 1130494775062216712) (lf 1695945) (lf 1695945)) (node (lf 9003074085041039229124) (lf 8781559980984648679432) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391797) (lf 8191210140623480274976) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3506539) (lf 7453340383171314171946) (lf 1597603)) (node (lf 100617059360931) (lf 123152416636980) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449731147) (lf 1130494776672829472) (lf 7449731147) (lf 7449731147)) (node (lf 7449960527) (lf 1044912086343942156) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695889) (lf 12483387450) (lf 8191291228506517274698) (lf 1695889)) (node (lf 1387172460461703188) (lf 9150611983537613340730) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967005335) (lf 138002265997386) (lf 14967005335) (lf 14967005335)) (node (lf 66528440295513) (lf 8191291198819703324692) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12416376969) (lf 126454307012636) (lf 12416376969) (lf 12416376969)) (node (lf 6644342851) (lf 8412724216084984234060) (lf 6644342851) (lf 6644342851)) (node (lf 1585320401457315920) (lf 720650713075810312) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195149) (lf 7453232287984164061210) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 981901278542774356) (lf 2080595991) (lf 2080595991)) (node (lf 12101532530700077006856) (lf 1103463281961631756) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577847527) (lf 7010429357724455305228) (lf 16577847527) (lf 16577847527)) (node (lf 3309887) (lf 8781695102167609573408) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 1044939579503476798) (lf 13221568645)) (node (lf 7046733833) (lf 125356540198966) (lf 7046733833) (lf 7046733833)) (node (lf 53331750395977) (lf 1130514568150859812) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657385143260479568) (lf 828747003763834900) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1543675923) (lf 868363) (lf 8781695136252470034526) (lf 1543675923)) (node (lf 105015642742935) (lf 13691076684) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 5460866824533992112136) (lf 1794139) (lf 1794139)) (node (lf 25502318700) (lf 828752501456273430) (lf 25502318700) (lf 25502318700))) (node (node (lf 50031738707987) (lf 1026906484061798428) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042054213) (lf 1026937270387376212) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214430625952) (lf 7674593206973476683784) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3162391) (lf 7674728324857902694426) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 1117018063457157220) (lf 1318945) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 1130488178797658132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047258185) (lf 6051225687487578062860) (lf 7047258185) (lf 7047258185)) (node (lf 3490125) (lf 7674701308757696561188) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1138699) (lf 3408255) (lf 127555697705048) (lf 1138699)) (node (lf 837765199679471754) (lf 1008906379203444790) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1008921229322158224) (lf 1103509463195516966) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023651) (lf 6125057704176870785044) (lf 2023651) (lf 2023651))) (node (node (lf 29139004465157) (lf 123154631311456) (lf 29139004465157) (lf 29139004465157)) (node (lf 1414162721943142426) (lf 136354475212896) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224362949183415074970) (lf 6124985639985762959368) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 7986864191) (lf 7453340372176197894166) (lf 7986864191) (lf 7986864191))) (node (node (lf 1286173) (lf 954863188104085558) (lf 1286173) (lf 1286173)) (node (lf 112713432342661) (lf 9150621013826612281444) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1071957875511640072) (lf 1876069) (lf 1876069)) (node (lf 3244321) (lf 8191093047033168429088) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 13690830900) (lf 1335331) (lf 1335331)) (node (lf 59928551710789) (lf 1130491477466808342) (lf 59928551710789) (lf 59928551710789)) (node (lf 136355080093896) (lf 7674566187574735667212) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359067) (lf 882806693175001126) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3391845) (lf 8191291208715307974694) (lf 548883)) (node (lf 6778429477) (lf 1117004865827602484) (lf 6778429477) (lf 6778429477)) (node (lf 130305886822541) (lf 134702523695130) (lf 130305886822541) (lf 130305886822541)) (node (lf 893005) (lf 7674701295563557027852) (lf 893005) (lf 893005))) (node (node (lf 112711552966797) (lf 11543863402) (lf 7674755369545411149892) (lf 112711552966797)) (node (lf 1466419) (lf 8265060181606887161914) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 1130514569895690302) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147495) (lf 8781505944386189901844) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856606773254) (lf 102265050841116) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1432179320012849182) (lf 8486511190180933402696) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 123710025195727) (lf 6272586614173472079880) (lf 123710025195727) (lf 123710025195727)) (node (lf 3416479) (lf 6272613645666841002010) (lf 3416479) (lf 3416479))) (node (node (lf 121506572181645) (lf 954873083708735560) (lf 121506572181645) (lf 121506572181645)) (node (lf 126457663258818) (lf 1130507969201946632) (lf 126457663258818) (lf 126457663258818)) (node (lf 9003074085041038983332) (lf 8781587002582412951560) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522869) (lf 882793493800976416) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 3441009) (lf 909820589123387434) (lf 1409359877)) (node (lf 126455515504802) (lf 136347495776308) (lf 126455515504802) (lf 126455515504802)) (node (lf 14966989007) (lf 1130514567882424352) (lf 14966989007) (lf 14966989007)) (node (lf 131407076245678) (lf 5682272796012252938260) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 13422911560) (lf 1044946171204403274) (lf 1433759)) (node (lf 34638307680279) (lf 116561655005256) (lf 34638307680279) (lf 34638307680279)) (node (lf 16577716375) (lf 134704133767248) (lf 16577716375) (lf 16577716375)) (node (lf 1693419988130267224) (lf 1044916484390453268) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12416458889) (lf 8265042150715703230492) (lf 12416458889) (lf 12416458889)) (node (lf 14161584323) (lf 1026932872340865100) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212113) (lf 828752500516749320) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326221) (lf 7010528444612839030810) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 116559776137300) (lf 6375596055) (lf 6375596055)) (node (lf 13490495625) (lf 1130488178260787212) (lf 13490495625) (lf 13490495625)) (node (lf 1908841) (lf 666609716570521612) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 747687704002871332) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 107764488273988) (lf 11074183301)) (node (lf 58827831861283) (lf 7822320307239519846454) (lf 58827831861283) (lf 58827831861283)) (node (lf 12396644407632502292552) (lf 1130525563267301412) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 974931) (lf 7674539170375017906196) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 1117002668079775816) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 125358553464916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275530) (lf 6124949611188743929864) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2056381) (lf 828753600967917590) (lf 2056381) (lf 2056381))) (node (node (lf 85232590957989897410068490) (lf 1409076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 1008926170412744794) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 8781397851398063046664) (lf 7181492323) (lf 7181492323)) (node (lf 3293463) (lf 8560199061995336056858) (lf 3293463) (lf 3293463))) (node (node (lf 1297089471455674396) (lf 12214255668) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 113813212455107) (lf 1130494775867523092) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121032777) (lf 7010456379322219577356) (lf 8121032777) (lf 8121032777)) (node (lf 3342673) (lf 909817290588504100) (lf 3342673) (lf 3342673)))) (node (node (node (lf 614411) (lf 3539327) (lf 1071984267011932264) (lf 614411)) (node (lf 130303739125901) (lf 1035927976967716918) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107586627) (lf 1130514568553513002) (lf 6107586627) (lf 6107586627)) (node (lf 2056403) (lf 828753600833699860) (lf 2056403) (lf 2056403))) (node (node (lf 10182836931262867980292) (lf 126453166194790) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015911276715) (lf 15435907174) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853197) (lf 7674512142180183867400) (lf 14832853197) (lf 14832853197)) (node (lf 210014640652350) (lf 7674728322658879438870) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 18143888187405) (lf 12483657786) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377247941) (lf 137999716098084) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280644) (lf 8560145008904202862600) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227943) (lf 7674593220167616217120) (lf 3227943) (lf 3227943))) (node (node (lf 6644097059) (lf 15301640244) (lf 6644097059) (lf 6644097059)) (node (lf 44535388872717) (lf 1130496975025029142) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030211084331) (lf 738667310608580620) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490139) (lf 999900283486847014) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1044926379995103270) (lf 1204357)) (node (lf 125355869642914) (lf 1035944469373550644) (lf 125355869642914) (lf 125355869642914)) (node (lf 8707854109071898132620) (lf 1130514567479771162) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 8560172032700990390284) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980976582794) (lf 1138740) (lf 8191291225207982391364) (lf 7527046286980976582794)) (node (lf 12550856883) (lf 8265096210403906191418) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 1044939575007182910) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 8191237155624174780436) (lf 7986798647) (lf 7986798647))) (node (node (lf 1499287) (lf 8412553052910864777244) (lf 1499287) (lf 1499287)) (node (lf 105015844192430) (lf 9150611991234194735176) (lf 105015844192430) (lf 105015844192430)) (node (lf 14967070927) (lf 7674539163777948139528) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 7453205266386399789082) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615939724) (lf 1117002670294368328) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535120437257) (lf 936823497136144392) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012188368934) (lf 8781695088973470040072) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3522871) (lf 909815091565248544) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 936842186887659562) (lf 2483134469)) (node (lf 319525) (lf 8043618185729653817398) (lf 319525) (lf 319525)) (node (lf 16040714443) (lf 1103509462792863776) (lf 16040714443) (lf 16040714443)) (node (lf 7449976937) (lf 7453160227091591118868) (lf 7449976937) (lf 7449976937))) (node (node (lf 9731940489) (lf 14228217940) (lf 1044949469739286608) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 126457259802696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769429) (lf 1130534362313244752) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956185273) (lf 7453178242589612261398) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101165137297544) (lf 8412634117704157593628) (lf 101165137297544) (lf 101165137297544)) (node (lf 1859779) (lf 1117004865827848268) (lf 1859779) (lf 1859779)) (node (lf 141302345490593) (lf 738665111585325064) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260687) (lf 936849887898239002) (lf 3260687) (lf 3260687))) (node (node (lf 12819112095) (lf 119858311020634) (lf 12819112095) (lf 12819112095)) (node (lf 128107132035269) (lf 1130494775330652172) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274597) (lf 5682272791614206427148) (lf 7047274597) (lf 7047274597)) (node (lf 3408201) (lf 7453250307880231714852) (lf 3408201) (lf 3408201)))) (node (node (node (lf 73735) (lf 3391869) (lf 111063023157322) (lf 73735)) (node (lf 10994736881380117200906) (lf 918834386655871030) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709085556937) (lf 101166210785318) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 828750302298767380) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 1117004867103031372) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 123159932829786) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350171) (lf 7674476113383164837896) (lf 122610379350171) (lf 122610379350171)) (node (lf 2105533) (lf 8781397859094644441110) (lf 2105533) (lf 2105533))) (node (node (lf 120407060603027) (lf 119858310889524) (lf 120407060603027) (lf 120407060603027)) (node (lf 112713432342723) (lf 9150621008329054142554) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181459491) (lf 765686709349597192) (lf 7181459491) (lf 7181459491)) (node (lf 3244315) (lf 8560226083593100328986) (lf 3244315) (lf 3244315))) (node (node (lf 10805829789) (lf 981884780365135924) (lf 10805829789) (lf 10805829789)) (node (lf 927853687049044106) (lf 1130514567077117972) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835916005) (lf 693631314334793740) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473749) (lf 8781587017975575740452) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1663115) (lf 10469212167) (lf 8781532989073698357310) (lf 1663115)) (node (lf 1062952877763674276) (lf 116560715481146) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14295916739) (lf 1130534359763107882) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 8560036929110215540756) (lf 1728691) (lf 1728691))) (node (node (lf 14295408787) (lf 11544002588) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150620029098) (lf 8043699260418551283784) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101304989) (lf 5682272789415183171592) (lf 15101304989) (lf 15101304989)) (node (lf 17249018081) (lf 8781532967083465801750) (lf 17249018081) (lf 17249018081))) (node (node (lf 1279038238836817932) (lf 102266124976186) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670172896167502018) (lf 1130480481410842632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 107598678076773038304034852) (lf 882780299661443080) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3457321) (lf 7453250305681208459296) (lf 3457321) (lf 3457321))) (node (node (lf 12013838499) (lf 918844280247222324) (lf 12013838499) (lf 12013838499)) (node (lf 12249124496039062568972) (lf 1130514567211335702) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 61030076801099) (lf 747674509863337996) (lf 61030076801099) (lf 61030076801099)) (node (lf 3244383) (lf 7453340380972290916390) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 8781532975879558823974) (lf 548869)) (node (lf 12013887651) (lf 109958276907060) (lf 12013887651) (lf 12013887651)) (node (lf 130305886871693) (lf 1130531059885998102) (lf 130305886871693) (lf 130305886871693)) (node (lf 13355938164705535279146) (lf 882806691430170636) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1207006483456303114) (lf 1026906486276390940) (lf 8560226103384309628990) (lf 1207006483456303114)) (node (lf 11745452199) (lf 12483117114) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 138002669437008) (lf 14698569923) (lf 14698569923)) (node (lf 958549) (lf 909828289731313684) (lf 958549) (lf 958549))) (node (node (lf 117108525670533) (lf 94568469839900) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107373) (lf 8265096218100487585864) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 7453160220494521352200) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 999881586957287446) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 14631141466) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167501956) (lf 1103472077786349576) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307766132901) (lf 909801897425715208) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260715) (lf 7231979448788838760480) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3391851) (lf 101166478983210) (lf 1597579)) (node (lf 1368103) (lf 1035947767908483124) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 1130534358689366042) (lf 6376005711) (lf 6376005711)) (node (lf 909415) (lf 8191291194421656813580) (lf 909415) (lf 909415))) (node (node (lf 1187979) (lf 1026920779927552054) (lf 1071964470836396100) (lf 1187979)) (node (lf 837769598262853778) (lf 8486511182484352008250) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002017000365523092) (lf 1103509465208782916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 8560199058696801173524) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416376981) (lf 119857237147676) (lf 12416376981) (lf 12416376981)) (node (lf 1597507) (lf 954875278302806092) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 6125039683181291503624) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260681) (lf 738675007189975066) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 1035940076024807500) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852041) (lf 1103509461182251016) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 6124985642184786214924) (lf 15638257831) (lf 15638257831)) (node (lf 3522875) (lf 8781587015776552484896) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 909831590682116158) (lf 9463472261)) (node (lf 7046750217) (lf 116560447045686) (lf 7046750217) (lf 7046750217)) (node (lf 53331750412365) (lf 138001058660388) (lf 53331750412365) (lf 53331750412365)) (node (lf 909393) (lf 6051225691885624573972) (lf 909393) (lf 909393))) (node (node (lf 14027071633) (lf 15301959780) (lf 1044957166320730200) (lf 14027071633)) (node (lf 135802505339063) (lf 123158993305676) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549304248486494280) (lf 1071984262515638376) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 1153058410180968632) (lf 720658409657204758) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 50029725442067) (lf 8412724189696705167388) (lf 50029725442067) (lf 50029725442067)) (node (lf 46734143692867) (lf 8412724220483030745172) (lf 46734143692867) (lf 46734143692867)) (node (lf 1153045214564941984) (lf 7010510420318724866056) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227925) (lf 855768597501820954) (lf 3227925) (lf 3227925))) (node (node (lf 12819095703) (lf 1117015864433901664) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 1103509461450686476) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 7674521151578461880332) (lf 8121032807) (lf 8121032807)) (node (lf 3260747) (lf 1044936279626416164) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9731907717) (lf 3539325) (lf 1044949475108126800) (lf 9731907717)) (node (lf 783720904639398026) (lf 8412697182392592056374) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8265082710607389065360) (lf 1130514568285077542) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007251) (lf 720657310145576980) (lf 2007251) (lf 2007251))) (node (node (lf 29139004465171) (lf 1117012563684425818) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576050203) (lf 125359358771296) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 5682263782215928414216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1941693) (lf 101165136805910) (lf 1941693) (lf 1941693))) (node (node (lf 8043618172539944263818) (lf 837769597792239670) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125908377182403) (lf 9150621011627589025888) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 936849886690279432) (lf 15504007363) (lf 15504007363)) (node (lf 3490077) (lf 7010501426313609642016) (lf 3490077) (lf 3490077))) (node (node (lf 123705863938193) (lf 1116992771199516724) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388921925) (lf 1130531059751780372) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080093924) (lf 7010483400919983849484) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227993) (lf 828755801064947750) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 8560199068592405823526) (lf 155659)) (node (lf 3557072931) (lf 1008918473160097844) (lf 3557072931) (lf 3557072931)) (node (lf 121510062301325) (lf 1130493676758532122) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742821) (lf 1044936278015803404) (lf 7315742821) (lf 7315742821))) (node (node (lf 95118293049477) (lf 112161729896524) (lf 1071961172301512766) (lf 95118293049477)) (node (lf 16040452263) (lf 8265042167208377647162) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369429) (lf 138004280049768) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007253) (lf 7231979442191768993812) (lf 2007253) (lf 2007253))) (node (node (lf 1252017190627065862) (lf 1116978477548339228) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1564735) (lf 8265123239698251857992) (lf 1564735) (lf 1564735)) (node (lf 6376087583) (lf 5903651732698609958920) (lf 6376087583) (lf 6376087583)) (node (lf 3285391) (lf 8781695096670051434518) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638221) (lf 1409130) (lf 103914654638221) (lf 103914654638221)) (node (lf 1892553) (lf 1130496974085505032) (lf 1892553) (lf 1892553)) (node (lf 9003074085041039229092) (lf 936823495189987336) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424565) (lf 8560145022098342395936) (lf 3424565) (lf 3424565)))) (node (node (node (lf 873787397950750852) (lf 3285391) (lf 855777393594843178) (lf 873787397950750852)) (node (lf 127005875298467) (lf 1117015860944044084) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 1130496975696117792) (lf 7449862223) (lf 7449862223)) (node (lf 7449927759) (lf 1071933684510818316) (lf 7449927759) (lf 7449927759))) (node (node (lf 1302667) (lf 1026922978950807610) (lf 8560226109981379395658) (lf 1302667)) (node (lf 11363716796102272647188) (lf 1035930175990972474) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728663) (lf 1130525565817438282) (lf 1728663) (lf 1728663)) (node (lf 13872496543863466164312) (lf 8560226080294565445652) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805747849) (lf 10469851164) (lf 10805747849) (lf 10805747849)) (node (lf 6644392003) (lf 1008918473831350348) (lf 6644392003) (lf 6644392003)) (node (lf 1585320401457315872) (lf 8560009900915381501960) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244301) (lf 7674593216869081333786) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 1008922876307046484) (lf 4228112411) (lf 4228112411)) (node (lf 99135754527527676485861384) (lf 1130484879725854732) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 7231790286609372577804) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 828753601907441700) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 1071961177267748926) (lf 10000375941)) (node (lf 860169) (lf 126456051843126) (lf 860169) (lf 860169)) (node (lf 5436448841) (lf 1103496268921569316) (lf 5436448841) (lf 5436448841)) (node (lf 974965) (lf 7010456383720266088468) (lf 974965) (lf 974965))) (node (node (lf 1812111379) (lf 1138794) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322663) (lf 136353133035596) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909905995) (lf 5534653800828964536328) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105595) (lf 7674584207470803320854) (lf 2105595) (lf 2105595))) (node (node (lf 85231410240267290920763402) (lf 9150611967044938924060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 9150611997831264501844) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 747672310840082440) (lf 1859683) (lf 1859683)) (node (lf 3211543) (lf 8560172040397571784730) (lf 3211543) (lf 3211543))) (node (node (lf 53328528793629) (lf 1117019162968784998) (lf 53328528793629) (lf 53328528793629)) (node (lf 99740291179273090748661770) (lf 1130491477332590612) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 860261) (lf 6125012663782550487052) (lf 860261) (lf 860261)) (node (lf 3178833) (lf 855774095059959844) (lf 3178833) (lf 3178833)))) (node (node (node (lf 106507) (lf 3441023) (lf 130854232637528) (lf 106507)) (node (lf 103915460059301) (lf 9150593966940080570422) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229187940496) (lf 1130534359494672422) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023635) (lf 7674584206371291693076) (lf 2023635) (lf 2023635))) (node (node (lf 46731190509573) (lf 1117015860944044039) (lf 46731190509573) (lf 46731190509573)) (node (lf 105016045559987) (lf 126459138850916) (lf 105016045559987) (lf 105016045559987)) (node (lf 9224371956382669815962) (lf 7010429355525432049672) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7986733119) (lf 7674701301061115166742) (lf 7986733119) (lf 7986733119))) (node (node (lf 18143888236565) (lf 1008906383632629814) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377215173) (lf 1117018059967381604) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930162520101) (lf 7453340364479616499720) (lf 59930162520101) (lf 59930162520101)) (node (lf 3277089) (lf 8560027928508030550048) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 14227767348) (lf 2885984291) (lf 2885984291)) (node (lf 42336231399437) (lf 1103472078725873686) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355080077512) (lf 720652912099065868) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391835) (lf 909828290939273254) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 8560226090190170095654) (lf 548899)) (node (lf 125905692565667) (lf 981901273039798324) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898132676) (lf 138001058578458) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693645) (lf 855760900920426508) (lf 7315693645) (lf 7315693645))) (node (node (lf 6346382602072256233604) (lf 136350985707640) (lf 909834882774548548) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 8412634134196832010298) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623764) (lf 1130517868430622782) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147447) (lf 7453367392674450538516) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 7527109337371195686940) (lf 12282159251) (lf 12282159251)) (node (lf 105015911309487) (lf 1008916274808094792) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195679) (lf 7010456377123196321800) (lf 123710025195679) (lf 123710025195679)) (node (lf 3449251) (lf 828750302701420570) (lf 3449251) (lf 3449251))) (node (node (lf 6936696433977169445004) (lf 981894681473007688) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1646665) (lf 1130511267736879112) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 999873890375893000) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 8191237162221244547104) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3457393) (lf 8191264189316566958122) (lf 2483101701)) (node (lf 126456052375714) (lf 102266795671606) (lf 126456052375714) (lf 126456052375714)) (node (lf 16040730831) (lf 1130517866417356832) (lf 16040730831) (lf 16040730831)) (node (lf 16040706222) (lf 6124994653782087483412) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695903) (lf 13691347020) (lf 1071967769371279434) (lf 1695903)) (node (lf 34638307581975) (lf 119860189937736) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023575) (lf 1130525566220091472) (lf 2023575) (lf 2023575)) (node (lf 141303956300009) (lf 8560289130689348747284) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 828750302433935496) (lf 8412616103305648078876) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15235326147) (lf 9150611993433217990732) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212065) (lf 7231862342004387381256) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162383) (lf 7453250302382673575962) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 1117009267364134996) (lf 6375858207) (lf 6375858207)) (node (lf 15638077641) (lf 1103469879031496716) (lf 15638077641) (lf 15638077641)) (node (lf 7047274597) (lf 8191020978444014092300) (lf 7047274597) (lf 7047274597)) (node (lf 3227973) (lf 8191102056431446442020) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 1044942878038360132) (lf 13221666949)) (node (lf 1342104577679573002) (lf 8265042165009354391606) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 114912858317001) (lf 1103509463061299236) (lf 114912858317001) (lf 114912858317001)) (node (lf 974899) (lf 693635712381304852) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 981896878281670732) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 126458065109076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275482) (lf 6272523563778688778248) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2105589) (lf 7453232285785140805654) (lf 2105589) (lf 2105589))) (node (node (lf 87421711769747) (lf 109962706092084) (lf 87421711769747) (lf 87421711769747)) (node (lf 97926681115941660810297348) (lf 9150593986731289870426) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913024067) (lf 828755799051681800) (lf 6913024067) (lf 6913024067)) (node (lf 3326231) (lf 8781559990880253329434) (lf 3326231) (lf 3326231))) (node (node (lf 1297089471455674396) (lf 900819985864507444) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 120410416455883) (lf 1130507970007253012) (lf 120410416455883) (lf 120410416455883)) (node (lf 991337) (lf 7231817308207136849932) (lf 991337) (lf 991337)) (node (lf 3375445) (lf 936838888352776228) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1155211) (lf 9329000455) (lf 7674728344649111994430) (lf 1155211)) (node (lf 103915460010125) (lf 1116992771199942710) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 1130517867088445482) (lf 6107586579) (lf 6107586579)) (node (lf 2056371) (lf 7010510426915794632724) (lf 2056371) (lf 2056371))) (node (node (lf 10182981046450943836164) (lf 1117019160754192486) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911276699) (lf 136354877866086) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853149) (lf 666607517547266056) (lf 14832853149) (lf 14832853149)) (node (lf 210014640521278) (lf 882787996242837526) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10477894764999764770828) (lf 954865387127341114) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 117111747289221) (lf 138000118751274) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076773038304280612) (lf 8781505937789120135176) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260711) (lf 747685504979615776) (lf 3260711) (lf 3260711))) (node (node (lf 6644129827) (lf 15435874356) (lf 6644129827) (lf 6644129827)) (node (lf 59928820162573) (lf 138001058545686) (lf 59928820162573) (lf 59928820162573)) (node (lf 59930565173323) (lf 828753600296828940) (lf 59930565173323) (lf 59930565173323)) (node (lf 3539291) (lf 1044936279760633894) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1071947978161979430) (lf 1335429)) (node (lf 1026915284114751620) (lf 116555346772020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854107422429315212) (lf 1130517866014703642) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307430383788) (lf 8781532961585907662860) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7527046286980775231620) (lf 119856096297012) (lf 8560226106682844512324) (lf 7527046286980775231620)) (node (lf 12282388643) (lf 954865382698156090) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 1130531062570352702) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 8560172037099036901396) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 837755299711893532) (lf 12282159251) (lf 12282159251)) (node (lf 105015844192414) (lf 1035937872572366920) (lf 105015844192414) (lf 105015844192414)) (node (lf 14967070879) (lf 693629115311538184) (lf 14967070879) (lf 14967070879)) (node (lf 3383707) (lf 7674566195271317061658) (lf 3383707) (lf 3383707))) (node (node (lf 8117414155484147122316) (lf 954875282731991116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57730333745221) (lf 1103496267042521096) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257891) (lf 5534689831825006821388) (lf 15638257891) (lf 15638257891)) (node (lf 3359035) (lf 8560199065293870940192) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 8191291210914331230250) (lf 4630618117)) (node (lf 2617548809) (lf 837769593363054646) (lf 2617548809) (lf 2617548809)) (node (lf 1827023) (lf 1130534359092019232) (lf 1827023) (lf 1827023)) (node (lf 7449976913) (lf 7674521155976508391444) (lf 7449976913) (lf 7449976913))) (node (node (lf 10805715085) (lf 14630469639) (lf 1071971067906162768) (lf 10805715085)) (node (lf 105015777091763) (lf 13422641224) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426865737) (lf 134705744511064) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410315284712) (lf 693636811892932630) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101165808402568) (lf 918820093004709916) (lf 101165808402568) (lf 101165808402568)) (node (lf 14161633475) (lf 8265123246295321624660) (lf 14161633475) (lf 14161633475)) (node (lf 123709890896033) (lf 8191093033839028895752) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293455) (lf 101165405241370) (lf 3293455) (lf 3293455))) (node (node (lf 14966595743) (lf 1117012565899018330) (lf 14966595743) (lf 14966595743)) (node (lf 114912455598217) (lf 1130496974353940492) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121032807) (lf 6051207673089068548108) (lf 8121032807) (lf 8121032807)) (node (lf 3457353) (lf 855785095276511268) (lf 3457353) (lf 3457353)))) (node (node (node (lf 188423) (lf 3416479) (lf 999910180299456586) (lf 188423)) (node (lf 96218878664867) (lf 9150503894947532996662) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724066449) (lf 134702523793446) (lf 114912724066449) (lf 114912724066449)) (node (lf 13651122103079349665842) (lf 7010483405318030360596) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12013756563) (lf 981901276328181844) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 125358956118106) (lf 16644513974) (lf 16644513974)) (node (lf 121510733373595) (lf 630578720528236552) (lf 121510733373595) (lf 121510733373595)) (node (lf 2007277) (lf 7453250300183650320406) (lf 2007277) (lf 2007277))) (node (node (lf 120409073885339) (lf 123156845822004) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111478853827) (lf 1117012562409242714) (lf 117111478853827) (lf 117111478853827)) (node (lf 106993846205060452603936802) (lf 8781415865796572561416) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3277083) (lf 1044919782925336602) (lf 3277083) (lf 3277083))) (node (node (lf 123705863954589) (lf 1008906378532012084) (lf 123705863954589) (lf 123705863954589)) (node (lf 981897982156300426) (lf 1130517865612050452) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 128108608659657) (lf 8781343810401557757964) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490133) (lf 999889283538681892) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1155085) (lf 10469212171) (lf 7674755366246876266558) (lf 1155085)) (node (lf 1062944631225090188) (lf 119859250413626) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 138001461477438) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 8781397857995132813332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108525670547) (lf 954857689472204828) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150620029082) (lf 8265060189303468556360) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 5903633718300100444168) (lf 14832804045) (lf 14832804045)) (node (lf 17249009888) (lf 7674755344256643710998) (lf 17249009888) (lf 17249009888))) (node (node (lf 1279039888305586188) (lf 1116994973712973882) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 7822338331541218279556) (lf 1130484879457419272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474425541) (lf 8191237149027105013768) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522857) (lf 765699903489130528) (lf 3522857) (lf 3522857))) (node (node (lf 15235063971) (lf 954873077803057204) (lf 15235063971) (lf 15235063971)) (node (lf 12249124497688531337228) (lf 1130517865746268182) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 61030076604459) (lf 8560036924712169029644) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277151) (lf 8560145025396877279270) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 155655) (lf 3440993) (lf 7674755353052736733222) (lf 155655)) (node (lf 15235113123) (lf 1117002666804314164) (lf 15235113123) (lf 15235113123)) (node (lf 121510062301381) (lf 1130534358420930582) (lf 121510062301381) (lf 121510062301381)) (node (lf 13355929156955920744490) (lf 909828289194442764) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 95118293082253) (lf 1035913685531148316) (lf 8781587032269226901566) (lf 95118293082253)) (node (lf 12819226795) (lf 136351925076026) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 134705074077790) (lf 14698569875) (lf 14698569875)) (node (lf 958517) (lf 936849887495585812) (lf 958517) (lf 958517))) (node (node (lf 954848892909928580) (lf 1116987276057837596) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685107357) (lf 8412670170690432434248) (lf 12685107357) (lf 12685107357)) (node (lf 53332690034767) (lf 7674521149379438624776) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227907) (lf 1044917583902081046) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186389) (lf 15033794656) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646787) (lf 1130493675550572552) (lf 1646787) (lf 1646787)) (node (lf 128108474179749) (lf 8191264170624869285896) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309867) (lf 7674701306558673305632) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3441003) (lf 999900283755282474) (lf 1335443)) (node (lf 6912663591) (lf 119853881704500) (lf 6912663591) (lf 6912663591)) (node (lf 7449747535) (lf 1103472079396962336) (lf 7449747535) (lf 7449747535)) (node (lf 909391) (lf 8560226075896518934540) (lf 909391) (lf 909391))) (node (node (lf 1302673) (lf 1035927979182309430) (lf 8560289157077627813956) (lf 1302673)) (node (lf 29140480991253) (lf 1008908578226700346) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653250196) (lf 1130534361507938372) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023607) (lf 8781559987581718446100) (lf 2023607) (lf 2023607))) (node (node (lf 10805764233) (lf 123155772080156) (lf 10805764233) (lf 10805764233)) (node (lf 5033730115) (lf 9150539935839179931724) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 7453205256490795139080) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326217) (lf 6272640667264605274138) (lf 3326217) (lf 3326217))) (node (node (lf 4228128799) (lf 112161729626188) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874249) (lf 1130531058946473992) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911075) (lf 6272559594774731063308) (lf 16040911075) (lf 16040911075)) (node (lf 3244351) (lf 1044923081460219936) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 936853188446388286) (lf 10000343173)) (node (lf 303113) (lf 119858981978166) (lf 303113) (lf 303113)) (node (lf 53331750412361) (lf 1130507971080994852) (lf 53331750412361) (lf 53331750412361)) (node (lf 893033) (lf 6125012668180596998164) (lf 893033) (lf 893033))) (node (node (lf 936836693155217544) (lf 15436177510) (lf 1071978764487606360) (lf 936836693155217544)) (node (lf 101717107859607) (lf 125358016593996) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248956297288) (lf 1103512766159634536) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 2056411) (lf 8191075027137100775446) (lf 2056411) (lf 2056411))) (node (node (lf 50031738724379) (lf 1008892085552283676) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 1008922871877861460) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005126304) (lf 7231871349203642138632) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277077) (lf 8191210137324945391642) (lf 3277077) (lf 3277077))) (node (node (lf 14966579351) (lf 1035953270164340836) (lf 14966579351) (lf 14966579351)) (node (lf 58829979623499) (lf 1130534357749841932) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274569) (lf 675616915825278988) (lf 7047274569) (lf 7047274569)) (node (lf 3293515) (lf 1071957877390688292) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13490004101) (lf 3359103) (lf 1071971072872398928) (lf 13490004101)) (node (lf 837765199746654346) (lf 8412724203990356328502) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 941365585509941392) (lf 1130517866820010022) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007219) (lf 8191075026037589147668) (lf 2007219) (lf 2007219))) (node (node (lf 46731190509587) (lf 1026943869671735392) (lf 46731190509587) (lf 46731190509587)) (node (lf 1414164371814629418) (lf 126458870415456) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029675162) (lf 5903624711100845686792) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1810621) (lf 1044936278686892054) (lf 1810621) (lf 1810621))) (node (node (lf 8043618171440365453450) (lf 12215222326) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117111747322053) (lf 1117015860944126048) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 101164197281800) (lf 15504007331) (lf 15504007331)) (node (lf 3178785) (lf 7674584212968361459744) (lf 3178785) (lf 3178785))) (node (node (lf 15100813457) (lf 12482723892) (lf 15100813457) (lf 15100813457)) (node (lf 59928820162635) (lf 1130534358286712852) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108541542600) (lf 7231844329804901122060) (lf 128108541542600) (lf 128108541542600)) (node (lf 3277145) (lf 7453250308979743342630) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286731) (lf 3309923) (lf 8781559997477323096102) (lf 286731)) (node (lf 55528894275619) (lf 1026932871938015284) (lf 55528894275619) (lf 55528894275619)) (node (lf 130306155323533) (lf 1130494776270176282) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742797) (lf 7231979437793722482700) (lf 7315742797) (lf 7315742797))) (node (node (lf 112710479093893) (lf 119858310889479) (lf 8781650082664010203198) (lf 112710479093893)) (node (lf 16040583343) (lf 900822187169611834) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 138004682702958) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 7674701299961603538964) (lf 2023543) (lf 2023543))) (node (node (lf 1252030384766599174) (lf 6863008536317934354460) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 4228341815) (lf 8412697192288196706376) (lf 4228341815) (lf 4228341815)) (node (lf 12913153249393756454942) (lf 6051225685288554807304) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293443) (lf 6051252716781923729434) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682637) (lf 16644407416) (lf 121506840682637) (lf 121506840682637)) (node (lf 1892547) (lf 134702523547656) (lf 1892547) (lf 1892547)) (node (lf 9003056068993060733092) (lf 8191291192222633558024) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473717) (lf 8781505950983259668512) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3375473) (lf 882798991359115306) (lf 1089541)) (node (lf 127005875364007) (lf 125351439925300) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448523) (lf 1130507970812559392) (lf 14027448523) (lf 14027448523)) (node (lf 16040902862) (lf 8560289126291302236172) (lf 16040902862) (lf 16040902862))) (node (node (lf 1433739) (lf 1035930178205564986) (lf 8781587038866296668234) (lf 1433739)) (node (lf 1387172460461588500) (lf 1116994970223198266) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 2023647) (lf 1130531063375659082) (lf 2023647) (lf 2023647)) (node (lf 1693419988264583272) (lf 8781587009179482718228) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12416458901) (lf 136349911810076) (lf 12416458901) (lf 12416458901)) (node (lf 1614019) (lf 9150593979034708475980) (lf 1614019) (lf 1614019)) (node (lf 1585320401457250336) (lf 8781370829800298774536) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260685) (lf 747682206444732442) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 1026937274816561236) (lf 6375596059) (lf 6375596059)) (node (lf 14027399365) (lf 1130485979237498892) (lf 14027399365) (lf 14027399365)) (node (lf 16577781927) (lf 7453151215494289850380) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 7453232293481722200100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3473785) (lf 909834889216999492) (lf 11074117765)) (node (lf 1333122666856742920) (lf 12214681654) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 6510223437) (lf 1130517866685792292) (lf 6510223437) (lf 6510223437)) (node (lf 958563) (lf 7231817312605183361044) (lf 958563) (lf 958563))) (node (node (lf 1812127763) (lf 16644137080) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 119860995244116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 5682227753418909384712) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056429) (lf 738672808166719510) (lf 2056429) (lf 2056429))) (node (node (lf 85232590831888008332066826) (lf 1116978477548781596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412128261) (lf 1035944469642133588) (lf 46734412128261) (lf 46734412128261)) (node (lf 6913040483) (lf 8191102041038283653128) (lf 6913040483) (lf 6913040483)) (node (lf 3227927) (lf 7674755346455666966554) (lf 3227927) (lf 3227927))) (node (node (lf 158331889238044) (lf 136350985551978) (lf 158331889238044) (lf 158331889238044)) (node (lf 99740291233317385855918090) (lf 1103472078591655956) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500738633) (lf 6272586616372495335436) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211601) (lf 8191210142822503530532) (lf 3211601) (lf 3211601)))) (node (node (node (lf 221195) (lf 3473791) (lf 1044957171689521246) (lf 221195)) (node (lf 95119232770189) (lf 1026920777712959542) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 138001058709546) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 738671708655091732) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 1117015860944044043) (lf 46732801187861) (lf 46732801187861)) (node (lf 105016045559963) (lf 15301689444) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305051) (lf 7231790284410349322248) (lf 15101305051) (lf 15101305051)) (node (lf 7449862207) (lf 855766398478565398) (lf 7449862207) (lf 7449862207))) (node (node (lf 18143888236557) (lf 1026920782142144566) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853765) (lf 1117019159479009382) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139018789) (lf 7674701293364533772296) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293473) (lf 828753601639006240) (lf 3293473) (lf 3293473))) (node (node (lf 2886000675) (lf 14630469684) (lf 2886000675) (lf 2886000675)) (node (lf 59928551710733) (lf 1130493676490096662) (lf 59928551710733) (lf 59928551710733)) (node (lf 61030211084387) (lf 8781370831999322030092) (lf 61030211084387) (lf 61030211084387)) (node (lf 3440987) (lf 936849888703545382) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 8781587019075087368230) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 1008922871206674484) (lf 125905692565637) (lf 125905692565637)) (node (lf 8117504253868195217548) (lf 1130507970409906202) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 882782498684698636) (lf 15906676941) (lf 15906676941))) (node (node (lf 7526974222789667537028) (lf 425991) (lf 8560199085085080240196) (lf 7526974222789667537028)) (node (lf 3959857203) (lf 918836585679126586) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 138001460691006) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974951) (lf 7674728321559367811092) (lf 974951) (lf 974951))) (node (node (lf 1237139) (lf 8043618171436002656284) (lf 1237139) (lf 1237139)) (node (lf 105015911309471) (lf 9150593976835685220424) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321423) (lf 7231817306008113594376) (lf 15101321423) (lf 15101321423)) (node (lf 3482023) (lf 7010483408616565243930) (lf 3482023) (lf 3482023))) (node (node (lf 8117288054694580748428) (lf 1008916279237279816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 48933703852101) (lf 1103492968507588616) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616103) (lf 1044909887320686600) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408183) (lf 8560172043696106668064) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 8560199070791429079082) (lf 4630585349)) (node (lf 126456052433063) (lf 7527109351664846848054) (lf 126456052433063) (lf 126456052433063)) (node (lf 1695947) (lf 87968782680096) (lf 1695947) (lf 1695947)) (node (lf 131407076245678) (lf 6272568606372032331796) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 14227767303) (lf 8781695125257353756746) (lf 1695919)) (node (lf 11437512784544503578662) (lf 123158724870216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135254830104726) (lf 1103509466014089296) (lf 135254830104726) (lf 135254830104726)) (node (lf 141303956299961) (lf 8781695095570539806740) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 87970997764232) (lf 9150485866255372320796) (lf 87970997764232) (lf 87970997764232)) (node (lf 1663171) (lf 1035940071595622476) (lf 1663171) (lf 1663171)) (node (lf 141302345490641) (lf 7453223270889304653832) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211535) (lf 855785094605422618) (lf 3211535) (lf 3211535))) (node (node (lf 10805829787) (lf 1008926174841929818) (lf 10805829787) (lf 10805829787)) (node (lf 14027399305) (lf 1130491476795719692) (lf 14027399305) (lf 14027399305)) (node (lf 66527500755045) (lf 8559955859918876213260) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260741) (lf 8560036937906308562980) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 1071964475802632260) (lf 13221798021)) (node (lf 1342130965958639626) (lf 9150485880549023481910) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123709085573325) (lf 1130534359360454692) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 6051252713483388846100) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 1026932874555457612) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 14227947604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224209946) (lf 7231754255613330292744) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 2105581) (lf 7674593214670058078230) (lf 2105581) (lf 2105581))) (node (node (lf 102815008792731) (lf 112161729380404) (lf 102815008792731) (lf 102815008792731)) (node (lf 97926681115943859833552900) (lf 1026940568922259546) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6913024035) (lf 7453250292487068925960) (lf 6913024035) (lf 6913024035)) (node (lf 3162395) (lf 936833390794637338) (lf 3162395) (lf 3162395))) (node (node (lf 158336117121054) (lf 918834384642424884) (lf 158336117121054) (lf 158336117121054)) (node (lf 120410282221763) (lf 1103489670777962516) (lf 120410282221763) (lf 120410282221763)) (node (lf 860233) (lf 7453178237092054122508) (lf 860233) (lf 860233)) (node (lf 3391829) (lf 8191291207615796346916) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1269899) (lf 94568470110236) (lf 882809986475393086) (lf 1269899)) (node (lf 130303739076749) (lf 109963645616186) (lf 130303739076749) (lf 130303739076749)) (node (lf 1745107) (lf 1130525563669954602) (lf 1745107) (lf 1745107)) (node (lf 1859795) (lf 7453232284685629177876) (lf 1859795) (lf 1859795))) (node (node (lf 10182981059645083369476) (lf 136348770959466) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015911211163) (lf 16643981418) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 8559955857719852957704) (lf 15101305045) (lf 15101305045)) (node (lf 210014103650366) (lf 8191237156723686408214) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1279039888305635348) (lf 1008908582655885370) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840311429) (lf 138003608412254) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678058756990325784612) (lf 7453367386077380771848) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309863) (lf 8560036935707285307424) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 868404) (lf 11208532131) (lf 11208532131)) (node (lf 59928551661581) (lf 1130507970141470742) (lf 59928551661581) (lf 59928551661581)) (node (lf 59930565173291) (lf 7453232280287582666764) (lf 59930565173291) (lf 59930565173291)) (node (lf 3162463) (lf 1071957877524906022) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 8560289140584953397286) (lf 1597573)) (node (lf 125355399856260) (lf 1117009263874179124) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854109071898083468) (lf 137999044771866) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 7674755338759085572108) (lf 1957999) (lf 1957999))) (node (node (lf 253963) (lf 123154631229492) (lf 8781587035567761784900) (lf 253963)) (node (lf 12282388627) (lf 8265123232001670463546) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 1130534361105285182) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2040055) (lf 7674755343157132083220) (lf 2040055) (lf 2040055))) (node (node (lf 12282224791) (lf 109961632350236) (lf 12282224791) (lf 12282224791)) (node (lf 105015844126878) (lf 9150620998433449492552) (lf 105015844126878) (lf 105015844126878)) (node (lf 1008928926708908190) (lf 8559982879317617229832) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178761) (lf 720660608680460314) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615890572) (lf 981896880496263244) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933166948361) (lf 1130517864806744072) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 5682263784414951669772) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 936836689329520672) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3424627) (lf 8560226092389193351210) (lf 2483200005)) (node (lf 7046750245) (lf 9150422830154240180278) (lf 7046750245) (lf 7046750245)) (node (lf 1958095) (lf 1130494776941264932) (lf 1958095) (lf 1958095)) (node (lf 909421) (lf 675621313871790100) (lf 909421) (lf 909421))) (node (node (lf 14026940557) (lf 14630871130) (lf 8560289163674697580624) (lf 14026940557)) (node (lf 101717107957927) (lf 136352864600136) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 134706147213400) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445854497302812360888) (lf 8781343815899115896854) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101165808386184) (lf 9150503880653881835548) (lf 101165808386184) (lf 101165808386184)) (node (lf 15235375299) (lf 8412697198885266473044) (lf 15235375299) (lf 15235375299)) (node (lf 141302345375905) (lf 8560027915313891016712) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326223) (lf 1044936278955327514) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 1026943871886327904) (lf 10671579287) (lf 10671579287)) (node (lf 128106595131529) (lf 134702523580428) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274569) (lf 6124994649384040972300) (lf 7047274569) (lf 7047274569)) (node (lf 3162443) (lf 882806693040783396) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 3441021) (lf 1044946176573243466) (lf 319495)) (node (lf 102816082665643) (lf 8265096208204882935862) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085556881) (lf 138001058676774) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023669) (lf 7231844334202947633172) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 1117009265149542484) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 8559919828922833928200) (lf 122610245066907) (lf 122610245066907)) (node (lf 2007261) (lf 765694405930991638) (lf 2007261) (lf 2007261))) (node (node (lf 120409073868947) (lf 125355869110324) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907571876035) (lf 8486529217773582450784) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 855785093397463048) (lf 15504023779) (lf 15504023779)) (node (lf 3293467) (lf 1071941381092212762) (lf 3293467) (lf 3293467))) (node (node (lf 15100813471) (lf 1026920777309929524) (lf 15100813471) (lf 15100813471)) (node (lf 981896882577490058) (lf 137998642118676) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136904835915977) (lf 6051252709085342334988) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539285) (lf 1044925280483475492) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1206980094170578948) (lf 10470121500) (lf 909831584239665214) (lf 1206980094170578948)) (node (lf 1062952877763674252) (lf 123157785346106) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1794259) (lf 134703329247300) (lf 1794259) (lf 1794259)) (node (lf 2007157) (lf 7453250299084138692628) (lf 2007157) (lf 2007157))) (node (node (lf 10537312389) (lf 981879287236476956) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150619963546) (lf 918844282260521032) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832803997) (lf 6051207670890045292552) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 909809594007109654) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397525) (lf 13423181896) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412634141899923931268) (lf 1130485978969063432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474425509) (lf 8560172030501967134728) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162411) (lf 855785095008075808) (lf 3162411) (lf 3162411))) (node (node (lf 11476983971) (lf 981894675969933364) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 137998776336406) (lf 114912724082885) (lf 114912724082885)) (node (lf 58830516477995) (lf 7453250294686092181516) (lf 58830516477995) (lf 58830516477995)) (node (lf 3318163) (lf 7453367402570055188518) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p38801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9045d48c8f026604c461e816d17cd464e14581f7232608c2380c70117520c74120919318d9470e0d5810aa37f0a2c16a513183024792380c701187a04cc64747018d8e470c8fc80b7051631b402f831d0562323c1618c07198244c4085874b0e021d9c0e885210a4a46fa8fdd1f107bd47e6364831ea3ef215c3ac51f18da61b3c364827f050601e414391f0a3eb1b248d2c0a7234947ce14191f183f209aa8f7c75923db215c39b47c5829e1d643ae87050e1a1cdc3e280a300160f2a8f5c7010ece07428f4c1cf23cf028c8dd8766a3cb1b2436391e380ee05928f0c6c923bf06ec18f51dd819e476e051873923b31c243a7810ca3af090463651d5809e01d436986d10176086404a8027026206648e8c1c1233546d63a8882d0ee9271e3a588550e3d22463b4888f90ae1d0a1efc88f0d920f7c18f488fa3a2223a1efc3df051631b411d821b18ad223e3638891111e271c05381c9038a07040dd8cc3180e309406791b50e39474e434883aa3931b2403c91c8a34710041ee51318192033c8d1477780f644c2388c7110eed474636381c90382330c61284cf0e39473e0998ba8a39b21ac8e5c85d104946f636486c7237947261438266938f271c61281ab180e471c647421b8436007411151c78d924716161831a938f470c61e81a1013e0f7c4e386c90d8e01dc0b2816902fe05ac0c0801b004e03245f38bc7007201fc39687090e8a087462b821301e5470e0d086c90d8e068c0d28c25180e470603b91bca37f147c66151bd81b205a28ddc8550e6946d66128c3d236a465403784cf029e1d648dcc705236f1cdc05151b582d605b40b78be7178e465e0268094a32b1b1c214871d967232c21efc71d235a0c348da828b18da090c1208cc91752465c034919507bd46d638e86c9064646ce0e481c5235d46c68d48c56a35f19cc88651ad8d9246ae05380a9064546a60fb8230a34f0a2c41ac1f704651c5e38b8834a34b02a418f51978d9e19c43308049009616428c7d0d90d591c7636786cd0ce219a4330830d1982465c1ef871d0b1a162c35e8cc900ae266c1d183a9197644045d4471da32e463c38e89ce96f3007c015821890cf012c880471d8d8e465c4de85b3061a0f7c33986690c162de4325882f0e3a208c43386f70de614143288601096e133c0e2811d2347466c6124b799336330436786c708860e5c1d2844d08a2329c5d489a9138a2ce4025912b139b02ec03443df96f20f7c2f085dd139e273430591a18d2e467e379919d90ce1c7442cc8590d950f7e36786cd0d8e19c433486610b161af41b4835f139e26f444a89a907be0f1c658519b8d921b1c8ccc07702d1465e8c986cf0ce219a4330830d232a162c66485b1220a192465d519596f216cc86dc69121b5464621e8540938f0c3418e919113961a4437988670e3a211c4e391938582323a4e3c69116f219c433486af0b6616c42de89c6a3230c748c7c6cd0cd2198416d86c0863b1b2418dc31d01660c6a8c6c0b5063d456e25f84510ba6456a3cdc68d06ce13f424f471b8e361e6a8b6d16d0f39462e34686c0a3130804101867c8e331c64428518782360b528c2c089083d170e34985c30d59460e0a38176a303211c38e886722ff1a4437a517d909245ee42e878aa2f3188c4e45177a26e00b2389c7ed0e2621ac8bac6990de91e564348794a2e714ac3eb885d100945c6346847709fe0404250516f90ce45b64348788a2730aac3c6c6cb22721e32358c6810d6120fe41f865c8fb321343ec47eb8fd621a43b0516b8fe620343d1516990d21faa38ac7150f320ae28b3c6c905fa0bfc1508264a2cb1d8c8b1c84d0f1945861428264a2bf13f430b837308294576378864b10ce21a4417515b8d5a14ac236c84b109a201a231c463015611b28acc68b0b161b8c24f5157803600a41be515583f607e48a7515385fa453c03c81f9050e09928a8c337221d2ce603d8437066e0f82598cb310b6a172459c4b31966a16f459846c58df61b12180c6c9060a0c028a7c6c90601453605380ab0a3d452e34f86c2a2931a8c1c95147905a1d428a2c43722870e4c2d1c59d0b4619f28a0c0b1005944fe308913d8d0615ec89dc6cb102a44e6426885ea26f07ec0fe867ca26b1a8c21b8392a26701ec5d1913188720f82897c69f0d7944b622080b8a25713e420d51298cd619dc25b51278d3a1b0a892c5090a5d1fde42a87f6a24713e420f5121931e0c14543511f878201a288ec61b0dd1446e34486c4a23314e488bc43308d5445605981e8a22717b42f3869d0d821b3433e5111877e01a2887c07b086e0f62886c669096d14fe36686d10a9514f629f853d0dd114ce29b85330dd1442e219846b014e147a884cb99099e2e8a883c4b70d46441287cc07b066243e2882c431075e440e1978392a1ef10c487b5101818643fe1de8068a1fb06f429c84330a3d43ee21883b7072543e61ff842f07b143de1db846aa1eb186c339866521e7140418486e8a1e3140437450ef878e183c876c4d321d71b2c3f590e990d22162873c60f078e1812872c6810d5e15d4424881390ba204a871c4f90dd143861e384d8a1bf035c06f8198a1bb116423080b8a1b71abc37990d9908e435e4348866a1ab037c0b150d38d021a54358447d88f611f401650d183fe0a1411c50cf8c260fe2356c6810d5943362268451165d) (ReplayFast.packedGroup 6 0x1fb2930d26124ca1e5a930c2990d320ae4084926122ea21ac932c85d0f3e3232931c3b508cd498633486730a0a12da92fc10b24321e0a425c84d1095497639e80a2a4b7305c47f8bf68faf21743eb52538d0e0a5c155523f852e0ba291ac6c9244b4754542520f981e305c33a86690d922fa416c82b5147a47561878a4ea39316c48e3c43f0c6946f614b82a8a367324c2158c9ea2f301dc364826904ce009c059919a91ff06fc47f510980ee1b1c36480d3030a059a646c299061e0ba261fc0bd22f1304614784350c691d0e3a188570e412fe660885fd183508765fc835b07be087462f823b0482090c6228b91191a47d490191fe97f31b241478bf9063d30a68848b80980b110431a4bf9851e087405a81c50c7216b490e4bef848e30fa5e8c0bb24492f36147863492f7034c8e8421d843a25ec3844bb783ee08625d9cbb7179a2eb40b68bb2979b05cc0b78bca976f2f346058171176d1436343850c96e71b2416d831a843b08744bdc28f0d9246cc18f4705816a18d2316c4210c690876316821c844730cc0d28bfa843b087411181a10d8e1b244dd897b04760524382813302561c02382c6c912f60c348cd8027003608645b989610a1b0a5c91f421d8446027c0d0805f23921b1c364862d137625ec1208243249205242868b8d174e2e040f7919b04ae009c00d80290192034c3c1821d22662df4422858717321c1c5ca83270082005a380d23517d2068c5f5462d8c460f7a111c3df00be47248e391bd0482088c099812f16fe2e343168b7c844709041ef91c904462e349298704844708ec8de83df238e017c8e48131044631045f78bd10c5b01c40f780cb0e0218b2111d1c9044601c403691d51779088e8de83df238e017c8e4822317e6483c0858751105a1cec051842b24a1088e02486610da219cc09884a11852090c8de83df238e017c36986c70d9207bc8ea82230432067c011802702ce18b44168751248e30145ff8bc90b0e2fe42488baf02e623f2923c10b019e032c5e5462d80be1cec3ba80a30c5a08a2614c23b048246f48e3805f23921b4c36886c70d922fac6168b83248e30a40388131179a032c085874b23aa086442a8bb7033e008c01387290072059c03f817118151dfe42a877ea4b310ac213923b178232a492bc3b724ab01144e6525388564712382c05f07be01c405187370e0a1e040f782570bfa4712928c6c7249f2ce46394773908a1dca926c0cf2481492e0858bf2a49308ec1208b86986b191461a5247809208ec61452118ed61c8e4228722a38b1b1c59c8b988e131b248e2835b24220f7c3638bf10e1206940d98c2b18d243f491ec64518cd4846364806b00de01c46078c5903824842384c35b17e201741ef924301461ce4384874f247a491602e810ca4871b1c2158b3918c9490602e9214a47b0324067923ca47f0aa48b682e88f3b21a43ce523da3a2303a91dc6c7167148e63128af2a46f04cc5c65235834a06ac605523390ae1caa874c65d0d9643a441d5231a33a1bd2917c681233a45fa916d0d7102148ae2588cb4a45312c45e151d38cba474c408522790ae1e02912c075008a0252911c6d30da20114023819ca34710bc8d152218e72028a90fc64518e9468e03a86c72345487636486750cd20b5418d5211a3360a1c904c02704d546f6364919291ff01dc8de435b86b647c48e483df11fe4824637520f8192033c8e88c10a4130f7c1ad88ff05161b24038831b063e0ac416581a10392070490752059672306a901c049223d47fe3228c84a3c301ec21780b891ff47c48e4828b0d921b1c16091e1064608c405680b5034207240e0802b03d60f848ff805d232e23fc9048c1b242232b247fc6d30da2066c3638bbd182230b46398c7702de133c47f51ff838a02b48e4920317e50d6e145835b03ee481414583df0d9247e40d081c9038a070418d82b123fd486e90b80a2a43321143a751ff80ea47fc8cb920f97ea305402e80cf0216483c90bc74f108a1ce290ac0a30e72044e384874f0225484e3228b9ea40f19145fe52018c8a30728cbc06f00e230421adc35b23f145e603a818b232d1f1642a874a86b71f1436986cf051601d48ff827b07be1b443388661014e06840e481c5038206ec9008071242608c41609207008a01a404c8095033203e4016835b0b2245e4109862312c1484e5f78c0d18a6484621691dca377028c8dd871ea41f2fd4644805d085a028a905c28b240b0b041185201851608c41608c6e8f8b1b4c367828b00ea47fc13d83df0da21b1c00e8027005647448fc80a7016a06840e481bb013202541f0819907c605ac3e281c524011f1601391d103d601c4902805d24161f12906c82d0eb9482e1239209190204c45cc520980e210ac2fe91b984ae46e43c047c5981a314c3e28c4aa3f30a2c8fc5207848e2e42902c6d30d9e0a2c8ff827b0d92480c19182c105962fd2901c02723a200ac36380b5039207141f08be917f630042fe84cf137548065f98c1118ee31cc03787c5819e10b426787c4a3ff1b240ff826a87bf0f7c8fd8c8ea3fb0ebc1bf51fb8d920b0418d43df87be315c8fd91f518da08f411f8ba919921c3602283b900d11c06386875102150f7e8fd83df04de31ec0388701034207240e281c11986301c612919523bb01748ee519385620c6a380c70102d64794612919318da)) (q (ReplayFast.packedGroup 6 0x10ac5fd51b1908a1d3c8cb51afa4a210ac63d471d8d8e1c728cbc05b0219465609a8bf997f230921e8c5fd07a131061588230916347ec64447a78e461f42089c0b5016618d408988b1235e4a148cb81a100b60d6c3d391af250a044c45886c9232a31048d88c0b185a0b9454285fd253131062158c40a36306f408991af250a465445891970342016c051873b105a1ea437792b318ee0b9418982b1253e091c6295195916246bc94291970342016c61e928d037a330c8ca80a30e7620b43d48313048e46c294cc6c70dde4a3c0de9298a51f1b1c9564c418d8e4adc2168c40a49b49345f94c41837a4ab23d3d2b5182e327c6388c99250e028c39b88570f021f0495085fd099e0f44313c01504ad044e8d780b5016618d41ad86d3250a22c436786c9253a189c6128c7b255209ec0fb91af250a22c49468c25034202cc02d8231191e0ac41638313180e1e9c06781128c4f46bc05a80b3015a1b1c12386270462310491a802b03ee17f49474627916246bc94291970342016c31380a30e7620b43d4873510aa1d9c36382b10626188c3808ae1028e073a94ec8b1235e4a148cb81a100b6305c64f86270146091c39c8c47253a211494f8bf70e9e0ac493b52bd8e6a028a954c2e512e54a766238c7d058e4a7a8d7c0b5016618d48d752058d8e10a490252878d8e10a494e51afa35e071494380b3015a1b249548c6d193e330c95e8c7b04d607e411e8c56a57b22c4612806f0342016c8ca92bb81461cdc42b878105ca07bc12a52a9a35e071494388b10d8e4aa46348c9918424aec63b82e5257a10ac95652bda57631dc0f788b1184201bc0d0805b0d8e028c39b88570f02096c2fe92aca57702cc05686c904d607e411e8c52a55346bc0e2824125514ae62fe8256a35f46bc943d287038e09045f852b78d8e10ac94c52b5837a0724617483d90ba20f432e52b3984206f460552af8d8e1b24523830f14f94aa63778c60a50f4a1c1208109016a02cc90e86350e114a8e067810ca52f0b941895287821219d433482d90482318491a924f0c4631b2927c0b523b302cc31a4bef84de2fba63cc16b23b12f4e20584649163068405a80b3015a1b1c36481b7048222c463c924f18564aa462c826b004e00ac0b383e102d6319403992a7039e30643b69287105a2f4c397910900fe2eea927c0b501664a1494b924f25464aba927c6c700e201cc92752b18e76028a957c1a100b6028c63c88b10342016c39c88450e9e044294bd28518f222c40db81c30342016c61c8c7700e24abc05187350e72215442287670e9e4a5a957c1c30d8e4aac956cb3919594aae05a80b30856330c2d6863898f3090405980ad0d9231e49548c5904d607e45f752a98482050409a80b5016648ec63285fd0c6a31b2953c03100662eec8848bd2a54b016c01b83a100c54a8e2168635232932be03980a298f30ac40598c79195e46a43638b3918953106942929f188132be63c8caea5431b1c94ecb39192532be15880b5016602b43638231046e00ac1f0824b0b4a32ba63cd2850562050409a80b3253a17f494f8c41049608dc2d28c78a53f02cc8d4529d85624a728d8c2b1016646c294ec0b3046208dc0fb85ad18ae16941258cc8a53710b48ca5299967230ca94bc1a1015a016c36386c90216073c0649296916323fc0e08bf7016622c294bc16b02cd4a5621480a2a52748643ad51ed802e028c8f68702a5231ffc3c3528da51a3092947c3e118954a361728c7a8f6b21143da528b83f209fa944c1f9043147be17280a323de0532943c0cd0196303c47f8bf0a50b01e44bd528382d6073a940c1f7241549fe0298bb6a4fb016c03f806324f71c8c3965277819e042a60fc2e504a91e2e0388254826b05943808247131a307c3c581348ef71dec427478b8d020934936884910ba1e2c93b4c919922028a93bc6c9150a46f44fb4c1f91fe01dc36986750cd21b3c0db913123e2307a936c68124d9483e8cd80d3033d307e16c897b04fd04d60b2870100c204d416d8af692f71b2493b413591fe19d4334813512f60b4a3cfc85d0f3d306602d81a5039e042c5f4d2190ed52f2e41687848e03483c5e58701025e3052380c165241e2f2c158811b17d21c0402e81110e96215438f927b1702091c1268241181a308c607805303ee307c10f927d0b0e00dc60c527b8262305293cc7d30f5a1cca923c7870ffe1cc2907c1650562038c60a9279025204cc5f48b81183e0174019927b182e483c0d892470e96215438f927d849a308c03183a5073e307460c85a5220949ee1609274a4f31b4c36880e3033224b436880e30cc219cc25089f701de2b5a93bc1ff050a09aa93ac241181d49ce21e851ea4e323fc8d748b191fe22c2937c6af24c31b2c424885d10b547660e791d90ed51dee41b877aa3cf04a425b510d803601140cf8166a1ff479c0ea4c91905a1cea0b2d23502c92a3e36886610ce61282458c0b5038630043778635180d1c6638c87dc82cb498418e925b182e1b1c36488b1021249bc5ea910d02d2006c0b286d30da219843668673192e128454e849119222a3c55381e3033e04dc2a580bb21fd2a3e33086690d9a1b2425d84b9155e2a3c1d886bca21b0424339910ca4df19cc069919b221b070c8865261a4c2293a936c6910d5d49ae12b9269a3b21e0a933c54b0a3d499643587ed90ba) (q (ReplayFast.packedGroup 6 0x1c740d992df19311c7602d80a300b61ce4422874f1882042a04fc6c71672027a384c05b0e7221143a78645021a2ff204fc3d1026a027c3849285232a23fc904809f0e124a148ca86c70d9201dc089816901a6032447f805b00c21dd45fd8c7300e21c74051842125ca4a6c6548bc919591dd604f8709250a465436386c900ee044c0b480d3019223fc02d806100e61dd405184290856108c6618cbb179343f409b477587a204d49428cc08e3b46c439c4709813e0f443638be711fe1c740d881a70e12301c5f590fd240d1c76961809f17ce01dc47f86c70d92044c0b4802701922f243ba825117de10ac38e4befa2f201cc08991e502d6016c051873510aa1ca412092a700fe2fbc5dd47758d8e1b2403b811302d2034c064802923ca05ac47f8bf30ee9330639c88450e9e465c5fbd1d7180d2f2636480b704d62fda04fc43f25b20f4408986c70d922f9c03b88ff23ca05a40b580d31982027c0d881b5034e1c245e48beb006644c487e8bff175e48ac1d2927c998310fc5f3807711fe044c36386c902d218d414480c900b6090462c8bf118ca01c40868751105a1cec05186750cd20b641e8813507924aba653c4cd21d12f9e1e892748eeb016c6038be718f631b40d882b5006607bc90b8cc10e961d4442a882d0e821dd407a8229092216541228ca707260ec46644bf38d8e1b2403b811302d2032447f83d1026a016c039842b0bfa31645f982b5242946561e89194a43b01c49204bf788420f4409a805b17ee01c40518739108a1d3c90b85fd18ca46bc5fd521780b6301c8d78c6c97ef108405b80b100b62fdc62c8bf300e60ad40519217249548260d88c0717f6475e2fe8bf2a35f0ad4085497b87a2044c36386c9182e31c403b897a97ef0f4408986c70d92306c639897ba41205a2384c1b1036a300447f8c208c4f04a416c43d187a2189c38483df06b64b82384c62707a210845e646278e121b1c36486270f820f444bd86c7167246ca4bdc3d112f618b6146862c92f74b4431387090d8e1b243e0c2e514f9189e1e887090d8e19d4334862725361c7421591af00f225ec9478b3909620b649578c928e3b31ec03c897b23ad189e1e8862724a210a496b8c768c4f108495a43d187a24bd41ad92d287a31c74384806f00b61b1c90e80a30e6e215c3ac87810f824bcc5fb924d193e2ce464985fd0c4e0f42926d21d25192fde5fb928518de2fdc942871d18e2487438492af250a01bc15882c724994a36037928c97ef4b4438e921d00de016c5fb80a30e7221143a7824118da4b6c3778c68a43b06b40d192ef24394a3617292e891630f8c233471d8e121b1c33a86690d924a342108427084622c438e92e5179a2ce42588c9318ca4b5c16c8bfb14770b9415a8a3aa5a70904969528d8c8a4bd4978928500de016c97381ad01461cdc42b87810eb2050494652f18c8a4bd48eb528d98f64a3497852f5a5e610fc5e652f397ee4b2e21f92d897ef4b2c0d681ab243a12c45fb52cba5a201bc02d80a30e6e215c3c0875925960b9497852cb887e4b2a978c70900de4ba60a9801104a9487e90f8c7aa55b2fa40eb521d835a06bc64c4c1990ae1f021eec07b07b922c6363842508464ab2384c8b10e1230641458c0506b5306638492e918321b1c59c92d923664bd2384c8b125e6187c97884b1243a090438452f3a5d230649798c9ea5eb22c460c806f00b612c45fb80cf0356476a979cbcd25e3306496852ef8d8e325487e8c2ea5db1b1c975c07b07c14ba608980b70d923064458843325d20c7c64a52e99162110460c92e78c8a327a972c42725b21c7260cc6c71672306294fc39b08a530660d688b10226016c363929f0842147c2908c1909622fec067810d0e9621543b392c325b232c42138ca921fa075c6194c1998324a7c17292a387924a8a96ec76703ad4a8e3648a84a53f30640d688b100de016c05187370e72215c42287810e9e4b7494f84b125462fea96ec06f035a016c0518739108a1d3c458843d25ca4b6496e52e580b64a8c971522ba4562ff2971c4b1180d4a860d6806f25414a7e172806f253d4b7e22092d8904b209442e886b0de130663638b3911624b5c60c92df235e01e44bd92e18482490a96fc1ad116201bc02d80a30e7221143a792dd250a12c49518bf2a5bb22c40d6806f00b6028c39c88450e9e090496dc05b09624a8c5f84c1991624b5c18686c70cea19a43648c7b196201e44bd8c6d25b6108c1e484b119760b6460390fd019e0ad461e8a3d028e306296dcc7b00f225ec63681ad00de12c49508c06a5af110496b92d9851a18d296bc44125974ad496352c9888206b403784b1256a31645f992a1819e471e15a9240916348ec9658cad238e326412088b118d1471e8e392cb198610ac037805b035a028c39b88570f024b2494292a118ed4b5612d801102994b2696592c8a5a71c2462f52cb8d8e2ce496552d18482318264fc3df193d4b3e051873510aa1ca404152cd8062020a965c4cf25964b34649828b25854b3626791c725894b2e8e384cf1962044c36486ef063e324a962c6ef1961471e96291c7051a4b261208c68a58f090462c52c5a38e0a3426786c716724b0e1208c64a58309fc95452bf886a4ad61448634a56731dc5de8c75099e468c639473f8e7e028a950c2e5253f17f412c529d9802133c5fd5299980e) (ReplayFast.packedGroup 6 0xb4604f8b93047601a40248c4684ab11048ec86d10d8e1b3493341359932133c09a92bf013e2e4c06186d30d8e1b3c4c2827b0486480c64e4135985e068c037805f193210a4051873b105a1ff42678135192907560ea86c704aa0b4487e86ed23fe075412a86c705a243f43824627a1fa189a1e8c6c907a11bb63768c8e8e0b1c1437644d189a243a2382c1330c4f027c90942d184aa0b4404f870485a3095404f82d1153e2e8a168c6750cd2133c1688627255d1c7604f871c8ddb027c8e7425583aa19d433482550dda32c49628cad038e0b6459846ed84aa02cc05681d50d921d1c0e387a904ce1bb413786750cd20b644bd8b318c4648d24bdc97b18d91ea633a866905b24abc0d6806f246a0f245fb805d01461cec41687a9166217f49508c58966306b46368c7b056a4a5a3e0c6c70d9229f454284cf0bfa330a12ac1d5035a01bc04f86c704aa2e646328cb11866017c3e092c5195a2cc403e8bbb0a3e2ddc3b6882d0e7649640514b31986601bc36986d10d8e2f040cd86ed02de02dc496851f0c56148487f47c199621b2463982e50c462a1212ac6cd03aa027c36886c704aa1d1c3e08b31170630f402280bb17e610cc61a4b31835a01bc3638b3118da490c5e1851f16ee1db4416873b014601742588bf0978731b4219923c966306b403786c700be2cc421580a30e6a21543b38bbb16ee147a5ddc0790d9202dc219826704de191411d8c4e9663017c0d686c71662147c5bb876b108a1d3c9718baf819e46ba5bbc52103ad2cc603c86c9016e099c137897b8476315a3e0c5050da61b44363819b0dda02dc28f85210f8230ac61e92b7254212c45f547c1835a01bc4bd8bbb02de21ec3e0497b835a01bc02f87c102de2f1c21592a124522eba3e0c6c712f51d1e0ea87c10e8e02ec02288a917911f0636986d103361d1c3e08c3d0dde30e23e0c6c70d921f045988b7717860b8e0b7892512260b8c49647c18d8e330c3e08bc697931b343688547179230d461e4bc997922cc43228cb497931b1c65d8bc919851bb603c86d30d9e1b248f9826684ab075414882550c5a1bb403a80bb147710f405c46ed8da61b4436786c904fe066c95486d30d9e09fc6168bbd02de23ea316c09f0d922ea45c683d18bfa0b94542425583aa095439e86ed147618b463441d5813e301c0ea83d10e0b2fe45cc41d583aa0a2438243d18d9e1b4c0ea807905121b24133826b03f20a0c60380bd017211045fe813307a20b425fec6c9051201e413581f917f9301e0ea86c9051201e413581f9180e319411d8c4a980f075414487050d9e1b4c03c82890d92099c13581f90506301c22080b901762ff2603c6cd0da21b1c5fe80bb017210d42a38c0718ce30ac5e48c68980f19d43348c0705b24abc267823b18a5301e11d812b18892ff604f92491715075692781d48ddb1bb46348b31899e2cc212acc590dda2f9a0eac09f03aa2e6412a8bf98266320212acc7305ca027c5cc86d10d8e1b3412a80bb008a1c242208bf38a3e152c454c3b700d11c2636386c914fa1b443668cad0a12151453f425598e61b4c36786c92581075612a81d511521c245fc86c721fa133c54fc13319111c2636390fd013e1c24614812905a122a636390fd18ee133c168809f246d075612a8435035a01bc36386c903aa316461582e511522a1453e83c9099e028c63487350a3e215429092dc83ab095402f86ed03aa0b945f992a303de0b9402f81ad153d075636384350a3e14843648c2d17e6075454283c925912fce33a8669255e046c16c41d5835a01bc33a8669028e07543b6882d0e76028c1e491d509620b624bdc1d5125a24943b683c919211bb602f81ad00de1b2439e897b17e60b9459884cf150a0f24051873b105a1ea494b86ed02563222598c6750cd22cc25f9c07d088619d433492b316634abc168812b05b125ee36986d10d9e1b2413f819b25521b1c5de8c2d18ee1f060b784cf12491cf604f86c70d922e3461487c084ab2cc412a873d0266317a39ec25518b20b9436886c70d9a1b2453e84cf12f631a212acb31035a01bc02f8bf317fa301c17281ef04aa04cc3c387ff0e7a2fbc6424c0798ea108c9644bfd80be06b460382e503de2ff465a8423153f01bc54f4c0798ee2ff62678bf982660b4633a866905a24aba5f9c6d10d8e1b344bd8a3b80be06b40378be705ca07bc51d8bef252a32d25f7c42301452f9e36686d10a8e1b1c6168c7718ea2f26267852715b52cc60d6806f013e2e2c5cf8b8d00be108c95d4a9f814628ee39b88570f0209524bdc44124cd1dd665d8bc719920fa4598462d899e1bbc3164747813e2ea438ec6ef17451bb6267929d056a31a2375c04500d10b8e17184d10dd617ec2f890e885c31bb41708ca68e1319d433482d9013e1b1c3648b8b16fe2e4c6148a3a8c5b330c36886cd0a8e18b465d470197f21c02316c6c70d920b943778a9f0a4e30f21f0cc8107a3133c64441358a4e143a089c82d0e8d027e91d809f026a044c8fc413587a204d404f83e1050e0a3c1ef92c70bfa4b0a1f0c6c902260c7c04fc3d10226016c36386c9013e305c92d807711fe05a401480c90c5a324c1f080b7084210ec217843912f6327c64c807103661c24051462d87a2027c92d8c170d8e1b2403b811302d20324013813500e60904630928518e217f464f828d0c5a)))) (q (q (ReplayFast.packedGroup 6 0x1d4442a882d0ece1cec3c08f7b0146075c121844900d240dc1e090308f0304cc81147578eae3aec15a81b103de1e043bac8450eea3ce23c0c0710f06095a3bac05f0e9e1cf43aec1311ca11d5e0f7807105ca096c3c18781108a215c3a78769035a1d1c77181331d82073c0b681311c751d1e0d6805f175d19863308f2a8e73017493446619daa033c02e81ad1fce0b9439c42558cc209547f38d491e563b5417281ad019e016c39cd2690e5701c412c425584aa1cac1f04737819e497c12d472b80be06b4037870105ca07bc12d8783108a1d3c12092771a091c061208d568cc33fec313c2411ad90f861208d1887a30b4412d42e18a3e11fc27542d197961d7212ac2b5048234120b4c7ff0f5505961208d62826b21543ab410d821a320409a810d18f904d609a88ff021a09540db81410cea19a4169816505a24a1436386c900ee05a40138231051a1c02168c135028219d433488ff021a0b4c0b282550d8e06dc89886d10d9e19cc1e883e1083643f425b4255826a043412a87752335095647f80d30271088e036803b00fd043609a809f021a04cc5cc8b9300e606dc8f2817f02d644c447f809f0d8e2dfc5bd8b7d00ba06c401c807f0e56215c39b8bef01462e7c21490fd1745043609a8141013e0954086925b1726324c617805d034a04c40398bd50196325c11181c30e8e476a111c1350282496c6178c93013e2e4c31381a500ba1b4c368873923c9043609a88ff013e19a4339810d173204c416888ff17f62f6c065805d1866088c330410d84aa4a1409a82e1026204343bac1c324e11d1e21492aa821b04d4369928505c21d1c0d8805d0c4e01dc36886c70d9247940b4819f019202ec0348775021a1d44416873b195d1dd621080b9051a0edc3e0474780e604d447f87470eea4b2c94c4747a50a23249658bf685c301cc47f809f16fe2e0c02e81b105c22df4065874703862e8c21491da8e8f027c47f8b7f00ba198663c91e485c3027c5c68b710da61b1c36786c92212034c13f919b131a26140e189730bf217fc1708ba284ab04d447f8141013e0954330925b1726324c61781a50c4e04c40398bd501961d1c8f281c319324a1c8ed47478da2325c617809f1726069412a86d30e7305ac0cf80bb00d21cd41db8c948e6b01cc5f7852923d61cd2330c13511fe095433a866905b2027c36886610ce61ce45cc8c65044630cc5fd862702620ad45ed873d0e9612846558855148a1d9c24881d7194214a48808ca88e7304d447f86750cd20b64957814102ca095403983c90eea06c439c80a7120a028a39cc13511fe19d433482d90d9a4abc0a0816507921d1c0988627078e198403483950e720f0435e82dc8e7323fc12a80730eea06c465787350e72215442287cd0e9e24140e1897b02d61ea40658bdd17be2f84291845292f706c447f825500ee1b1c364816701920432482c8ff04aa01dc36386c923ca05a40b580c90f5306c439a873910aa21143b3874f02160ad40e78c2a8eeb23fc5f581a701461cd442a876703ae073c5ff852502d630040e191e48e8f4abc0a08165079201cc47f825500ee027c36386c917162dfc5c182b50362028c39a873910aa21143b3874f0e7a2df4069928302cd1cf6065810a8e3b00a41c143e187c24aba1e8c3d117e91c2604f8b908e0331bc2fe8c8e8c4f011c03b86d30da21b1c364910c87c30f1c52143d1856a317a171c21321c90b460e184b684ab017402f8bf0826b04d4942825525961c0212ac2e318fa0b8c168825485c70b8c12a81350c4e04cc09383d1051a19d433482d3255e30141f0462785c60b9412a81350d8e1b243138a7d013e4b7c6144627813e1b1c5d486270e390f4664783d1190118b60dc80b885c704d412a809f250a2e340998c6e84ab04d4942809f0da61b3c1718b93192631c49658c9f0bfa0954061862d00d2011c0248045244609ec5d989048c5b327c04f8b9307821d1a12ac2e3026a4b2c12a42e3826a4a1436482e318e60b94542870925be188c65842e3826a18b439e877501860b8c17287a9115124760fb821e8dd7045407042e381864a1463d83b70dd630b45ba86d30da21b1c364819b05c62ef23e0c423085632ea3bac1350d9a1b4c31692850e7a487c17287a90f821b4433086c70cea19c433486cf0d9225ec034843d07720ecc2a586bd082a162c28f84b1071a02b40598233046e07dc169827b026202640cc8bb30eea17f448e497b8da21b1c36680a70156499a3e0cbe705ca1f023d4c6d10d8e1b3c3648047008a488c0258bb3083a245c48e83c712291cf696581348c5b4a1439e92df0c591106051873b105a1ff42874135888204d460a809f02662e02220c135181e1ea4220897b24023092220cc0f088225ec60e444188821924317859f18451ea609a8c17181e302c60d8073034e017c610920501461cd442a87670f5225ee04f8b81018608ec1218c0d2406308a3d4cc21181630740eac52703ad04d60ea813518fa0b4604f8133172504d60ea8c9300de30bc0d1813523661ea4630805f01461cdc42b8781193e027c5c9825501860f044bd806918e200641684a9f8d3243a24bdc1ef25711ea664f87478c863272168c0c30da61b3c36483c1240601a400e8045050609a212acc9f0c8a325209acc61013e2e4c09a825501860edc1684705851218e2376c04900d1) (q (ReplayFast.packedGroup 6 0x1c7c12a800304ae1e0c422d2191089095612a8063074a401a12ac04f18ca318c05f8095012e09dc13a840b081a3ffc374839f0d76018c16e871f05621f145c5403b80763fb20cbc07f0006095a01dc197026200266fb816f0076068c0388e7704aa033401c807f0e5a1ca43978745026a1dfc3b680f501e6053c12b81d108e22e1c00487890f7e45a428384d2832f01d405d819697bf401c5edc58708162f56197837e9797033c3e2884497930cbc1c04bc785be0c6a01dc03b03da2f0e03f8ba1a48e095a0cbc1a300e204ac76a805d019e2e847d786ed032e476a5d0c1ed0cc31ce412b4197832e072480584250cc10b161628df7174235240188fed025204bc76a8e77178306ac067817100fe2ebe3968865a4324912162c0a3175e219473b8fed17823ebc02782b118ca318c16182c5057a04cc76a8d49006609345c5900d228e1c94031839520120e7c1d28fff200e2ef42c3840b06fd2f061238fed026635225dec335066619f25ddc04f04ee104c04c4bb3835e1efa5d7c0bd014631946318ba11a92091c1268faf1fda40340978bb3031a063c5d790091cee013c13b809908263ffc253849113652ece02780bd0376025404b81e904ee09d427c8baf8dd22ea635d82dc974f3ffc205900697470a3c1904ba182663fb25cfd19d0de12e66096812f02c92e5642d880b0a552e4e0958edc97230ee43764b8d8f96216a434c471068e124a380c1330e010b5e35382d8859f0b3c33782d690cb04bc7f6486380da4b3a430d135096d217e19b914490bb01c460f485780da49f242ac6892295213636491528e7b069439e4845834a465a421c06d259920fe0298218906f1b1c899406380b6018a2bbc6830aed15e63418578829b01bc0a6408380da020a12bc07104ad053e037814e82a701bc0a9407f80da01fa1e6c0730799054603781508453017c114410f80ba043a088c05d0221042e02e810a879701cc1e543cf80e60f3a040c06d010102160368084905b113c86742ad8d0e0ab2155c68705550abe34382ae89331a1424c44978d0a125a24ac68509290aa634382a884b701c412d46af8d021aba359c6810d65124e34284928af71a0c2bd45738d0615ca2bac6830ae920a6344912e9047213441f481f909a207a3ccc84d0f3120564268814901b21744214707908a1c1a3f2c8450fc91d1642287448f7f215495e46ff90aa1bfa3d7c8550f7d1e963d787a48f271ebc3c9477d8f5e1df2405c80d10151fce40687f28fbb20343ee47cb901a1f2a3b2c80d0ec9208641b8828903720dc41047c9906e1f223dec8370f79205e41b88168e1f21a4387480190d2208a3ffc86910351eb63d688008fd31eb43f447d38f5a1f4a3dcc7ad0f7115763ff855c8ffb20b43fe47e7905a1f9a3b6c82d0ed91c0e42b87028f67215c3d946cb90ca1b2a42dc8630d95210e42d86ca90832184365483b90be1b2a32ec8430cb9203e420865c8e1f20ec32e455d901e157200bc70f002d1c2e38580168e0f1c1c00b47038e06005a37fc6ff002d2e2e067805d23852e1e34391bc97071a7c8c54b8180f24582362c6890d892dfe344912696fb030c87b4b7b818a44621ecc07b07b1027603a809c813301d404c458d8d1616321edc07b07b509ae03c826a84cb01e4132426780f2099a134c07904d10bf636482fc8d7b1a2435e44a18d1a1282273c6c709cd13a636384e889d71b1c27544e58d8e139204bc075012d025603a8094813701d404d458b8d16162a2c9c68b0b25163e345858e8b231a2c2c844a78d1a129a251c68d0945127e346849e894b1a3425246bf8d121afa361c6890d851b0634486c086071b2418142ff8d920bfa17dc6c905f52dde03b90d482c701dc0b1416180ee05820b3c07702cd13b636384ec96eb027c8e24b718186480a598c09f175125ee04f8ba2920b027c5d048ff813e2e7a3e0c09f17311eae04f8b948f53027c5c64787813e2e2a3c0c09f170d1dd604f8b828eb3027c5c04627813e2e9a0cbc42101720a3c80784270cc1028e05181971ff6189c09590448eaf185c374425999e205c466c425580e237dc73b80cd02e20964168814c832f065c12a87378e023f9a1e8c6fd0dd109560cb80a30e6e09541f083d10eae04940b24757848233c212acf2b1ee206b417282551cee04947f643d183de03341e8816d0482349a12ac16d04aa073a39bc19701461cdc09481648e77103c29e4737814604a47f6419781461cdc39d8756832b065c37381948eaf04ac81147518c3609ea39dc1270e751d1e3a3816f02da36ba3a3cde902e2398239dc73b02563ce239dc1ef0e760f44066812b02463a1239dc12b02463e040b68e8487a301c40d682e507a2053239bc12b1fd90956038876d0ed220b442b87850eb24b52051c25501463fec8158eeb1e82033c0d5806f03de017c93540a381461cec39b8f351dba37fc3c08f7b02de06b43a38be9039d1cde03881ef0e6e3aec6e181ad05ca096c3c387ff0e621d7c77181331d8205bc03f800102991cde0f7807103620ad439b82570eea1e0a3a7c0a90c6d1d2e3c188450e9e1d1a39bc2b5036207bc038805f05ca1cda39dcfe71e563b546fb8071035a0b9406782590f0e1ffc3af814d02de05c47b8812d1ced19861db9006814719843ab8f3501463b72224c61b0829028e0d6806f00be011405d87470e96) (ReplayFast.packedGroup 6 0x162c02b833306f934de23b84a09a4f0dcc2c84cc9a2c6494a302c6230c09330e18682fc998320142954cbb8682127a65ac6a7023612da658c36d22b132be2b1802c995b142426b4cab8fba21443584ca98fde329e3ec849499431a443584c9f850e0c7a64ec8490d6132662b185610059325e25d84950926038c1a0819f083e072c2218530992b0574649c47f09cd32463358590991f0c143744c8983ca077405c4c818202128263ec0ef02f531ee410884098f31e743b04c7790b20a5c3ce82ea98eb0a5c1754c73a4c21ac2637cc6f0fdd31c63d08c6f90961ac2636c5510c0d31a623884d898cf01cc21587be98cb01d405e80b898c7006c10c4c598dca1b9c20a4c5789e613aa407c5991036203a5d3c3a5073e2e9c8038fff017e314e0288096989f0f7497583312245312e029821e972703145c9473d80720174625873d0f8a1ca2625c17300fd311e345821e988b0fb401e8862988313ec0cf4c3d808a025a61cc51b08fe139261ac1bf01b20582619c61b083930be26f8b768a9302a431a45438a921b642a14c2d80fe00ec0e84c2b8d8a07a2614c04b22212e9e1d2839f174d309623f84ef0a221392611c0d3036e05fc0b04197a466489c0cb45ab816e119a2d3c5a70b5619f2610c5690cf9307e19d8c1d867219f260dc07123dd305e2188392982b11dc24f4c0f86120a02606c47109a5301e1d88392980b10943df4c018b0e17b25efc06324f60202330c31f06420c1c3304bc387c602025c9c53903d11e1627e86e88ebb0b940d6814c8e030c84330c29b229d11160e480a284fb11dc3cd416583a2020401dd2330ed1002601d8009204503ce5de838081470a3c89640858e8a1cb2004c03b1e7200240f780f304ae4a4439887850eda01c402f803b04fa068c0b78c0103a249740518085007a148421083e3088a413c6b1905901860ef423240f38076381c004803b01e605921f0d0b5085a42c2079c0450176002401d824300d20ee482f40a380622f0a01dc03b0146002438080f307c23cd46eb81ef0eba05cc5ef40f3848219846ab8b930cc237fc6ab80f3007204c473f40f3819e19846ff816f1aae068c02f830d0476090c7dd903716e240c40988e7f206614a40e8876b0ed21d1490c91f701e61cf40a68295170e45b4173474787e60202330c1ef034601bc02f823b04861d1c0178661180e30140b7803904ae1e1491392910eda46dc39881d1010a11140988e9f1d4a302e061911e8cc307bc11d82430e8e00040d1866097d313f42504747980233647118df1180a2dc470f81a30396033c710852917d204c43a381d0980f33646828039024a33c2602c12b1b8530060b78bc28e0300243808f1b02660f82380c00904fa1c047bd4bff8702185c8954bfb8e3e1f145f040099e5600247f34bf18056087a5edc04f17b52ea629481d0972f44dc10f4b8ba48a46d4114483fa48a1cde8a3870a8e1b10c4232403b8e1a1cdc38680a317e207bc01d80bf047609041218d371a323624027827d17f6103412b8d19024a34140278b970f821e0c90c8b8b05622ea413b8095107e06448aa8bfe84ef09dc13a86e8881b02fc0c9840d012d2fee68c8bfb19e12ffe3c1831b24320ac45c54bfd8b2a17aa01dcbf103de1c34051803b017a090468c8d2703462fec67881251a0a033c09286611a092fee0d1816d019a0b4416f82570f060c6c90c82b10586042c6824bf98f3a21625fbc32f06f92fd6015837e80772fc40f7805f0e1a028c1208d191b0609f40d1803a97e714940e88be997d24912386d2570e192fc60048f2a8e1b02ec03a80a30e1a3f9c79a903100be01bc5f8813302623dec73f9033034605b429490fe97e310945f881c920692fc6210842701720a3c81c470d808a02ec3868f4f00d219241dc8f528e1b01c405d80750146002413e805f03de04c4095825703461e0c3c29227243248343b6870d236d2fbe24880f497d7455410c403b80ea01c401d91b897330a3c31b403b884210942138d870076362a39cd2452526053a386c1a30e1a05b406681d1029e141c39c81c9215614a48584739884202e41478739084e14a485a4739a48a3bf2386c4211d3e10942138ea31d4e00ee0e4803a84fb00240f782410e1a1ce46938f8104ae4a44398813104f91ce612081ef17321ce47038e8502e22f7e01c8bc28e73095c948873102662f7a386c24304821ce46938f9d01761c3239cc739017a090c0b2870d20bd1ce6097824103de04cc0948d0519e2033412b81ab0e710b460a682d104b5088689b822097cf10fc881473b812e1cec0f4427d9bd21d1c13e8e6097c306ac067924497bf336412c8cf104fb00e403f427984fa1b9413c4bd38c2220325e5c32f07620e02422c7cd08a50b1602780bd04ea063404a4255a27615e201dc28f0171002605182c51ee200ec6a48fed04aa37dc004816f0062049403f8ed50e5a033c422425580763524126900d048e3fb47d7825517be39dc0928ed52012068c5e5871f0ece074429085290a4a401c80580bf08662f8403180371ffe0eec5e94be1817e0e541cf846508163ffa5efcfaf04aa4024066804f03462f843bf825703d62f9c1ca839f074a2f7c7ff4be7806603340318721111e087c07a858709223ffa5f0c0330e3e1d043b3806301ea12e40e842559fda05ac0b68e77024a3b5406790091796))) (q (ReplayFast.packedGroup 6 0x2e9c67c43cf887a0f8c5e08cf107d20fb46798cef04b714e41d78464802b06ec21e8df91a0a338c6858d0319f600e40b8800b21fa341a005c42b0bfa0fa404087290efe1ebc1e683cf00160054633814904b50bb6337867b02520ac40dd84b7087a3aec6fc812f1da20b1403e8bc302660bb45ed8cd505622e8c39886451dc11cc622182b11a920a2c10087309a9335241208e349a9300c40b88d491db11cc62218ed117460c6416f87311c6d335615882c505da06ec33d866f025212dc66a83209aaf11c48774cd5837604a41458d5719aa2e4a6abc2411dad3356018816b199a1cb4391806304820e545bd8ed6999b00c403f4bdb8cde19ec09484b7025e3b4403e8bc317b6333466a4bdb825206ec7688ba30c8a3afa176c2c5006206ec337867b025212dc75d82b11da22e8c09782ed17b6355c1f4842321ee0a2c6df87210e4e48cc3e9808102d607a42908453074a3d7a6dfc063074a35761208f2e9aaf0bb40dd8ba31da201f45e18b390c8a3d525edc2b1025e19ec3378129096e3aec16282ed037610f4768807d17862f6c66a4d49a4f601fa66ac1bb17260c8414582411e5933360dd843d17b7078c28f4bc79016216a5e1c1bb0a22444418d830703d10bb601881bb087a06ac06792450e9a451c8fb92330e4a2f1c03184cb072a2ce41768031019e06ac92291470e4a018c0368bc3074a2f6c6808ea097b700c45e04bc38062033c0d59245048e09043a69233178605c403f4bc39cf24a0473642ed80622e4c29c846502d62f0a162c1bb0cde19ec09484b7087a3aec6fc82b11da22e8c0978133199a0b1403781ab019e49143a6922723ee33545e38d4905da34045ed910108560f247418eaf206e36fc7384bdb84822f6a680c42322012f6e01981bb087a319414592450eaa1fa43a6888f174634046ab8d5d248a451c392910100c610ac211824d048e0e5480b902117b63ee26aecba72009355e0198491073e03d4260816b0a4207a2680d01d174f10ac88042ed9a9219bc33d8129056206ec25b843d1d7637e41628ccd0356033c922874d23ee2f1c265812f02663b4466a831b037610f459c8c65051601d406781ab248a451c39282df05da0a8c15088651a0205ac0178241201209045d380629a930ac40dd867b0cde04a425b843d1d7637e41628ccd0356033c922874d23ee2f1c2658b39025e04cc7688cd518ca0a2c91392191aba355c6a481ef06360b7c3c54bc7978e054a6aec1ab00de01741588133244206ec21e8df9174610ac1e484231b26357481b8dbf1a812fbe0208bee9bf301e414380b899ab033c0d592450e9a47dc913806f03762e8c884816b10ca053c16f84cb06320a2c6fc910d19c2334c66a81ef167233642fe8256a21b033c0d592450e9a47dc0a784cb228e1c940379101221a00dc0198db91b5a10ac87c8daea21b018c1ca8b7aa21306ec5d18b9306420a2c6fc4ed5874a018a6fcd245228e1c946fc8ce12212336a6fcd10d006609040318dfb074a37e2162c2b10cf619bc09484b71d7604cc8c982a1058a0a2c11842c585623b441628ed4a22314440f484f503390b1676882c52222344411d8d0ea2230904888511989221302888c2471e451d0e1cf84910e86018a76acccf04823732768c2f506353b2606580cf1b3d1d0e3a180f49b7f06ec5c98181058b0b1402786670cea19ec337913700ea06ec18d82a31a0133361588ebb199a0c6a67fc0dd233133360dd8ba305420a8c17a82ed05e60b7c0948133037643dc057828b199a33fc68182411da133fe33d866f096e340476a8cfe9a0310f43338675005a0cdc88881e30a7614d404a911d012d33fe337867b096e10f433a802f009e3b243c187231b7e444429c8ed91a0208ec67f4ed98482018c76b83a51db13b2612d903703de3b2276ac66f0cf612dc6df91191a0a090476a51198bfa342c1208edaa22307a40c782e09b7f10f419b8b3907b600b4288808f03d1333666682411b7d43de0dd83209d7706ec15880a906411cc601c8ebb0e561e0c94887230e6243dc03f817119f53aee59c8ebb1a1617f46824ebb807243dc3909233108601fc1f481711d7538de71f8e371c7a338c1d2803100c61c7c3bf878b03de08c471a510d9b4e36e46cf8db100e206ac0679109884e440602e91da9ebf19147af50f78482018c1d2839b074e091c1188fb32006406c86ac0570b0e087a432c1ab10ca1d6c0a650cf80ae00b2858c1ed0f1540e62b286a50cf940de0f68256a06b02dc0558233003a01a2771c4371dc540c60d2921b022140ae3019023861a094417d500f8fe621c43f888210c461804806c6510de1402e18790d321b21bd2803c5010126067a7ffc5d50b9a28c27fdc54f0ae93f9e3ff88109f7713ec2a24faf89ee127a7cec0d302c13e0631186f29ef71bec4144f718bc220a27a9d1690c22216279cc49f0cee162a79ac28706413cae23c849e9e371a144204eeb817e11a2771c33707253b762b98815104d3b067428498870b1a1c420437b86f6007c1c24ea780a2100c752c33106f93a8e14a879305513a163ee885a9cff14242964e7789e211e42504e618cb215ca728c681101938ee3eb88130ae6195c24946058c161812711c479094937fe309883a9bef0dcc2524df18d4e0b4a6f4c36d1baf11dc2514d8b8baa49b26c3c8411042181a6b6c6770b1a) (q (ReplayFast.packedGroup 6 0x5bc6724ccf999e33440b88d0c999f05cc0b68cce810b020404280f4a42f0c1c90b523d806e018c1a987b30e4148ee30c86e8a46f33bc915cf47055148a63d98350a43f1a5c295880321ae486e31286f0a00f0c24803521789ea05740cc521581964402909c2431a4948263ef9252a40f3ec41228d38a40b08f46c85203803a08c2900c1a7062547fe87d91f98d4e307a4e3c9c7022147ce33b867b041147be14d91eb860a0bf23e1c42307ca0f2c1a887b50f8547968a08392a3b710fc1c951d98b4a20d28ebc2411eed1d3e055874ea3ab0cc41ec475f819a05c40a744df89be4662001d189046100061728003029a0004008825a80071d7c90692910e5e2174001807ea1e30c1c87851cf89020cfc33e51c589c2454261cc4f307aa30e28e1c309033631040699198a37b21044108600a36b08cc01180b88fd72124409857282f313543f58178a3671a4c35651b188ee46be353867ca3370d2c8cbc5510ae5465635384b69103194c32a88808a8f13ec2a3500f837637e2412c60b0a12403c32b8653104a1802807c5090c16403c5c6448f8cae123c2bc51938dca1b8c0cd8199009a02628a5c55f22953a962c6858b00ae3a921fec8410f920ff2730d163102a39841554edd8c22188c2a88edd0c012e3628484d2905b2e34416518b8c42154c30051798612186c049827ea2db0d7c1b8802c8e3b006c38e516180a2027275cc6871d7145667f28fed0bfa3fda8a9c815106523d62e088f497ff01ec03a802500322ffc20b514b8bba162a8a2c44d0c9537162a7868321d137068a28dc507ca37028a2c3e907da3bca89ac4511e2544ce5e3852ca263116c2a5512fa1ae1bca32ec65d225b1f74249511f8a02106a72dc80d10921aca725ce5b1c9605bc6d4436786ce11aa86dc2ab211f1e4c42986b0911b223430788929bcb182c6e7c6911c650d3e6e78de505ca0d3a7a4c07500f209fc13c861922213d1e40b878e9e830a541554f3380ea01dc27f810103393c9e27b8d369e2f395c0b78da29e231a0418790da869f01d403b834f1bc9344e79382411a253ae63c68b869cb321248bd8b869c8f1a54719c6811c6537862a885749b9f01e46e78de102de05c472c4de19b9e01d403c8da702da3782719d2611b9b17543574dbb8b9a15d2475c471092921e603d807709e221e2441c3c70c0d220624a82ab0fbf1e4c3ef487988f213aa43bc0190abb008c10c434f9b9a0ad47198eb902e636ea15cce470aba0d3c45580ad021202bc03a80790632228c14c88811e2221e434c82b90f2e45ec154820b04f221da440c8cf016202bc05680a521421b6437d88e50a3e07a431a88eb1e2e220444188890a12188c8474f17828e22fa475c07b00f201dc7998f411e8a3d1c78b8f490a4a17f44754f11825204946f24e47a23e22aa6e6c07500ee3c4472381731b993c4e42087170c951576455911f0ab9392642088170ae5373e03a807900ee373c78981731c91449e4108602a23f0c3c451511d8abe19f2888c0191dc3008c10f455d91460d3c43f80ad015e0c641a788ab014a01ec03a855d117e30940f48de5024a3b8403b8f369bcb01d403b8dd39bca374a2aec6950532042488840178aba005a7afce9102e238526f2cf5f1cba05c46f247158e2a21b26e9cdd31e2d40163c99004a223051c17487150f41443642890d2a21311ac20d50f7852e44e247bc50909a9239603d807711bf11fc27548c38062018c93d8842869f22ac03a807711ca0d3c47b88c30db21b6c46f48f7815a02bc18c48df833604840ce48c391be45c447b9025117612ec461502580ea01dc27d81e3033523de46f91710dce228c45d84bb097a230c45981e30a96151422d8505116a0c3c309922e91bf01e403b8f3d204a0b94824434f91ca0d3c36d88de91cb01d403b8129024a06521a7c8ab00ea01dc1a781210252067436c88dfa142233a1a7d17102d601d403b81950336038c09281230db2140427a90a111b6239446f88a108e201ec03a92530f221f7424b8347069e23dc1e38e0710ae358a850c69f0d8137660b9816d1bb140de411886c994f329c41d4e859d0a124a802c8530d5d374e72681731ba53d7e0b6816f1b553d560b88dec9dc3380c0b78f7e9db33a2479e81711c153b4614281ff04653afe95289c702153aee02880989d07046c23b849f096e10f46034e718daa1b3471bc205040e19f271ac67d040e453a603c32f180d36fe1ed92eb09e6324a6a4c07308521efa685c3e507e63842682cd050a4614a47ca4d05a142149c7c94d038d2e1bca67dc1bb017133e60de80b899e310c42334cef8c223fea671c47109a9335624084af067619f2633c38700592f6e2a88578978737e405c8077229d2f061f483e51b592e9e93090d297431c5c4274731898e0f3e3f4872685db00c41f48080858b133c1e5425b80fe491c3c54259a41a1cbc04040158cde19ec0dd82b1026604bc09484b7087a3aec5d18ed11bf20b1403e8bc316720bb400a8d1919ca344c69080390bfa096487b828b1a2207bc5d0808284b310f41f183e907da346c12d8d16802b04cc09781290cf619bc25b8ebb056206ec5d18ed1058a01f45e18b3905da005412c80390e6233c212cc1ab019e49143a6923300fa06ec1588ba3079e2e9c12c8080974f06ac06792450e9a48cc398817101011cc60d580cf00da) (ReplayFast.packedGroup 6 0x4f1632d8496a787183c3068b2aa783183c3068b34a77f02fc04b53bd84160aa29b5c69126d54eee1098ffa8b6f18542db53b981de4ede98a8496a76b1a1c63953b38d920a6c81c53b1866e10dc1ed53af8c52340a380c1630e014eb617d81c102c54eae2a8860d275344ec2ba51bd8aa218348de53a78abe4e96351867ca74713f41ff842f093e11ec23c92ea991f1b2464753a1885e11aa9cfc0ab25d54e7614a8a3ca7374bac217841ea73302d41904e619cc220ea9cbc6810d0628c29cacc230a894e4e92d8592a723009c014826b016e4baa9bbc0b3016a4dda9c7c28703820c7a9c6c7ed19814e2e0719252a713050463a53438c224d0a9c3c0e305554e1622885d70c954e0e14a82ac88bb117405c53818d121bec374537f890200b2636c60d18d94df60ed80b8992f140442488510fae202c64b52698aa61a4c934537b81de45f287bc68721ed45f6929917d24d94de619f83310b15081e10381f90b194dde135802b25d54d6650a9359143931be34884bb18de4d529bac5bd24364bee97d886ca6e712ec25e8b14a36716f48d9537186d2452a9b7c1bf26db03640b1536b897631ca9b4c6b1262f21248bd87d7262d4d9e062846a99cf339c3595271901a20ec424916324e21aba9b2c4bb21a54d8e8e792eaa6c3153c2da86111c914a762ed929ca6bf472c9aec8310c954d6e228864aa4371a5c90d5359904a285a9abccef04761662926d24d10914d562388b8ca6a700b41519351890619f29a7c6770dd54d36284928c85c71744171534b8d2231ba9a4c01f043d11b623686b2a3034604358518f8c4617248c7534783f216429a2c45b0a814d0e2e48e5aa6830dac20f526ba4d6434a99fc377267b085c2c8533ba2c60aaa99cc6810d0a287a99bc6251a054cd60db80b8a6670ddc20f533180ae0a0a997c5c9265b2034424926ca0630174818532b897212ec49b5329897212ec5904c7b8c0a182c63d53278d3e19f2992d165055d4c8e2e5919aa64307fc142826aa63f034c08353138c164c4a98ed25322414c6e0db81e8a63307e410f5317892a4c5632d82aaa62718444a552f98d2231ca7c8c61116d9399e7c885230a5234142488e669f234be484d85251f214c4625c84bb140d4be62488eab0a4a398a517c6110c1628ba91bc5b5246d470e27d91c2a0171a648054bf383522fca60dc1ad18351fae02092f88b6f16dc3f547c3864e1f0a8ebc24d23ad4c3e23f8cb49b7718446dd50718c1a41c2051c07501454a9e06692a6904b188c4124bff89f22ffa8cdc60d233546c634691b09f77078c7dd4865819e219242bc03110ad4c1e27a9306a5e3080497852d388464b4a92cc1c324b14af60e192bca55700e495551dd8a0247725edc60d17b54c36305918a99df16d46774c9589ea32525c9c1bd172520de04f8836a6171b1c36481670052478c05a92eb0382043226fc1c309bd4c2637d90a0985f070c617440d809a1032981d3030132007400f8265016e0f6a983c15d09d14c160ae84e70cf6453a981c0a90156099401583daa603113c29552ff8d0e31ea6ddc2131b754bf62a085450242441a41cc7cb10714bee425926ca5f3124407b52f7804e006c10f52f5804e1b2418182fb23120c1c23f8162a5e7034400d80290702492c1bf52f1857e08d2977c1f704694ba660f8c16a5cf02fc04d470588761c12972c1c90a3d4b8e0f78228a5c3014c0835029a0be41cc2fe9028a0e30d345ed4b338c16184c3088b329ebf3d7c7a24f55a0e23d5478f52df89ee128258ec5cb0b7e174c5b54a038c4a188c58e493594062c1c0778934a5bb175c2ea8b1a963f16d42e585c9163d2c6658d85bd1631137e06f84de814702ec05149cd808a0f044e64c3d817630f296dc47909cd4b660e18f9c90c7109c43152d78cfa2ef496ac5670059463e348918f0de14b4e19383e507954b462cf91da970307fc5c052cf81be138c8cc52598872496247cc8f90426240a318c1c5064118be31780b70c614a4e31286f310da1e6440f82b70cb216620a9d29302a54b3630a85728fd71a4c2a787eb0d5d4b2e14a90e8a4d349a435752c98a02067a963c181012d4b160c08162a58711c424952c1900a14c286cc6f121b21ac2952c03925492f1e5e38530975f00e40658baea57f067c0b152bd89c2058a95dc1a5220141c60b9816d1bb54176336867b05b12ebe0d28baf2555409e838905d0bfa409a95cc1a5256f032c92252b39cee0df2957c4ff094d06360c686e8a55705cc04052a989fe34da953c03902e203d23adc7450eb54a960b98164810b00e404252a38cee1292950c4fd094d4a762af858aa537143c3d687548e331c643595299860e058a94bc793055d4a56357917d05554a3e12090029d071a9c741528da30249b269acd47047634d2943c107250711dc7d7527d9b060fb466d508fa11e494a93dc23d1f8149469289010a4ef0e542f6527589fa3052938c655055549ae42481f3a2f63d020f8c1f303e21c3a934c70f108d499e2a8860d0ae9497e2af858c9aa308ec6a8525b8bda17ac2af8590a4b3138428f52578a9e15ca928c23d1fa9493e2c38c4aa49b45ec157524b89fa34da924c23d1cd902160b980849bef11dc27e8df6a48f1a443785243856a40c28eec61b0126107a686c1ab23b9339e4248ce5a2f60aa2668c213170d333e6678ce71996))))) (q (q (q (ReplayFast.packedGroup 6 0x21a45314a5f8d0e297c6398b51160650c45a14b5198e61a1c5a88687295131ce4ce860f1365297e3438b231692297c5828b3d168e52841e3869518e6216c99687cb073a50da2e1d0eb19c5098e8b8826326220f449a394992672170aa53c3c726a9170ea58829b0d92216c40687dd0fe62124a5385c31451529ea58830708e252949fa849502820d040719489109a505c2c8801d13ff1b8ca5a45c3941627fc1a385c31d0a529c51254b1a7b22582a4cca0d14022884a519359868e4fd29a3d1711413282450a8b09943a0f1c9ac426387a22c241315329965e520c5aa90e116cd098e8b8945328961a1c14d830710b621643ee87f321ae20044e294b1170252cca44884d282e0074015826306fa4d1c2c786e30b66526423894b501c6125499484b9287a2c02a5ac199033a02f404c54b385360bdc16bc11b05ad52c6a25868710b61fcc14d914f028252944de5453a8961a1c1838b4316922d465a89453164d52be23890e0a95b188c3255407a68e0994589c01d00560df2584c29b07a245c41838b130c12501c58454a788de4472a03c68725f212ec25e937315fa31ec5864b1387a2501c343829b22e21b24a5385b31ada447458954aba91221342c6511d8d164472a03d17105360f441838b098d0e26b4a5489ab280e12fc57c860f1611501e28486910d62211c428884b21ae202ca0386f10a5617c41f38b24a9534be425f8af91606514c5844b13a8521a1c97c8859097612f49b990d7196a2c4c28293f6a94f50a499654a588e223daa51c9c30c1e2682a50cb230c1e2d1aa4fc5eb0b154d6e18394890c2e162c2c6836322aa51aa4fed495142e4d6c4fe53338a02185c0479332a93b1a6437951c98d464722a4dc5010c2e007c047837727355266a26868716ba2c44a4bc62322694e163119384a92b182c4d95493a512086415082faa5271a64949549194da12e452b548fa4aa04faa46c0772917158c2b0946aa91319e42b19416a8ff51fc56854878d92519c33e5485860e0bf4a3e82a128d5520e5aa84711691520624b8b48a6234c445038a2d0972287a988d481262212fc4fe5481940212f450b547f897e2aca9b8ca5f097a2952983c0ad26e10f5630b83d5260d442603a807b014a02c4884547d80ee51baa3dd0bb1f4e149c8625479a8ce0beaa3bc0770046505a44fc89f28d527ee227845113f5289e2848a26a8eb154c3108602a8e7113c32554718376066272dc6811cb551be17e82ff00f2519aa36c07700f20bfaa35c30728ce00b40ac94169f1751ac84185291f1551ae29285231f0d51a67c490810a4e4222a33c2a1054600b2a32c07700ea0672a31c0731a0151860f0819f017604daa2fc563041144e63439138a7374e6c20e545d883a02fc235545b81ea22440e8545990b245a4870545786620f6aa2ad16f0555514e1e38606a8a31a2c36482a10ac619f2412c3c710494c5698a84d4a057154c314902b1a05513e30589baa89b182c4e7544b939e183c4d454498ca60c3430184d527e309449f854478bb61b0aa14c60b285151168ce9246a88713fc08084a6a88318bc833543f8ac6157c8f2543d8c460f1c87394350c020944186865705fe050487053e78b164f9c2c94c7b878e31ec420885904a2208486b82fb061a50d2a1dc6250b7a192aa1cd0d727ed50de1d183f8a6e302cc0e49166a463185c9b84b8d8d16185c87843d1860e1a2c36486170a020f42303c85922d221044108509195a2e340a086570ca6181c918940f84a2503a26cca630c461814a1a860104a20c3432b82ff02821362a1ac6230c021944379543381de4a5aa18c4bf0ba6396a9dac6952769509e0a08dbe969f2d04a138b4ea85f1b2401682a125ad33963488ce4a85b0dcc24f542b8662443aa14c613134d509e284921a939318444e450e586e649d2672d26d21ca212432c8ce4a84b038c2515423809a0252a10c7f30c2a216aa0fc509246150760718d36a81b1b24a06541b80d204f2795c4f11e55506635285670cf9505e8a782fd050e099299dc681267550563408c72a827112c29554119fde09046b2540f861a0bfaa06c29b2361502e340883b22c6502c7a0533ba76a20ec32a933aa317462c5b2540b81c61282a04c4f108f2015c02984a4a80f14243f7886d195a330e8bf8141198550163438ea2a80718a48c591cd1a05500634486c905361a8433e5347a68e09929ffc687101944b614d83029033465c8968818a7fb1b9c20f51858a0246129fdd13b232d4b2e2a88685259625b29a3c563268d4fce3c993f2a1e31b2487853f980ae0e029fbc6290d2e1bc29fac4711d09327614a883d193938ee1a68e3aa60b12ec98253f38caa0aa29f8c14105fd4fbe05e80948e03058c38082fea7db1ffc42353eb852a1a6c38753e98c1a257a657c5930b1a0ddc65753058d224ed21eac30709e60f540ae930509ce19dc33d884d05fa1644201819b27c2403a9f3c67910994f9614d93e38d4a0b5288ec6a722393a163428e84a7c302240f0819aa7bf0abc155865b0caa125c2b786ae953f0a5454f53dd852a0aa2982c4f5060e4c1294bd2970d954f6e420882123154f4e30693d2a7b3183c4ab4ea39d461b2a9ebc43b01714f564e48615134d4f4e30789a2a7a312ec9e7c0ef26d14f360278096a79712ec9b4c88126d14f2631489f4a78f216c3c682ab0fba) (q (ReplayFast.packedGroup 6 0xc1c5818984964745b42c54b038c0e14241e393f7159126564ea83d504c6185ca4d8a1f00ee26541b48b02932b45c450f81410c162c8c4d5868713292c8e343880d10b621ac3f98509294a4fdc56a4b0da936185c581d48b0b1528ce30394a5078e2b024eac3d504c60f448b889d50abe1a745128a2d285228cc539c1410d0e1b2c3c9830714d252ac2c68293277928b61e8869d0abe0c1c30b8501293648c450f858d0b1644240ab836328d6524c0fb8ba30b6128961e8855f22e250045168a2494d31b5c35e4a6385820bea516c307053651dc2af8617293616342c5836328d6524c0fb83152391275634389bd145a50a4406886b15c214244ea4a2da2e2287c0a08a2d292a513c28494a524ca275252fd48d0b1528b6406885b10d61fcc5168b4e94671a1c42d87f315ae28b6a528ae091db289c33d866f09d610e41ed801f066252d45f585910dae285409786c087ab0f441ea898d0bc216cc13186872852203441886230c96113c2288ab087ab0f442f083070d16185c2808b8d22121ad4476815d07aa52245168beb0b220d8c23f9486945b1404047933316f6066a513d14f1e6a0bf2476c3d10bc22634131917111da28b40a08a26945b526c1e88b8d0d7614042f0861722120c1ca448beb0b220d8ca4294670a020c1c8a78287064218c49f081bb283523b61e88b8d0d761ad44c685e104c645c4513814111d9289e305868713062656406885b10621fcca5293851329276e1e882db060e05748b883d10bc20a6c35089db0dae1b024eac9d50d3248e437849d5a43629ca476c3070536453c5c091868ab71ffc417426393aa528c4768687060e270c406885b10b221ac3f988010ab6325428286230de21bdc328830d04c5156e18394a3158a50f456d44d1a91213442ad49d587a21a1c47689c3060e182c406886b144e0f5428289d527ee287c31185db0de21a645344a2791da287ca4d83d111da1a1c4e183070c2e182c406886b2912176c5f586230b220d8ca42830d1a062b9a50fc5010c2e0c1c9f3836906ee44249ad49d5a91211fca0048ed82ba05043439171060e23b4a51880d10b6216443587f310022ba450f89d4944b289436b8828944b176c1c68d6c943f2b6c343885b0fe611c48708ac493ab2cf4a1e8b2291db05741e88b8d11da270c305862313aa287c311868702ba0c1c30b860b101a21aca4d807714921a64a4586f30b1a0c34a494a1f8d0e216c3f9880d106205044db8c69078a287a4eac9c30d0e182c42d87f3101a20c45c681410c46275463483c5137a287e28086170b66178435d864b0886106c0c28181291d27560ae89b6937b1a8416d86c287a345c44de89d526720f4250ac307260e1b240cd919300ea02a405591670cc24c0c1704a0d8c461a6437849ff8c462e7a4dec68713aa0f461e8944b029a3254282880d10d62bdc31186f7061a26f24f1c43907b5276e8a782fd050e501a4eac14d07a2325428289bd061a50a491749bd860e13d40ae82fd0cf623be9d884ea91db45c44d6455b9d4a35b4275426385fe0944301414d87a245c4131814d2962156c5058a15144228a425d844f11da0e3451248eda8762e848d9455b829a23b451983d114260f1c516917129624ce42ad48ed87a205348b8933911da52c447785090c465112477d36b143923b6183886994562834a5887db90b621643f990d7100250f2268d4ab27ce0a84151916c829b0f44131814d09a226f237fc2952271134626889cf0d0e1bfca25885b0fe6529c4d446ffa89621644008b2f078e0e348c544d1a2e2514a0a6c3d1029a26dc47684d089b31b5c2c944d1a2e226aa0a6c3d1029a13421a9c6ff0f620d4a0a6c8ed029907c62af858e829b270ca5187db13421a1c42d87f308e243840b582df10ca1a1c42d87f321c201bc1e3883b22c62164400879521ae0c1c0b582df0d22136414a82bb055244e402f81f1007e05323edc29b0d0e528c42d87f3138611c418389a1078e43840a0914f04a2361c3288659060e505c00e86871076212c35791390b66038c4ff94aa8ab305fc09e44d18ab213448b88c7313660f1c343855b860e181a2acc4d122e21a1c639885921ae2c9434885090c461bc2268d17118e61a1c591885b10b21fcc86b880109a10536877882321c206bc2ac80cd029913468b88b47060e50f2131c3d109a252c48b8931104c6156c4348a13140e287c5148a3308e20f1c3ed486989a20f448b882630ab652c4988933910d223bc5d389da91df52c499c88ef13c62e9c4ea49e388e20d1c3ed92c3078e1f7488689e293bb11c41a3844b0fb64b0c1e387d7144e3302477d4b1174e275a434c4d107a245c413194b126224ce493090d313b1156e9888a0d140227745168a170ab62882268c26307a213423edc3470896124c1fc87c90fb5156e1a3869510d113468b8830714be156c18388ed289626f4343885921ae216c3f994a509a223bc25c935891df529c59044d18d0e2cec52e86070d32142414a84d10bf61bc2476d4292609156e183917114be05aca51855a90d332ac961455b8d0e0b7c42d87cb0fba1fcc4348a6d165e2c5c47788ed29062d545b39329052a0d1c34c90ef21d20f1c1fd9481035e156c2ac803901d205360a6920d0e1521a634388591002435c42d87f310d212f49b98afd287a2c32434c68710b61f749da8a5914aa) (ReplayFast.packedGroup 6 0x1a9c516932f029a287c4e74a2d93922a7c2a8854713921a0c0a68a2d169f1a9c50fc6fb143d0f4e8958c4f07a61dda2a3c54713922a7e341932e8a8f151c4c74819a33a3e022a3d171139226340a686fb169e1a7c35e88190b662e9c4c28cc108e2151c54f829319852a7e2a88683193a2a7a661c5510d0625444aa93230d32474a660c7ef102a466c4bf4ba792b225ac14a8ba68a8f053437d868909f6151c0a084d50a0a078c2a24c9d86964fea640c15d09d525864b090e098df02a405383208a8f053427d83070d92289c98381dd0a8d096e01e825a98db15443004beb8d4a16c22a3c547033517d61a685f48a8f13ec374840f0a8d2a7e54f8968974f16cc4f682131411206627d81e310312d3e2888c949613204c9ae4a3389f6152a516ca2d12c5287627d86fb13b7078c2a549b988e232a426a47db8fb621624dbcc190f9d26ae34e86fb0bbe1af240cc6fb226117d61a58b0088af0d245d342e388be115c05c414d85c605344df82e3103205342fa8b6d135612ec8b88b4a9357053417185f510322db434089c925f117d65a782e3029a26dc14d8a1d22e21a044d593e9135e25bc4dc84bb08e231bc2fa8b08936f45c45a782e3029a0c1c4ed89af137212ec23886910a1232724d5c60711cb12ec56942e385c6270c4d5867b12b628cc5a782e313560a6c472860d135a25b44db869508e24b2a472c4f511ca26aa519c95d05c726ac33d82e312b713fc64042e385c62d3c5f584bb13650b8e4ad82e3169d256e8b88b4f12b612ec4ac495b98da2d3c519895a98db45c45a78c6d05c7154430682e298db057427a89ab0cf613ac1e28c950a0a2d3c14d830712b225449b28849108e472c86b8c6d281e45fa5edc6a30cfa2e862b292d4935726ac4e185510c1a2d3c5d082e38d220b8a5d0c9ab12b9276e5ed8ba093572d3c5f584bb1356276a655c65b09a932763588c7b9092211c3f690d719861352519c509231d26ae30689ab060e28ca5f5cb4f0d064d0a4ddc691230126ae8b889bb169e2f6c4d5895a97b70c1c0ae847f192a13d417e941709d6147428d831500560f6c9f08bc293772d3c5ed8ba122e226ae4dd89ab0c1a4c125edc95b17430c1c0ae8ba119292e9e9158bda974314745134b55852a1a644114b5190b220042a886038c46180a5a7c819131d287627a88e582ba19ec27588e5143a4ec2389c5090e2652925a1c623141a47343014b3da4f2114a586d16919c52c2634a8c9c92c325845ed4b038fb61e2240cc819029a2c0c4df482fa25e20ba581c81915d220644ae85510c1a1a0c5164a738fda135250ec4f502ba0c1c1eb8a1c94d320546774a2b8bbe20a2477ca21239a1bda40cc81911de28aa52fc65309a928ae4c28981104a263240cc819029a14044e488ef118a1a7c344830715de2b744f985090c461a1c4068a2b10d62b4c506921b08ee305469b80fd020a292c57693b3285d28ae2848685101a28ac435900c94671a0c406885910d645a440085090aa2188c37b94490de128b642088171b7520660a689c90d3e23bc8b88985131a254c40c89830c4611c42e68a2d0d86177c10d82130c5e3f1a516c5510d060b6c10989671bc21a6414a91d294571424406885910d645a440086f7294a180c18693f09393182c4e44a25a36e30649694a218aa2180a50ac213142923be0ae84f5144211fc4774a2189ea057434483070d3e239423f8c5707ae288450eca1d28cd28863648e35282d287e16d86c0943b03fc047819c94370d2c9614a15a7ba3d1c6f04a09a456378240cc98d130626144bf898909720d2c2e58471103128164208551224d27f62a9869b0c422776113859888bb0494094819888ab115422e44d189a2338a4edd17113650fe61e383f893ab084c14a9236932b4f4c9ea4961a2d22042476c6832755227e342913b20e11afe93984b687a30d1c84c909507d2385a131c58b00ae08620a6c89f029a0574131917107a2287464a86bf0a0a287c31185b30bb617844fe8a1b287220ba44fc26312ba098c4b0814d02ba098c1e8889f171a287c35d85db0bc218bc4aa84b90c4641b244fc14d0d7f0f44183815d291213d464a930711da276c35f4869816a1192303c68125f105360a6826312c105360a6826312b505363038263132a21a4a4d814d0c2e0da42f0858b0ac6158444f4869932a45c41318307142e1a1443449958c0e26541b4949b0c2e053418385e114be4f9a4cac26322e228243428471132a0a6c9ec850910b243bc86b8a0d13ad2656183868527b231ec4f546078c0e05323eac42f07b9181e30385db04c645c44f889ed13de14244b0862f0c46255425c90c72216114485e460784c627c4131917112b2181c30b850122122c341a0826312b611c44ca84b909261f548b494a50282287a4cac26312a91f6e8b484d48c0f181c13189ea8c0f098c8b8830707c652c43038a2b142e288434287da8c0f256c58483e3296226543038a04932b12e44ee4607878e1a1430344d18fde1f6496143d580a20672131c3d122e20c1c1ea826309ea057464a9307143e1afc513867b0cde13ac03d8a6909a11afe0ae830707a213d464a8a1f05361a84a0b94ab003a1b5c50a94b5025e1afa131c3d504c60f448b889d5132a157c34e8a25145a2614343942910b61fcc1838a73146526564ea8263132a1a1ca14880d10d6))) (q (ReplayFast.packedGroup 6 0x523269fcfb71aa234fa7dbc241048e3edaa85c1ab034606bc763535b8da61b3c13d935aaa134cdc4c54cfd8356068c67e550780b64ac2a82c6e30dca066aa81c02b004600741839478aa0307dc625545b81960694a2d54ff89de13ec0b154fd8dc61b9c13f53e7808a4f9aa7dc3ed134d50d6981833102193c660928d369e2b11dc65a4de79e4e13dc6e8c055093d0b9e187829905cd25be6f3896f1ba1397e30b85929bcf05cc6e8499195060c3c526486f87da2642326c60b0c9a208430094350c9e4672326c86f108219343794a5f8a12435c8b48a5f0de130262a080c50a892ed6342880c97632ed4604817317612ed60b8816d176937566ea817102da379a6eacdd502e63c62727cdb31caa05bc7324de39c9e05bc72f4dd19bc605b46e8496f82e23c520ecc5d503b125464b7821312a12dae1878dd283b317342e08b6a807705cc955803b03b137f61208dfc806b00d403154f9804a0dfaa7bd137189553d6067814ea9e710e427091d4a9e3143c06494ef8996058aa76d189286d1d669858758a9d71c943f384c0a9d300c40315457885e515aa73c4f70a95538600d94e0a9cb0a6417454e383860582a70c02906fd403601580292019537e0d292ad02155376433854a8e671ee439954db8092087c10c86190b15536606183c108d64954231842f0839535e37d854aa8d33e2ca3454d58abe176c2c654d383fe0a1411854d18662278aa67c42d084e14aa15dc05d00be0aea39bc2bb2996017439b54cd851a08da4c8c9910b820e344d249918bae264219fc67709ce13ac19f89e2a9970adc15d81b1248940de81b86f4a99310e41ec54c78cf619bc25b4f118a1e053c8fb87f88b7b18942de8f10a98b188c5849266a98711341a4864b22a64b32a60c81b10dd52fe340932ca6bf4d7c30054bd80ae4cba775c4011dd552ee37d86bca2d745ac26a4a058d062812a5cd46f01b200b238ac6990e2a45d2385d3c116da063e30a8b3a831b063c0c64043864e010c38554b7a31208d2a5ac5a5180d4ade0d992b6a96701e414280b8a95703340d1814ea9531494a53c1a903a1528606c92bc8e8700cc3a1549989220d42a49c0bf085e100404b801f07b14b6e27892daa923084c2bd5237842648da416c613105907ce8bf81f310d5523e0778f40a91b0a6415b548ba422018aa44c4fd093d521e27884e49ff7183440991cb1ff62884105825104f552162a7886b10da204c40f9356a9070db479554818b5a474a9a2c4f9268936ee0498dba98db18346364c8189ea3202510c60d14414cfe30d933ea32f18348cb4d278c2e349a051c1c901453eee37d8fbaa6e313bc9b84cc189ea33029e4c61927914e5e3439396a3a31b248e852f59672043239dc0bf0e75490e15092f48833017c921441788321b8c20b547f873651f601b8062a8ef01bc686546b809245da760c6851d81514e0779252a89301541be544584be0bfa539c14714e545968b29252a87b182c3098b3aa87314248ba4df39ed239bc6f9873d1d9d50de68e8f25047a3cbaa18c07500f61072a0dc07700f613aaa0bc11d281f295425b54079ffa4992a00c11505a94fc608d8cb527d319ec6f84661860e01dc03c80ad015e1984a3e53e7817602629f0c56106ca162a9ecc0af00594f5633c866b05a52986238849694a7294c53053d3a21e04329e4c563042a16329dec20704d54ed60ad80f903394ece7f4823d1abd4eae016815928dd065e0cb91b6a70b0a6c8864c1d8d4e30729bec0f90dd53f7e7ef8d97047a406a9b9c1bb144d4dc62888c92a6d70d9423d84a4a6a31a8c9a8536580ee01e48a7532f80f64cba9aec1c905f94d663639358a6b7087408653599ffa46ba660c15b198146be23f91aea41f1ba4907819aa68f0b842744869814e21a299cc0570b151d1e01e874684c719e40fd826298c7009c6315333a01209046c2532f866200b2545ca8b151a12f454d4a8b89762a2a994d10f0ac20cc42c853238a4a1bbc2918fa4a60f491400687bea60b0a1c13551d18056009c363919923a202d4981d2ed02194bee19e83d894a74dc425f8a52a5f3359c1208ff0a5ab1a1c99c52cb823644346f89279851608ca939c181030a04fa52ac43d0725294e5298a550976295a934c6a51ffa19f28c5d18b1a6609047d64a8b897e2a2a932c6a726a1264e4cb84bb13253ff614e8ffc9337266c4e284b91369498616e813ea45f045409b522b8d0249a2906d0c921161bbc8624ffd853e00b2232c43308c935ce6b982411ff9474e1468232a39b410c84582e51eb94726378869715e9436634890d8a3872a1c1878a50a367112c298519b9fe23f0c11e8d66a3272ba43148ae6a31f4f244fb518b848e08ec6a151879ad209047fa5181a2da459e3538483053e19f2897c4ff08fa00b407e84a0a24f067c0ce81db23312d9665a848107252d6e37b8d0316b614245b2510d8d4e461a673c29719cd4386049911ea1a7046c1674c778d0e31da530d49114c1425684a8abf15b212e45755095a8fe12f425d8ab6a0e3078c2a1500d854a2ef279aca7b061e2912752cae30a122baa71ac4fb2701385e06a80d70cf937860f0937c9b7714046194d879cb249b2661cc890172021c8e14cc1890e139a627c243049a350a5d3c9d3061e279a54fc6131c6528b62828a1fa5f6491a4e7c62322b9151e4e485470d06) (q (ReplayFast.packedGroup 6 0x313c8c351098386136c8f150f3a3ae484c69644938926435c32986f09eab098c10d4dd39ba6240278bc23f048a350273dcf63048a348a69fc24b047e3492654c4711952134a67bcd3f19ee090473d4e5781ba058269fc24d048633aa698cd3f1cae09346984f0f82de30b272bc2491a7d34c61218d309c9f012c0344e45803a00ac1c04ddf81de4f1489c4b6b8c1e516247ac477274923ce1d7858a91d3113c29848d781de44e2442c61711090d3e2ea834e91a73d54727488589fa0dcca18434f869e234a361c36d18290d3e47480b1015e02b4052807b00ea0094010801900f2008c03b85b311e6479442a88290dae1b3436c86db11b20b8436181e90e020c7c46b82db11e208cc15c8885026e09fc89485bb076608642c7834e91af09f423b849f06da235a361c69f0d8523ce47985b30d3a1b0e8b886bd0d861b6436d88f128c923ce058869d11d202bc056807b004201e401180770b661af4361932b0d9a1b6436d82db11be0b843808231057244a42d848f180ea008400c8077020e04bc0cd48e98b663dec46948e78d0646f2471c61b21e5238611885b091a723d41c685d711a522be78b8e44915b377c78781711cad229e30b910906d250c2452c29b26c9221e03c807705360c02442c07500ee065444388af16d6229a1a7c07500ee06544528885069e22b246cc0b1015a01ec03b869f29761af436c934691af236447085b511ad23862da88e711e2209447048d991d223cc471882511b152360b781d0a67b01e403b830505fd4cae05880af0c6932be30b8caea5471744109924da49a49b293bcee3182e106a76ec02b00520a92643c6170b1531ee27e83732546349a618c60d1429304e014848518ae538c2724c03a66e24aa5f6c5d129192efe20f841b06820f1476e4b8f860a2e3c1309478971f00b40af946e94e718641bc933c929b158c10a8d269237182ca0a45ef8b96530a07ac6df0daa152a01fd51f01c603d448d803f02760a9e1dc8c8a807f00fc48d868b0d1254d201fc03f02660a9c07a951f0d122e9460180330bdd246e01f951f0cfe04cc5dc8ba50066547c07a86890cfe0a9c60185ef8196018c38f87c517da043a153c0f5054e00fca8f865f0cca0e5425b843d0cfe04cc2f78ba5074a4d9c65b467f8d161a242f68c8a81eb00fc094951f191603d42f7932b02d600fc0948127171e1d0c0668c1324e6215c5df45ef8d161a2493b40f5807e04a40938b8f0066547c0dc82a703d2031464183a500c61c943f385ef092254a407a45ef807e04a40938b8f074a130429184b1190d0a9e01f951f0a420a9c0948127171e00cc995808589220e7c04242a78d161a341538ad32a3e29cc15385ef19ca0a9c344868d15b117be345868d0adb084c56942a78cbe199425b8a73007e078ca8f848d01de246c1538c3124da2124282868b0cfe1a4450f932d107a17bc2b6894a923700fc0f184912a3e246c89f894c923700fc0f1865f0cca12dc53980ef091a124428885052a3e1a2c33386e1227e25049368c7b1b0e246a802c695200a4f72539d52f007e078ca8f865f0cca12dc288865f0cca12dc28286670dc21a2434689ed13f224244f7848d24da31ec4248a7313cd54be01f81292a3e1a34995849113d94cae6459529177131363088e3298871a2416e4bf180ae2fc41c04c3b842626fa618c2131299309e32c82a897db0ac416e4bc58d161a242f24a17876a17b2042d4eb00c500fe071803f026e046c3449260807f547c36f86d5007e12440428a171916329409588671806152c65b92b9034a48643b58ba902d60ecc07a4a1787722ee207ac6890d1a4c44077932b129212f4a9740858d161a3461d8c3100962f2a01fd51f0d161a2401f8c3b077217b201fc03f01ea285ca8f8529010a04ac6458c8307822ee2042ca170a52547c32f8665096e2fb492a8bb9178a32dc60180c308ca032c1f1808497db0ee4a9c4bb98d161a242f640f5aa3e309ca9b8c55188604ac5f680cb25721d343aa888f0fd2313492a8bb9007205cc07a4c4d872a0f042608529189954dea8f8b45072a54dc645812b18064ae43aa87e9098214a4a9cc3b7196d54de3459536968b1a2c024821f03f2086c37086dd1689309e3458c3b184e54de10d8049043e07e437086dd07722d1692a827e807f547c36f86d50a42152c01f8b4518762dc46134b45818654dc376925500d2310c5dc802f025605cca2d8bec807f1b7c36a854b0a42547c3458689007e2d14a9b92550bda322c5e2812b02e6516c6015537aa3e0e541e084c119161f8409587c52572300a5a2c68b0d1230ec1e085ec942f1a2c3468b450426285aa9ac38d0bc933963088ce4aa67197c332851d023e12daa98c1a9254954be58280ef126528c62058c52929b1a2c3448a3101de2532a96c6112a57153c724552999160ec463f552783be14642a24a078d121a345858a0701de24da9fdc60d27f54db69b68a26aa4b012c5e455238d161a345e455218aae1cdaa8fc5cd0bae1a2c34485d516360e34345868903b154762ea8b4caa371a9416c55198d320c3c8cf55178426361a4eec69b13b91ffe3ff8788aa2b385c016551398ae544696c84e4aa1f09841804bf5803a2fd26e8cdd11a6d543614582c1000552361098ce4a85b18642c6540789fa50b29aed40700594bee0e1935c9f6f11fc97d4d51844e) (ReplayFast.packedGroup 6 0x353e06981b7836e058a69fc0bd163b013404b4b19963a2c62691cd23048e08ec6924d239a4609047b14259807a05bc12c814e9a7b184ca5f4a058c1a2812696cf651f9e14947e64245848a40847f1823d1b35091678b8d5304963ee211fcd2d047e39ec1228527240d09167da82451a7908fe69f824b047e353c2938d4a9a5b34b47b68fe10a4e3f62696cdcd1a5a08f47bb8527203d34b669685271b31373690290148ef717546e6877b049d40d61a692cc9d931b6420f4db9861206626dbc6db0dce549a6dac053009204ea6d9c2bf045a4a04a1a92652aa136c63088bec9b5f4a6417d428d80f60a349eb4dad80f610e467c4dab88b6448a6d4c61b08cd369e30885b50a9e192c8a985729b4b03bc90484989b47182ca3a4da18c321642658c66b0cda32c26cfd16f22e936761848159229e09bc0ca4739819e1ce2686c341078a36ea67dc61b0299332e20e8bc1817e02522e1c6850b852eb630d90e097570a3c67d4b8b880650aa58fc4170c362ce4279841e96332c7c58c433b80a24cba008c0a90461003e19d8da5001e02a40088b8a8e0b07dcaa841a1885e0682007c00f1b4a0cee00887048373136c0b1400f801e0a346dc954b0022332c0dc824d076a36da0dcc00f051a36e4aa18bad1756169460b833b03724bbc60e92f11b5106e6008953d1995003e0dc8db1001e10c405c8025069e36dc2d283b5182d06e6aa785a503721694007843f236906861dd955e821746241194011978206846dc80111b6e0d3c0078d0d1b6210d40854d0d8022553a5e0c0111b6e030caad410b821602e2468c069206a4d1a0d0d543002323446d8953b1b3a2f046dc83b90b3e4b44771802b002236bca408db51b4a06846d94bc1aa9623461e080c300d2007caaa88d0837306e4aae48d1aab236923e6c32f2a711cfe23384f908d51cd60d48d488e0b0904665426584d647ac13245978b5216bc33e41d5a3d62e0418141b9975a2eaca978db51b66148c6dc81ff1b4e01c4213802b003a07541c994b5072a0ee46d68ccb00b606e459c847f231212d46ce81b30b2d06e621384431b5e065c0dc85fd064e484a0eacdb901560e2c0ea8069199507561d28a028373110c6d781970846114a0d0d5471b42017c03981a9084a14a400787350e7e3434880816b0f5a53c46cf410b851a090c6d24011aa8e368419b8daf00e60cbc6d68db1082e065c2118db30a520e5c22988d10f9a54fc3df400faac6332c00783951b4636c40538db31c9e0e5c6d6400f9b6600446d28da31b62003c2128db5039236ac0e38d9d056a06f46d081c31d9214a4a6f400f8342042c382800f1b5607140e08d9d1d924402007cda31b62042c38281b91b4200446d2805f03424ac43b6800f1b3a071c0ea8db4801f00440078da48e0b00446d2806f1b3e06fc0e08d9d001e36aa2cbd22109db1c8ca3f41b9802236940d081b9036e06ec6ce8d9f1d9236ac03791c6821716546d18db1002236940858ccb2a8e368427683b9076636dc6d68db30b2e14a46dc87051b4636c40088da500be06845e092b10f7e1ff43e6845307c64544265851d0a1e36d25e0cda31b6200446d2805f0342065c2298afb8f7e1f32276d5471b42368c6d880111b4a02d41c98ee3065e0ce46d7841700e62f0408c8d9d083236ac0e081c91b3e13b46da84cf15f5042e2ca80111b4a02d40858dad180e09146db410b9b4636c40088da500be0684a3f871f044e1f143df806f001a367c08581bf1b391c1603880731b4e1c146d74da38022369405395631996555c6db823f1b461bb4ab183b71995555e0088da52ac6332c5b89556aac700441208da4aac338dc135555f87fe119aaaec5a504650046008955f2ab9004605982310056007411b80a72aba01a4aaa85ad076e36dc0088db8aabf557c2d2822d1b6e09246d18049043e157ca6d88672ab5557e05988350466368c0159555049236daaaec0b31717332c5c588352a792e2e5c585a51b6d2e2e1268cca8ee706c4aa94633864e0f32114c43f0c6500463208db0801f06c402e82b5001e48849208773002208a2007c00d001e2e2aaadc6491b615566aac83c1048636daaacc0c30dda555e11d8da2a60f1f443e69219260d55561dc85a5206a0e4aaa9c071244155465de90ceaa9f19246db554d815601a2aa5c6451b6155263f484c6aa8f04cc6d45203a40601a2aa2c3b31c9d550e3218db6a8af0ffca2b554189c22ce2a9fc1a509623672964c307259154f61238da2aa7704ac6d4553987624b427b5c309010e067a725c5290a463daa5adc6f30d222d6a472c8e515c925be4b78e4aaa6f292c1878a80aa6b259c1878972aa5f12a425791889d8f16b4a664ec39d86148c763552994920c3c53f5187860a461aa8fc4bb13e212ec0778926a9c72b6449780ef13f1530e4c189870976263aa2ccffd1be150c608c813aa78b02549d2c501082921d65e08e96832f065c74f83ed1b61065e1f983e51b5d01ae03585fd085621d40cb491d8d1624729a3c01f07254cae3a6922710b9281e0268106926b1a2c3468a070ba224d2909c7cf18320f328ebc055020d46f601f8cbc9f8b10049d84d698d120b746454d339a663f147fa823d1ad134ce8de8245047e34ca8decfad0496350a8c3c30103820bea6fec1df0a85337e0ef854499a7337c126824319a5337e6fe8cde989f)))) (q (q (ReplayFast.packedGroup 6 0x230c6c08d2f1a4235d40d38258ab53366c4618e30a3ff2e4c61a92d91cae47fc09b55a78612251cace851101e64e5437386e10da61b6c372836922fe09dc20f51c7a4624e5262cc60b15ed03ceace851b0a220c14184904d128e11fc373941b0db6484c08d80f311be0cdc62c867907b6471c9ca4c599dc61b6c909847f0da644749ca40f38a3a146c28886a708fe1b8436984e11cae05848d78c1f003629542af945501e646942358c591665566649695991255569656a862915ad568e88e93d6ab3b413423f86e706120c146498c352329566e56089eb279e2482a2ac6e10da6165c16c53958c22182c9ca51659942538a847d1652a4d4136182904d211d2a9e3058aa6a11f182c542504da11e357c18286e70612251c30986e5209a0c3c56089eb12424e8c07785051b3f367c929504da11e0c1418489471abe0c3c373831b0db60f5c61c904728aa0e4c182831b28aa18bc36d8f7105ba41343119238ab2f30e41eb8392aa27564c27254558db61a8c91894550bb61af2a2ac2dd212a41229d1c47f192613940a08c350a1a12dc894820b066e10dc8a4939d8b220ec42c652a38c1627da847c60b149d411e1eb8c250a22150422d95929c3f0a54a9b958d28aa45d2701cc35096d357e3088b678c162bba4a3c47f0dce0c2418286e10da61b6cacd959d04fa251c34f8c151a6e20a41ba8f1710be100c06a94f7265e38dc13c49478da61b8437383050612567413e83d7128e11fc69b95971e2e5064771494785ba567437383050612184cacd86db2a260c6c1eb827d08fe34dc24f8e1f2b264e8c071840325b2251ca9b860d13ee2af45b391c30d2212fc86d908f27392d9e9518b66928f41248238e031e6e251c7bf812d1abe56861d288c2928f14a40b789450c1a251aa89c47f2a2634daacfc26b04f15676599959b88fe1b9c18483050d863cac1b283731a6e3c5c4f19592ab3318a486c559788fe506cacad53b1a6d564e23f8c93186a2182ac8c6c308fe305469b882917060d9478b81250bb6295443042bd857a0c6aac7d3cf1225563649480ef15a54e564a589f716c22db49e88b4a9c3f4dc4288939487d70fac1f883f71c3d46d68da84eaab1703740b3553b81f6040c016548d83465232a66c4f72a7538ee30a8e3a886b031421a4fb98d2e5332609c0371f7123d634688f487af0f5c60955898c16180aa8bc5d12a2d541e03895068a8f15ac2a34001835a000210ed1f104393bae2178eea887710ec95a54ab82da52aa330c0250cc1561e37d93449a7f062c69f4d4f82fe353a6f3c4771bcd47060df91c0979b10fc3638b39179a0432518c0bf1461472692391c88cbb1a1432e53ab860e4eaa504c60d141123be30688ee913f185444f4b438c162d0a921c1ff24852d563438b548cc3006433051af8d8e46ba898c4f9226150fe2b0943ea8330a74a0c558584360822ac1c21b043e07e4a7e5581865e04ec1d980c1229255fe05a81e8aafb02f4629557b875e1c323afc75f0eb64a9aa43c47722e2521c0b152c7817a4b1aabcc05322ed55de27c854b0dae1052abac0510662100c1bf555f885e557aab9c1c11bf106e60e180d3031206e2082c4e10eed03f608280fd174155c627c861708b655be1b48414aadb0a2c11b51fd865e47f2a12c6811082203440b88490d5e194432a857322720d04a12556b829a55a630d90f086a7153c2ab8352aacf189478955658d363542ab1c087018d556e081836f0945556676882faa8e7184ca395557845a0822aa7c6110d0646768ce921aaa9713dc9a355478d2e1894a42921aaa870d7424f47db828e1f6aa9fc61b191d54f62a789dca4771a2c91d4435886a2eaaa9dcf2708ee4bf47d754098bbe2dfa110d409044154e60fe857f189512660778498aa4f03bc0bb55118a96219c09b55098aea3d1c1564b6f8c4618945b754f189e6185c1eb8363083953362a986290b312c1e3418685160d036e06d82a4961318443118b09232d20be417864a9b4f18946d351b980e246e2a2bc4791e4e1444612833128ae21840908542a917318c97054759dba307a4fec5c113f90ab614b82aca7af0b4c16a828b02154efe14c9036a6ff160c2f353598a9e40d2653c685194d4d1e23b8d37093e2f5602a8bd4a5031a54937c68124dd275694089d50a42530a966c213184d20f614c883c93ab27542ef897e93ab262c2d9897f0bc22624308854f13aa1a5c31294852a12486c18685050a464fc43258967256320cc94cc81f13b9275616d896713aa254a940c4b913051cce01e83510e660202613c68710821b2c40b8793184e15d2932c27d14f1396672c8ca0a45b2b64909c2db2141481e41482dc9d973eb47de82b51d9548160d281d0993b183464e51c78d164cfc9ac45a18b4253328bfc3691cbd319e8ca811d18cd32ae8bf886b0f3e1fb465582e8a36b05840b381c309c945be6bc83e91aed3bc66e08ef0a2a7009c0158b13195e0e02891c05501e541f61f983ed20f9438605e809aa03f01440794fe1a45a465a7e7c41f09e64bac20b4a218c4628827e6c4290a4a143a7dcc39f291652a2448cba911222fba7dac0cd0e850b1621482c49f33066c02681989eef014c027819c8e9707bc3a5885c9edb029405681e89ecb035c9bf4f638a2e10c42a14f17aa22237a73dc0d302c5373602693be9aa73e647a7816f1c3d) (q (ReplayFast.packedGroup 6 0x1b6c373804319be1514604852101e604bc09481330862000414683e116724cca146cd9504824062000c1ad296609e40fb948116720a341f08eb1208205c400043e180de133c214844128ee016c684428d9dfe0f84a3b42239c52382c09481331b8e3374a3b8429085a09047108e2d051a37ea021c2230086382c035853900860c2436d83f7027a04fc08b8a068087088c29c80430eba37b413a82471ed11d7629085390446010c3ae81a319ea356c6e392ad17c1356e29c8043044614843ae8cf504ea068c0eb82470ed63b3c695d21917c133d6092800f04ea091c737475d80c2038c2588136808733d429085390446010c06683050ed61da490c91f717c234ac0b68d85023604ac18d8cdd1ae209c43ae8d5a9b0b0c2436d8d0907ee371a67ac5210a72088c0218cf51a56068c0b681d09a5734ac0958ec499eb038c11185390a420c2436d8109035604dc1fb81411bda234c0e843f7987a44c492a404381e60fdc5f09219228e1dac0218cf50262337413882751ab607b469d4cf5801e09c413a8e8103da39ba021c3f70356033c02e806f008604c47328cf503a1010e1848cdd292609d45188d851a76010c6bd4cf580de050418488d3292609d45188ea11cde010c74c42238a7201ac29080f306121b9c36d8e01044605bc0d1948d185a1dac01c803124322f841fbc3f7024a04c468443f79c7e04ac67a42238a7214141fb8f7b1d1212c403e85390282234c762813717c22dc43a68f692466088a744c12502623b146958be10e9a451c91987251d110fde16e811b1d8a2f843a6914723ee48cc447872507ee04c46958e89908653a41f18395186e3e4c1f691511f3530de8ab91d687ef3b140d580cf186e01f40a088d31cca54440a792a700723e4c238808107ee0fb48764e019d12380275fc6a7237e5162744c309022e3e0c0b781a3185a00bc01c81071d1101ae0798309060a1b9c37086d30db611dc79394cd250603ec035811b1e32048c25982b9201a54ecabc9189233501ae94190f90db6533429c8f2725b2379c290806b02623cf494185211bce3c9c36d94cd0a7243e403581311462382c36d8f270262533429c85211c033b945f092190ed652347c1474b861e2442035ca310dc21b4c79880fb08ee12bc882832f0e96169c5ed8ec100f20d3c7d39043216638ac864816f034601aa3a5c13d01f60af4700953b231238dc3a54e01804601e415282bf0e973afc6e38e151c021d2c6fd4ebf9d7e3d746848ec500623c3a7aecbe124321daca468f891efa1d2c7ba4f31827a4b6407d8477095e44141978f31208e008c1a782a51eba0afc9279436a08f03ec37086d32a7655e4a764f3188ee1b843698ec11eba0d3c5ed4ec18b3a23d275fc1ad03563bba0bbc1770ec61d848b191692629387e23b91071f5d37be90488ea9b930f1c4f54d2fa5aa20ec8b186071a5d0f5e25d89ec81e70f5c0798def1b9244844fc86871076458c9c58e769b930f5c18480f31b912fe68b18bf89c3b03845d04e03a3120b5a6f7c0f31b9d372696a883b22c634be8908bf9a9c6494c4fc4a1588fe12da2b6cc9f04f10ff65fc8c8c87af0c2418283d70d3e11fc9b885111c050f5e182830907ae03cc2b689e7060a0c2407983d70ada0ff418483050db61b9c6978a7a87fb1b6c3738d2f0ada244c3438a7914fe1b2c42083fd0f261c5c53b8a2b105228542d9862528e515b636d86e70dca15b2690cac5068e2ada2b6cd2f0ada24244f589f113da1a14420881707fa27a47b88a2b105227cc4fa85b326b10ff65da88050d0a0d1c22584b91d8214c40b983fc8adb34bc34f8687052e348435e8dc924263ae442c90d71bde235c2b685db1e6a4cdc56a4def9246377648f84b9124d37263438d2f08fe3dc49098eb910b21e742b68dc9078a13ac0a08c8d122115b614b88d70ad9372634382972272248c2488921105a249a697c47f182a34dc41495911e2e4d1c21b838d180d34866908f71052e3ae489c82132b19348614b86872426348475c885b2272202c490891f124e2444a098213061e14149d1958c9a430a5c34388d710b2216c89c879d10162b045228ab315a232340b691b287af1b6c1eb882899fb19243218fa498731a1434389ec87af0c1418480f307ad251e33c93d687af251c37386e10da61b6c67e85db08fe0f5c61c8d130a3a34bc46f83c5208e16cc69089f713d227c44f984510c4615449af4d2f9cae450a690c5b30d0e34849668ae5292e2ae2690d2cd15dd28261098a089a2711fca894cfd8dce251cacb4a1595062b54a29892a928f1a7c23f86e70db6251c2828e031925251e41485b314563dc44a389f52a8e27ca4a3c8290b6628ac7b89213128e2934aa38a4a928f09f470f8a1504263ae454240f38db6413490980f32b3a144418489470c2650f45628ce10976566a670c60b16492ab633c829f164503ce62c959d01e616cc282863f143d09662f9825681e71b841828309128e4134ace85110a3a03cc8e386e70c2611fca0d84cb0da61b94ad38b9323fe237c1ff8401272a164c2c5820b042e09b425886790c5e0e5435382b12b4632645be80c919c20c341608aad04b2230c669425999a633f431f8d8104b234ba556c62f1a422ab46894d219e6209046904aad8be627dc28686251559338631f95a92b5633846ee8dc91bde38740d18ebeab57) (ReplayFast.packedGroup 6 0x33243f7406b8e9624944888f371efe0a640a481d30e2a0096695876a802f1b6c18280250dce152c0e5850501e60c24372827504ee4c2409781290266005c48989e714fa29ec08880ef08e21e243c891690eca1f74269817d092e0f1403e83ed225629e200bc30901e6000437386db0a96072c13b83050a320c6c8f185050a421b94035874b124a21f4488890910f6248c1f084710d321a1c07480f1002e0b9c1f3832d09a61fbc8b18799170e354410582131256535449443e78d324efa196c5ff1259005e34c87a10f461e948b1879916aa1fcc4398b871aa2134c37c820d04260cb42fd801682f345aca72406b80d63cd456789ed09860f840a387e701d63d0c68a87251da901ae0bc89d3148e03bc0354179861e0f8424680ef13de051c2e181791e8634541fa95a087c339347478e3919da2f841d295490ea909de890892f13f22b8c56c8a51028e549c63c8c8c84eb141418483050baa49b4946884900863cd48bd8111061e4dec4e94111946a523c4f340258dce1b6c2a581cb01e61414184921302220094186824b8baa4a320bbc14719550446890892f13f22b8ca71806b828e05da012c0250dce1b6c2a581330a32145c0f38111060a046c35380f30612478c28286e10da61b9403580b904960f4c0488b39082a12a41978ffd28aa0b5c33e80e1045632642b4424b8db6484c96a80f306120c148a88275159e29ec4f6892315822b5c0a383c70c1e346475c824b297d09d613b828d04ea29f453c8d5715090a36492892d1aae248213bc9ef13d6355c4fb4275852e03bc46b925322fa1e24138d0d70c76491a035c34f113621fc455937b1175009636d921325aa1464373854b03ce145c28280f30dca009463280b91b5a106c45f88bb116a11c487788cc804b146437386db0a96145c0f38111023609dc09d400181e60c2418286e70db61b946db80010a82152c28b81e700d6484c1f080252242279c0d6958f14f506b6057811b1bce3c9c941812f065e06b2012c6e5060a0c240798db700021b6c37385410a96145c0f3806b24260f8428291e304ea00941f589bb051a0f9c1e990d90c3e26ec18686a701e61b84369827105220afc9b143e7994221243eb90d90c3e26ec18683090dce1b94895841504e20d04148822f231e569424c9598851b03cc18486072b36454414683e705ca09c404b8051205e0fc481d43eba45a27e457194e31bdd0f9eacd8ca107d621243eb828d07ce2494961892287cf051c5678da513dd0f868f18c65017236b41a7887f115622fc467912b028e396c45a828d9eae0f9c7a840259b6e1b6c37380010a82152c28b81e700d60c14079830923c609d4088811b0276009413bc277003e0e1c034427782360c141118db500ce011452a822f0ada0b3a012c1e7063e02e48698079004a0d3caaa91cc84eb046c0f38de71e4e4a0c097832f04460c7c05c90d300f20d3ca5a91cc844702bc0d6cffd1d7d0446182812f061206b418f8c9f0516443414f8110835b04bc08d83090dc21b4c9ea90d322ce52cc088ca0725c209e2035c6e70db600042a585410a0a0c1407983091b6e0c6c0358f7b261204bc09481331e4e04420a2c9d1121e03bc51c4111a3c604440a2891113a6291c52280ef1bdd05161878f45210235c4187869905321c5437a80cf03562f8443691470f321c9415b947f047a41dc59c94631f92050e02b8587179504468f18a7b1226279c53e80ef1caa38fc7548ca9028a050ca31406b8db60c6c373854b0a8214140358913146a279c89082950d2a04444dd406b80d6294448889d30d2226ec14b8111a1b6038c0778f271e6901ae035812f1e4e0c3c80594e31d2101ae187904880871d2c4894001860a03cc1848db723c60004021811b1d7a1b6c90982b100d6148437386e10da63cf41118d1d048e3c9413b81ad1bb606c4088874d2466210c3098d2e835b06b479e4223826604c478f8e550196537a0d6cf4505823572021c30501e60c246db91e30002148418d8f451e7a1b6c90380431a3a04ac0998c0b02623af478f802f008a06c46ed88d31859010e12382411e4a3cbc004c5a525dd000636d86e70086337c2a28c09028201ac29080f3060a00040f681ad08622ce477f900f17c240cc3a9871106360ac418f828b051e402400490b50c524b8a0f6c11b063506b6218900f035a07b478281af08520a343fe95070eb907b6218900f035a03cc18481ab17c21d343aa9147244e1eb414681ed0446541c6ca813320d1088e21583c9218e1cac21a8147111107b65f0874d23ee06ac067814f28ee10ac86384350032008446e889d020e03bc75841ada0823b7c0d7885c80031b9c36d80430a8a148407983090002524c1388275044606b41f083f7122e07b4820885d1dbd245e7ee8ecf10bb133c214929b17c107b60f6885d0f0648641238be10ebb34240998ee487ef40cc7e98eff03da4cac5f043e18252049c82d81ad1ace016c834806f099e10a42204223a11241fc81681af099e10a428787fb0ffa4864a838be11ae2049c77740018db61b9c02185450a4203cc0009089035e088c7778be116721d5483f87ad051b133c214850e844704a482440018db61b9c0218cdf0a8a30240a080f306120c14111800127e20a341f08ee5024241a476c84cf0e96245a1f0d477085241a2146c00101e62ce482d4001835a))) (q (ReplayFast.packedGroup 6 0x4602195c6e7060a0c2407640e78dce0c1418480e701d907d62a989dc81db038c48989e701de34dc53d40e78d2a1a0400080f306120a641fb951f03ea0e549a194150d62246c3098849108e1f5c3ca84350576039c07780ed13de22644f989eb08e24b0c918883d06560d4c4fa41f5861200041fb951f01e60a6434a86810d62246c42488470f3e1f5c3ca82bb086a039c07780ed13e227bc44c89e9028e11c4961915b05d620f419585070a1607d48f64435861224b21fbc00101e60c2407183050dce34dc1588ad1159e248c79a850902ed0fd616e813887e31b9c36d843123210f9e18f93f084db09b42c543bb8c46182c78942bd8052007c08341ed9bca2aa2035c679269d005e3088613152900063698305000201ac0f683350db61b84373830901e6005c79380e32506379c15e82ab0f121e4c3ce88530776080c4978ae3119e0f9a1ddd26d22410cd61498295052e0eea15ec1ed00d6000418286d3057a0cd41498295077746c451a43358db61b4c37086e7060a000400b82bd22423c9c071806b22720cd454085cf0c2a499453b42bd869e0c1407980011e4e038c36d86d30dc21b9c00b806b03da4a0c6f3829724a61e243ce82bd07762b8c1f3c147247e470c1f0d1b1065e3ff21ddc0011e4e038c035829722720cd41dd827d0ba2184c56343bb8ba2176455c4335869e16cc00092831e4e4f24196c3652a750af618486e7125e44e415e89290d86176448f42bd8b9e185448f827d1241080e348929483db07b4000866b25060cd436d86d30dc21b9c182830901e63c9c6f38477057a0cb42b491370406533428b9283066a3c9c8828a55180e152c1d9812f1a650cb633584770d863264068940e857b0cd403b8023015e02c41a7887f115622fc46388cd0ad218e40a386290afa3d820f6c0012506153403586db0da61b843738305002e0d04793855f01c607b45408aef052e182c89c41ed8d0e038c30888410d96205c3c985730b924c72035c3050db61b4c37086e70002005c4fc806b0ba617244f486c313e501aea5f8d3d0c2227ac87289f2802f4a0c79384770d3e3dec98487cd1e320ec419784b714aa14642ed85a50b3a3b04aa58e17057a484c09782a50a96008c71b829105c5000637386e10da61b6c00b8541000227b4035869f1ef64c242d981ed298e0ed460f8c1705cf176c146cad3041b184496641ed82521512035c001002e1b6c373854113da01ac5598ad90ba652fc0a4c60b15ad01ae56c86870886116c560861310821c5ca1d838d15a90006182830901e6000400b806b0d0a1b9c36d85450396150422186e10da6052434f8f7b2612484c2d98129298e0ed460f8c170bb607b4106817915022a146188a34841b4c4c49686231e2507b634289f713e632744f44149860a0c240798001002e01ac37386db0a8a072c0a4820d03da44844fc94e323061d8c8b1945283db12f453b89e902f3051c077908e82930c1418480f30002005c03586e70db615149a28179023604a408b812703da0e340a442779076212c6c541498db61b9c00085410a8a11646048305061203cc0358179057218b436d86e700021504182830901e601ac37086d30dca18bc0a486770cf219ac60f83b5075e09b42b49137040634ca136cc99042e164a0a4c6db0dce150418483050dca052413a83bb1b4209b4977829084eb4f245914211876a23ca0bcc6db0dce15043729129076a0ebc1c6858b02931a1437386db0a8a072c2a084431666216c42087650fe61c5c0bc8149125e50ec4954149828e05220bcd12128762a0a0a4d52718d237244fb406b8dce1b6c2a28541124a29f44f7829700d62b8c25e8ab5268a0842035c0ef14fa1a7c7bd9309242604bc09481330636291ca2984b7061e1e441da846f19da1f7455a839f092d005e000806b0db6484c00b80f3061205240bc8ae3124a2b3c4f784bd052e2ad422d82119586184c46b417982921b6c035921325aa141418481790cb611c456c89ed1246051c10884d704ea203463b886b248e17f456b42758db601ac9098ad90292141413882eb0f4a21cc92385f115ad09c62fc8ad6842327b436d806b24262b640a492d50a0a1fd43f987a510e2216c63a92470be62b5a0bcc1490db601ac90992d50a0a0c240bc8ad913da248c3488297028e1f6c26a87ef0fea208c3d28c750bee2b5a0bcc1490db601ac90992d502f2005a106c92f097a247a0bcc50500020c240bc820d097a24bc62c87da841b0c2448f87db03e7182c55e417981e6141422d817903a7184c3058aca82f3116c18487db0519052636d806b24264b541828001002e1414079912114fa29ec25e847114ee116c53c90ef150901ae00b80f3060a1414000830900d60b740a48913146a279c53e8a7b02221a64343829508e21e2486b91690e1e134c37885fb15090526290814902f2274c5238a4501de051c2388b0324a505e6354830f03a62b3c45c89ed116e130c0a387e302f2143423a84730422083438141d3861e074c4f780ef1b3d074e0a3847102f105263a5892512222424491868708e21a6414c86f5206e21ac3cf87ed05ce0cb4269406b8a0a1b6c28c831b0a72478c29090a100d644844898a3513ce29ec0888691052a03bc89c878904e24a52035c06b02922b8c5678a4713de0c3c07781f28293051c79b8f35061e11c44e984d501de) (q (ReplayFast.packedGroup 6 0x51c0bc94530a4a2c343c440f18912005c00080f30612448449781471d4a338c5fc87ee81db0a34138801701e60c24182811101da44840a3892e81db0c1418480f3002e09c414681110db61b9c07681472426244449582271bde03c434d814b052e01bc2388687079224a47b8891f08a2073496183450532203487487972a410a6636d830901e609c414686e7060a03b400b8111028e182c49641cd8fae2014284852a81db484c076411189121b9c36d81cd0f2e044490983eb22410446238868701da0a5c6f780ef01e203a4284892b122221f4671869b0fde208c11385570aaa1cda076c91301da04443ef88ea851b09c400080f306120c1437386e10da61b6c14682e713da27bc4fa89f113ce0bac238921313a60a6434d83c913e63dc44f4845109720f5c9c68ce287af14244f743c98c223712173c82924261a7c60a82e7201a0ec452a43ab8d062f4a175c9ef1212051c4f342e78d3e11dc23942ad8d064fea146c01713f109c600b828d13f2000400b830901e60a3413886e50d0e4484571814705ce538c56c84711d4a338c3f787f322c61f6415688eb092e082c84a843510b615c457842e7802e0a34890827101e62b8c0a3800115d60b9c308861315e2439456642e7a2421a1c63b885b10b21fcc52f8cad0bfa2bda146c271000203cc37386db0dca0bac1d583ef05ce1a8c35e85db0b66051c14b8a2b051a494c3c4879122d21d948c1817b00fa0f241068ae487934284292913919c6135426b846f078a0f5c78c9347096e442c20d428d81c603bc69b828c85cf0fbc1d5827105d603cc18483050dce1b8436986db0792038c0778d37105216cc17343c9828e484c6f792530f121e7491f8f35214220a42ed86a308ee0f2469b447397063c6425b43ef87561a8c18286db0d7a16cc2ed820d15010eae18289e70db628ac4f482eb04e200040798309060a1b6c1d589f307c3176c41443ab8dce1b6c1f086a30d7a16cc34189f10972184422889ed101a20ec60a87bb102a0d042bd824707550f8636d81470dce1b4c4f883e113da0d2c28484d087c330544148ec1068216942d9958b227e08ec79743c99d8253dc2d2958b1e4a3cbc11e81311a390bae07986db13de20a42d985db041a2b72138c6db0612005c484892f105216cc2ed8177a6264b3449440e588ee0392075c6952529039624f83351e29005e0bb801701ca45f42e9827102ee005c14b80e501d644e49e583c905d60f5e3088ad28793184455c42eb82ee039400b92530f121e740798309052e44e437386e10da6305469b827d07ae0f241f0892915ba23140a382e9061a0baa1f0c6150c1a2b2a1ebd2530f221d943c49169052e44e4184869521b618444948add158e051c8c1817b0a4a0fbc26b43c99496185452140eb81e60c241388177002e0a5c07286e7227203ac23b86c3280e184c55840eba796494c3c4879d22d20a5c89c8acf1246051c075427182ee005c14b80e5000203cc18486e704e22adc56d892711821b0c0a38ad108e2494c3c4879122d21e743b287dd18d21354174817b092e10a40da8c4484e30004572861102ee005c07290f6802f0f2423b8177060a000413880e50dce005c54685d307ae2a8c1f08613280e2a4a1f0c68124e10f5e3089424802f11dc13e86c3002e2a8c2e49424879305dc182800104e20c2448c80e50d021b9454d936915160f242d983d71546184493843d7860a17745528693154e38ca1e4caa70d02203441d884922c61f641578ddf27be082c1a08593154509c6138830502ee03949e58a7a866b0cbc52a4271860a05dc07286e70dc21b4c138833524d628d219ac30501ca05dc36986e10dce09c499d88ab07922a0c34990db066a34dc07d810319322a043068a8487931b4c37086e7060a22ac1a9c47728320cae23b8d372a760cbc24f4271915611dc25f8d37093e29dc1a0827d0d860d7453c8a812a7618542db940b1506506451a4177860a279c00089f101e627bc13880e5028e14240bb89ed097626e20bbc50911361b9c37086d308ee34dc24f8177061a0bac18789d285d7040c23b86a707c20cbc33c8e032a7505de0bb82718612242212cc86729b1094e06086ec839b1fb4a5240e5839a0004072825307ae27c2129c00101ca27c407280f313de0cac07281cd13da0c244848147269652920e6c6e72839039e00c94f881cb038c3738d3708ea0004079830906560a5c07386a90d0212345688acf1176248c522814701ca42541a98ad50b8a1a4c35788490f3e1fb440680eb85d609c465640e5891a2b5c195800101e60c242468ad1159e248c07580e509320734239865318e2051c07280eb116e22e414b868105d6094c284870709ae1e0c3f990eb04b221c492341cd88e6194c1848923028e22dc45c82970d02133456b83c918e20bac2fc825322661c1c0e6955289330c24246832b01e62b3c491814700022b4424c88490d520c248b244998fda23da246c0f3061203bc49284710002547c23a832b052e1b94246820b093216cc35988490fae4b0c1a08da10abe24b4915892a8933164c92f858d068224ac2a686930cb9123618480012a3e396419544758656000418484750912547cac685d10426339a23ac0e30dce34dc6d88ad288b31a4c2e286ae886b177492f43538bba0d4a1fbcfc304763fc21a9c6e10da61b949e4914b0abe) (ReplayFast.packedGroup 6 0xf444d04457932a17fc22b89ad137e26844e18c3b113d115e25c899d135e26cc26684568bff25a426694048bf717ec4ac8955097225722fdc95912aa0f444ab45d9857e0a92142c0f5003a482c032801b00324954099813100d6075428381f10dba1b8433386df033e0a142fd828105f62ce40b3939b0bb22ec447c8c4918aa31441ce89348bf749545c086e10dba0c8e0358282850b1b7c33386e10dba0c8c14294d30bf646d427292fb147517ee21b953329650c8e17d91b52762564c2889117083d03d692a812b026604c42d7806b03aa141c03480a50156030c19180270906004490584b71ffa4c0ca2a80e10b2e1b7436f80f50506107c92c85d9007e32cc3248cbc8647075409880690186141c05380a9014a4954099806b005a08040ff822d064617ec3638c430b2d17ee13c85ad03e22ce420b85ff0b2e1b8436f92bf0bf517fe1ad810c8bf706542ec8bb1007e23e462845d997c62f64007886f17ad0c8e0ff8279045a16bc0f8866508fe12a42a1823916ee0c8c19092428647150c13c8323049e134613c88d309a224022dec427085a10ac855424faa6a3e2c6e94239832a05348cc41d58a0e01ac02583b3065e075403480ab026217641c941d5876607542fd83b30096548c197850700d60e4c25a84ad016202dc091811b0472454c547918883ab0ecc025832f0a0e01ac12785ff14aa0e4c87d8ee317ce02c405b80b50472009c1009153290e11dc25b83210d3e0754326812d1ec616f41b98b1920de412c37790728b7b2fd49e4865d138227144b685bd12ed1976a9a94688c9b45c47939581027117fe1d985fb8096141c035954d065e0d542d785ad2a4611dc2ec80fb0bf64624016932f00f201d41a782792052224a2fdc35b286917661aa8d3724961b8c92f837e8b9f0004141435587020df430b925e849f012c1d98069065e0ecc353804b2a4602940558ffd07260b4c11685a9049d01ae02481f7123a01ac0348011014a02a405588350d4a141c2d485fb065e3ff401681151b661bac8fa945884db3c1c7d38e2b0e7a3aca127d1f50dd5052e0d281b11f0d01ae283806b0262052c08483b303ee17fc97792790d610896311864c821f0c1417d406b8b9e07dc32e91d31da24bbc02482330152087c2b580af056249e40a5810907660e54105822500c2086430c8b91076e26f435894db04da04cc035912901925504087874d0f6617641278649213e3abc857804109220c9c1aa424fa1863eac8488529049d17665b786ab0c8a42b4842903f08561762355c6ab0ef5173e37a865d25de01240fb82330152087c10c86191da202bc158927902960ecc5c883b704da032408792190c8642ec21385ce8deb19740fb82330152474c5c883b72192192485e44a588fa1292375cc1d26b9052e1d981f70a0e052c2fd81f700924bbc1198115043e02bc64c94da8297141c1d981f70cba4bbc93c814b02621ac20a5c5070cba4bbc4de81f723a60ecc105822500c2536c33b84a30dd6190c77c8e4102962b5457a84910baa3c1a0a5c14b0d261dea375cf091df63c34721849115aa171456c46b1a7aa536a32ec5070bfd194ea9d84a2849f069c0eb824f0ede1de43be816922f6214c9008b8724da27e231cc5050c72149476146398c723c0231dc6d70a9518b6363862c8c73149c762462d8cfa121c242802c8c0f191483645ff876607dc2fdc049043e157ca6d45f98cee38722fbcdc11de2370c1f98efc8be7186c6d545f182120694a8581b31e4117760dd81e88bb306c490e45cf80ba410c3b9908a8b87012410f45b781ae4b822bdc54b037a15022bbd2e123ae16422b9c41118a515b6027821e84af07bc12b45578d0e50ca2aac5e110a90c0e6d783028a1b057c285c48701c1141e1dc95550b4a00ac46880a90465137e0378bb289af070417a8e5689a7029c05a846a89a323e40218d2c899b084c4c440f38a9e084c07944998d1a1e12246d05f1c1a415481494fa88eb29548944473897a12ec4cb43d787ae3e8c291947a8023004403443ef8036019405c822f05160bfc15243eb808e54521ebc52528f500ee75a90c5214e3ea471790bf0a520fcc01d43c98c8642f21a2c31b28ce289a14cc9d513590a3626f92d922121282138c66f0cf216c20e6c0930c364e6a0bbc9cb0c2a26a2079c5bb0aed03c6a0386771a4d03b614f86ea802f17349664001851a09c400b800101e60c2418286e70dc21b4c36d86e501da29fc56d892715d62b9c0a382e715a203bc0788ae51ee2514c07784710f121e448b487650fba31a463e8497078a01f41a0841d1a4103c62a782130b761844a8440ed81da03cc36d86d30dc21b9c182830904e2005c57182e7159e29f456f8925051a484c523869b28a61e243ca830f1aa103b600b80ed01e22b6423b827115ea1b9c146868702ee2bc42da8cbb2a5905de373801704e203b40788ad915ea0a3434386c3157e16fc2288c591e26052e3108af681e31b6c36986e10dce0c1400b827101da0b9c91686db0da61b8437383050612005c13880ed01e20b9c53d814715aa0a34522869b029648fc3d087991aa1052e13880ed0db61b4c37086e7060a0b9c79a40f1925e0b9c49140ed88e20004184828d04e20c1436d80ed097203c434f86bd0b66052c0888ddd1ee205da0a5ca8314ee484c7b88a3515020a5434d83c88223)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14324dcc11708e92316462827a9367188c4fb49af90e639da4cec61b093126662af86a308ee379c941836504d9265e28c94cc843b0874a1a4977974216c24b4c365225d257e184923a92bb0d8c643495781fe04ea4aaced104f524de3098ce0926b37840cf4921805a326460e48cd89062332285c0f90a15247614d902a9233182c3098b36921f11f4487463b8dc618ea47bc02b11ed09d630c8274922f160437548f78052007c5bc861911ed244e05480b708d1243ea9d92de91f3087408648f3982a13c447984b691ef0d3c2d9916d1932162a45ac36d116923ce0e486be91bb03e491748d1a94612ec63948cd8d4e505a462d3cd04fd23067fe91b091731a9c23b886e916b16cc9f0834f0b1619dc2b18652915f0d3c2d985930b1a0de464c42638cf2098c2c648ad8276094c09c44758ac211d2455cee3182e105a44fc0ab2afd227630783c727b51ff673b87fd1e55224e71b827a91130a6caac82d690ff257c4d793d1137d21f69f4810a90f74b6c21c887388f213c478b486f8d1a19f436884a090db37440164861862a0c5c05c485d80020a0242dc4fd10a6128424f83612a75214e27e847b08fa54ec1ba84a68acb159c2b2483d9c9e04da2b2c6770aca54ec250456d84f615b413f4835882a407c20d48239bce0dfc941422188f208823fec35d2a751fd614f94008a17056c28542218d1a1b1c11047df89022f6a3eec62328e51f6e2888a148f7713e42a547ad90c20e3c77147a586121e56049850103350ff63d283fd1636295c54886830c221eb449b81471622216418790d70f3a45d4282879529c91eb68b887a48f2b050496d43fd89b61e520a3c14707f91e9658387a11636295c54886112a32188c59047a381de4a523d0cab90b921e5655c87858c2252fa3c1c27f226e15b2134ce3704d11df69b782d88ef71a0c72445ab815216aa3bcc0a922291dbe3b7877907d20f947024779a09e0fcc70346b18d621dce93e83e507e633623b7ce0920b20fb4828472b86121caa3aec1c128e103ce7a380f28ea720744ee474ba396207239ec3c711cd1cdea9f8546802f184400b472b8c36024c1404715a14e425c2678f4c8e2319ec64047078bd616322facb0b0bea2c6a37cc36129111bd61168bea8d6345bc66b46ab852a038c94a465d8d223132326c61b07b517fe11385c1252517ee30b956e8bb313c471145afa1e605cc66945a98996053a2cbc62113ed03ae14a80ea8b1f0c2404984d98c360a0a268c3090c3238d2266cbfb29d1123630586210c95115e1238d4c87ab01541ea44218d064d821f7cb6f21210fae228844f15110c8e2f0836d0d7a1b5c36c8f388607178426c85e10d7a19ac2c742cb8c264512136c68b0d9251449a9424f8d1a385c24d95788473158c0fb858c84634c8413c41f1808e01a20cacc3b12b900ee01d88ae81eb03d40b8816f1cc503d6007816d1bd5019603b9334807722b40b9816d1b950046008822f0562495401d806b03aa141c0f88065059603d4060812d037601a45bf801909b602e4210843d1c1a3a2c773906f00da032c0d9924081eb16b4032835b002208b401d85a90b5e01ac0ea850703e203d40ca8b7f041b136c64540f580220194165803b0271019603285ad0b5e16a401d8011045a0e4408d8df101ea199c09c8195808e0fac052806880cb0044117803b018201a400c839119f24fc2008d2550a0e01aca6981d503e200ec5bf84db04f2019400880471d1641546eb906b0922260a032c50700d607540f8803b00ca2dfc26d8d690b5a03d492a94d304f216bc00e918900d211fc0618b39082e123207ac35b2605019605b80ab240500ee03581d50a0e07c4098813324aa03d400e801b241608e433d803b29a608c413c80b308fe12a41819199032a0b747bd84d116fa093a01dc239025604cc09882b105b600ec92a85ad00d6075428381f109b609e41368dd709520c8c22b8491099900ee01d8001170100ee16d82b1047203d400e806524aa04ac099813100d6075428381f100761b8c141820c8647003c03683ef1d6e3904734842d2061083626d8dd7041900ee16d82b1241649540958133026201ac0ea850700760c8c5c044db8b9a4b72106c4cd04da136c4b1820d1395136e25e89551b622662266c9b512b236c44d743238dae495419144579c363e5c39e8ef887df3c2c7d48e2f0e7a3ad21e8cfa90a5242fa142c4371f6d00ee99086730cca1ba430485ad0b5e067c253825103e24e5c33d846f05fa0504617854500760a145c0953f0e1a0fbc42c880107a2175c96e8a2116290fbe7ff8df304264b721e8d32328d10a163048b810a8a54fc136870d26220f5ca5f92cd16c500ee2a28609094e2e04a9f870d00763ffc1f79397101a216c42487f3050a135450a83d087df386477b8f950e7a3a6a1e8c39d16222fb45874285a2ca3ac211cc507050a0f4411c928529a60afc2cb43d18b5e1b6c36983d084730a142d7850704721b3c36b83d18b2e1af415f82dc84730a1407a801d003204ac11c843716724bb443085970a3a55041f74239a4aa01ac14085ad050a03d400e920b00ca006c0958133026216bc0ea8507021a165c15f8231016612dc1e88c41033e13d411c43d1857e08c405982930502128c0f885d905fe058c26d8511083a11944ca85fb08ae17fc1e8898108960f2485d43d1935a) (q (ReplayFast.packedGroup 6 0x2a5c00085d511120c34a5f89190d261abc42390d71ab51c1e30c8d330e0d35fe982827a91a31a444684a03ab4a12f45014d69816e46324a3c6770ce2251a468c8d124dd358e2c883bf0b193576083813e9ab74cdc48c49af86f20d944604873935e39dc795833110e5355e23b8f150236295423a83651861355670b85769aa30a74aab4d3d871e00b269dc4770d4e046c35f4d33823611d254bd4291b9d2206305888092d329cc4b448818c262a5a356c0ef11024c5c35647bd8c161ef2697c60b0c2624f2696c61324dd34ae61786529a4f50a49374d219f86091c6b34d1d8c320a0a57fc60b0c262bfc25f8b2c9a331a8c5514d159f7a08ec7f44d139c9e030409c4d0984f62c74054826a8efb1df48f54cf98dd2067c0f186fc94c73b445314cf5897a4b0a550d3b31f79002e70a908d205a41fc7a28f5f00164202316cc990c592a6654c83c7154133b603c807504f1335e1718cd718ca1eea675d0e125ce152a674c13329b9339e5bb936f096d338661e92c7026d2cd659a8b59078e2db266fd18702c5337636b8590984344dc6104cd9878e1d2a15bc23b056d17e633c85f88ea7153c407474ba61a1d2c4fe45d98b7615447fd8752894b176425241cd8a0207324dfc611137d335e171912a94d3182c7c845f594d220ea1a4c3490be909563418254927311442268938999337546f1800e997719043004961869a2582658cd3f1b9a152a657c02d1eca034425b4caba852396a328c65118e132a62a7859897832f0420a418fa782063a650c6832a55327e17d8321193b0bec0e0914e9677188c59d4c97a86207a2646c4b5027910ce21985449917290c1878a7899031b9c372841f083a134c06191e098fb4e8420e4c7b875a18bc8e183ee98ef02dc9cc4b4d89024c9a1f7c5e316320fba1a4c34918ee2d3263cc5111a2531de1a3834b16690d261a4834b164d2c068668b0098eb1bec3604c7394aa531a638c683275131a6ab08278977b1b4436386cf021a50d45de4c05980a45620a3c14714e910ce219846698b3152c2a1851929fd310e1979148962f133c6c443a398862c5c1d4839d074635e22d7c5af19ed1f7e9a887df005921d60cb88751d293136982935a85230e441484c4999d208ec6754c43962e310c1cf83971b21310e6bf83a521390a4614880b8987f00a41c04c31893e1b8c2c84b1798622c5c1cc839b1b2d2c5e6c683a121752c06580844f162d253ea15810d23e246b49e6414796da253c5578b5d0d06051a61dc4fd083930c68519099074e35ea22bc4570476090469d445788ae3eca605c055070130161208c04977b107c1ee482f8c4620ba5d8c3c92192191485d4bad818a11a25b0d2b128e51f6e353811b0fb5253636384f52475230664c88c0910b4fb435744a598f622141b984fd0c2e4dac9cd804f094a253404a80ab017e4bac8af48e9a0722e8493443ad875a379452747bd8c26296a3d1cc3f012a117c2a543ad977a0eb44c646ab80f21a5603a827e875b2ef41d689f70d561ef442982950d2a17543d1892c8f7b2ef44fb82950d560eb434a85d50d5e4a54424917b0f7a23a40778bb091d3252c34a85d50d5e21248bd8bad13ed1ef634a85d513ee0a5494a80e324951e8e3d18ad68c2b30f4abe9260875b0eb43558bbd125a1a542ea89f7052a4a5407180ef1e4e2b5a1d6cbbd15d21aa430a86ab125a2b2c34a85d513ee1abc14a93d1252a213c4288ad701c61ef44058de91bae2af41a084bf2366112c1d681cb05ba018409f4615977a2b2c57786151c8d23263088b608d572ef434a85d51192078c3558bbd1596184c72348c9977a17548b88ad715d212ec34a86ad1092213c38b816b1192232c428880b11d22b2c184861b0126325c32b8c3115de11c457086a9181530c640986110aeb2f2c2ba48e9a8e623a498094cf035247a2355c6ab200d30be03c8075050130b692a8d42983b09f460bd4572505302e28080010d8e1bf491d405980ce0162602cd631ad617f46aa4bf9a4aa0a0a5ecc101060a4d945ec953a90a722144a68853280d2fb631182ca87f70f1c1fd4beb860a2f622ecc3730bb12f661508261229e461c73d4bd38c2e496c72f4bcb8416163a355c6ab13ed2ef62ea860b25012ece13089ac97632d2c5d6c21327b92e3e3408b818c16203259bc55f11e92c8e2c391dc9637089c4fa4b15a3ba4cbc5d64b118426254a246c45109192c3e04380b888eb157c23a47378a021cda586c60b0b892c1e4ae8cae8ffb21e43fe46f58ace1bd2581c5191bf92b3e2f08cb092bb15844ae4aa7a446006c98586d30da21b243638045008e449a552c68310752a8e3649352953701749834a958c164d7a549c5cd29092a460d78f10951f0a8c6ce4a8d83523f32545c1a91809236636388d88bdf18542f74a898d0e4faa541c61129892a06a3694b88b8b1714a5f499b88e6266a537d33d171d26b6a369478932718443058a6e88e7264c23984bf1359297e30b858c90f7426432290a490e721cc1ed80b51f3a21ea52bcbbd00aa0e0a528c67d177a126ca244a3b811e016251cc4ef09f22ca21e4c6490791279e1b6928293bb1b5c36d827a93ab13fc36144998c12126459949d184c208224e2cb4b16c24f444a549c3827e034409e42718cf619bc001827093831284aa1953a87130f0c1c4838293774f0c5b0450d8546) (ReplayFast.packedGroup 6 0x229c5918e951646078c45381cd1ba9229e28088a6839b2c8c04985010612186407c819d01b2056c14181cd06d222b40f18501114e024c1848619025e06742c78def1a5a056c0ac81cd06d24d9c05b93bd22f13a562c78d2d8126140418485871bde4ed40e64b2383c6024c28083090d1600a44ae83630ac253c46dd8da1085e2dc4696875716461bf2696c6c9224e04bc3844b238bc24d9c591858e962b37bc2c74aa588f613f418291eb1a5a51ba112c3c70449115634293c6811f186c22a808f162918363068aa49d131a64187941e939f182c4e74e858d161644367867c9ccb1bec2a18e651ef53a064f48e6f802e2ae2734d01104823632732d2d121421a7c24091e69cbf1384a644e5b8cee19e40704e598b6a27ca50cc6831431395627a851e990f32646434e51819a39362678a908f8712443e14d0d9a1a258a725c9cb0426258a5bac01f1c921b2470283c516e93926364925500d202ac06191ab1779391e0e48df89c871a74a2349218d162482720c25f04c2526c1718b149c7f1b2c9f9926e9c6713e42a24e2f8bb63dea52fca5f00b138b60608c289bdf085c10a802c81b707ec06d4d739bde35166b9824d04863512714c0bd2799388e36b8ec89c4316cc42a4b119622262270ec5db2859386602b81549c1b05341334e0b80ea01ec20d4d0ba0fa342c7094e078952450a2fac6110be9334623b836506f209b2079c0f319a1381618d810c9bd71a2c6f54e038d0e4a5a3ffc9fd0ffe3d02700c4ab096644da6fec4af095244da4dbcdf3136e4b4a6fdcbf521a937ce21183e5253d37c69b991ea987f006c61f4def8b5e010a6f6c6d70d76164a6f5c61721c5378e3508c749bb3017c6ec4cfd99fa3e8c3228faa9997332c2314ddf9ba611f47d746f984c21be26edc5771a26376a6ecc1ef237103d607a8f1d01ea37647294ddd98ca0a0a6edc8ad0b210cb6196849e9bab4f240168217160d24e649c89329ba718642b182150b2111f633b8a7308f9372e92a841691d714248b988ea9b9344dc4494dc7870e54ea6e2c6250d2e14148ae47f58d4e1fd26e1c6211e252db65b68b35261937060778a2e9b6f13dc487847d06ca127a253c4fb02020dcc2534db386da3eba6d8c4f706550b2e2df82ca9b5f013c9f74dad81e201626d5c35301c936961b98bd29b47182c4c64d9f8b16163402b86ea9b3b140430b920e8eaf14043ab437786c60ddc7fe4a198d0a1a1c50c4d0d936a03bc48343e78c462812170cb4f016202bc056807b00ee484c36686d90db60b8445283e6952b2c246868a949b2b3a1432b877a9b13022c0634c7d842627da43ecc7d08c50b3e350868910fa0b3a541c5cb150530ee0c0827e8b7316e434186111875361631186f30b963f82251cbe906fe128a61dc4512acd2a0e2288a82978313f45e08c3a9aff392c7eb4d5ba4aa1bb4061841e9a27344c09d4d5784c2540a6a8c1bd0d7d17ce13e84fd01c90dae048836b0be534b633d8dd09a5723b44fb4223870e088a684c67b0dd5270623e89c093b713ec4ed4ce580960e02047c501011e4d02655c159229d2d960ac80f903312d36abc8b2980564d2212bd29104ad211604883808ca31ebc42245c98ad617222e8c34b19e917262e485d11236082c67245d18ba2246c1058a030ca123462ea88d095ff00041854acf9a120a0a24bc34d092d2ab607782af0ae24eda516c62513a9283e2659150940718443098a0e93ab16eca9e418f8ad6063a4e8c6891699233601488cc8df3159c6a8447b88f61be24dccacf06450b9e34482e691e711dc4794935a8ca24d24a6c55f13710f5e28283d6927b0a745564937897a1ab248dc5d500b2234634886b3966649ba328c65124dd0b2e31282ca822b3b748e74059875a016454b86b30d16157c5398da106ca045430c8ced26523ff4a068b37021a46948b88c5323e11ace02c855f152e368430c843500020a0c0288bf688e70c244a6415580a20a0a08ac6c710f211e49344059927a1acc184861908e60eb46ad811512aa33b402c4115927a1acc18483ad08e633b408a86a90dfa25341b8835f1ffa2344241870702aa4df2468d16d07624f22383c6a7023a120c35f46b388e624f44ea81150baa23446554473927a45c435481150baa24f437e84730612253448d86b310921f5c383491b95fe52fa383c6191cb62464349870706824e4a383c9372586246c3098b2888e750a42398e5a822b24f48b883ad127a1c1c54b8309204a274430c8a0312aa01666d085630cd619e4184861900b2326408a8d2c80b3023407f805894070c2481281e306e20ec4a168c99076623724e8c30709f6078c50189d11b42326407f8d2a93a3186414d837122da32644aa89d094070c1c14d815901f2045486f80e08e0f24f41d685d50e0e280c0f18f63145a2d92383c3ad0baa1aa43838caa9a570c1c6dc819f02b2023464c493d8baa1a04996893d08ee35fc695942915fe0db46188ced0ac615843294d2b927a355c1b685d50d66212423b86c30dc61b9c6188e510ac6158469594289aaf0eb46ab893c9aff24f427b86c3127a35fc1d6465388ee194a6bfc4f701c924f61d68a9700021a9c30c85d50236356ca5f8937123224f42c886790ac62554696cd7f05b124f62ea86930d5e21248e587d722f64a8c30c8341276e09ec07782511a5a368c49e4d5b875a))) (q (ReplayFast.packedGroup 6 0x53a4390872524661db404082ed291a0f8c3ba450f89623fca276c5d5098d00967f88fef02020e540128ff30a4610942768f6f0a1e3b4c0918d4328fe304c393816b0fa60d9c94f450f83521094291850f1e52033c5f08bf30eaa05ac3e9836708a5143e28783671536114a287c16b030a1f046fa44ed9fde00947f984251fe2148c0908ed30e6206cc7948d4f0996143c09687fb09da350a398cfef02423b4c5f091470e4a51fc328c12d1a8500960128f6f025a00947b784b11da63fbc6a1947f0e3e1f143d787bf115900963ca8fef1fe214a40808395004a0d9c3988f2901a6070c95e865102c51cc67f781010e62350c7f88529072a2f843aa87e90772131c39dc5d51fe900960d28fef1fe205ac5d4876924661d1c6fa8185004a3ca2398c10903961726030813c86cf01fc1f183f3163a37d2080c73102020c962f684db1fe9040608087311fe24c4407181010e623fc439d899b0c120d9c3988b3d0ad63fac7f88d43073e4e4c30988c31bea172403a8def064a48f22e4c3670e6217244a6949e8e7744e437f8293221a294a398c7310d523fc41b38feb00fe445c7f78397167a350ca3f871f0e4a1f143f384c70a5212c47b78ed3037a2f840f4817f1e511cc6354807f21421a7c36b86d90db61cc40f8c1f11a851cc67f98ff106ce3fac03f8c5d18be00dc1cf87311ede24cc2918fef10fa134c026818b0e7524ce7f88ff306ce3fac01b839f0e623dbc26381210fc23b4c50a87c512b91cc6292873100c5172606a8c5d18be157c9a843678202015403f8069231601fc0a18e4f189d05d6727813c8203038c24483671fde3fc42e48b151da62cac5a68d43152a040409e8a011266072c26087e10fce1f143928be129d200d49928174952b2a54197849d09360d9c7f78b4d1a863fc42e48b151da62cac62e8c5f0a52148c7b78ff3087a29548a48b711e522f848a3872529d200d46fa8fad00ea37f4aca4b7180aa01dc0bf80d3285e4b6254acb4d1a860d9c7f78ff10b922c547698b2b09123fac795947f0e3e1f145b8852915292dc6a75947e969b172459ec07f03e12cae03f8397074a3fac6a1805500d12c8e0918d42962b048c6a18ff106ce3fbc1d2848909623fcc29184c102421f947b7876b0352075a54acf6f12bb2f846a78f28916b04847b745c986ce172413e83951fde122403f83b90762350c7f58f2b288600dca3f9151163a1c847f6876f0f6625722e4c3951fe20d9c7f7848900fe3fd41a7810104fa215458e8df5070e54ec54a87e70e4a53a46a183b3025a3cac60a8f6f0dc614a445a85c8952b317462f84c1098a148c48d8dfd1fe525ee20b844917a1172661e91510ede2cbc2e48b2a881b51fc1f2832724521c821b3c36708c625ec54a8fed072a3fac1938489182a10346fa803d07da0d443dc872729d22c1e1db8d42952b0d9c03f842f08d125ee1b3807f2af50d9e03f843106ce49d24aec32706a122b65f08f28914f04b47b7428985123f923e3d11116991cce1f987328f830fcc59e87468f7f353c26584e125a63fb23d4c4231fd919467f684cb08461944969479589623b4a3bacf2929e63fb2171c6491fe901fe03f8fef0c8a19247fb8ff50b3e1d3a041c6451fed01fe03f8ff70186350c0418ff1073e0ea47f587cd1fe9020e05f8df50186350c03f88c318b6313c22185b30c263c4a03fcff10eea3fac0618d4300b602fc6fa803100da03147b7839f00c61c7c03f8ff3085a06a43df407f818602fc6fa80c51ede1dd47f58d4300620e7c03187212466020c794816f00fd020e39092330e3e1dd47f580c31a86016c05f8df5006201b40628f6f05c61efc0d28ed301060fb47f694a102d63332171c0a7015202942158fed238a1384171914c8eeb0ebc055832f2292030c05f8df500da03147b78c5d18be1dd42588ed30f2a10ac7f683ff21f214442314795865e029495d918b019237f486747758186350c0628f6f1fe2016c05f8df500da029c7f98525085a06a487f844102d605bc2658ce71e511d665f28be30dd11d5e2a88093177e110c54a46d38d161d5a35ac62f20e519b60ce8251271117f66e993c90bc22c4a1efc5b1087e4ad21adc11926d9095e338861904ae162c1b4835b0816495447f86490c4d0d6e3638b3911f1095e36886c704ae0d6c2c3826f167230ca1adc6d30cea19c433486730c323a141b4836317f20a0c20588ff0c8a4b4459842578da61d44369861904fe161c36381cd07c619b435a91a316e243f408687ab0eb21ea43e0897b18220d6c19382c507be1e1c3e385fd04ad1ad636386d10b0e186435a466d839a186433686c70da2161c35acb39082919b68d18b71021a1d643d487750f8230440d18b3106b617f42158dd90f0d07363458309012607343ca866d2ad2238c6ce91d1016609ac8bc466da2f219b436681cd200e0c243ca80d300ee024c345858f1bde0d8ca788dbb239e0be49bb8cfe8cdb1b340e6900706121e5406980770d1619b4337866b267e229c5838da10d6a0da45ed85ea914f45e40e6900706121e540698077012637bc1b194f11b76229c9bb9198914f073480383090f2a034c03b8def12ba1ad404994f122f2055c72086fc839b024c28083090c3207348ee911f1c160d8c453819d0b1e37bc0ac815b272245e2453c619039a47741b185011c1603e458a41cd83c6) (q (ReplayFast.packedGroup 6 0x5c46664081a6de4b248e04061800a39cc0b680611fe101be0d181ce80c300d4a54850e806b072c002813880630f8c1f4837d00a237d2012d47f0f4e37ca002c025006200147f580611da603440408fef06ce4a0c0918d43006a01ba040c005004a020494180611da603440028feb1fe2048c6a1839f02a1020621880611da600147f58ff1004a148439287e70102028c0918d43073e131c39d80051fd63fc401880611da6009494181231a860e7c258839301a21674970891b09f204842a28cdd0f41028e0028031004a0ce47d782bc81030edc6a1807f0062009422d8b1d1bea016c392876d0e3e0184769852102423dbca468f2926de12c47f980810e6a138c7f6408180c23b4c01280d1037e53fc018936f08b64ec4272406198ba317c030802901aa035c04080a31fde313c21883b52285028e0408d4300c2034c79480051fd62feca3f408180c2042405183b91fea009404080d31e523fc42908be10eaa1fa427640a380fe0094002803101a600a40518df526e22c7459c84f912f5042603f802500c2035c018808101aa00a400d8021004e042462e8c5f08620edc87d91432292028c984910d0fbe169c7fa84b71bea3f142ea8b210abe456429b851928462c742078cd704be0ff2040c0d701aa00a40028feb1fe2317462f8395072e0e740404061800a3fac7f8807f00c20e541cf81f080c304240028031004a01842e48d43008e4a1a030c0611e523fc4012852117c21d548a387e90e4a1304244865102a300c4a74806f940e37d2030c05d000a3fac0378ff3036605440968d4302ea3fbc212806082eb00c461180051a9e3cac0968d4305be132c03f843100ca041c0128521009a014c6fa8fad00da53a438f84410efe10b485882891fed05460378109004a01fc2a1813d008e22a2037c10900ba00147f5803100fe070c95e8e7b1fda132c039806f1ede04f40d2804700d20edc7f78423144901be0028feb004a148429c812d1fde26dc6a14005800a1274018806f23ad00167f88031004a148403780051a860ecc09691d70246122476981511fde150c59584c10fc22c0c28887c51cf622b20a8c00502fe350a002c06f006200940028fef075e4c248eb849b02a2501c1924151875e10c403f8466800b00146fa806f065e01540188025006a0f8c1f48fed00f610dc997915102a23fdc3208ff50762301c8eb8bf5133231e20a8c7cd05c500d6ad08ff0800b3fc4018807f28462c74518840307c63fbc7f6842302a2350c1d281750fa21f3c3918c19006a018c7d6800504de0f3462787cd1809054602a807f076601a2037c031004a148403f80c901a2034c7698f2900ba01bc0d581511bea2c745188fef030e49143aa87d302ea393c6a14175806228c47f7807f163a3fc40128521074a05d20c3c4031fda108c1ca8afb02e905460688ed301a63ca419780a3072a0ecc2668d428147034476980d31e5206ac06b80d501923fc4012852118ba317c9229219228e1dac392948d1ede04b46a194e9074a0ea4040cfef1fea10c48a1406180620094290836728fe1e9c94f40319fe200940188df5014601847f580811fde062c7b781851e52068c290816b03a21dc43e98397030e05448a8845307ca3fb20c3c0611fd602047f780311bea062c7b781851e52068c012852102d607443b5872328fe350c3b491f7099653d4319415188464ec47f640a380c23fac0408fef006237d40c58f6f030a3ca40d180250a4205ac0e8876b0e4651fc6a187710fa61da48fb83e31fe2150cabb839708a6109c7fb80a308763fa47f282e502a2132c59c408180c23fac0188df503163dbc0c28f29034600940b585210102350c01b81d10ed61c8c03180a1873e3fc2040c0311bea0614794819102d6009403f8431076e048c7698467019e148462e8c5f0802103c7f685331fe6133c2148a9080c300c46fa807f00c2102c040406180fe0184aa28d4280c300c46fa818b1ede061479481a3004a14840b581d10ed61c8c0c884fb00fe317c03080a1006a3eb45dd9381189e0ec4600417587c6100c3d4845281430ef47f74031804a05ac29080a11fd605d46a187391ede00c47f783bd29d20bb43928ff30eda529a018c4331e52061c39c8f6f02ea350c0508feb004a3fc40b5807f006202061d78cf0806300c462e8c5f07c6102404085330e5e3fcc3b694a888671ce47b781751a8600c403e802509f605ac290807f028252340cd876b0ed21b6c391923329d202041ca83e3086628ca39cc1e300491ca67f78d43077b0e947f84175914e0ef401280a11fd601fc0e581750a8518ce0918ed282eb0ecc2588174877b02847f5817f80fe0ef4091812d02e902860508ff0820310c493140a182023b4c0508b231e520094290839f29d21c943b6948d116902860bf8f6f02023b4c01e816b004a148405083e301021cbc3b681d10352143a050c17f1ede01dc01e816b004a148403f873901021ca439787af0eda074405081a9034e3fcc7f4843d238a55cc2228fed22b218ca39cc3f307da3fbc3ba8fec820300f40b581010e5e1d1c0408fef07c60fb47f6915109961dd479481ab0e711dd6218816b00fe47140bf8ff31ede304c5838466820305ac0128521228e1db45f092051e5205fc7b74025804a04041da802502020edc6274025804a3fac7f781010e630ec417142ed8062) (ReplayFast.packedGroup 6 0x3fbc29380071fda00946164081809600d47f78527000e3fb421480051ce60e540408feb00820c9c1f284530fa21ed4a4c8ff081030e5401a80391bea012c7f785270352001c7f68073000a39cc03f83b31a86016c041818702d6314a030c3ed254900d60038fed01023fac0258429035201cc7f880611a862df47f880811fd6001c7f680051ce6124402580851e52035c0398429035201846a180350146132c9b791c1255e04241ce8ff5060e072c4e68c408213012c7f88525160a4e1498483ad1615035e0038fed00e602047f5804b085206a40308b06814702047f5804b1fe2001473984910a4a028c3f080d7072a130206bcff1000e3fb402580811fd610a4193807f151a1fe460c83cb086222c2051c0071fda012c3fb8a8c810b03340b684cf17de1d6ca5540818102219c6a18ff100b6001c7f6804b085206a4039852521fd020e019806324220742040c0051ce605ac0b98a311be9012e7f981cb0095018602d839f237651f2025c0050211011692a8df48073001473981730025003626592ea800f001401c8df5010201140038feb08060ecc0ba400780c205ac19b84370102001c794800d1fe606bc0028e73019a00e46fa8ff117de1d043e28135256e053c76984cb07b210047f788910095018601c8df5010201140068ff3000e3ca47f880051ce601fc04b840108063fbc7f583970a46124426080051ce603343f187e1111e1f145f792b702da0182040c00d1fe60f14042400d800a0034037c4b102750186769804b824e3dba006c00d007237d40258093000a39cc7f884031fd6124402084011fde0e5c950840507c6001c79480cd066e01847d6806f17de24c43a483b90f723fd42b7835880df3fbc0028e7302da3dbc0de806f07724b44041406f800a39cc0b68f6f1f5a3fc47f58491254201fc7fa8593185615bca8e4061801a00e46fa84011fde01fc5c882e2809700147398ff1007237d400684031fd6124402084011fde0e5c1f180071e52033403f8061012a05ac5f787490f720d642b5821b000a00e46fa800d08063fac03f8e73000e3ca406683e308023fbc030809502d6012c7b78ff117de044c392947f1a8601041cb84910e921ee41a8832906b21d0409a8505078a316c7d6857121da053c09381ab1da501860028e731fe212440208397008a013c6a18fad28fe1c843d9888f06b2084c3f5400d801a007c4f1400d801a3fac21c80051ce6001c79480cd007237d47f8807f012e05ac5f78741026a012c7b783dd0996053c0d587431da6049c6a1404b800a39cc7f880071e5203345f7874500dd003601c80d71be9001e144804b1fde00e46fa8ff1078a018404081811ede0cdc0038feb0806062c1ed40078a4606a40e8876b0e8a1d9c0028e7317de001c0068a8a8103018401c8df5078a02147f880051ce630f42018feb254212444914061807237d41e2804b1fde02147f88523084a0014739816b187a0f8c2018feb008212441cb84530fa21ed43f283590cba1322025c0391f8a37d201ccff1000a39cc03f807d0072012c7b7817302ca004c7f980611e5213840e190f923c23fac24880811da6516c290925881031384a50808123820c1c620891280c3012c7b780051ce605cc0098ff1019a068c037874517de01847f5876921f247dc2d4406f8ed601ba025c3c5034202147f98d431fe200140258f290146004c0b594a10275028e29c925880970cdc0028e7302e23ed4051804b1fd5068613783b703422ce2137c0051ce63fbc00981711e52049c769826f051355047f9426f884a01b20f8cb7b1fe505fe0938ed282cb0f1404280051ce600e47f8807f035205cc292816500260f8c1db817e834300147398ff100fe05fc1ff8feb09220f8c19b843722920f140d08ff3142a11ac2908085024e54c47b741a18996001473984b109c23b4c79481ab0ebd05fe21b8466810b3fc47f680051ce6350c01980851fde0e9429180630e4a1f9c0c5817f22323faa0c5c4371fd905fe7f880851fde148c6a183a5084a0014739803300c61c9c3e9845307c61c7c3e292b71da61c943f3805b23aa39dc26f8f2901b204e41bd8b13297a062a09cc7311fdd02167f88d4300fe10bc0428469000a39cc019807f07c610041ff8df51fd60e7c5ef816b02e605c47b7931b1e5102166a1807f010a068462740858a423fc40028e73006602147f54013802604e4025817f10ae350a0c5c059098d05fe0a8801282eb0cc495991508273004c0028e7300723fbc7f88fed07d204e46a1815180fe551209cc3a517bd004e7f78feb00260e5c7f840139fde3fac0028e731fe21d1c396874509222fbc0098732821312c409c40a3800a39cc01c94e917be0f8c72f80a31e51035e201807f18a60014954807f0806314c06b84f51715035e03f800501ae01442018331070601ec6298ebb02122e2c30c800508fe33042738def193206046b1813e8213100ca6840d78806314c9548ea680970e5403f804b1c9e035a025c395066201fc084915109ba012caaf8fee8097110c1ca80050e5234dc025837c82130e5403f83ff1c9e1ca2036c06d000a39cc06581b32201035e6a180d7072a04241ff872882133b8c198807f22a24dc496d8c932af60df41bd86e31fde015ca6a80591601035e1ca807f1fe20e947f790f907fe13849b8846481471c8491980051ce6)))) (q (q (ReplayFast.packedGroup 6 0x42dc7868fab218601cc0d28d0080273adc85b8f0d2152432c7d58e31219206cc2928060800f215441486d90d9a1b5c34f86a90d160e541c58387071a004c01a8a151926236423f80d909ca26f4a5b8129024a04ac01c8593000e45b201cc0d90d1637bc89b94bd043200bc02783db07c633dc2d78cd321e64aac5ef872d0fca00e401ecd4d0486365a01cc4c5098e12442928d7c806b004c41486db0dae1a7c01e8035061a01b425b94c72252120c2c6858b00720dc4a9a8bb705b101b601e803510521b5c1c683870d9a1a7c34584ad238226f4a5b806d0cf2036c2c6406d90521a7c18686cd10aa1a2c33e81170ac60ae436d86d90d9a1a2c0948c9922da3e646f6812528d6013c6b9403d9052004c1c386db0d3e21547bd806d0536229401e84ad023a047c161945105fa45b40b1806f1bd900f641486db114a0a6c36686d70d1644a401e801d1b3d01b641486d700260e1c36d88551ef601b46f6858b0cf244a49b2835b022e01be6f7814c80db20a400983870db61a7c1b8803d095a046408b945122da2a04022c0af064100f641486db0dae1a7c7bd84b7298e44a4241858d00722134944814d275900d6009838d10521b3436b869f006a26f401e83b306e20114894858d25de3512022c3870d1612b415c8117005a44dc003403d8dae21546f6858b25de44a40958d4480731aac13a4035937a0c6a009c38d070e0e2c42a88290db61b6436686d70d3e0c8c7bd868b0a0a12c42548013041637f416d94b70072147c97280ad038600f4071813100a655e4a378e1701f215342c083c3088600d403e8d45132254a479a8043008a0bac157878f0f121e4440d880b0a56016c2388111151228d202dca4713fa2b82022c17b0ec61d848b19169055e338c4f7403d837a04dc1d980490062536a01cc68b09521a7c1c688290d9a215416d94b7002637f410584b10a0a0e1c7bd83230db20e54265941b007204c409983b3076e51aca6d8e5b0a1a49640ad831b0bf630f4022862f007a41d483d864120f100f6685806f007a003c7098e111c2a01043e1403d807a01b40b9805a80df34bc4858eb9122901b67c38f8f0c823e3202dce751c723a3c72e8e9300be06944314045932254a479a8043008a016c0368875191501b6342849101de05cc951913280b7003c24885c11c550116021899100b601142e08e1a80b7016c74e404582e617047cb403990521b64254941b0a3a1a2c34f838d0d9a215416d94b7002637f4258838707161b6c36b83231ef600e41e183690b0245b433e80dd07b613aa01cd41b0d160e5488282110cf200e4316850b172604dc98f8345144e0cfc62b83e31dd6011202dc5c1132101166698d4521e6230c021816f1a22090c68f403980a6013c09b8b93175a3ddc92c841c806b45349cd8468806302b40e18e5b005900963558ffc802712a41c688290d9a1b5c2c983b310aa1a7c34582db296e34c2003c5632739001600980051fd60ebc09c40059fe2004c1ca80051ce601146a18033000e3fb4248840d1fde0ed46274013808a350c0098feb0142004c7f58045006a3dbc0038fed000a39cc03f8ff11bae124409d84b5004a0f8c1f68df500620f943868fee80630f8c63a81e3161638a448d4025800a004c7398feb1fe21244022813b022e50c40038fed00de3fcc21483271a8600cc01a8f6f06a21ec43dc87af0e4e0f2c16294e909963ca49628df4802701b400980391fde001c7f6805b0f9a3fdc215832f008a350c7f883a500de3fcc2918afd004a45c4018406f808a0014037406d808a350c01c8fef000e3fb402d87cd1fee10ac0028e7300660f8c7f883a500c61c9c3e984530a4601bc7f9401380da00e402d80351ede001c0028e73184a3c9c0408df52256004c2c1816b02e230fc0db8f2881030014036852100723fbc0038fed00b61f347fb842b006a3dbc7398c5d18be104c040816b031a060429d8f291ca23fca040c521008a350c1de802480db00e47f7805b0f9a3fdc19780071fda001479393090062050c1bd8059167500e603f843108ce317c62e807f010237d421880071fda016c3e68ff7085600d47b780051ce6101c20480391da612c42568ff309ca11ac290853d00da3ca40c1936e80db03340b88e4c807301fc0408df5000e3fb402d87cd1fee10ac03680391fe502062058cf080b7313c022c1511fe201147f780071fda00147398feb00820c9c1cb83e509220d443db87e700b60ee47fa85d50989016e0028e731fd6001c7f680451fde0f947f88491072e016c6e58af880b700146eb404590ce00d47b7817f1fe23fac1db807f0dda3eb402280051ce6032c02e80071fda0c9c02080351ede01cc04087030e9a016a040c0071fda0c9c1f680051ce61244020808306ae032c01a8f6f041e03dc04087408107001473980351ede1ec4040c7c500b74adc0f84025806a3dbc0038fed000a39cc019802500c63fac39387d308a60f8c1f4957d1be9012e17b9304807300d45bd8f6e806b00d401c8df50102012c02d8c2c8097012c01a8fef0a4e001c7f68429035201cc0028e73236e43fc913816b02da3ca40418feb000e3fb40258429035201cc0028e73065e028c90a8ed2814701fc01a80391bea020c7f58051012a01d406c936f186a00b453782df05ee07ac3c58fe4810b07ec1524083810200d401c8df50096) (q (ReplayFast.packedGroup 6 0x556010811d00022fd4a7080e7065e0cac01686e302a9008608d80250d4e11dc13e861b24ea2fa42f9837506c20084098801105a903f60008d371bae1b8c1b78c2f005900860008c2f023a009423b9195065e141421e8a5506fe008436686c7260620dc13d828725ca072466b402188ee1a348d888e901fa0082160c893159d08c671b885c823b009408e91b11a6608c4012811d2362158c23b86a71bd20db47d79483024a1afc0568dc68463009408e91b10ac611dc286411d8da21b0c3388a7304ae1b1c36686c90c32009400084771172127ca15810d023a08c416182c10722465497281c90d5647c46588cc312d2097410a945e84631c248fa8068823b1b44072408b804a1a9c23b868d023a046c90982e105b60b543669189065500960458025182a047636c9212804b047433c808b046218642c58a73000217ac1c78024823b08c40459283053a37a408e8dc6846345c4045829f053a0a6c33a86a7000211dc34692751bae127c3e386e3159d041689c810481170a74000808b1e9236c2045c08b053a0a7c200811d815a21e469d408b853a007c00c800108ee37443718e190ca501be7998f6c804300a400d8021004e1a9ca9d806f22ae30fc0458355195d022e00d8021004e0ddc12b8c6280df120c08e829f0036008401386a7096e0e2c1d783b100de022c3fa82d725ee311c09785890b02100c8d7853f25c9022e03783b301161a2c2c0916707ca1c22045c0270036087c037c11d0d4e0ec44de8483071612dc010802700360e34014953b01a6142c037871d046201bc14f802705ae072405080010c360a0c2b6808b1bf108c616082331da202a48968095046202821aac6a7087a120c14f8029003600840138c3f119a548c4a68355223a2a8c252450d82a24b2a285c29f0fea00a400d8027004254ec3538caf087a52d4965838d06a90dde3458377122d13b611e8fd089c7352c2948d2489c344e414b897c89bf255416b44dd8db21b6c7bb44d99aae0532266ca69287a0734a2644c99b1e090480944c783f607e466f9154898314946bf44a7a9a609ea24bd0350cae125a252c359189a4c0a1c0c37b0702014426c448da8ce0a9223cc213134511a686892f12ada043a232c30f0bfd0cd623f8b76812f11dc6eb8335096d025604a809700021d42229c5850bcd0a462cf85a505210f8e31183e288771e1c5538e48880b1014a70443396ea4c0a07bc853094e03da217c2cd13ed03de27e847b094a0dcc30b81031e5603da216cc49048e09047354423a4f6359220ecb8714fd103e2078a6d1372299c00b89f088274b344f8440f8cba299c2ea8dad041627c4166861312da214c52c440d93ee1754933440796664e5c48d8af5194221644008b6c880b009c010885b187d100e2c5868b22ce1006197802c87f3114490f43ef8c16370a1f6c4790f3621ca1f4c5db06450f9636391fb25e90f8e187949c87b31b6469b43d78dae0a0a1e8c6fb2a510f361b68dde85c30b6c17043cb860e2d92194c66b06510ef62df848c86e323dc5944369873e51f21b3c0d525c10d6e2af8e1c86b30cdc21b92ed10bd051e534814686af18bc1f743518d8e253a19fc04d0f450ce62e08b6086634a0c47943298cc6251a193c60f07f10afe15f8a62864b182c41743238abe1a2c30c93c9030e0e3c68c42ed8d8e2dd49e942eb8db21b346d542e59a6e1b6441442e38c260b363408e3e858b089c3179020851320644fb42778bb6367a137c60f1105092e9518dce81b308ec06c421191ce3c4c1f2877a841f18444dd41f18dfe29b2003c5e1000d074627c953e838727547f39256836f0c1448e41af8c963c4c419864f253106a62ad89fc8347531c2cf92e88343008c00c8f490431063643083ac828b0514157418b81de11520c3d3390b1905fe14d877c82f72a6455741758ac21642082ca13020a28a20b2c6871139058e7e382471ad5056e4d386291349054634593a6829f4fdca608fb882732bdc1568af0826b11ec436410b859a042a093c15d0c4628846368251078a1c448a7411f84be023a089c6230a02186c3ab41118a363252084c6850d0e2762082c89d13ed03de9cd8095273e2f02076c30d23dd036e2808309012619b439540d98d2622142cc40d789f24e02066c2411ad503265a38de5169102864c4898f01421e12051c051179102862ea898e8107309c695408193f2005c578407f9a1e0904791406f871a45fc02c800716de004c036c62f00c301846cd82471fc5018612682491a81004e00980610766164a030c01322fe001c30c8059131d00e60008d1c806b0f5c1e8947a80270ecc1c680350c5e004a01ac04900f2157400086190d29004e3458007009201ac1c68035190e326413a858b0dc61b0c9f383872762004c353803900c22dbc2e0806c80271b3c024802d1bfa4ec489b84ad002600e2030d4290b8900e696a942904ee2bd2009d42927ce17145b78039026604c42e0801280732dbc01c40358766045c01480270042194c01a838d000e0edc03085d50c5e41cc83590651dce4154ad2842709223a2c06994771e7d01b681090a91c6242dc11383ed14b9018657a8b6f0c5e00e62e09072806b04cc24180c900520084013806b071a012400383b700721a9c08e8ffd18ce0b64186813101da041401a8505049500e600382dc806b2bd42e08b6f0c5e) (ReplayFast.packedGroup 6 0xb2c38b838513d9035e4c1861701b22b64522832515aa129c5598257095e0c1406b8ad703522b42257c32515aa29142328a7a81b329144f68295094e0c9456a86a901b10c9619283ad15b10c9614384a7156638bc56884510bae176c52288bb0d322b5c1928f350646260a253c3ad15b2001c1434459970e27b206cd23715a62acc2e3859515b217ac22c884922f60aa41058a5f0a9a2b5c31080d8894b44e432d8ca686572c6c4e9403d865600f2127d3e12a76158c2c5824f0b19109e10a86f8881f109c20744a1897e2b42246c217267e0162117c29b062a08bc16b447da34a2ef2220d13515a110663458d5480e301c441f440f80e243fa203c0710881100e0388418880301c488043fd80e248821f6c07124b90fae3248c8287cb0fac53f43bd895a4f8a1bbd3d904650dd697784a6865b11f419684a086df17644fb41a983520ef2101cb3f128203bc101436d96a6250c9e88b4086c313649d5435d8bbe26f21abc0ef24990d562f3885486a30c1c71a432b8482093480d42e781ca170a16acb5f044e299a160cad32a9e2b52143c9ed002e2b4a0e1c611038509162dd93ba81b7038c06d41f18cd219c43138bcd0baa16c45b78b3080e7082c6d6407180e601c4465860b0c0a20841c2889882f745c4568412d87c22622090c6a90141039e073928306ca3c9c012802108ee0eb460b817b03e2150c0968121096e06b4a6386a318ee10fc5ec8b6f23862afc6ba9087074a42320f8c17b0042039c8729283004a305ca1582311bce3c9c70f80d106ca1864010800108ee1a3488284b502a23724355848c82f7039c000802121ca4a0c0128c17285608c41b286191bce3c9c23b868d14aa12bc2af8dc91c2e1aac01640e781ce307459c8021004a45c40738c1d1e4e07c412285191cf600046f3847b00ea0d1455282310c3613dc1d691c306ae15943518f270d1a385c0bd424581ce4a0c205847b183a3c9c012802108ee150c09084b7035a531c3518c7717b231ea0f8c0210462039c30d800109ee1a3420d8533075a07c2118c6c91c0907c627b80e70c36106c8b88c1d1bce3c9c94180250042000423b8e1f25fa4bcc9b786cd03e201e405680af0e020ae20f8c0e708f6186c012802108ee1a3409a80610636470c1ab86a3226e08c2079c1f113e1039e01082dd01ce00945ea80f3004a4a0c795915101fa2b34231876e81fb00841d640e79bae009423b80f317ea039c07e832f094506b662184b6820b06f441e40f3835a00945ea802122e206b40798d3f187a04f407d8709163a02ac02680e300ea009400084770d1a127c79586e3096a3724016838f075a4e5c57a8393183e0a4c385810481e700848b88b1d18de029c6e68c3d004a000423b8125048a4a0c7958e7b229a1afca6386a305fa03cc1fe4245804a2f520d6c075004a375c2028bf500a210020bdc021000211dc34686a311ea0a940fd889282ab024c43e91dc828f1e0c13d413980022674012923b268d03f60008477003e374432986e3266103ce2f483a281cb4a2c14140e183b23282022c2af25450096012827d0042000423b868d22e2556c0229283182a375c79586e301f61aac1c386531ba62fac1d680e504f60b0434f86a3272e1c2c07040e581ca560c3e38c3d1c523232072c2dd0d3e001c3e340e184a203940a38b6f14090116022835d08ee556c00080fd176609f48b883ed2856038448d804506da0d04010838d01e611dc1c6917107da09f407e80e106da0d0401280010d1a38dc13d86d70dc60b9c0ec840681e71a7c07940fd81c20d7407e8ced2b2903f6070804506ba45c400086e3093a09ec07e81390dc60a0c13580a90ae504e608b800108ee556c8b8827d28de338414140e1808a0d741b684772ab60004070931913590386012836d08ee556c3468b970d461a7c347827d22e20fb4a158021008a0db41a080e101e72bd48e182dd13f2411459a80f302f503965388b6316b23a2455540e18baa1aca030c02d28ce543a025d365098e00b2022c36d08ee556c13e802123fa0e341d883b3008a2c0c0dd81c9038a04f409b84b70d3e2ccc0ec8060808b01141d9838b06da09f423b955b27620d74012802100021a34770804b004e37f4a43834480c3038c0978035081e1bfc4f8404b88ee556c8b8827d121e1ff44e0953b005a147c08b94c7026e0384714804b29f901160108061008a008413e917107160184072838d17320d7423b955b0002519c09c89c12a7600b4371811701c2012c13d4139871a09f423b955b00020ec41ae946712360ecc9d880250d1a009c130827b06021b5ca4388292a5e2dbc12240e5a356314c6fc827880c309f448d838b071a2e641d983b108ee07240e284b70d3e2dbc030402584fa008400084770d9e19a433886750d8e1b444378c15285604348d6917106a22c74141402180420474012800108ee3c5421e813901ca0e3c0aa86cf0d9a1b1c368930325ca4bb424f86ab23e207244118cd7081606b43dd4155871e1a9c23b868d226e444497b95510ca5039678a843d0d1a03941c986d123f104e678a843d22e2008408e80250d4e11dc346827d071a0e1c61086cd0ce21b1c368930310de4b9465891f080430474045828702aa0e340ec808b0042246c143811d068204e2143c0250d4e000423b868d1bae127c37186d1185e09ec60f8e372a75))) (q (ReplayFast.packedGroup 6 0x3ac2ea86af10961a046ff8a0a81d703ac0bf885302fe246c105821504de1754171426f80b62354257417fa1ca246c10585d504de0b32075c6a901420084075404b860a012a06fc60b0949016e56d805b14fa27bc49280df15c64f4406c869113de545c54f8add21ca2b0a06fcadb13de1a1c00b8add000e049c22885d707762b8202dc17f01be27bc343801715ba261415b8adf00b62b845c0881c856f22fc1f4417f81be0eb457140df924a0adc4f7868715c6261406f830d15c21a1c3058623233e195446b802101b1037e14d810f01be2b841288add0c162d4206fc03f0536043c13091eb26de186444383050d921a840bf82d3057e535488e929d01be55421b6cb8116ad0ade15b8dcf2546362c4248681170200841b642b79b162124340944f1019074601f81d0854f182c5ae426f8c26267a101c3bb13ed03ae32e8a650baa288c14a8203200a03ac10580e32496246a106c659056d07660898546807f083413783b904de0a9c098820d0d161a240ec803e841b1a2c3448bb909b608341378131007f00fc36f86e10daa1b74247403f8d161a2401f839709b632f21cbcbb9007f00fc65f826f072e0f043228cb2872f00fc65f8643197900fe13782a70cca04ac32f84b704de0a9c36e86e1007e1a2c10d8049188e04c4072812b01764444099806b0cbe199c22282d9075d00fe1db803f07d60e5c13783b919790fae1f5824918a10fae01f83b7872e09bc1dc82a704de1b7c37086d50dba04c45e782490eb10e5e13786e10dba0edc5fc8396876f2d14137439784de495413782a702620edc1cb86df0dc2067c093826f0d161a2434689cb136a34341a5952517ad0ede153813304dd0ebe13782a702561a241fa4397872e0ebc282861f007e43621cbc2a704de1b7c34586e10daa1a2436e8397024e04c42e985ed0eb10e5e2ea82a7072e09bc36f86e10daa1b741dc8758875f0a9c137865f0cca04ac25b4397826209ba0ecc38d03b10a9e137868b0d1a0e5c64182a7024e0ebc1cc952518fd0ebe33f82a784de0a9c1f5839784de0edc106c68b0d1217b4344868b04190c961cb81268367032c0d9426f84de0c94345868908822e2412183af174911063458689049a090463583af871a17b2137c26f0d121a2c0ec85e5196e19143178cc6864b1a2c34483250bca07647688ba508821a2c37086dd03ee11b2192c32504de16942d68cb70c8a331a192c24d04de19245ce426f84de0934192426f864a09bc1248b84864b1234192868b0d12285a192cba5197a0e3436f86e10daa1b740938325075e0154247c03f0eb112361378bc5174a11061238c5484df1104246868b0d1207641c6826e891b09bc36f868b0dc21b5436e83b5174a12343ac9501048231aa246c26f076a46f2236c56d043509be5dc812708da2e94192826e88db1a2c34484da875f1a2c34683af1791110602b868b0dc21a3436e821b1652311c1c1840b01c90c961d4839f194909be65183a1197906de3118b68824f06dc4f4844104de11b4093424589f60912137c5db1cdd07ce2ed89bc824f110409382db08823a0472181b6824f3a040db8441091a5354105812714ee27a40f98eb8824f123422081b729aa082c94e8127123e22cc13780d713d207cc2ab426f8abe1a746684127836e049c8b88324824f27a45208ab7097e131c55c861112fe0a5434c812722c6123a093c50b060e1a1c3f78827024e2ad423884a126aa5294387830d078a050440882ff0426094455e857904de0d046dd8ab0824f0c1c0938abc891f142c40a8b550426123c9c1450b8aa22af2263c9e90d0e29040db848d0882535410584c71d4512fe4f481b7091a110453b84bf157253541058eb9098f184c4bf81cd156112fe00b89e889431a1428484a0836f06dc55d44af89ee0cb20dbc9e9036e2904257881d13fa2af2257c68717022af20dbcabd12fe182c4f48687170221ac42c8801036e20742e08fb904763ae453b44a788c61a1c22c8cb8894311c481b43518d920d440a642458d920912246c9e9002e2ae437286d70d9e1b8c91d897e88db3dec22042118aa2084222cc9fb13e1110655f8de5157910764e289f6881b082c0b443ed897a12821c2c40d13e50e064a68256862f270c6ae431388da14b2160c19502d10a1e9fc838084ef4f745c38a3684af15849e486191bde00b470c8592836706cc2004169883a27c2032c3050ef2227c03281e91be20c5c17e4149884e157c14d88870d921a2c24686ea81b3035c0b48ad881af036456a80d706ba035c16d814901b22b5406b828704ae08b44f68ab30bae0b0406b829b0d921a244c180d915aa22ec2af861904ed0a1e4f6898301b22b5453d82871d72082c1ad42c1a59a2b4a12bd38501ad036631280d702d22b6416d8ad70c1616542e080d915a6035c0b48ad918721ad42f08ab3169e1102122c307270105a66f28ad681b315ac2ca816901b20b020b4c6970c4a2a4c68140d98c4a16d430880d90c96091441840d9884a06d406b86970c4a16d430882b1116e0fb40b4831301b21e3c12b8ca9103a0916409824513d9095e11d845881b31a5c31285b50a9e205c40d935681af129c559832515aa036456c868901ae2b4c2a782570df612bc31285ef158213e4a9f898284af129c5598ad101ae2b4c19285b915a9035e1928ad5094e2acc06b8ac10c26) (q (ReplayFast.packedGroup 6 0xeb408d86a70baa04443bc91df05a6434c14e8031871a049c1f6955d20d5006e0258183075a046c08886a9026604bc06480a10d4e0e3c44f877923be4c0c6c58851101621248bd81cb003611fc50a8505037a319412585270a5a103200dc6a7003619ec6a894c680373db43bc91df0d4e0e3c44f93030062006c00e8dcf0c122bfc2ea951b02d207a40de838d0b5a557409383ed241905a605e80c505060e34aae84af0746049a018c38f1ffa00c4a8d822d0059032609083ad05360444025838f0266060c0008065017a03141c68127050e0e8c58f859d0b4a110416b805b061a17546e7934d041d012e1d68d8b108e435c35385d50d520324000804b02d21b2414d8889061a0db42b4844100b64d348c98b5a82d3012c0888779046604443bc91df075a227c06481831b162144405884922f6046c35381cb05ae417433a8293232a14140de8c650a4e082c0b482a9044227b2025c1110ef203241d6801d004e00ac14e831303fa07dc22082d70096477a189c3ad053a04443bc889f0192000448d861b09be06ec6ee429f853e4b2a064c183075a04441898505261e016c1a985091b1621243eb917b0baa1aa44f880c90b6a2402189c1831b16214440588490fae45ec40985d50222072c3548353062612ec4f880c90b6b2ab4a5f44bb844226c44ac821319dd0d4e43f8902862723f44808221897614b20c1c3ad02361a9c0108f1508ee06f435f887906a608842f9891a82230eb48b88111062612ec06c41119b1621243eb917103c62b440c185b90222016c1c58127097a16d22dcc1e322e227c46c5884922f616ea2daca1b0b69060e8b881e30306092c2dc8661045e3782125c3ed03c30e34093418383c645c44f881831b1621248bd81e1049616ee0b485b9042623922dcc1e313e229fc8b88ad11b1621243cf917b0baa16d471d898701b62b12125c661049516d60f18ae50627072c6c5885110161754189850502361a9c73f85af942a016a0c1c1e322e2072c3738001030616d44c385d50b5d16d635494c28b5f0c4c2828c930a12016a2d4c24120290d1e1a381268b4f29d44128a5c86a71b1c27883528b47078c3d245998696087a2c4d21700b515e630c830505360854130895528bd126e24d8c0a8aeb000415f41159a2e133c6bb40db970e494c10580da807f00fc08a4147807e051a2b9c03f1b9115c601f947485d700fc1754359807e0d62085c03f021515be01f8e068abb00fc700455b807e37f21a9c03f06a5151e01f8cf88a8b00fc610453f807e20d229ec03f14ad14de01f8a508a6700fc8e74527807e31a228ec03f0b4509c601f827084d300fc134451b807e1baa28cc03f2af1143e01f956a8a1b00fca9f450b807e2f6a279c03f2245131e01f952e897f00fc38244af807e5542252c03f1545128601f94f6891f00fc806448d807e5432236c03f11c5119601f94b6889b00fca354445807e459a220c03f235d101e01f8e1687f300fca1743f5807e50621f5c03f21e10fa601f8c8e878300fc92143b7807e4b5a1d7c03f2311000e01f8002872f00fc71b436d807e307a1aec03f19a90d2e01f9136861f00fc29e42e3807e444a15fc03f0dd10ade01f867c854f380c37f895084df00fc33b8d08806300fc01391670e0e00c4894424b90c222220f9c6451ad506a601f8117096a45da00cc01d0032007c1bc86528347525440640d7897a1c6467a408b89e6016e13781f30346016c0458adb05c62612045c05b03e6148404580d708c607344c240d78116049c137824b01ae12e40f984510346291c2eb90bb0bb62b7c0d48ae083e700fc045812715ba09bc12580d7069607cc0d18a470d32016c226845115862b6c37d873714fa0c3c6c28ae083e72b74137808b024e172c12580d706960db20d1c03f04de2d3c56d82db03e62b7c350808b024e016c22882b7214245c408d86cd01ae12e41fc862520c214140d1906c83e709bc15381f315b90a9e13782a7169e2b6a153c08b024e27bc1098a8315c1022e13782bf01160d7456f408b84de0a9c56e82bf117a1a5c312954f15262614681808b036a035c1cb8ac3069a369c212844f080d0e5e02d82a715ba26142a785cd0c221a0c89d8574857f261402d82bf054e2b742e6811315c10afe1538add0b9a09bc1538add057e2b6c561844f00b645c406b834d06db2c2457042bf84de016c4c2917101ae291c1538add0d3e26aca5d82bf15be16cc5618625069a070a1abc36506f23ff2171c1cd143a13443ea8230859b16fc09342bf8126186cac3845b07a50ade42a826e854f001c137cae31b1621245c78ae0849745c402d40eb889a049a02dc9ef00b603ac5718b4f148e0a54492824b04de049c4d58adf11ae03644dc923715b909be153826f15b90a9e01f805b01d62b8c5a78a4713de1bec1f08adf130a186414a89250496119446b8a7d01b213dc647426f8bae27bc02d80eb15c62d3c523829514122b82125c98501d6016c12586fb054d092e01f805b04961824647860b0c2628e2125c0eb00b62b8c53e8b4f148e184456e83e108ca2b7a0bfc34b024d03ae3408d8b109203ac32e836c81d7362c424868101d62e044a140eb81d6362c0bf88490d022e045a0417f8baa092c02d93cf06ae12f41058127123603de59c957081d703ac02d86a901ce15ac09040eb80b603ac51180f70d22) (ReplayFast.packedGroup 6 0x439c32c82510552082c13d433d8d0e468205cc661060e1b240ae84c3067a48ec37e84cd09be14ec7cc819b010e02e412f83cd229e018433d833709c1140e231836b07ab140c82c433d89860574183852d023a016c03d8677067a18640308def07aa1642296c15d0986139228fc15d0b45146e02d89e309c113c618984f08a2b0f1c0f041b7836e44e2289c3271072126a119c0eb046514466cc8b171a3d0ab622082ac8a07418c2678f3a89eb4ec411844f19c06060a1cac3ad042607c21a1c47f0095018e1ca806285970e5416541278686049a223c447024d0e6e1cd8126874f0e9c093439f873e049a1ccc399024d0e861d0812688a31144093439d873a049a1d2c3a5024d0ea61d48126897312e409344ef8bae049a265c4cb0a0513ae265851e87bb132c1ee44e98996443a273c4cb2331059e265816680b7139c02d44e589d2016a270c4eb00b5137e289805a899b145402d44c58a22016a0afc15f00b505760ae805a890b121402d4487890e016a261c4f500b51306278805a897b13bc02d447f88fe016a1aec35d0add12ee2c38dfa819301dc064449b8c1652b2249c1cb0981109e21385788217042cab643338666126a1e6c307079911f646f851e80e301740384473860a37c2230c6830be90cfe19f8cea826b13f409a410b8516042a138c67504e1116e980880510061f5c249444b8b82559a224c44f04651116ac490231f0111062e58126870b0ab40f04255870a0952217c9f114fe065475c441d8ae20e4a20dc57114a910360978129012d0a5e59492f70a8a0d2c15241b7852e0a540db43ed8896049a1e9c47112c10f361518caa8027004c2d343ad80262bc21d1c01309c103ce00980f28103004c040438b80262bd21c2c0131c950dae0098b008693004c1a4418f8026063a1b1c0130e1505de009817686a7004c5b743178026470a189c01328950c3e0098a6885ef004c46d42e78026228216bc01311150b4e00988ce8597004c26242af8026130a14fc013150d0a1e0098aea84df004c593425d80262972125c013135108ce0098a12845f004c566422b80262cba110c013127d083e009894883fb004c48341f1802627e20f6c01313c907860098af683bf004c4c741bd802622520dbc013147d068e0098970831b004c49741838026258a0b4c01312190566009943c81b720ec42c91630f3a036a0abd4450171052600984cc828b325c18b41218c2e0d8c0ba411f85ee4e3a08eccc100b503f631281b681ef534c11a956d2a05035e92a82e680e74f745c3814480b34f745c389648037009c14f40139b9e0484009801b25460eb43058059125a2ba49e8811d01b10166309860b0d521bf423981cd00b62cb4284869126ea456c0f08918808b02ac364847c8027175434880451a4e047c00d84f900b201140398b790026049c27c801b0c2e047c02d83ad0baa49b442487d721ca522c06b8cf50682046c9cd8d5b1b5e04da06bc5d5292a52fa039c11f00b601142ea926d1092006c35486811b5a03dc0938bd30682035c0d1405988b62ce42fd40458baa1a44937804500361754936884922f64a8c305805901fa01cc06c40fd803622048728a9c80b301142ea926d0026182c49692a3109245eca298a84808b006c07e80d90036004c1d681490baa011436480fd00b2182c9518579110e24b491c8937143e049c282836b04de32d202cc5d524da21245da80d8808b0eb444385d524da21248bd869100b2082c0ab8127079a03649378045254603bc697415780b2085c1d681490af2221c2ea8691030627dc93785d51a5e184c49b8db71649004e00d815702b2004c09383ad0baa05a40c1c059041649b44278717161a2fb456489eb0292361c53c4169875a016410585d524da213c38b89f71b0e2b2c1658af302922a12009c15900360eb40ab80590baa05a4230861906121aac10b82150202004a0b4c15900360eb40ab80590baa186418486ab042e0854009857f02d20e1c6f74169888a1b344ed4013927a004c31381e311ba24820acca9702af006c0e681218baa49b4424898d0c164ffc4a9411f8fb60eb207ec11d0759006e2ea94bf1392047c32e85d524da21246f280fd083a19744a585d50036246c599820b085d006e32e8b4b13ee13e43eb917b0baa1974a47893728a603bc5da8993024e2aa49db845b0d920a6c353801b06821f6c2a1836d0eee112208fc6a90142047c32e89f2823f23446c588490f3e45ec06d811f02421aa4468861b0d92140404983090a8d04860718bcb055d047e32e81ec80e701cc5c341118c36106c42284148193055c0ac80930612186c8bc80e5023d02468888cec8097139402d4031a5b6016a00dc6a9075a006c0ef81e70fb600c428b80a10002039c7a480b911a214ec29a80010a72186c15f83d316720434048841505162f241d883b303e100c646883ad00361f6c0ef81e7023644a465a8673022200c457f81211e922ce4a638f151b16211c86b88490fae45ec40986a709f2186c187912b082a14fc0488341071a0e2c28d80b904ba08ac8f982d704160c3406c8c0327720e12018c111075a006c3ed81df0d4e339c08d94c71e2a079c6c588490fae175435480a100b600047a491eb031a0e2c09380d90ba212f449486ad13e5006e0258183075a046c2ea801b01924f94117822d0061032600d804b0306))))) (q (q (q (ReplayFast.packedGroup 6 0x13dcaa594cd0a1a04e428b831b086501ee04b800300f6024407d810308ee256c34f838f015e12dc0ee81b9051a0fe460a41dd88ee1a7c05784b7012e000c03d8091071e54ec1c880fb020600044ad81770032018418d930309420e5c0ee84eb026a13049d88c150c3655d414041dd8166029c04a8526826b13ac260847c815f025c001807b01220e3ca9d800108ee1a7c09290a10dae1b34738814680f711dc0bb80970d3e01ec23d940f024a0d5203fcd83099e363a03dc177012e1a7c2f386bd0db24d1a010c07700f60082001c097043603ec23b895b0d3e122400185210df652ec984928309ee265c19f8ce9299a04940978517098a53bca5a84571a460abc3f087e50f8a1dac588807f17c252346de4003812e2c4404b821b020605dc00c8003024604c4034885518de141c76589668007025c10d80fb02ee1a7c00c84770f0208740ee822500060ebc05781350b5508960bb869f08ee34c48c581250d7612dc21e835d044a3054a4484c110d213aa112c43d08ee256c0bb809717aa12741ff840909a60afc23e82f10615087604b821b043a462c22b812f1a4614a44c3421d8f0211dc34f801908ca000c1d780af071e54ea0eec177012e34e47ea83a904823f647d885a50bcd05de01280970d3e09f423b8103132a038c00c8177170620a409284b7070e0ec49418c1506621b9c26081b928de0a9c21789eb104a27da0bbc6d9182a1b3401280970d3e086c23b801902ee502442a8465077e462a0bbc6cd004a025c34f821b08ee006435d8131071a119469840978d3e025c1f085db0abe1b5c36686db05ca093c2c686ab10ed025e04b8019182a0d9423b8d370d3e26e4a0781252142215436684650b0e048c8c5409788ee256c87289b90d3e1b8c36c86d10dce13dc2608b831052118c206817706f20d942c3849d012e045c08c812b29de077404e88fb03cb234c66783a501e907766178573005905de36c89b90d3e2e0c20684c121ca13dc23186d108ee256c00c8dd701c6049425b8475037210f420d8ee3056e0b7c14984eb014e2c740ee817708b107760bb89f713d60f1c2fb8d5310ca3d3a0bbd13912321ef430987ff159500660bb801903ba176c90986d91d05078e1f290f708b107764de8018804302b423e401982ee006401080fb03c500860ee8177023611d40108dd7117206f41ab41e388ee05dc78a843d004245c4872809d03c61b4410e849e83c707740bb811b08ea11dc35382b70526038c872802103c626bc618820b09e1078e446913905cd07760bb84771b6637a436186d109823c5407d843d070e13ac05688c082ef05dc36c9213004202820bbc177182a0b8490989bd07620baa0c7c5ed1fb105de60a834103c20eb415683ad182a0e341c5854f0682008413e817704a905ee2288bc682af11244f84087868e021a0a4c34d084103b600981de817301d4587408789724fd2009c1e1010e004c08f917900260c34043815d044a08ba009c01301ce03b4087825101720eb41f381e081db021c0ae80ed08e20362076c0b9075a03b430681e081db02e40f8808705f20a6c149815d02820eb4341916303c215441548b6b04161cac5aa825c810f004c27d80b9075a0c1c04382ff05fa09440f8829303c20c3c2a88603104e458c0f193871b71021e009808701da02e41d681e10aa20c3c0a483cd03e2094497f860281db072433084fb060e02347bb8f9901da0794513843d10c1052605c830f061a198403081f1071e0e2c1a9833c810f004c073808681db0bcc13c40878026168c00981e3002613ec183819b1b72021c071814901da31dc0ab84670a8503b603e80b906c603b41d6829b0602078412885510c06209c41587d90f9629841fd826e8293004c0a4866101720d240ab831521ba150a0abc01309f60c1c7cc81490cc20e1c1a241498026198427d8307016a07747cc8149079601820a4c307002613ec7cc87a501da198405c802b0052039c69e838706920dec58c85e307ba1c52076c01309f603b423f805a81db004c330830709f605240cd815703ca03b20abc4fb060e0bfc17e825f0cf6322426f805a8293004c33084fb060e0234043811309be052426681568293004c27d8661011a044c04380ec8227047402d848500c103b6009811309be391c07641138a3e004e0a480130986057418386610dfa0fa408982ff05fa097c139867b0336138402d84391bc1044e05c83ad031e004c261815d060e1b2418680ed04c209cc179819b033a11cc0dd817b0a5a138423e8485090e044a0bdc1e1078a500c1c586a50a66278c1ed811d022703fc8a040ed89860574183914f0cf64ec427040138292044c05c83ad03c2188c009873d0455004e0f0862301720eb42a88683060e1424412917104de11c40098251168623bc076825c8027142417f914f061a0a4c14d90370d32004a089c0b9075a17340bd811303c105ee05c814102f60e541d6917104562b441e981e082f702e41d6814102f6078429a85cd03b114d60f0850900262094506886b0fda45c4671826e82f702e41d6853502f61a0ca10417b8a6a05040bd81e08a6b45c40a080b9075a0c1c0a4829b0a1209bc67187f10fe6208443881e10c46288481186f682f70f1c65694af02f5052637e850e817302e40f081cd02920c1c31181f10c3208bc1e38687107621648b188010c02) (q (ReplayFast.packedGroup 6 0x1a7436086d70db6035c7e08c7516fe41840ca84b900060a6206bc0d70435011e0018013003e2dfc8308d650b4a00141cf90510286108a00fc01320c232140018ee3003e35941cf83a920a241948818143016a10f434f90a10db20d0c1ea80470906045c06e80e0808f004c85086db261253bc273927307ae053200fc047003e004c85086d701560e4c881817506a9011e0098ee30006418498490a110aa1b5c36c8b910286105492a874f0ede419cad284b90c462cb200fc00320c2393c0349051003e011c8ed8e8720ce1244ad241598c4626320abd46704c2043a0a8c0eb142104e64ef8da713c104d631281c28247004c00382db2426046c36b8e43119a0ca46ed411d969e004a082c5530c420ce2081c6112acd03ee98480128043141428484c3004103c6228921e81db517423140ad815a03b407880f3074201fe03f8d1a81e7424c2678f4a81e30e9c1cc811481db03b41d383991af903b66c783a1213502b62888715073602b2073c335144d03861b6851d281d036e009824507d6118a06ac017121103462b5899513e2065461340a18dfe299a040c9f100f3005c4a240138006004a03ac8411076205c3ec8496803312e40bf80788027036403a818d03e21a1400c86cb0f26514c0ef8013053d01b630c806d0a364de4270407581da034400c82d301b2077c117829f0d0a3c6c40687c910421c5c43581f11d72082c0f086230102186403a8f130fba110c075828720e210d428291c880eb186431183090b6650b42c9925f0a9a095c1a091c900ea0282068d2d501a200640ef80db03e10346076829e8143141408e407b839213aa03cc4411b2901d61e38cbb064d01b630c8677090e09d46b6404b88a20652018c56d03ee2772009c00301b2004c00cc60b03c1004e00080130d0a2164400880d10d607c40c680ef227200640f040258f5a012a010c15d00b5006632c82930caa1112001c0030032009426d80030042082c00c83ad11da0782010c00300320eb41c2834100420094001928324ea0daa010c021000649d41a08019070a0eb2010c031004a118c00181f100324a0c1a08f2701c6008400183ad0d063982018c00300320e5400c80250006063a010c01900060d8a00cc025000600847938df708c60dac0368d371bae1b8c260837906ca00642c6807903c213a44a690ad19320f1c17b4019814200846eb836506f234dc26086d122e201b400180251e4e37dc1b58463003201d410a807b0232045ca778031265e02b67ad90bf099e42b203dc2dd1a2501d605080750042375c1bc8d3709821b9c8b8806d000600947938df706d6118c8b08e2718c6086403d816703fa05c47ad40a18142008469b86d10dc601b40128003059a0e2c1318b3681430d3c0108dd706ca34dc2608f27004a000c23b8def059a045c1c586a3072212dc27580a7020901d60108dd7000601b40128f271bee0dac2318ead00ea075404bc2431cf101e60108d370dc601b4012858d129a22ba03accf31d520ea4756406d804234dc0018021098213fc7938df70032375c1a080750c2a01b203ac1690442083c3438515105901b600180211e4e00946fb846306d601b427f8dd70afa01d403c809707161a8c6688c351a25025e001802517f901e6001801905b901d6010801900063c9c0128df706d6118c16e806f9c123cec0b88e8680db13fc373807700ea0b5c03780f4806315748a084ea804300840298097004a000c23b90e501f630541a08365006208546f7932f00ee0d3c17b81e109c203ac28940318042000c872820b01c613c2010c0250006369403680d5000600c404b80e300f2040c60a94c706ca10f4010407980da0a4c00180e301ce0c4c89c818280db000c01880a101ce01e4189838b00da387c056818280db000c01880a100f20e2c071802500da03ec1198b030006039c1899283004a006423b80ad035a1eb41f89487144e0e8a056c6870a0a4672036c003014201e48b880e70626025c0f8806d160603ec00180e3003204bc2a1854b098a1b6ca778a27036d02860018019004a118c1b580790716038c0ac83530c5e01b407984a7217a04bc4068fa510d6149490d4079803213d459b4021804200b4a33820501420c4c1d1818280db0d4ca204031812e00c42b180788063025c0368c1506ca040c23b803100ee12d413640318006078404b806d182a0d9408180f10d92034423b807900460a84a28806102a212cc1c580310006060c0b2824a80f330541b280032b2a01e40de80a18c32000413d406d80320094001847701420dcc0568123015e05442f5835300d902be18e82ec815b02841bc8019057203441b2802d0006048c0928201062e0c6c55040a1982a025e04b84ff024a034427e84c109ee0094001811929de283c2588502812f000c0128475093a1b8c2c5859109fa130427b86d108ee17ac351838f096e101c28c8a0f072206e4056813480f7009c150915503f23274a77402580f6279c0128003014101ee1c68003071601ec071802504fa00640578687012e3d040d140af8626055c0f685c10b2e06ba04bc003004a09f4189878c80f7375c012827d00060d046f48313071a0eb4070838a8007000c1728dd70762000c92580971bae0b9469b86d109761b9c36c86e308ee0cbc251805109320a0c2d98b1101062622001c177012e0064001807b0df6) (ReplayFast.packedGroup 6 0x3a3c0198eed2102007c0658047210a059c0998f8725721d3444787eb076641d2023c015009a3a3c84080d909220ec483a4033803e04a40238015009a019c06c8051006612c485c403380b601d401984b11d5500ce5d38589028252943f68805224a069c25c801f025605ac2588d8f006605dc031407580b6007c0958ba7060e0bfca6984b10991016e258908280a314142848589174e51a2023c015009a019c00f812901b204ac02381c7037e2424a34805b1f423aac0b68f58808f007c0948075121201dc5d388ff003e04a444d84b11f423aac85c816d02e612e47338f591c4a014419a8387071a06a41d88047047d01de00988ff1d1e3e1ca348d6f210212440b984ab097241d47098117000e014434f859880eb141400f812928d2016e02d86ef00ea3b1c99140759d8e42f200ac067003e00541618631051604a409584b10992016e0b285251cd100560098067003e005402d807505b6004c0a0830d0a420c6c63b89d902ba142403d943910d61fb434f84b708de135203ac01302820c3400f82db0636057438989d280b70054026806701b2004c0e08521003e0b6c63783210bba0a3c02d8f011f3e3aa485e81a50196100431589f680b7004c00f82db0a4231bc2ee84b9026e004c0e0801f05b60c84147831b05de31dc26b930b023e01dc34f8335000e0db425b83b900f61af40af86d7089a051c4d98b111fb500560268067002a004c290801f05b631bc2ee8013003e0b6c18689d3121203d409b92550bfe0e344fa4015802605ac02680670a42007c16d831b18ee0b7c00a850900f6034a00ac01305b60c6c330830718ee31bc29084c30eba06740cc8df9144e072c09983cd0cf60a8402d802109c2043c29780150676013c51d808d100a0424a58880c809b004c0338521003e013416d831b00ea04e404280ff060e1984261810f02260532087cc77039211f419b8344810b004c09c8075010a013400f82db06360b7c5b9812f024a019c06c84b9029207240a185250c72043c78e41498026007c16d831b05be0c84145838d0026007c16d8149021e0cac796410f8356043a09cc01300ea013400f82db06360b7c63b8b73025e049403385210a1204e403d814380263c0c7d08f5910ca05bc712869f2252101c50341398026019c284804d003e0b6c63b8c6f02d6050c09c8df88287004c026801f05b60c6c183816b00ce142403a82df18ee2dcc09781250a42453c33d866f091a04e419084eb051e3c0c2f88f59202640f486080cf03de188c1684139802601d4026801f05b60c6c16f81250392034e78188651eb101d6009804d003e0b6c63b8c6f063604c4033852105de0bd40e08bc3051601d40ae850909d6132203ac013009a007c0e080d3010a04c409280e300ce148406c91d725c2281c34284b907860c0c2d986b9066a12dc92c8417140627ac03a89f2810b004c026801f05b60c6c16f812f026204940718067010a3c046c68f9f034a043c7ab80d302ba4b840c1410f97c2033c0a9408591d60362026c01301c6019c00f82db02620494042814301b201346c68f0111d6274c15a901129a604e40c6810f12a506361b38183848e3f5209cc30702ba0bfa026c013003e0b6c06c806709720214098812f0272177c026801f0656011c7b9404d8026019c00f82db01b212e40988085027217842ef86b90b6623fc092804d1a0e06340c1801d00a608d4766823d1dad063607b814986563b5a09cc5210786015419781390cc20d8209cc3c3065e015498f946f0db6481a026c01300ce149400f82db0286036425c8685010a04c447f85b30d721aec2ef85e1029227cc0c1801d00aa013411a8139069a27ac20b83c5031a063c0458f531819063e15f850d0c122c44041418d8dca4ff20c1c9f3020e4c7c20382a30a9a47ac588861118e105260098067003e0b6c06c84b90bc2177c35d8131025e14840b5850f01ee0ec409c818309c60ad44ef89e10292275a0c1c1a706d205de392876d039d04e680082b50271050e042801f0262019c8408167210a050c0bac4b901b1050e00981430bc2014c10d8b29043e44440ab41718e260572042c013003e04bc03382db174e42047c581311ade23fc0b39085022e004c35c9539080e021425482b682d3161c29e90f50435059e1268d6e82cb3dcc1208d28828735bc08bc2471f95019e009801f00ce27c2070cf7b0025019e16d89d30026038434e94bb0b661bec1f089ab00ce036434c89f3075618440bf8797227a08343bd40e193ea019c06ec5ff13a5019e0098ba701b21bec03380dd0d3a0f84a5d89f30b6605fc58489f681bb254c00f832b08d218bc4d9901680cf004c00f80d90d0a1bec51589f5240e3dc42d9810313e5011e2348952803f004c00f806f0bbe51040238fc100ce004c00f806f0bc2177c06e80fd20cd0376009801f00de177c317406f90aa004a023c0130006007c34f806f20ca17840238c8507620ee48288d6501ba087c1a584ad0276156498f40dd806e007c83080531d0e124403183cf059501be7108012808f004c42a8013008e3f0400f85e1281218bc83380fd00cf084c4d940478026007c2f0911116524bdc023802d03ee50441dc801e808f007c8308f3b00ce015c02780531aca41440378fb51d0d007e009801f0d3a390c36086d70db6011c92a80d70506004c00f8e43008e))) (q (ReplayFast.packedGroup 6 0x7c027803700d6027c30489f1025a05fc05040b180060364003801f001e04c402780370972002403585a51cd1009625c8685172a329c282846f08e20092035c01f001e001c09888ff0dca04b436b803701ee02c4035801f02621b5c01b845326fe040a035c007003e003c09886d7006e03fc22980f7025a1b9447f8003016201ac06c40ff8c2e179a058ced1046e55b497882fb016e1072035c34702fe04846c68d4b09720b5430c89a080bb043c47f87bb02ce150c27d84bd037210f415e8a0f22920e4c01b859d0b4a0d742038367140e040c09086b119b605fc6948d1b02de24ea004c01f025a000c003801f001e04c402e804f00d6068c771920701ee23fc092812f035a03e407f816b274a50fc20d841d0ae216440588def041600247348165099250a42928e0313e105ae0b5801f026223fc16f8307057e06240d581b110ca3d5c1cf8d1a8363341c1cf8f00835706ac77941ad88ea10620d5c2df02d60c1c43282bf03123d2a035c05d003e003c003813100d606a618d81a9213241d479a84b92a5106a618d818521020e7c6b741859e6a05fca9b4121873e4942035c00f003e001c09888ff009e481c07b805d0bce167420385a500d60af450392e1020603d420f84170722003404540f581ea0362081cd7909da400207ac17f068e2b1a035c01f001e04c447f8407009e03fc1838661057e0624009838f00c1017600f8007001e04c4027920701ee23fc02e8c0b06f6391461f84f3054a0fac15e405d809e003c003801f026223fc01b80f70b0e15f420c81a300ba048428086d3032249da02ec05517ed013e003800f0dae007c08980f5024a000c36d86d911e213bc00f813111fe364485d839f213a0cbc02a8c0b08ea101c01682390b51001e001800f003e04c4081805d001e001c6a586c905be01d400f804f047634e40298c4b16524bdc888821b00d64b8403081eb03f235e40b581851ab2096c66d410380ba001c03a801f035204b418d8d6f2a6e0c6c6b78b9b009e16cc04b8103132106a60078131003d0176007801f02620172079c0f321350176007800700060172009c3510025069e4de801283470f8400941a187a2004a0cec35b0025065e2fe8012832b399400941939c86004a0c7cde300250636167801283072744009417789a2004a0bac555002505b6909801282d353540094167a9ae004a0afce350025057694e801282a73eec0094149a142004a0a3cb730025050e362801282732dfc009412d85b6004a08fd11b0025045e35e801282271aec009410f8df6004a07bc6b9002503d635b801281a71a8400940cf8d3e004a052c69d0025027e2ed8012812f177c009407b8bc2004a031c6c1002501760098075003e540469c82491b22177c588807b0026007c2ef8ed104f2018c0158d59140e0b6c0928a1d02d6163c0c281930b4203dc18d82371a0e346c6c98d6f016602dc02e83db019e306c23e85bc80c7018c009407b8026009c031404f9b22090c6a540379052004a003c241000600dc003824d048e0ec47ec4037800e013c01b406385b608d201bc013003e09341238fd91f623f442ef9279006e08d47e582b1058e3b340d889c700c5013e013801d000e027c007801f020e04bc0b582471faa3ec47e88f671826131c7eb4007813e003c00f8053000e01d4625950125ee04bc8008f73020e40440b58c130ab6404a003c013001e007c04f804f00d640541b8800700a6312c10d92f7070607e48bc810680d7004c35c86bb249e178425081fb02d216da027c01303ee540493f86190b020d7c027869d0832101c18481a122d9013e00981f700a64bbc1bb86a1080d003e009806700d617842ef807b012e003c74f804f014a33cc59484370002090473c8ed10c9a15b2027c06700d6013c1dc8cf2809f013c04b400f812e0294679800f009f07dc1208e78801f004c033806b0bc2025c0528cf3078a087c86a802f009e3a5c007819710861cb43918062814b019c1dc806a812f004c736807b00ce01ac2ef85e10006007c023823b042639e416d956d08d254dc747407b8026019c03585e104362c44736406b9d5a090c12682491cf233cc0358e6c80ef161c5f84067802601ec197809714aa3aac00f80771d5a021467980670f9a3abc3778e8f05b631da04bc003002601dc75685a51cf2176c03d808519e60cbc9fc9248810b004c1978c290156301c2ed800319c901ee00f80771d5a3aa474b839f19e6141c73c9255001e017c03d813300d204ac73180a91c7a069404283371d3e025c757859f0451025e2158c44810b004c00f80771d5a3aa474b839f19e604ac71e80690156029c05480a50a0e39e492a86b917ba4b441c98eaf0bb608ec736821b25ee087cac18001089a156c49a8b1f050a0cd42de94771ca501ee03b8ead1d523a5c1cf8cf30a0e39e4024823b1cd901de03b807b1d2e2f9c2d6809680f70e7475440778c863aba03ac0070025019e754839f180e3a5a02dc12d0025013650e8012808f004c00f82db002b00544038809103e1c5c00989d3008e001c1c689f3145a27d2023c4ef0067126c4fb401580261a7c033804d0066005406c80470a56141428485ae808f004c25c8685000e0e340238491091638f402889f50d2e274c19589f3056618943a940519cb227d2023c9f51b4e27ca00ac067002a42040ba8015009a) (q (ReplayFast.packedGroup 6 0xcc00e8011025a00ac0118ffd0a0e4432019c0190022030c01d8027014e013c019802b003a008ca3380410b6602ec02280ab01520e4c1ae851d010a027c23f8c6f02ae086c0258b1119023f547b3849301a22b9201dc0a9014e013c00c80bb01860114019800300be009c015801d0046519c020801101560e4c28e809f08fe0214637815709b2086c02583351622320401d807880bf009c053804f0032030c015801d0046519c020810718de136202ec451130d01060b386e729fe289a019c05d014e02a418c80110006006405d80c3009e07ac0158027011204c40958033013e339428392d10122017c04e80671f0e3bb470980410296032c5d7812700e102761928eef1d2238547c483f3175d017e83a90771d1a3fe47078ee91f0a41ec02f8173034a14a420740919e6a06140489529097242647c98ef52006111c2014091809a316466480428113052402ec0110006006405d80c300561b5c36d810f0226039400f805d0326339450c8e23132a1b2c3c984510581017600c80c30022044c00f80030db602ec36b80e5014e02a418c85e7046e020c03b83f700ba3452041c01d0046009c64c810f0dae1644711820b08b20f94a148eb8802302ac01583930032007401380ab015200ac01180a5002202b203cc4511271012e015801d0046519c05380a9004e289c64f8e0d29dd00ce055802b07250066055802b00320e4a012d5291e6a12e422b401980f20064025861b01060a7433d8091014a1b5c03186e50dc6027c02780a7000600cc72b8089018e067c221845f01c6049401240338006186c36b86e50dc616cc013801d006612c409b810701125412019c063096e117401940838032012c30d8091013e086c00c804b0c3602a403c82670122008c013801d1742169410440798032012c04186e50d9e008c013801d1742029402780a70056519ca3782b7013a117c03c409d814e18ec03cccfb0669012e04180190122027c0158023003a012c0ab861c8097006437186d70d9e024404f80a50152012c05f8463181212a42ad85270c39012e01580030122027c00e837f0106006437186cf0c12008c013804f0c7602c41fa850b03520a4c0f1845907ca02740718eb90962012c1cd8325030a35c2025cd0500962b447b588d700f102c600185a5013e19ec256951b0352027606d81368107020c63740198032020e116801d0056008c7fe8091004e2e84096809f077a0b8a00cc091013e013c0138019095a000c7228083018e02748c28a07026d0276041804f012202c4063809f0032169425485430cf6008c013801d174202a404e8e0d2b0902c6001804f003212a40418543012211fc2568673000202c206dc0e303c502c6ab18d89099602c415f4083817e020c048804f013e006425685a5027a044c001867b0046009c00e8ba10152086c09b8209020e036c13340b9937e10ba041c00101c90066015801d0046009c5d080a5015631bc98182b728ce0d2c1cb8091013e16cc00c8aff04f600ce4e48003143220ec8b18b11010601cc4f94019805600740118027174202940558c6f26060adca3383970122027c0018a191c8a0a4c1a5804f006612c40a980b91392006441d850122c6118c1608103018d02e605580a7015202e460740198006286405589c910b220ec3ce91630582040c0638019284e03b2081cc6f017e02240d4946907da322a00cd53505d225d400c89788067000c2d984b7016204dc07181030002064406384431392286442082a70e2e00ca012c9c9085e00944c141038156029c0af8e55057d02c6089813c8123008c013801d014a02ac05481170d9a02441d780ad8c6a25da048c0ab0152024431a86f4812302940118027003a2e8404881ff07bd0246001867b0122008c013801d1742013c0568209095a4b8409b40ad8156029c0528117021e11fc27580030db61b5c04880b10db202a4015801d047246a4722827b001a332c05640b1814e0cd2048c04f014a008c013801d1742024408b810f0db61b5c053847f09ce02c405f80e5029902c6053802709ce029408b810f2ac60532048c67b022e1b6c36c86cd0332066c05f80890a6e12a414280ad08fd013e0558549009d01ae6a2803d00bb068425c8f34809f079c02781030162182401580ab017a031406083930b4a027c0018e4500ba02a4048806b041607ec0fc816d193e04860d4811588b23ae41f2406b805602ac06280c10726169404f80031c8a01aa048c0ab00560e4c027809f0006040c05880c501821694722861b0121040e01580ab018a03041c985a5013e000c7228001012103fe19283a5022a35f2058c04f015600ac1c980bd018a03042d2809f000639140728091843601ae22b806b064a0e9469a406b800e0364248810280bb1b5c36d811301ca015610d918a809f00ac055800322920e4c05e80c5008a030405380270046007401b89770dea1b5c36d94d304720ebc2638c6f135a391423f84e71b7e02b2007c4511cd10026077842c800f007c0078007026204bc004810f0f7601342a1803729ce0af461b8a55013e017406c4009801e007c003813111fe013c01b85b301ee02c44f880ff06820154004860900d6160c1998405130e02441db829305561e3c40b949115c903fe004800f003e04c4027803700d61694090800301fd04866bc8241200103fe0588ad1000e) (ReplayFast.packedGroup 6 0x1409780a507b2045a017c0a5022e043c0138779113e007c00a80a50c6a00bc019d3c90abe2382017d537002e2e9a013c0a5022e1b6436d80150dae1aac00f8027011a024c017801b04720cb4018c15d071a2fda017c005025e005405281170db61b5c3558129004e060404685f90126076c36c94610266007c08785b1276210fc5d5847d175a000c05281170d9a1b6c36b86ab0bf20f7c17f857113ba082c9d8802f02ba0e341be402f814a045c36c84e5021e2ccc1c48383022a017a013c0a5022e1b6436d80150dae1aac00f827f29a60f7c2af8565071a001405281170db61b5c00a828301ca087c02b801f04fe1aac36c8129025e51841058133021e055443e8b330722378412f8120802b000c1c680a5022e043c00a843126cd005600f80a5022e043c0e5805d002a03643438987097242ec29888050c8e2032011c44f13d5007e0968004803b1054247811080371b6c36b94d30061004e0bf861108a90046376887716f2318c02480110059003630d841e800b052436b86db000a004ca69800d06ea064c018400d81f6003400c803b00de001400985a102b241b200cc00301b100360a486cd00260014067803308ca11fc07d8019046a55b41e0817500062864a69806f0b42272441d9163058214242408237016e003427590271319004e08d806f000a169400d8ed10a0e00640a486db0d9a1b5c009818d016e301c00e803100f600ba00ec00500de141c00e927f02750076002806f0a0e169400d81490dae1b3436d80190652004c0c6801d016e301c2c885e712ae088a00ec0fb0ef204f2009ced10516042c16491a7063e11fc4aa914f002653ba00cc00502921b3403780b3023200642d285070072063200cc0b3000a01bc2d28236800b006400283b900dd001600e806f01f6001404b84d3003e01040114005804e001201cc1bb038a04f2013c01d016a02cc31b8019019a05d431189f7002e03f200ec01900de0ee400c81750066052436d86d7003a1aac97c918b000a2ca4013804500722bb41138a4a807300cc03785b3009600e4aa792cd13e9012e03785b301f6104a013c01902ea462c594800502921b5c36d801d0d56009c022d10d023636d47fe402782921b5c36d86ab02ea00cc36c86cd019e011401392f7012645e4072821f011e015c7bb825f1b764b3c14b404582ea2cca013c17525ee00cc07d800325c204fc3bc889f03d218dc06280cd0c7a007a00ec01902ea015200cc1490db21b5c07d8045003a008c00f8019004e015200cc023003e052436b80fb005e10c42359367017e00642e7821f00a604fa017c0fb0046007c0a486d90dae009e0c9802e803b01140a486db0db21b3436b806f01f6033c001925504b2007c711801d0d56173c072827f01ae1bb402482530afe02a413584a50052060c17c819b0aee25bc03c401d82921b5c03786d901f6096400180270436012400e8218804f03ec0a486d700de1b6412c801f01d603ec0a486d700de1b6412c801f24aa388c22c802703260fdc23c83251f7d009e07d81490dae01bc36c8259003e4954711862f02b6009a022c06f010a01bc0018077231501060378041074a1f340f940418f9a181a01cc523076a007a017d105005d00ce04b8138805f10c477180ec8057043c7194027a0da0c9482b402588a22b9a011c023064a0e946b04023a0a60e6c6b3400b863631bc63b900f08e630ec0324009821e150c2a086e3001204cc060810f0286018c71686ed192100260878149004a038407b8023021e150425e84f909f61b9c36886e30a86068c0ca801d1dc60db41c980b7015602d408e8237025204bc25b8483066a00e48f28265005e231404d800900ae017c07f800b10f6322c1cd8772801350a461c80271e6a010c0048ba6804f1b2c38d898b12e655944b3402581c203dc011810f0a821b440d1836d0726047463b4023821e150c33d866f23ce018a00ec02b008a29540198c73003a150c09480fa803b00ac0228a55003a008c0199467040a07ec6398041072602dc05a8321046e00440348027004a012c027898728d204a4228801e809f163c0cb404b80d2041c0b081e9012a0794a348279120100ce020802b008a0e4c05b8a55016a0c840678ee30462004400e80690ac6009c15b84ad006600e426c810703d204da01cc0b5021e0fc42a084fb01cd00ce01580450ac601047718231019e0adc23f8393016a02dc52a823700220074034802709ce00cc025803904ce082410585870b0a013ca14805f022a013461c86cb101a1e4c435807313ee2e9c9d7815080bf03cc03f839f1cd1013e77193c5115500e601580270046374c6f781970c3600e40008411057d012e0198041008a00ac1c980b7046e3b8c008801d00d2009c011810f0226012c6f781970072073450381448097044c00f86d90dae158c00e82670412161c20a8099010500ce020802b008a0e4c05b80b5064208dc008801d00d201ac01940458082004400e80690ac6009c01180a5013e068c36b86db04721634103897703f6011417d806a808b1b6c18d8c9d174501060d3801d0056008c7fe801100d2158c04f83931dc602dc022804b23b207fc020404580560e4c08e8d69008a048a025c0d305b2043425682b6808b109c0a64041825a18bc069818f00c627740b18d212b4a00ee25c89868067481c08f40118032)))) (q (q (ReplayFast.packedGroup 6 0x7c008804f0015004601080230006036400880e10016006c1058da3029a155c47d402380220c14020402180060044070800b0036082c01080230bfe03644c588c715ce2bcc3058557125600f40e68ac9104a130c0364023803e2934010800b0d0e007c99b886b1702293a010c01f061a008401189670006007c45180e114920364008800b0036082c30c8217149e182c2ab891106c200a42b0937904ea00cc25c80f08047008400f8a4c8043000c186801101c2002c00d820b01b20084573898b118e186410b8af30c46182c2ab892b06c20734014856126f22b2413a803309720d1c22d4021803e006c97785c10c4a0b12008c00b0d0e006c105801f00221b2c75c879327ba28d2008c6110c162bbc00880270c2600b4005801b0416007c0e68021004609da018c01f149500860e680308023000c01680e10016006c105801f0436318c43b802100b21e2401190d7014a157c0c3821903ee25dc30f86f30d3225ac008896c805b000c070801b003e54a479a802d006e1b5c008402d803e038400580172a6e54a40138687003607346458613089e00c42258990804f000c00586870036082c00f80730f261b2c30592250006007c00d820b001601cc34387930d96182c3c490d7004e18fc37940278d32293a011c78921ae4cdc00f80230de61a64526402380161a1c3c9863f0d95002e0058038802703744fa400b800630e400580750025002e01f8003004e008c00d820b003e002c18d8ba7007e00b484585291f1a00ec23089f2805b000c01f80279432080a005c0031432002c009c4ef08a2080a005c0030036086c182861b16524bdc8888521003e004c0138057135a087c030946718de31dc0e08bc300160394147840b19fa2ec429480468027006c10d83051652004c064802c8027000c00d86c925ee0364970838d0096110c1e180130092087c2ad862f006a399c1e4404b8006286451789b300a23c4a020c6190d560c8a016d155005a137401b402d8cc2007c01693ab01f22a3c1e68c6f18ee403a01ec14102e100467aa887718c6086c00f80cf006e01d43668011097200f425f815d25dd00c600182170c3200c200dc01b0096014c02085c115d9014e00d838d09dd012e2e6801a80431b5c01b401b81c2006c0298ced004250b418480750701008602580211abe01540018699052a1a1c41d87990576458c9ee86ff01b203a4406886b077627fc7c08425036a0ff490c823b2995015600b8aee80434a8c00180550042286402586990511015600180211432006c00f8ba713e628bc4fb862303b208444f5402193e2014c02586990036007c0ce942d254618bc4d98677198a467c5cf8021174d014e02586990036007c029814d13ee4a8c18d8ba70c46326c8cf40539b461a1c025801b101a21ac0a6897307c62632025c01f12ce000c00f80530212006c4c9858f0095014e001801f0212006c02281cd0f7a012e52488410e2e293c3ee8a42808b007c4b3401b8036007c524892700062b444f880ef0dfe182c574401b808a006401b86d7009603bc02986ff0c22182c00d8aee80a700dc36b801b003e013e00b8a4a8097006401b86d701aa24a400dc0370d9a033c00f81690b1a01d433b84750972119400d8fde808b000c61c89f7077611444a9804500ea27ca022c623140a09444ee8036808301d4277403f8b9a27ca01dc00713e900e607089f080671414284852c805f11440758ac4804f015c98c400588d2001200ec1470009006e0958004802b04a4002401382660012007c113000900360978004800f000c0028007002a003404b8133013e0dec2d2800f0026006c80083a51a8d006e002800f001a025c0998015013e001c1bd859f048235e43228d8080270014007800d012e04cc04f800706f616949478d7a801f003404b809f01ea001e0028015001a025c099809f0006001c3398675120a23fc19283590f56028c47c4007800a006c0038003002a003404b8113014a003c27c8bff0a8215ec09681e706362bfc25482bf0c3609a4148400f800a006c0038003002a003409981cb113e1de4096802f01b2025c04f80a5002612e42d2800e8027186c4f88a7f0102514c07781790f22022c3b2801d02fa00fc03e8fcf17e23914acf4007800a000c00a800d012e027c0e58a19025a009c06c8033000e27c407780390026028201cc60b1191001e22884b9000e37040bd403381024c4c22884b9178d00be00680d9013e2c440028097022616cc02d817f227d009e002800d0006027c08981d1162223ec06c89c90aae254a00dc005002a0034089801b009a143a00dc00500360034089846d002a013404b809f08a202e200dc005001a044c2368005002a00340018097013e044c0e5804d1432143c4e480d9101a02e425c92c0802b000c00680c502020014062800d012e044c218873f002a36a4286812d063610cc2ba401581b2001400680970226016c0bf85b308862c2463e913e801b029408b810f002a007c013889f0ef218d40198005014a045c087801f002a006c01c802f004e1de444f86db0dae1aac09986d90d9a18d413885b100ca159c05e80c50506082c97b84af0786003459980d9007627c42ab8080807712e401e402f814a045c08780270ef2227c00f80150c6a00bc019c0a5006500be002802f003e0c6c05281170266005400d8d448073) (q (ReplayFast.packedGroup 4 0x22011c625002216cc03a82270d360ac42ff8043002a20742cd402180060034002800101b224a407787ff15dd0026113869b059a166a000c00d0062000c00780050042036400885b300ea004c343801f0c4a0054418886b1a06486c28280230972292400480010886192c1f781d3246a37aa011c00301b203bc06f8a4e8043007c48840178aa6089c34d81f5101e2074238880d011634ba00ac003001e0364077868722f61f5c5c0948f0556494c9db865b068e125452d84b9147a07445354013803e000c00980d9000a23ec07789670ffe2632009c045001a262400780110b6601d42ff8625056254d45c68981285203ac0d7400f801e002a006c017000b00144fa801f004100162ca8005003e004a002c005003e274a002c9f50c4a254c00585b30562089c002802713e601ec011862f13ee003400a874b029e39f476d84290365009e0018953060a189406c8135069a27ac30d836e8047000c15889f50bfe0c4400282270c4a225c06c800b0b6618bc4fb901d1ef21d2c0a784b903ae35243b340218006274c34c80d90016025c04f89f302fe184404b80070b6626cc010919713ed00862d988111026435c41886f10c96141422184510a8627c2009cba70025006e2218dc48017002c00d820b0042004400b868727ba1e4c5b386ca8043) (ReplayFast.packedGroup 3 0x118c25c90988013007c0574001803e00240098001061200342ca8a4b044e004436486cf003a54dc1ba8c60802b054c026850508862bbc00585b3139d00460078013000211b4004800b166616cc008815300360132008c00f001200340098001149611b45638ae5020a2bba004c01f001e004c00081cd00ea0024057895e8013000c03a8013000207340048a4301b2184c27d84c3010e2922004c00f0006073430c8075061203642ca82b1044e0dd421d817712be00bc23184c3202212e45628cd915d10006010801300020014001800f0c4a00442d98619052a0364343802307d2002400b892c801301d41588015103a))) (q (ReplayFast.packedGroup 2 0xd1c309818b131605dc49540078006002c04f85b3000a1a1c000802507762bca001c00d001e00045768007000a007c52586990006002c2d98097002200ac3dd85050886273c57740118d0e2b9422883bb15dd000e00f8a4b0d32000c06c8ac7003e292c14a800b1666025c46b80f506f603ac494801515ca) (q (ReplayFast.packedGroup 1 0x7c001800b013e00140008019149a0a5400380091256235c3058af28013000c005809f000207344c540078006002c04f8001000e006400280091592) (ReplayFast.packedGroup 0 0x300ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38801 : (runProg 6 (evenMask 217) (s38801,get4 s38801 0) p38801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h56 h63 h64 h76 h84 h90 h96 h99 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38801 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,Z7607,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z5356 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,Z6224,Z1954,Z1954⟩,⟨(R Z2740 u61 61),(R Z6978 u108 108),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R Z269 u8 8),Z4092,(R Z7787 u108 108),(R Z269 u8 8)⟩,⟨Z1127,(R (R Z5515 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6548 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7114 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4930 u22 22),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1498,Z5661,Z1498,Z1498⟩,⟨(R u126 Z2394 126),Z6751,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3318,(R Z7283 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z680,(R (R (R Z5236 u22 22) u32 32) u96 96),Z680,Z680⟩,⟨Z1762,Z5968,Z1762,Z1762⟩,⟨Z2596,Z6862,Z2596,Z2596⟩,⟨Z3519,(R Z7447 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,Z7632,(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R Z5390 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1977,Z6284,Z1977,Z1977⟩,⟨(R u56 Z2826 56),(R Z7023 u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4308 u90 90),(R Z7812 u108 108),(R u7 Z315 7)⟩,⟨(R u121 Z1279 121),Z5564,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u108 108),Z6608,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u121 Z3048 121),(R Z7159 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4980 u32 32) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5703 u117 117),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2454,Z6778,Z2454,Z2454⟩,⟨Z3352,Z7304,Z3352,Z3352⟩⟩,⟨⟨Z705,(R Z5261 u22 22),Z705,Z705⟩,⟨Z1834,(R Z6016 u108 108),Z1834,Z1834⟩,⟨Z2646,Z6886,Z2646,Z2646⟩,⟨Z3593,Z7480,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3839,(R Z7682 u108 108),(R u1 Z44 1)⟩,⟨(R u24 (R u20 Z976 20) 24),(R (R Z5431 u32 32) u96 96),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R u71 Z2023 71),Z6356,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u56 Z2884 56),Z7051,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4441 u32 32) u96 96),Z7847,(R u71 Z365 71)⟩,⟨Z1372,(R (R Z5598 u32 32) u96 96),Z1372,Z1372⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6700 u108 108),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R Z3120 u108 108),Z7196,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z599,Z5030,Z599,Z599⟩,⟨Z1712,(R Z5764 u117 117),Z1712,Z1712⟩,⟨(R Z2501 u108 108),Z6805,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3412,Z7364,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z745 71),(R Z5293 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1863,Z6080,Z1863,Z1863⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6909,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3663,(R Z7526 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,Z3877,(R (R Z7759 u28 28) u108 108),Z141⟩,⟨Z1054,Z5471,Z1054,Z1054⟩,⟨Z2074,Z6416,Z2074,Z2074⟩,⟨(R u121 Z2950 121),Z7076,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z436,Z4628,Z436,Z436⟩,⟨Z1458,(R (R (R Z5628 u32 32) u96 96) u117 117),Z1458,Z1458⟩,⟨Z2336,Z6730,Z2336,Z2336⟩,⟨(R u126 Z3206 126),Z7237,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z646,(R (R (R Z5204 u22 22) u90 90) u117 117),Z646,Z646⟩,⟨Z1743,(R Z5839 u117 117),Z1743,Z1743⟩,⟨(R u121 Z2541 121),(R Z6840 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3451,Z7397,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z795 76),(R Z5322 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1923 u117 117),Z6160,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2706,Z6934,Z2706,Z2706⟩,⟨Z3725,Z7564,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3761,(R Z7619 u108 108),(R u1 Z10 1)⟩,⟨Z859,(R Z5363 u90 90),Z859,Z859⟩,⟨Z1962,Z6234,Z1962,Z1962⟩,⟨Z2772,(R Z6996 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z288,(R Z4108 u117 117),(R Z7791 u108 108),Z288⟩,⟨(R u71 Z1171 71),Z5521,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,(R Z6560 u28 28),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7133 u28 28) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z493,(R (R (R Z4939 u32 32) u90 90) u96 96),Z493,Z493⟩,⟨(R u126 Z1546 126),(R Z5668 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u63 Z2404 63),(R Z6760 u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3322,(R Z7289 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z685,(R (R (R Z5241 u22 22) u32 32) u96 96),Z685,Z685⟩,⟨(R u99 Z1794 99),Z5978,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2605,Z6872,Z2605,Z2605⟩,⟨Z3563,(R Z7457 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R Z7650 u28 28),(R u65 Z32 65)⟩,⟨(R Z943 u23 23),(R Z5395 u90 90),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1992 7),Z6296,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2836 63),(R Z7031 u108 108),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4369 u32 32) u96 96),Z7817,(R u71 Z321 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5573 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6656,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3071,(R Z7163 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4985 u32 32) u96 96),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u1 Z1668 1),(R Z5728 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2472,Z6788,Z2472,Z2472⟩,⟨Z3372,(R Z7322 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),(R Z5266 u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1838,Z6028,Z1838,Z1838⟩,⟨(R u99 Z2655 99),(R Z6891 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3610,Z7486,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R (R Z7737 u28 28) u108 108),(R u65 Z64 65)⟩,⟨(R u24 (R u20 Z983 20) 24),(R (R Z5436 u32 32) u96 96),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R u56 Z2038 56),Z6370,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 (R u24 Z2897 24) 56),Z7056,(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩⟩,⟨⟨Z387,(R (R (R Z4453 u32 32) u96 96) u117 117),(R Z7851 u108 108),Z387⟩,⟨Z1378,(R (R Z5603 u32 32) u96 96),Z1378,Z1378⟩,⟨(R Z2268 u12 12),Z6712,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7202,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z615,Z5040,Z615,Z615⟩,⟨Z1724,Z5772,Z1724,Z1724⟩,⟨(R Z2505 u108 108),Z6812,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3420,Z7369,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5299 u22 22) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1885,Z6104,Z1885,Z1885⟩,⟨(R u56 Z2677 56),Z6916,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3675,Z7533,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3881,(R (R Z7763 u28 28) u108 108),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1074 u117 117),Z5489,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2080 u120 120),Z6440,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2954 121),Z7080,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z450,Z4656,Z450,Z450⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5634 u32 32) u96 96) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2345,Z6734,Z2345,Z2345⟩,⟨(R u126 Z3210 126),Z7257,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z651,(R Z5210 u22 22),Z651,Z651⟩,⟨Z1750,(R Z5853 u117 117),Z1750,Z1750⟩,⟨(R Z2556 u117 117),(R Z6846 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3470,(R Z7407 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R Z808 u96 96),(R (R (R Z5340 u32 32) u90 90) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1928,Z6172,Z1928,Z1928⟩,⟨(R Z2716 u84 84),Z6940,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3732,(R Z7588 u28 28),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R Z7623 u108 108),(R u1 Z15 1)⟩,⟨(R u20 Z878 20),(R Z5368 u90 90),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1968,Z6248,Z1968,Z1968⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7003,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z292,(R Z4224 u22 22),Z7796,Z292⟩,⟨(R Z1177 u88 88),Z5530,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2151,Z6572,Z2151,Z2151⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7141 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z4953 u32 32) u96 96),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u63 Z1572 63),Z5685,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u107 Z2428 107),Z6766,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3326,Z7294,Z3326,Z3326⟩⟩,⟨⟨Z695,(R Z5247 u22 22),Z695,Z695⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z5992 u28 28),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2611,Z6876,Z2611,Z2611⟩,⟨Z3569,Z7463,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,Z7673,(R u1 Z36 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5406 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6318,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7036,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4408 u117 117),(R Z7837 u108 108),(R u71 Z326 71)⟩,⟨Z1341,(R (R Z5587 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6672,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7167 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),Z4992,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1692 65),Z5738,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6793,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3378,Z7331,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),(R Z5272 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 Z1847 99),Z6038,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2661,Z6896,Z2661,Z2661⟩,⟨Z3632,Z7496,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R Z7743 u28 28),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z5441 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u56 Z2047 56),(R Z6386 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2939 57),Z7062,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4469,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R (R Z5610 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2313,Z6716,Z2313,Z2313⟩,⟨(R u126 Z3198 126),Z7215,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z623,(R (R Z5193 u22 22) u90 90),Z623,Z623⟩,⟨Z1734,(R Z5784 u117 117),Z1734,Z1734⟩,⟨(R u57 Z2512 57),Z6816,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3427,(R Z7384 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z5313 u90 90),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1897,Z6116,Z1897,Z1897⟩,⟨(R u20 Z2681 20),(R Z6922 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3691,Z7541,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,(R Z7767 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1110,Z5497,Z1110,Z1110⟩,⟨(R u57 Z2089 57),Z6460,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2958 121),Z7094,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z460,(R Z4680 u117 117),Z460,Z460⟩,⟨Z1479,(R (R Z5641 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u126 Z2380 126),Z6742,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7266,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,(R Z5220 u22 22),Z657,Z657⟩,⟨Z1754,Z5874,Z1754,Z1754⟩,⟨Z2579,(R Z6852 u108 108),Z2579,Z2579⟩,⟨Z3475,Z7417,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5345 u32 32) u90 90) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1936,Z6184,Z1936,Z1936⟩,⟨Z2722,Z6953,Z2722,Z2722⟩,⟨Z3738,(R (R Z7593 u28 28) u108 108),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R Z7627 u108 108),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5376 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1973,Z6264,Z1973,Z1973⟩,⟨(R u126 Z2816 126),Z7013,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z296,(R (R (R Z4263 u32 32) u90 90) u96 96),(R Z7808 u108 108),Z296⟩,⟨(R u57 Z1248 57),Z5540,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2162 u46 46),Z6592,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7148 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4972,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z1600 u96 96),Z5693,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u107 Z2434 107),Z6773,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3337,Z7299,Z3337,Z3337⟩⟩,⟨⟨Z701,(R Z5252 u22 22),Z701,Z701⟩,⟨Z1830,Z6008,Z1830,Z1830⟩,⟨Z2635,Z6881,Z2635,Z2635⟩,⟨Z3575,Z7474,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,Z7677,(R u1 Z40 1)⟩,⟨(R Z969 u67 67),Z5421,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u71 Z2018 71),Z6340,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7044,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4431 u32 32) u96 96),(R Z7843 u108 108),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1364 u28 28),(R (R Z5592 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2253,Z6685,Z2253,Z2253⟩,⟨Z3106,Z7173,Z3106,Z3106⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z5005,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5745,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2489,Z6801,Z2489,Z2489⟩,⟨Z3385,(R Z7356 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z736 71),(R Z5286 u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 Z1854 99),Z6046,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2669,Z6900,Z2669,Z2669⟩,⟨Z3641,Z7500,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z87,Z3873,(R Z7754 u28 28),Z87⟩,⟨(R (R Z1047 u22 22) u23 23),Z5457,(R (R Z1047 u22 22) u23 23),(R (R Z1047 u22 22) u23 23)⟩,⟨Z2061,Z6404,Z2061,Z2061⟩,⟨(R u57 Z2946 57),Z7070,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4536,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R (R Z5615 u32 32) u96 96),Z1393,Z1393⟩,⟨(R (R Z2320 u46 46) u61 61),Z6725,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 Z3202 126),(R Z7223 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z631,(R (R Z5198 u22 22) u90 90),Z631,Z631⟩,⟨Z1738,Z5826,Z1738,Z1738⟩,⟨(R u57 Z2524 57),Z6824,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3443,Z7389,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u32 32),(R Z5317 u90 90),(R (R (R Z784 u8 8) u12 12) u32 32),(R (R (R Z784 u8 8) u12 12) u32 32)⟩,⟨Z1919,Z6146,Z1919,Z1919⟩,⟨(R u20 Z2686 20),Z6927,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3710,Z7559,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4060 u90 90),Z7774,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u88 88),(R (R Z5510 u32 32) u96 96),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u121 Z2115 121),Z6488,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),Z7102,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4921 u22 22) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1490,Z5653,Z1490,Z1490⟩,⟨(R u126 Z2388 126),Z6747,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7270,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5229 u22 22),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1758,Z5950,Z1758,Z1758⟩,⟨Z2585,Z6858,Z2585,Z2585⟩,⟨Z3509,Z7422,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1945 u46 46),Z6204,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2729,Z6966,Z2729,Z2729⟩,⟨Z3752,Z7597,Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,(R Z7608 u108 108),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z5357 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1957,Z6226,Z1957,Z1957⟩,⟨(R Z2741 u61 61),(R Z6992 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z4096,Z7788,(R (R Z270 u8 8) u22 22)⟩,⟨(R Z1128 u88 88),(R (R Z5516 u32 32) u96 96),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6550 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7117,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4931 u22 22),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1499,Z5664,Z1499,Z1499⟩,⟨Z2396,Z6752,Z2396,Z2396⟩,⟨Z3319,Z7284,Z3319,Z3319⟩⟩,⟨⟨Z681,(R (R (R Z5237 u22 22) u32 32) u96 96),Z681,Z681⟩,⟨Z1763,Z5972,Z1763,Z1763⟩,⟨Z2598,Z6869,Z2598,Z2598⟩,⟨Z3521,(R (R Z7449 u28 28) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R Z7646 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5391 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z6288,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7025,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R (R Z4320 u32 32) u96 96),(R Z7813 u108 108),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R u121 Z1280 121),Z5566,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u108 108),(R Z6614 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7160,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4981 u32 32) u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1605 u127 127),Z5710,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2459,Z6779,Z2459,Z2459⟩,⟨Z3353,Z7307,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),(R Z5262 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1835,Z6020,Z1835,Z1835⟩,⟨(R u99 Z2647 99),Z6887,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3595,Z7481,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,(R Z7683 u108 108),(R u1 Z45 1)⟩,⟨(R u24 (R u20 Z977 20) 24),(R (R Z5432 u32 32) u96 96),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨Z2030,(R Z6362 u28 28),Z2030,Z2030⟩,⟨(R u56 (R u24 Z2885 24) 56),Z7052,(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4444 u32 32) u96 96),Z7848,(R u71 Z367 71)⟩,⟨Z1373,(R (R Z5600 u32 32) u96 96),Z1373,Z1373⟩,⟨(R (R Z2265 u12 12) u43 43),Z6708,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨(R Z3121 u108 108),Z7197,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z603,(R Z5032 u117 117),Z603,Z603⟩,⟨Z1713,Z5766,Z1713,Z1713⟩,⟨(R Z2502 u108 108),(R Z6808 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3413,Z7365,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5294 u22 22) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1870 u108 108),Z6092,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2674,Z6911,Z2674,Z2674⟩,⟨Z3665,(R (R Z7527 u28 28) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3878,(R Z7760 u28 28),(R (R Z163 u8 8) u12 12)⟩,⟨Z1060,Z5481,Z1060,Z1060⟩,⟨(R Z2077 u120 120),Z6426,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2951 121),Z7077,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,Z4632,Z440,Z440⟩,⟨Z1459,(R (R Z5630 u32 32) u96 96),Z1459,Z1459⟩,⟨Z2339,Z6731,Z2339,Z2339⟩,⟨(R u126 Z3207 126),(R Z7251 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z647,(R (R Z5206 u22 22) u90 90),Z647,Z647⟩,⟨Z1744,Z5841,Z1744,Z1744⟩,⟨(R u121 Z2542 121),(R Z6842 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3454,Z7398,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5323 u90 90) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1924,Z6162,Z1924,Z1924⟩,⟨(R Z2713 u120 120),(R Z6936 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3726,Z7566,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3762,Z7620,(R u1 Z11 1)⟩,⟨Z864,(R Z5365 u90 90),Z864,Z864⟩,⟨Z1963,Z6236,Z1963,Z1963⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z6997 u28 28) u108 108),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z289,Z4116,(R Z7792 u108 108),Z289⟩,⟨(R u71 Z1172 71),Z5522,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2138,(R Z6562 u28 28),Z2138,Z2138⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7135 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4941 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5670,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2405,Z6763,Z2405,Z2405⟩,⟨Z3323,Z7290,Z3323,Z3323⟩⟩,⟨⟨Z689,(R (R (R Z5242 u22 22) u32 32) u96 96),Z689,Z689⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5980,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2607,Z6873,Z2607,Z2607⟩,⟨Z3564,Z7458,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,Z7654,(R u65 Z33 65)⟩,⟨Z954,(R (R Z5399 u90 90) u117 117),Z954,Z954⟩,⟨(R u7 Z1993 7),Z6300,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2839 63),(R Z7032 u108 108),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4372 u32 32) u96 96),Z7834,(R u71 Z322 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5575,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2228 107),(R Z6660 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3079,Z7164,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4986 u32 32) u96 96),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u1 Z1669 1),Z5732,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6789 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3373,Z7326,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),(R Z5269 u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1841 u35 35),Z6030,(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨(R u99 Z2656 99),Z6892,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3611,Z7488,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R Z7739 u28 28),(R u65 Z65 65)⟩,⟨(R u20 Z986 20),(R (R Z5437 u32 32) u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2041,Z6380,Z2041,Z2041⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7058 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4455 u32 32) u96 96) u117 117),Z7852,(R u1 Z389 1)⟩,⟨Z1384,(R (R (R Z5604 u32 32) u96 96) u117 117),Z1384,Z1384⟩,⟨Z2295,Z6713,Z2295,Z2295⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7205 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z618,(R Z5043 u117 117),Z618,Z618⟩,⟨Z1726,(R Z5775 u117 117),Z1726,Z1726⟩,⟨(R Z2506 u108 108),Z6813,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3422,Z7372,Z3422,Z3422⟩⟩,⟨⟨Z758,(R Z5301 u22 22),Z758,Z758⟩,⟨Z1893,Z6108,Z1893,Z1893⟩,⟨(R u56 Z2678 56),Z6918,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3677,Z7534,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z194,Z3882,(R (R Z7764 u28 28) u108 108),Z194⟩,⟨(R Z1075 u117 117),(R Z5490 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2081 u120 120),Z6442,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2955 121),Z7082,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z457,(R Z4660 u117 117),Z457,Z457⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5636 u32 32) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2346,Z6735,Z2346,Z2346⟩,⟨(R u63 Z3229 63),Z7259,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z652,(R Z5212 u22 22),Z652,Z652⟩,⟨Z1751,Z5855,Z1751,Z1751⟩,⟨Z2560,(R Z6847 u28 28),Z2560,Z2560⟩,⟨Z3471,Z7408,Z3471,Z3471⟩⟩,⟨⟨Z811,(R (R (R Z5341 u32 32) u90 90) u96 96),Z811,Z811⟩,⟨Z1930,Z6176,Z1930,Z1930⟩,⟨(R (R Z2717 u84 84) u120 120),Z6941,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3733,(R Z7589 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,Z7624,(R u1 Z16 1)⟩,⟨(R u20 Z879 20),(R Z5371 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1969,(R Z6254 u28 28),Z1969,Z1969⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7004,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z293,(R (R Z4240 u22 22) u117 117),Z7803,Z293⟩,⟨Z1235,Z5535,Z1235,Z1235⟩,⟨(R Z2157 u46 46),Z6580,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3020 57),Z7144,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4966 u32 32) u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1574 u23 23) u32 32),Z5688,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2429,Z6767,Z2429,Z2429⟩,⟨Z3331,Z7295,Z3331,Z3331⟩⟩,⟨⟨Z696,(R Z5248 u22 22),Z696,Z696⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5996,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2612,Z6877,Z2612,Z2612⟩,⟨Z3570,(R Z7464 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3828,(R Z7674 u108 108),(R u1 Z37 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5413 u90 90) u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2012 71),Z6328,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7037,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4424 u32 32) u96 96),(R Z7838 u108 108),(R u71 Z330 71)⟩,⟨Z1353,(R (R Z5588 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u107 Z2234 107),(R Z6674 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7168 u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),Z4995,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1694 65),(R Z5739 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2482,(R Z6796 u28 28),Z2482,Z2482⟩,⟨Z3380,Z7334,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5273 u22 22) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 Z1848 99),Z6040,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2666,(R Z6897 u108 108),Z2666,Z2666⟩,⟨Z3633,(R Z7497 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R (R Z7744 u28 28) u108 108),(R u65 Z69 65)⟩,⟨Z1041,Z5444,Z1041,Z1041⟩,⟨(R Z2052 u8 8),Z6392,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u57 Z2940 57),Z7063,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4508,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R (R Z5611 u32 32) u96 96),Z1390,Z1390⟩,⟨(R (R Z2316 u46 46) u61 61),Z6718,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3199 126),(R Z7217 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z625,(R (R (R (R Z5195 u22 22) u32 32) u90 90) u96 96),Z625,Z625⟩,⟨Z1735,(R Z5819 u117 117),Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z6817,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3428,Z7386,Z3428,Z3428⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R (R (R Z5314 u32 32) u90 90) u96 96),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1898,Z6120,Z1898,Z1898⟩,⟨(R u56 Z2683 56),Z6923,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3696,(R Z7553 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,(R Z7768 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R Z5499 u117 117),Z1112,Z1112⟩,⟨(R u57 Z2100 57),Z6472,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2959 121),(R Z7097 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4696 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1484,(R (R (R Z5643 u32 32) u96 96) u117 117),Z1484,Z1484⟩,⟨(R u126 Z2382 126),Z6743,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7267,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,(R (R (R Z5222 u22 22) u32 32) u96 96),Z663,Z663⟩,⟨Z1755,Z5898,Z1755,Z1755⟩,⟨Z2581,Z6854,Z2581,Z2581⟩,⟨Z3501,Z7418,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1937,Z6188,Z1937,Z1937⟩,⟨Z2723,(R Z6955 u108 108),Z2723,Z2723⟩,⟨Z3739,(R Z7594 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R Z7628 u108 108),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5377 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1974,Z6272,Z1974,Z1974⟩,⟨(R u126 Z2818 126),Z7014,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z297,(R (R (R Z4264 u32 32) u90 90) u96 96),Z7809,Z297⟩,⟨(R u121 Z1274 121),Z5544,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,Z6593,Z2171,Z2171⟩,⟨(R u57 Z3033 57),Z7149,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4973,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5696,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u107 Z2438 107),Z6774,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3339,Z7301,Z3339,Z3339⟩⟩,⟨⟨Z702,(R Z5256 u22 22),Z702,Z702⟩,⟨Z1831,Z6009,Z1831,Z1831⟩,⟨(R Z2638 u35 35),Z6883,(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3579,(R Z7475 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R Z7678 u108 108),(R u1 Z41 1)⟩,⟨(R u24 (R u20 Z971 20) 24),Z5423,(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u71 Z2019 71),Z6342,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u56 Z2879 56),Z7047,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4432 u32 32) u96 96),(R Z7844 u108 108),(R u71 Z361 71)⟩,⟨(R Z1365 u28 28),(R (R Z5593 u32 32) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2254,Z6688,Z2254,Z2254⟩,⟨Z3115,Z7182,Z3115,Z3115⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z5006,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5748 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2490,(R Z6802 u108 108),Z2490,Z2490⟩,⟨Z3386,(R Z7357 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5288 u22 22) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1856,Z6052,Z1856,Z1856⟩,⟨(R u20 Z2670 20),Z6901,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3653,Z7506,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R (R Z7755 u28 28) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u23 23),(R Z5460 u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2067,(R Z6409 u28 28),Z2067,Z2067⟩,⟨(R u57 Z2947 57),(R Z7072 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4548,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u76 Z1430 76),(R (R Z5625 u32 32) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2325,Z6726,Z2325,Z2325⟩,⟨(R u126 Z3203 126),Z7226,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z632,(R (R Z5200 u22 22) u90 90),Z632,Z632⟩,⟨Z1739,Z5830,Z1739,Z1739⟩,⟨(R u57 Z2525 57),(R Z6825 u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3445,Z7390,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z785 76),(R Z5319 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1920 u117 117),Z6148,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2694,(R Z6928 u108 108),Z2694,Z2694⟩,⟨Z3712,Z7560,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4069 u32 32) u96 96),Z7775,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u88 88),(R (R Z5511 u32 32) u96 96),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u121 Z2117 121),Z6492,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),Z7105,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z4924 u22 22) u32 32) u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1495,Z5655,Z1495,Z1495⟩,⟨(R u126 Z2390 126),Z6748,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3302 126),Z7271,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5231 u22 22) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1759,Z5956,Z1759,Z1759⟩,⟨Z2586,(R Z6859 u108 108),Z2586,Z2586⟩,⟨Z3512,Z7428,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z845 65),(R Z5352 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1949 u46 46),Z6212,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2731,(R Z6967 u108 108),Z2731,Z2731⟩,⟨Z3753,Z7599,Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,Z7611,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z5359 u90 90) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1960,Z6228,Z1960,Z1960⟩,⟨(R Z2743 u61 61),(R Z6993 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z4100,Z7789,(R (R Z271 u8 8) u22 22)⟩,⟨(R u71 Z1167 71),(R (R (R Z5517 u32 32) u96 96) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R Z6552 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7131 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z484,(R (R Z4933 u22 22) u117 117),Z484,Z484⟩,⟨(R u126 Z1535 126),Z5665,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2401,Z6758,Z2401,Z2401⟩,⟨Z3320,(R Z7287 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z683,(R (R (R Z5239 u22 22) u32 32) u96 96),Z683,Z683⟩,⟨Z1764,Z5974,Z1764,Z1764⟩,⟨Z2599,(R Z6870 u108 108),Z2599,Z2599⟩,⟨Z3522,Z7453,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R (R Z7648 u28 28) u108 108),(R u65 Z30 65)⟩,⟨Z917,(R Z5392 u90 90),Z917,Z917⟩,⟨(R u7 Z1986 7),Z6292,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7028,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4348,(R Z7814 u108 108),(R u71 Z318 71)⟩,⟨(R Z1282 u90 90),Z5567,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2187,Z6622,Z2187,Z2187⟩,⟨(R u121 Z3059 121),Z7161,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4983 u32 32) u96 96),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1659,(R Z5713 u117 117),Z1659,Z1659⟩,⟨Z2461,Z6780,Z2461,Z2461⟩,⟨Z3355,(R Z7316 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),(R Z5263 u22 22),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1836,Z6022,Z1836,Z1836⟩,⟨(R u99 Z2649 99),Z6888,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3596,Z7482,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R Z7735 u28 28),(R u65 Z62 65)⟩,⟨(R u20 Z980 20),(R (R Z5433 u32 32) u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2032,(R Z6364 u28 28),Z2032,Z2032⟩,⟨(R u56 (R u24 Z2888 24) 56),Z7054,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4448 u32 32) u96 96),(R Z7849 u108 108),(R u71 Z369 71)⟩,⟨Z1374,(R (R Z5601 u32 32) u96 96),Z1374,Z1374⟩,⟨(R (R Z2266 u12 12) u43 43),Z6709,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨(R Z3123 u108 108),(R Z7198 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z606,Z5036,Z606,Z606⟩,⟨Z1714,Z5768,Z1714,Z1714⟩,⟨(R Z2503 u108 108),Z6809,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3415,(R Z7366 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z748 71),(R Z5296 u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,Z6094,Z1871,Z1871⟩,⟨(R u20 Z2675 20),Z6912,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3666,(R Z7529 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3879,(R Z7761 u28 28),(R u76 Z178 76)⟩,⟨(R Z1072 u117 117),Z5482,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2078,Z6428,Z2078,Z2078⟩,⟨(R u121 Z2952 121),(R Z7078 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z446,Z4644,Z446,Z446⟩,⟨Z1461,(R (R Z5632 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2342,Z6732,Z2342,Z2342⟩,⟨(R u126 Z3208 126),(R (R Z7253 u28 28) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z649,(R Z5208 u22 22),Z649,Z649⟩,⟨Z1746,Z5845,Z1746,Z1746⟩,⟨(R u121 Z2547 121),(R Z6843 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3456,Z7402,Z3456,Z3456⟩⟩,⟨⟨Z799,(R Z5325 u90 90),Z799,Z799⟩,⟨Z1925,Z6164,Z1925,Z1925⟩,⟨(R (R Z2714 u84 84) u120 120),Z6937,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3727,(R Z7568 u28 28),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,Z7621,(R u1 Z12 1)⟩,⟨(R u20 Z866 20),(R Z5366 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1965,Z6240,Z1965,Z1965⟩,⟨(R u62 Z2777 62),(R Z6999 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z290,(R Z4212 u22 22),(R Z7793 u108 108),Z290⟩,⟨(R u71 Z1174 71),Z5525,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2140,(R Z6564 u28 28),Z2140,Z2140⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7137,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4950 u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1553,Z5680,Z1553,Z1553⟩,⟨(R u63 Z2417 63),Z6764,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3324,Z7292,Z3324,Z3324⟩⟩,⟨⟨Z692,(R (R (R (R Z5243 u22 22) u32 32) u96 96) u117 117),Z692,Z692⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5984,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2608,(R Z6874 u108 108),Z2608,Z2608⟩,⟨Z3566,Z7459,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3823,(R Z7656 u108 108),(R (R u65 Z34 65) u67 67)⟩,⟨Z958,(R Z5401 u90 90),Z958,Z958⟩,⟨(R u7 Z1997 7),Z6304,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2842 63),(R Z7033 u108 108),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4400,Z7835,(R u71 Z324 71)⟩,⟨(R Z1312 u28 28),(R Z5577 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6664,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R Z3092 u64 64),Z7165,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z4987 u32 32) u96 96) u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1678 1),(R Z5734 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6791,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3375,Z7327,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),(R Z5270 u22 22),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1844,Z6032,Z1844,Z1844⟩,⟨(R u99 Z2658 99),Z6893,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3613,(R Z7491 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R Z7740 u28 28),(R u65 Z66 65)⟩,⟨(R u24 (R u20 Z989 20) 24),(R (R Z5438 u32 32) u96 96),(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨(R u56 Z2042 56),Z6382,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2933 57),Z7059,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4456 u32 32) u96 96) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1385,(R (R Z5606 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2306,Z6714,Z2306,Z2306⟩,⟨(R u126 Z3195 126),Z7210,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z620,Z5045,Z620,Z620⟩,⟨Z1729,Z5777,Z1729,Z1729⟩,⟨Z2507,(R Z6814 u108 108),Z2507,Z2507⟩,⟨Z3424,Z7375,Z3424,Z3424⟩⟩,⟨⟨Z762,(R Z5305 u22 22),Z762,Z762⟩,⟨Z1894,Z6112,Z1894,Z1894⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6919,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3689,(R Z7535 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3883,(R (R Z7765 u28 28) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1107,Z5492,Z1107,Z1107⟩,⟨(R Z2082 u120 120),Z6448,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2956 121),Z7090,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z458,Z4665,Z458,Z458⟩,⟨Z1474,(R (R Z5638 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2347,Z6739,Z2347,Z2347⟩,⟨(R u63 Z3230 63),Z7260,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z653,(R Z5215 u22 22),Z653,Z653⟩,⟨Z1752,(R Z5858 u117 117),Z1752,Z1752⟩,⟨Z2567,Z6850,Z2567,Z2567⟩,⟨Z3472,Z7409,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1931,Z6178,Z1931,Z1931⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6942 u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3735,(R Z7591 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,Z7625,(R u1 Z17 1)⟩,⟨Z897,(R Z5374 u90 90),Z897,Z897⟩,⟨Z1971,(R Z6256 u28 28),Z1971,Z1971⟩,⟨(R u62 Z2789 62),(R Z7005 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z294,(R Z4248 u22 22),(R Z7804 u108 108),Z294⟩,⟨(R u57 Z1239 57),Z5536,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2159 u46 46),Z6584,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3022 57),Z7146,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4968,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1590,(R Z5689 u117 117),Z1590,Z1590⟩,⟨Z2431,Z6770,Z2431,Z2431⟩,⟨Z3333,(R Z7297 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z699,(R Z5250 u22 22),Z699,Z699⟩,⟨Z1818,Z6000,Z1818,Z1818⟩,⟨Z2613,(R Z6878 u108 108),Z2613,Z2613⟩,⟨Z3572,Z7465,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,Z7675,(R u1 Z38 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5418 u32 32) u96 96),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2013 71),Z6332,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7040,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4428 u32 32) u96 96),(R Z7839 u108 108),(R u71 Z331 71)⟩,⟨Z1358,(R (R Z5590 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u107 (R u99 Z2235 99) 107),Z6680,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3102,Z7170,Z3102,Z3102⟩⟩,⟨⟨(R u76 Z593 76),Z4996,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1695 65),Z5741,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2484,Z6798,Z2484,Z2484⟩,⟨Z3382,Z7337,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R Z5275 u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 Z1850 99),Z6042,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u56 Z2667 56),Z6898,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3635,Z7498,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R Z7746 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z1044 u22 22) u23 23),Z5447,(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨Z2057,Z6394,Z2057,Z2057⟩,⟨(R u57 Z2941 57),(R Z7064 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4524,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R (R Z5612 u32 32) u96 96),Z1391,Z1391⟩,⟨(R (R Z2318 u46 46) u61 61),Z6719,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3200 126),Z7221,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z626,(R (R Z5196 u22 22) u90 90),Z626,Z626⟩,⟨Z1736,Z5821,Z1736,Z1736⟩,⟨(R u57 Z2521 57),(R Z6819 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3430,Z7387,Z3430,Z3430⟩⟩,⟨⟨(R (R Z782 u8 8) u32 32),(R Z5315 u90 90),(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨Z1899,Z6136,Z1899,Z1899⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6924,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3707,(R Z7557 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3958 u117 117),Z7771,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,(R Z5504 u117 117),Z1119,Z1119⟩,⟨(R u57 Z2102 57),Z6476,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2960 121),Z7098,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4704,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1485,(R (R Z5645 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u126 Z2384 126),(R Z6744 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7268 u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z673 u30 30),(R Z5225 u22 22),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1756,Z5906,Z1756,Z1756⟩,⟨Z2582,Z6855,Z2582,Z2582⟩,⟨Z3503,(R Z7419 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1940,(R Z6196 u28 28),Z1940,Z1940⟩,⟨Z2725,(R Z6961 u28 28),Z2725,Z2725⟩,⟨Z3741,(R Z7595 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R Z7629 u108 108),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R (R Z5378 u90 90) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1975,Z6276,Z1975,Z1975⟩,⟨(R (R Z2821 u117 117) u120 120),Z7015,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z298,(R Z4284 u90 90),Z7810,Z298⟩,⟨(R u121 Z1276 121),(R Z5547 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,Z6596,Z2180,Z2180⟩,⟨(R u121 Z3046 121),Z7150,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4975 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5698 u117 117),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u107 Z2440 107),(R Z6775 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3341,Z7302,Z3341,Z3341⟩⟩,⟨⟨Z703,(R Z5258 u22 22),Z703,Z703⟩,⟨Z1832,Z6010,Z1832,Z1832⟩,⟨(R u99 Z2642 99),Z6884,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3589,Z7477,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,Z7679,(R u1 Z42 1)⟩,⟨(R u20 Z973 20),(R Z5427 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6348,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u56 Z2881 56),Z7048,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4437 u32 32) u96 96),(R Z7845 u108 108),(R u71 Z362 71)⟩,⟨Z1368,(R (R (R Z5594 u32 32) u96 96) u117 117),Z1368,Z1368⟩,⟨Z2256,(R Z6694 u108 108),Z2256,Z2256⟩,⟨(R Z3118 u108 108),(R Z7184 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5008 u117 117),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u65 Z1703 65),Z5761,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2495,Z6803,Z2495,Z2495⟩,⟨Z3388,(R (R Z7358 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z740 71),(R Z5290 u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1857,Z6056,Z1857,Z1857⟩,⟨(R u56 Z2671 56),Z6903,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3656,(R Z7522 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,(R Z7756 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1050,Z5462,Z1050,Z1050⟩,⟨Z2069,(R Z6410 u28 28),Z2069,Z2069⟩,⟨(R (R u57 Z2948 57) u61 61),Z7073,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4560,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5626 u32 32) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2330,(R Z6727 u108 108),Z2330,Z2330⟩,⟨(R u126 Z3204 126),Z7232,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z635,(R (R Z5201 u22 22) u90 90),Z635,Z635⟩,⟨Z1740,(R Z5833 u117 117),Z1740,Z1740⟩,⟨Z2530,Z6828,Z2530,Z2530⟩,⟨Z3446,(R Z7393 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z788,(R Z5320 u90 90),Z788,Z788⟩,⟨(R Z1921 u117 117),Z6152,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2695,Z6931,Z2695,Z2695⟩,⟨Z3713,(R Z7561 u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4071 u32 32) u96 96),Z7782,Z247⟩,⟨(R Z1125 u88 88),(R (R Z5513 u32 32) u96 96),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u121 Z2119 121),(R Z6536 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2964 121),Z7106,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z473,(R Z4927 u22 22),Z473,Z473⟩,⟨Z1496,Z5656,Z1496,Z1496⟩,⟨(R u126 Z2391 126),Z6749,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7278,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5233 u22 22),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1760,Z5960,Z1760,Z1760⟩,⟨Z2589,Z6860,Z2589,Z2589⟩,⟨Z3515,(R Z7430 u108 108),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z847 65),(R Z5353 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1950 u46 46),Z6216,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2735,Z6969,Z2735,Z2735⟩,⟨Z3754,Z7603,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3760,Z7618,(R u1 Z9 1)⟩,⟨(R u65 Z856 65),(R Z5361 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1961,Z6232,Z1961,Z1961⟩,⟨(R Z2744 u61 61),(R Z6995 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z287,Z4104,Z7790,Z287⟩,⟨(R u71 Z1169 71),(R (R Z5519 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R Z6558 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7132 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4935 u22 22),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1536 126),Z5666,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2403,Z6759,Z2403,Z2403⟩,⟨Z3321,(R Z7288 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z684,(R (R (R Z5240 u22 22) u32 32) u96 96),Z684,Z684⟩,⟨(R u107 (R u99 Z1793 99) 107),Z5976,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2602,Z6871,Z2602,Z2602⟩,⟨Z3524,Z7456,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,(R Z7649 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z926 20),(R (R Z5393 u90 90) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1987 7),Z6294,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7029,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4352,Z7815,(R u71 Z320 71)⟩,⟨Z1296,(R Z5568 u117 117),Z1296,Z1296⟩,⟨(R Z2188 u108 108),Z6628,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7162,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4984 u32 32) u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u1 Z1666 1),Z5715,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z6787,Z2463,Z2463⟩,⟨Z3359,Z7320,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5264 u22 22) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1837,Z6024,Z1837,Z1837⟩,⟨(R u99 Z2651 99),Z6889,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3609,(R Z7484 u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R Z7736 u28 28),(R u65 Z63 65)⟩,⟨(R u24 (R u20 Z982 20) 24),(R (R Z5435 u32 32) u96 96),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨Z2035,Z6368,Z2035,Z2035⟩,⟨(R u56 (R u24 Z2891 24) 56),Z7055,(R u56 (R u24 Z2891 24) 56),(R u56 (R u24 Z2891 24) 56)⟩⟩,⟨⟨(R Z386 u88 88),(R (R Z4452 u32 32) u96 96),(R Z7850 u108 108),(R Z386 u88 88)⟩,⟨Z1375,(R (R Z5602 u32 32) u96 96),Z1375,Z1375⟩,⟨(R (R Z2267 u12 12) u43 43),Z6710,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7199,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z609,(R Z5038 u117 117),Z609,Z609⟩,⟨Z1723,(R Z5770 u117 117),Z1723,Z1723⟩,⟨Z2504,Z6810,Z2504,Z2504⟩,⟨Z3417,Z7367,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z749 71),(R Z5298 u22 22),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1879,Z6100,Z1879,Z1879⟩,⟨(R u20 Z2676 20),(R Z6913 u108 108),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3668,(R Z7530 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3880,(R Z7762 u28 28),(R u76 Z182 76)⟩,⟨(R Z1073 u117 117),Z5488,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2079 u120 120),Z6432,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2953 121),Z7079,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z447,Z4652,Z447,Z447⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5633 u32 32) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2344,Z6733,Z2344,Z2344⟩,⟨(R u126 Z3209 126),(R Z7255 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z650,(R (R (R Z5209 u22 22) u32 32) u96 96),Z650,Z650⟩,⟨Z1749,(R Z5848 u117 117),Z1749,Z1749⟩,⟨(R u121 Z2548 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3469,Z7406,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1927,Z6168,Z1927,Z1927⟩,⟨(R (R Z2715 u84 84) u120 120),Z6938,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3729,Z7572,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3773,Z7622,(R u1 Z13 1)⟩,⟨Z873,(R Z5367 u90 90),Z873,Z873⟩,⟨Z1966,Z6244,Z1966,Z1966⟩,⟨(R u62 Z2780 62),Z7001,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z291,(R Z4221 u22 22),Z7795,Z291⟩,⟨(R u71 Z1175 71),(R Z5528 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,(R Z6568 u28 28),Z2145,Z2145⟩,⟨Z3018,Z7140,Z3018,Z3018⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4952,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u63 Z1566 63),Z5681,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2423 u43 43),Z6765,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3325,Z7293,Z3325,Z3325⟩⟩,⟨⟨Z693,(R (R (R Z5245 u22 22) u32 32) u96 96),Z693,Z693⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5990 u28 28),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2610,Z6875,Z2610,Z2610⟩,⟨Z3568,Z7460,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3826,(R Z7663 u108 108),Z35⟩,⟨Z961,(R (R Z5404 u90 90) u117 117),Z961,Z961⟩,⟨(R u71 Z2007 71),Z6316,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7034,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4404,Z7836,(R u71 Z325 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5582 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6668,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7166,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4989 u32 32) u96 96),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5736,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6792,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3376,(R Z7328 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),(R Z5271 u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 Z1845 99),Z6036,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u99 Z2659 99),Z6895,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3620,Z7495,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R Z7742 u28 28),(R u65 Z67 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R (R Z5439 u32 32) u96 96) u117 117),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u56 Z2044 56),Z6384,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2935 57),Z7060,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4464 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,(R (R Z5609 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2310,Z6715,Z2310,Z2310⟩,⟨(R u126 Z3197 126),(R Z7211 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z621,(R Z5052 u117 117),Z621,Z621⟩,⟨Z1730,(R Z5779 u117 117),Z1730,Z1730⟩,⟨(R u57 Z2509 57),Z6815,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3425,Z7383,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u32 32),(R (R Z5308 u22 22) u117 117),(R (R (R Z779 u8 8) u12 12) u32 32),(R (R (R Z779 u8 8) u12 12) u32 32)⟩,⟨Z1895,Z6114,Z1895,Z1895⟩,⟨Z2680,Z6920,Z2680,Z2680⟩,⟨Z3690,Z7536,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3884,(R Z7766 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5495 u117 117),Z1108,Z1108⟩,⟨Z2083,(R Z6456 u28 28),Z2083,Z2083⟩,⟨(R u121 Z2957 121),(R Z7091 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z459,Z4667,Z459,Z459⟩,⟨Z1476,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1476,Z1476⟩,⟨(R u126 Z2377 126),Z6740,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u63 Z3231 63),(R Z7261 u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z654,(R Z5216 u22 22),Z654,Z654⟩,⟨Z1753,(R Z5864 u117 117),Z1753,Z1753⟩,⟨Z2576,Z6851,Z2576,Z2576⟩,⟨Z3473,(R Z7413 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1934,Z6180,Z1934,Z1934⟩,⟨Z2720,Z6945,Z2720,Z2720⟩,⟨Z3737,(R Z7592 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,Z7626,(R u1 Z18 1)⟩,⟨Z909,(R Z5375 u90 90),Z909,Z909⟩,⟨Z1972,Z6260,Z1972,Z1972⟩,⟨(R u126 Z2815 126),(R Z7012 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z295,(R (R (R Z4261 u32 32) u90 90) u96 96),Z7806,Z295⟩,⟨(R u57 Z1242 57),(R Z5538 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),(R Z6588 u108 108),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7147,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4971,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1591,Z5691,Z1591,Z1591⟩,⟨(R u107 Z2432 107),Z6771,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3335,Z7298,Z3335,Z3335⟩⟩,⟨⟨Z700,(R Z5251 u22 22),Z700,Z700⟩,⟨Z1829,Z6006,Z1829,Z1829⟩,⟨Z2620,(R Z6879 u108 108),Z2620,Z2620⟩,⟨Z3574,Z7466,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,Z7676,(R u1 Z39 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z5420,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6333 u108 108),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7041,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4429 u32 32) u96 96),Z7842,(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),(R (R Z5591 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6682,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3104,Z7172,Z3104,Z3104⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z5000,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5743 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2488,Z6800,Z2488,Z2488⟩,⟨Z3384,(R Z7353 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z733 71),(R Z5285 u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 Z1851 99),Z6044,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2668,Z6899,Z2668,Z2668⟩,⟨Z3637,Z7499,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R Z7747 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z1046 u22 22) u23 23),Z5452,(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨Z2058,Z6400,Z2058,Z2058⟩,⟨(R u57 Z2945 57),Z7068,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4532,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1392,Z1392⟩,⟨(R (R Z2319 u46 46) u61 61),Z6723,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 Z3201 126),Z7222,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z628,(R (R Z5197 u22 22) u90 90),Z628,Z628⟩,⟨Z1737,(R Z5824 u117 117),Z1737,Z1737⟩,⟨(R u57 Z2522 57),Z6823,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3441,(R Z7388 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u32 32),(R Z5316 u90 90),(R (R (R Z783 u8 8) u12 12) u32 32),(R (R (R Z783 u8 8) u12 12) u32 32)⟩,⟨Z1902,Z6138,Z1902,Z1902⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6926,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3708,Z7558,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4056 u22 22),(R Z7772 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R (R Z5509 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6484,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2961 121),Z7101,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4716 u117 117),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1487,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1487,Z1487⟩,⟨(R u126 Z2386 126),Z6746,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7269,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5228 u22 22),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1757,Z5942,Z1757,Z1757⟩,⟨Z2584,Z6857,Z2584,Z2584⟩,⟨Z3505,Z7421,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5348 u32 32) u90 90) u96 96) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1943,Z6200,Z1943,Z1943⟩,⟨Z2726,Z6965,Z2726,Z2726⟩,⟨Z3750,(R Z7596 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,Z7630,(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5380 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1976,(R Z6280 u108 108),Z1976,Z1976⟩,⟨Z2825,Z7022,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z308 7),(R Z4288 u90 90),Z7811,(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),Z5559,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u108 108),Z6600,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7158,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4979 u32 32) u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5700,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2451 u127 127),Z6777,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3351,(R Z7303 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z704,(R Z5260 u22 22),Z704,Z704⟩,⟨Z1833,Z6012,Z1833,Z1833⟩,⟨(R u99 Z2645 99),Z6885,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3591,(R Z7479 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,Z7680,(R u1 Z43 1)⟩,⟨(R u20 Z974 20),Z5429,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6352,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u56 (R u24 Z2882 24) 56),(R Z7049 u108 108),(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4440 u32 32) u96 96),Z7846,(R u71 Z364 71)⟩,⟨Z1369,(R (R Z5596 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2259,(R Z6698 u108 108),Z2259,Z2259⟩,⟨Z3119,Z7187,Z3119,Z3119⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z5010,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u65 Z1704 65),Z5762,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2500,Z6804,Z2500,Z2500⟩,⟨Z3390,(R Z7360 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),(R Z5292 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1860,(R Z6062 u28 28),Z1860,Z1860⟩,⟨(R u56 Z2672 56),Z6904,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3661,(R Z7523 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,(R Z7757 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,Z5466,Z1051,Z1051⟩,⟨Z2071,(R Z6412 u28 28),Z2071,Z2071⟩,⟨(R u121 Z2949 121),Z7074,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4584,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R (R Z5627 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2334,Z6729,Z2334,Z2334⟩,⟨(R u126 Z3205 126),(R Z7234 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z644,(R (R Z5202 u22 22) u90 90),Z644,Z644⟩,⟨Z1741,Z5838,Z1741,Z1741⟩,⟨(R u121 Z2535 121),(R Z6839 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3447,(R Z7394 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z791 76),(R Z5321 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1922 u117 117),(R Z6156 u108 108),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2700,Z6932,Z2700,Z2700⟩,⟨Z3715,(R Z7562 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),(R (R Z4072 u32 32) u96 96),(R Z7783 u108 108),(R (R Z268 u8 8) u22 22)⟩,⟨(R Z1126 u88 88),(R (R Z5514 u32 32) u96 96),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6538 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2965,Z7112,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z477 76),(R Z4929 u22 22),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1497,(R Z5659 u117 117),Z1497,Z1497⟩,⟨(R u126 Z2393 126),Z6750,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3317,(R Z7279 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z679,(R (R (R Z5235 u22 22) u32 32) u96 96),Z679,Z679⟩,⟨Z1761,Z5964,Z1761,Z1761⟩,⟨Z2590,Z6861,Z2590,Z2590⟩,⟨Z3517,(R Z7444 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z849 65),(R Z5355 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,(R Z6220 u108 108),Z1951,Z1951⟩,⟨Z2738,Z6976,Z2738,Z2738⟩,⟨Z3756,Z7606,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38801 ok38801)
