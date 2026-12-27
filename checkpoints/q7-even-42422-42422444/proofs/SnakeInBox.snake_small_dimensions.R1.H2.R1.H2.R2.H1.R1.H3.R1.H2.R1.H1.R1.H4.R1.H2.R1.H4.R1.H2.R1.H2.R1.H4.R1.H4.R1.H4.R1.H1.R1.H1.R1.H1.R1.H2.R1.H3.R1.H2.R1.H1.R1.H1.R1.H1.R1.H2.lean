import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29233 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543863340) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 116553870131240) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490495625) (lf 1130493675550572552) (lf 13490495625) (lf 13490495625)) (node (lf 2056403) (lf 7305649320498383061004) (lf 2056403) (lf 2056403))) (node (node (lf 1138699) (lf 112159246352438) (lf 1138699) (lf 1138699)) (node (lf 103915728511117) (lf 9371900847131911159852) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132995510293) (lf 1130500273828397082) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249067233) (lf 6125057710773940551712) (lf 17249067233) (lf 17249067233))) (node (node (lf 10403094675) (lf 954846691000483864) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 981886979388424246) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105785658228184424664121374) (lf 1130512369530224682) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326251) (lf 1507416) (lf 3326251) (lf 3326251))) (node (node (lf 120409073901723) (lf 109964048269376) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691389105) (lf 8486484164185122619456) (lf 106115691389105) (lf 106115691389105)) (node (lf 16711999689) (lf 6493920521460625080328) (lf 16711999689) (lf 16711999689)) (lf 3359079))) (node (node (node (lf 1204363) (lf 14228185172) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 1144019866924613672) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982156300426) (lf 137997836812296) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2040055) (lf 693635712381304852) (lf 2040055) (lf 2040055))) (node (node (lf 9887797121270128132100) (lf 1144024265575612488) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7449468971) (lf 123151745204276) (lf 7449468971) (lf 7449468971)) (node (lf 135254830104726) (lf 101165808181280) (lf 135254830104726) (lf 135254830104726)) (node (lf 3416479) (lf 91270471270436) (lf 3416479) (lf 3416479))) (node (node (lf 116558434312338) (lf 16643981352) (lf 116558434312338) (lf 116558434312338)) (node (lf 11585104749883086422042) (lf 1144024264971190326) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 134702926594110) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 6375596055) (lf 116561923440716) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 9372062992111659581512) (lf 5033746499) (lf 5033746499)) (node (lf 893035) (lf 6125039683181291503624) (lf 893035) (lf 893035)) (lf 3359091))) (node (node (node (lf 4630814725) (lf 16644104312) (lf 4630814725) (lf 4630814725)) (node (lf 1333088032240467976) (lf 123152416636968) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6375989323) (lf 1130534357749841932) (lf 6375989323) (lf 6375989323)) (node (lf 2056411) (lf 747678907909849108) (lf 2056411) (lf 2056411))) (node (node (lf 1695889) (lf 105563317338136) (lf 1695889) (lf 1695889)) (node (lf 35737416605737) (lf 954873077803057204) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133398278219) (lf 134702523777060) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244303) (lf 101166076330020) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768329) (lf 12482723892) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685107373) (lf 1117015860944044086) (lf 12685107373) (lf 12685107373)) (node (lf 7181492323) (lf 1130534361105285182) (lf 7181492323) (lf 7181492323)) (lf 3211591)) (node (node (lf 53330676293649) (lf 136354072559706) (lf 53330676293649) (lf 53330676293649)) (node (lf 4899512325) (lf 8265123246295321624660) (lf 4899512325) (lf 4899512325)) (node (lf 13503584176538449985582) (lf 8781388844198808289288) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3391869))) (node (node (node (lf 1237127) (lf 136348502523944) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 981879282806997036) (lf 26941055131685) (lf 26941055131685)) (node (lf 12470404363979179180050) (lf 1130496975025029142) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 69826975227967) (lf 6272631657866327261206) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3288473609) (lf 900803493190074392) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 1035947767908483124) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331803290) (lf 1130500274633703462) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293467) (lf 108862791794726) (lf 3293467) (lf 3293467))) (node (node (lf 101715631349897) (lf 14630469686) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200686117039) (lf 9150503897146556252218) (lf 140200686117039) (lf 140200686117039)) (node (lf 65427854647335) (lf 2056280) (lf 65427854647335) (lf 65427854647335)) (lf 3391835)) (node (node (lf 2617548835) (lf 954857684640038952) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 9371981937213971415130) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007715) (lf 96766150443016) (lf 1007715) (lf 1007715)) (lf 83571943735320)))) (node (node (node (node (lf 286739) (lf 442375) (lf 286739) (lf 286739)) (node (lf 3557138469) (lf 136347495350312) (lf 3557138469) (lf 3557138469)) (node (lf 58829040083011) (lf 1103478674856214536) (lf 58829040083011) (lf 58829040083011)) (node (lf 9224480056518695862450) (lf 792710506137124876) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 614411) (lf 136348502523958) (lf 614411) (lf 614411)) (node (lf 8707709976289488486564) (lf 9150566939844758159404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134154714497220) (lf 1130512368456482842) (lf 134154714497220) (lf 134154714497220)) (node (lf 17249018049) (lf 96767761055776) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013723795) (lf 11543085096) (lf 12013723795) (lf 12013723795)) (node (lf 12886417560) (lf 1116994970222805046) (lf 12886417560) (lf 12886417560)) (node (lf 15101321423) (lf 1130525563669954602) (lf 15101321423) (lf 15101321423)) (node (lf 3244337) (lf 122058944790596) (lf 3244337) (lf 3244337))) (node (node (lf 981886983952621706) (lf 123158187999296) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115557171361) (lf 8486511185782886891584) (lf 106115557171361) (lf 106115557171361)) (node (lf 61030211084363) (lf 666607517547266056) (lf 61030211084363) (lf 61030211084363)) (lf 3539303))) (node (node (node (lf 1597587) (lf 14630469643) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 112157300195368) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928551710789) (lf 1130488178260787212) (lf 59928551710789) (lf 59928551710789)) (node (lf 2039929) (lf 87970862596116) (lf 2039929) (lf 2039929))) (node (node (lf 774698310208405636) (lf 1035944471588290644) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702699) (lf 954865381221548084) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 1130514567882424352) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 7305676355290286866468) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 102266124582956) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 112157300195382) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555800609) (lf 138002266783818) (lf 53332555800609) (lf 53332555800609)) (lf 3391803)) (node (node (lf 12819112095) (lf 13691076684) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 9371900864724097204300) (lf 13624713411) (lf 13624713411)) (node (lf 892973) (lf 720650713075810312) (lf 892973) (lf 892973)) (lf 3506547))) (node (node (node (lf 13221568645) (lf 17046683659) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 837764092583641132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 1103478675661520916) (lf 7449862223) (lf 7449862223)) (node (lf 208915397443676) (lf 891813891221798932) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1302663) (lf 123155503644696) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 954875276826345524) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909840411) (lf 1130507971080994852) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 882795692824231972) (lf 3195157) (lf 3195157))) (node (node (lf 48930482233365) (lf 14227767348) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738356244535) (lf 139646433312822) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 1130525565414785092) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 123705863954585) (lf 136354475212896) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747289283) (lf 8486511196778003169364) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114718383) (lf 91268592222216) (lf 17114718383) (lf 17114718383)) (lf 3506557))) (node (node (node (lf 40134926016521) (lf 9328574516) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055082509) (lf 8043618180232095678508) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1130511268676403222) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902398014) (lf 6494019608349008805910) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879456909) (lf 1035911484024455192) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 1035951066443415604) (lf 12550824083) (lf 12550824083)) (node (lf 6241869909) (lf 1130511269750145062) (lf 6241869909) (lf 6241869909)) (node (lf 3277089) (lf 882798991359115306) (lf 3277089) (lf 3277089))) (node (node (lf 828746454143238280) (lf 16643981366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864796144299262110) (lf 9371927876426256826426) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 13208400242012120989734) (lf 138004682096728) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3277151)) (node (node (lf 11208532131) (lf 94565113888808) (lf 11208532131) (lf 11208532131)) (node (lf 13893181639) (lf 1144037459111002208) (lf 13893181639) (lf 13893181639)) (node (lf 679987) (lf 855758701897170952) (lf 679987) (lf 679987)) (lf 900803497418096664)))) (node (node (node (node (lf 1106053) (lf 12483354682) (lf 1106053) (lf 1106053)) (node (lf 11074289796) (lf 981886979388424232) (lf 11074289796) (lf 11074289796)) (node (lf 99739700883462732043010058) (lf 1103486371437723656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523817079) (lf 891789697939456012) (lf 8523817079) (lf 8523817079))) (node (node (lf 1663115) (lf 981886982677020730) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488437388) (lf 9150593961442522431532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14967005383) (lf 1130525562596212762) (lf 14967005383) (lf 14967005383)) (node (lf 3162371) (lf 101165807894560) (lf 3162371) (lf 3162371))) (node (node (lf 46732801122323) (lf 12885426216) (lf 46732801122323) (lf 46732801122323)) (node (lf 136352328261784) (lf 1008911876090232886) (lf 136352328261784) (lf 136352328261784)) (node (lf 140202833862815) (lf 1130507971886301232) (lf 140202833862815) (lf 140202833862815)) (lf 3375413)) (node (node (lf 2214846491) (lf 139650862661696) (lf 2214846491) (lf 2214846491)) (node (lf 141300197630113) (lf 9372062987713613070400) (lf 141300197630113) (lf 141300197630113)) (node (lf 61030076801067) (lf 6124994647185017716744) (lf 61030076801067) (lf 61030076801067)) (lf 3457387))) (node (node (node (lf 872488965) (lf 15033171979) (lf 872488965) (lf 872488965)) (node (lf 126455045701766) (lf 1035944469373550632) (lf 126455045701766) (lf 126455045701766)) (node (lf 112713566560397) (lf 1130496974353940492) (lf 112713566560397) (lf 112713566560397)) (node (lf 25233924184) (lf 6493992585651732906004) (lf 25233924184) (lf 25233924184))) (node (node (lf 647175) (lf 1144037459715145824) (lf 647175) (lf 647175)) (node (lf 11745452199) (lf 1144016568389681204) (lf 11745452199) (lf 11745452199)) (node (lf 48933972287513) (lf 1130525562998865952) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293449) (lf 7010555471708161441828) (lf 3293449) (lf 3293449))) (node (node (lf 10256632915856606773254) (lf 116559775957036) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 1117009263874179126) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457315872) (lf 138004682702958) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244351)) (node (node (lf 14966579355) (lf 123159530176596) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 9150566957436944203852) (lf 14161600707) (lf 14161600707)) (node (lf 15906480301) (lf 828752500516749320) (lf 15906480301) (lf 15906480301)) (lf 3424633))) (node (node (node (lf 11074183301) (lf 9060139048) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 981879282806980652) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 882786899080019988) (lf 14966972615) (lf 14966972615)) (node (lf 2105589) (lf 882786896731209748) (lf 2105589) (lf 2105589))) (node (node (lf 1695903) (lf 139648178307096) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 1117004865827602484) (lf 12953460911) (lf 12953460911)) (node (lf 104576584825608357357895706) (lf 16443015204) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211543) (lf 122056797306916) (lf 3211543) (lf 3211543))) (node (node (lf 10330573015638421438472) (lf 868404) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 69823216705591) (lf 8265006138411358617658) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315431461) (lf 16845946950) (lf 7315431461) (lf 7315431461)) (lf 3490125)) (node (node (lf 123708011454617) (lf 139653412798566) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111747289221) (lf 9371981933915436531796) (lf 117111747289221) (lf 117111747289221)) (node (lf 1958065) (lf 7305676339897124077576) (lf 1958065) (lf 1958065)) (lf 3408255))) (node (node (node (lf 79791760605864921497911300) (lf 119855827861556) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 7822338316140471222316) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 16845553686) (lf 14698569923) (lf 14698569923)) (node (lf 140203773386943) (lf 855766398478565398) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 792721505079361672) (lf 837753100688637976) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 169328347856916) (lf 126450951569460) (lf 169328347856916) (lf 169328347856916)) (node (lf 6241820749) (lf 16845684774) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 882802289893998640) (lf 3309863) (lf 3309863))) (node (node (lf 50031738740763) (lf 112162668904506) (lf 50031738740763) (lf 50031738740763)) (node (lf 1144019871287591070) (lf 1144016568390074426) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 16040911047) (lf 6493884492663606050824) (lf 16040911047) (lf 16040911047)) (lf 3490145)) (node (node (lf 11476983971) (lf 102258474123304) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1130480481410842632) (lf 1646665) (lf 1646665)) (node (lf 2007267) (lf 9127526408) (lf 2007267) (lf 2007267)) (lf 1035911486239457304)))) (node (node (node (node (lf 1597573) (lf 12885426187) (lf 1597573) (lf 1597573)) (node (lf 30239321546787) (lf 954868679756480552) (lf 30239321546787) (lf 30239321546787)) (node (lf 120410416455883) (lf 1130514566271811592) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523800631) (lf 6493929535256949604372) (lf 8523800631) (lf 8523800631))) (node (node (lf 42334217674757) (lf 1008916276754251848) (lf 42334217674757) (lf 42334217674757)) (node (lf 4228259887) (lf 1144008871808679980) (lf 4228259887) (lf 4228259887)) (node (lf 14966907031) (lf 1130494776672829472) (lf 14966907031) (lf 14966907031)) (node (lf 3252619) (lf 6272640672762163413028) (lf 3252619) (lf 3252619))) (node (node (lf 10182981059645284720658) (lf 14630469672) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 34638576050203) (lf 1144019866924613686) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612367) (lf 16845766704) (lf 140202699612367) (lf 140202699612367)) (lf 3506485)) (node (node (lf 2080595991) (lf 126457259802696) (lf 2080595991) (lf 2080595991)) (node (lf 9445602263833815416992) (lf 9371900862525073948744) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 109412288176133265261609002) (lf 82472499068936) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 15436177510) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 1035947767908483112) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062962225558880396) (lf 1130514566540247052) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1007723) (lf 6494001592850987663380) (lf 1007723) (lf 1007723))) (node (node (lf 1187979) (lf 94568200896536) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 1035933474257109044) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769369) (lf 1103475378200330276) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260685) (lf 792723700276658212) (lf 3260685) (lf 3260685))) (node (node (lf 1253401) (lf 11543593004) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 119853881704502) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589668512) (lf 16443228222) (lf 140752589668512) (lf 140752589668512)) (lf 3408193)) (node (node (lf 8191210140627843104918) (lf 139652204838996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 1035940071595622476) (lf 1613893) (lf 1613893)) (node (lf 69826438324303) (lf 7453223270889304653832) (lf 69826438324303) (lf 69826438324303)) (lf 3539321))) (node (node (node (lf 188423) (lf 116553870016523) (lf 188423) (lf 188423)) (node (lf 837765199746654346) (lf 1144008871808237612) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1728595) (lf 1130488178931875862) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 6125012669280108625942) (lf 2007229) (lf 2007229))) (node (node (lf 1140957193) (lf 954846689523728408) (lf 1140957193) (lf 1140957193)) (node (lf 12953460881) (lf 116555346772020) (lf 12953460881) (lf 12953460881)) (node (lf 122610245001371) (lf 1130525563267301412) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522841) (lf 855785095410728998) (lf 3522841) (lf 3522841))) (node (node (lf 101715631349911) (lf 12885426230) (lf 101715631349911) (lf 101715631349911)) (node (lf 96114251522628260181950494) (lf 9371810782835944980538) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1603340847549022244) (lf 138002265997386) (lf 1603340847549022244) (lf 1603340847549022244)) (lf 3473749)) (node (node (lf 1008911880453079192) (lf 94561490010152) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 954875284410613892) (lf 1008926170412744794) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1007735) (lf 7010555456314998652936) (lf 1007735) (lf 1007735)) (lf 3539327))) (node (node (node (lf 7379382255801213173892) (lf 102258474139655) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460059277) (lf 9371864818334892130348) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972369429) (lf 1130491477735243802) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445881521099197104318) (lf 6125057707475405668378) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5570207763) (lf 9371846792941266337816) (lf 5570207763) (lf 5570207763)) (node (lf 34638307581975) (lf 1144050653250650164) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701903) (lf 1130500274902138922) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195179) (lf 909831590682116158) (lf 3195179) (lf 3195179))) (node (node (lf 10404369013426501148682) (lf 126456320278586) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 175926223028272) (lf 8265096213702441074752) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 5534689829625983565832) (lf 131407143297191) (lf 131407143297191)) (lf 3424613)) (node (node (lf 15235113123) (lf 126450682724392) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 1130485978969063432) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023651) (lf 6493929530858903093260) (lf 2023651) (lf 2023651)) (lf 1105960))))) (node (node (node (node (node (lf 286725) (lf 1105972) (lf 286725) (lf 286725)) (node (lf 3020234789) (lf 119852807667752) (lf 3020234789) (lf 3020234789)) (node (lf 110514207752328) (lf 1103473177297993736) (lf 110514207752328) (lf 110514207752328)) (node (lf 1859795) (lf 738667310608580620) (lf 1859795) (lf 1859795))) (node (node (lf 106507) (lf 116557292929078) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 8265123224305089069100) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544200349672429731908) (lf 138001058578458) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17249067201) (lf 6272631663363885400096) (lf 17249067201) (lf 17249067201))) (node (node (lf 12013707411) (lf 9371900836136794882072) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 1008908577555300406) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913288357382577569822) (lf 1130514568553513002) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3457325) (lf 12751405118) (lf 3457325) (lf 3457325))) (node (node (lf 120409073868947) (lf 112163071557696) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691389089) (lf 981890278997311552) (lf 106115691389089) (lf 106115691389089)) (node (lf 2040009) (lf 828743704423596040) (lf 2040009) (lf 2040009)) (lf 3408231))) (node (node (node (lf 1335435) (lf 14227767307) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 918844280247222312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981896882577490058) (lf 1130525561388253192) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17114783975) (lf 6051252713483388846100) (lf 17114783975) (lf 17114783975))) (node (node (lf 112709673787525) (lf 1035940073541779532) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243495) (lf 126450682740788) (lf 4228243495) (lf 4228243495)) (node (lf 135254024700054) (lf 138001058627616) (lf 135254024700054) (lf 135254024700054)) (node (lf 3449251) (lf 747687704002871332) (lf 3449251) (lf 3449251))) (node (node (lf 954846693886673028) (lf 17046683688) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559987) (lf 954875276826345526) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690051161) (lf 138001461477438) (lf 53332690051161) (lf 53332690051161)) (lf 3473719)) (node (node (lf 6375858207) (lf 119860458373196) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 8486457149184428113996) (lf 5570617411) (lf 5570617411)) (node (lf 7315742797) (lf 6493974564656153624584) (lf 7315742797) (lf 7315742797)) (lf 3391859))) (node (node (node (lf 9463472261) (lf 16643981323) (lf 9463472261) (lf 9463472261)) (node (lf 1333091880732491784) (lf 136347495776296) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731147) (lf 1130485979774369812) (lf 7449731147) (lf 7449731147)) (node (lf 2056379) (lf 8191102047635353419796) (lf 2056379) (lf 2056379))) (node (node (lf 1302667) (lf 109961363914776) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 1008916274136809524) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51133398278171) (lf 101166076616740) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260687) (lf 1071957877390688292) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233367) (lf 12885426228) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953559213) (lf 126450951569462) (lf 12953559213) (lf 12953559213)) (node (lf 6913024067) (lf 16443277380) (lf 6913024067) (lf 6913024067)) (lf 3227975)) (node (node (lf 10625612834976808763408) (lf 139652607492186) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5704884293) (lf 8486484175180238897236) (lf 5704884293) (lf 5704884293)) (node (lf 13503584176538181550126) (lf 828753600028393480) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3416479))) (node (node (node (lf 1368199) (lf 94567060111404) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 1008900880973873196) (lf 26941055131661) (lf 26941055131661)) (node (lf 1745107) (lf 1130500273559961622) (lf 1745107) (lf 1745107)) (node (lf 69826438225983) (lf 6493992586751244533782) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288604689) (lf 954846689523826712) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 119853881704500) (lf 3557187603) (lf 3557187603)) (node (lf 1126020317460381850) (lf 138001058676774) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178785) (lf 11140792358) (lf 3178785) (lf 3178785))) (node (node (lf 6789122479188201341064) (lf 15033172022) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200686117023) (lf 8486484160886587736122) (lf 140200686117023) (lf 140200686117023)) (node (lf 13208400242012121219142) (lf 16443490398) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440987)) (node (node (lf 2885984291) (lf 981879282806915112) (lf 2885984291) (lf 2885984291)) (node (lf 12027736542807803314182) (lf 1117012562409242714) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1007667) (lf 792708307113869320) (lf 1007667) (lf 1007667)) (lf 83571943833624)))) (node (node (node (node (lf 548883) (lf 1105974) (lf 548883) (lf 548883)) (node (lf 3557072901) (lf 139646432886824) (lf 3557072901) (lf 3557072901)) (node (lf 58829979623499) (lf 1130500272620437512) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040053) (lf 7305793435686459179020) (lf 2040053) (lf 2040053))) (node (node (lf 1155211) (lf 864793387331960843) (lf 1155211) (lf 1155211)) (node (lf 8707655931444491223180) (lf 9371927868729675431980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134154714497172) (lf 1130514567479771162) (lf 134154714497172) (lf 134154714497172)) (node (lf 2105569) (lf 792721501253402656) (lf 2105569) (lf 2105569))) (node (node (lf 12013756563) (lf 426024) (lf 12013756563) (lf 12013756563)) (node (lf 16644571321) (lf 1144016568389681206) (lf 16644571321) (lf 16644571321)) (node (lf 17114603743) (lf 1130534359763107882) (lf 17114603743) (lf 17114603743)) (node (lf 3260721) (lf 13288276038) (lf 3260721) (lf 3260721))) (node (node (lf 981886983751221386) (lf 126456722931776) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115557105825) (lf 1035933474525855808) (lf 106115557105825) (lf 106115557105825)) (node (lf 61030211084331) (lf 8191020976244990836744) (lf 61030211084331) (lf 61030211084331)) (lf 3359083))) (node (node (node (lf 1597603) (lf 14630871130) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1117004865827602472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 1130491476795719692) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307161176) (lf 720657310145576980) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 918813498284261508) (lf 1144034161180262490) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702695) (lf 1008908577555300404) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 16442982432) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 7453250307880231714852) (lf 3178761) (lf 3178761))) (node (node (lf 84022336846697872777953286) (lf 105564659515436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916399583387) (lf 1008922871206674486) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585320401457348696) (lf 2007224) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440955)) (node (node (lf 14966595743) (lf 136353133035596) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 8265123241897275113548) (lf 14161584323) (lf 14161584323)) (node (lf 7315497005) (lf 6125057697579801018376) (lf 7315497005) (lf 7315497005)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 17046790270) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 900814488306352172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 101165002874900) (lf 13893198023) (lf 13893198023)) (node (lf 2105595) (lf 12349243412) (lf 2105595) (lf 2105595))) (node (node (lf 1433735) (lf 126454038577176) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681310224) (lf 981896874993221684) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 50033349713947) (lf 1103489671851704356) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227925) (lf 108862657576996) (lf 3227925) (lf 3227925))) (node (node (lf 48929945329673) (lf 14630469684) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823350956091) (lf 1144050653250650166) (lf 69823350956091) (lf 69823350956091)) (node (lf 126459072495778) (lf 1130534361507938372) (lf 126459072495778) (lf 126459072495778)) (lf 3244363)) (node (node (lf 123708011454623) (lf 139653010145376) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747322053) (lf 9150593983432754987092) (lf 117111747322053) (lf 117111747322053)) (node (lf 1144045712428351662) (lf 747672310840082440) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3539325))) (node (node (node (lf 40134926082057) (lf 109960223064116) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403915789) (lf 837764095804915756) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794259) (lf 1130512368188047382) (lf 1794259) (lf 1794259)) (node (lf 14093884496544365527102) (lf 96767089967126) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805715081) (lf 1116976278525083672) (lf 10805715081) (lf 10805715081)) (node (lf 102266595197074) (lf 123152416636980) (lf 102266595197074) (lf 102266595197074)) (node (lf 6241869901) (lf 1130512369261789222) (lf 6241869901) (lf 6241869901)) (node (lf 3162407) (lf 891806190613872682) (lf 3162407) (lf 3162407))) (node (node (lf 828750302635278472) (lf 17046683702) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1144019871287689390) (lf 1035930175990972474) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 16040911075) (lf 1130534363252768862) (lf 16040911075) (lf 16040911075)) (lf 3318163)) (node (node (lf 11476967587) (lf 1116987273641295912) (lf 11476967587) (lf 11476967587)) (node (lf 15503794375) (lf 9372063005305799114848) (lf 15503794375) (lf 15503794375)) (node (lf 13651140118577370775602) (lf 107761266884616) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 918817895927611416)))) (node (node (node (node (lf 1138821) (lf 12482723851) (lf 1138821) (lf 1138821)) (node (lf 94569074278532) (lf 102261695397928) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291179273090748661770) (lf 1130507969201946632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147495) (lf 5903633724897170210836) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 1144019866924613643) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1035922479409578028) (lf 1433647) (lf 1433647)) (node (lf 14967005335) (lf 1130534358689366042) (lf 14967005335) (lf 14967005335)) (node (lf 3187075) (lf 107762877497376) (lf 3187075) (lf 3187075))) (node (node (lf 46732801155093) (lf 13422362664) (lf 46732801155093) (lf 46732801155093)) (node (lf 136352328261784) (lf 1035933474257109046) (lf 136352328261784) (lf 136352328261784)) (node (lf 14967070927) (lf 1130512369932877872) (lf 14967070927) (lf 14967070927)) (lf 3391797)) (node (node (lf 2214846487) (lf 116561655005256) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545776) (lf 8486421118188385828936) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61030076604459) (lf 6493929528659879837704) (lf 61030076604459) (lf 61030076604459)) (lf 3539307))) (node (node (node (lf 1409359877) (lf 15033524320) (lf 1409359877) (lf 1409359877)) (node (lf 126455515504774) (lf 116555346772008) (lf 126455515504774) (lf 126455515504774)) (node (lf 129756131049668) (lf 1130500272888872972) (lf 129756131049668) (lf 129756131049668)) (node (lf 1153058410315284664) (lf 828752501322055700) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 647199) (lf 1144040758250029158) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 954868679756480564) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865689) (lf 1130534359092019232) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 7305703376888051138596) (lf 3178765) (lf 3178765))) (node (node (lf 10268893331) (lf 119858310889516) (lf 10268893331) (lf 10268893331)) (node (lf 102816351084699) (lf 1144030862041055286) (lf 102816351084699) (lf 102816351084699)) (node (lf 17181712606) (lf 1130511271360757822) (lf 17181712606) (lf 17181712606)) (lf 3277119)) (node (node (lf 12819095703) (lf 126458065109076) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 1008918473831350348) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 7010501413119470108680) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 109960223064104) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 1008900880973856812) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 1130511268542185492) (lf 16040714439) (lf 16040714439)) (node (lf 2105581) (lf 108861583835156) (lf 2105581) (lf 2105581))) (node (node (lf 1695919) (lf 774702701744554008) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 981901273039798324) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584816600607743361050) (lf 11006861348) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227927) (lf 828759099599880230) (lf 3227927) (lf 3227927))) (node (node (lf 88520954929301) (lf 16643981364) (lf 88520954929301) (lf 88520954929301)) (node (lf 96111964126363120197550110) (lf 8486367067296275890234) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195720318304324) (lf 1130525565549002822) (lf 195720318304324) (lf 195720318304324)) (lf 3277139)) (node (node (lf 123708011454609) (lf 16643981418) (lf 123708011454609) (lf 123708011454609)) (node (lf 954875284611965122) (lf 1117009263874359380) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1941681) (lf 765686709349597192) (lf 1941681) (lf 1941681)) (lf 3441023))) (node (node (node (lf 79791760605869320014209030) (lf 123154362794036) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 103915728511147) (lf 8265060173910305767468) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569875) (lf 137998776336406) (lf 14698569875) (lf 14698569875)) (node (lf 9445881521099734106334) (lf 108861718052886) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1204243) (lf 7822320290746845429784) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 1117019159478976564) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 137999850078246) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 108863462883376) (lf 3408169) (lf 3408169))) (node (node (lf 50031738707987) (lf 116560715481146) (lf 50031738707987) (lf 50031738707987)) (node (lf 1144019321196232862) (lf 9372062984415078187066) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16040911015) (lf 7231754255613330292744) (lf 16040911015) (lf 16040911015)) (lf 3514795)) (node (node (lf 12013854883) (lf 116553870114856) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 1103463281693196296) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007251) (lf 81373255860236) (lf 2007251) (lf 2007251)) (lf 1116976279532273688)))) (node (node (node (node (lf 1204359) (lf 12886040640) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 1035933474257109032) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410282221763) (lf 16442785800) (lf 120410282221763) (lf 120410282221763)) (node (lf 7986798647) (lf 828744804740546580) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887652990688889487364) (lf 1035937874518523976) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 9372062976718496792620) (lf 7449485359) (lf 7449485359)) (node (lf 16577716375) (lf 1130496975696117792) (lf 16577716375) (lf 16577716375)) (node (lf 3260675) (lf 828753601907441700) (lf 3260675) (lf 3260675))) (node (node (lf 117108257235091) (lf 15033172008) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957909034) (lf 954873077803057206) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114587343) (lf 138000521166896) (lf 17114587343) (lf 17114587343)) (lf 3522869)) (node (node (lf 4228112411) (lf 13422641224) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 9371954905720602493000) (lf 1597507) (lf 1597507)) (node (lf 109412288176133265261412394) (lf 675614716802023432) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3309935))) (node (node (node (lf 2483134469) (lf 1106026) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 119853881704488) (lf 26940786663433) (lf 26940786663433)) (node (lf 129756131000460) (lf 16442818572) (lf 129756131000460) (lf 129756131000460)) (node (lf 1007707) (lf 828753600833699860) (lf 1007707) (lf 1007707))) (node (node (lf 1187975) (lf 10200973336) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 105560230330420) (lf 16040583343) (lf 16040583343)) (node (lf 66526426767385) (lf 1130496975964553252) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293453) (lf 855785095276511268) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768341) (lf 136350985551916) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224218816401005428890) (lf 1117012562409111606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17181712544) (lf 16845881406) (lf 17181712544) (lf 17181712544)) (lf 3440961)) (node (node (lf 1318945) (lf 123159932829786) (lf 1318945) (lf 1318945)) (node (lf 5704818755) (lf 1117004865827848268) (lf 5704818755) (lf 5704818755)) (node (lf 69826438291535) (lf 90169080578056) (lf 69826438291535) (lf 69826438291535)) (lf 3187075))) (node (node (node (lf 319495) (lf 116557561364520) (lf 319495) (lf 319495)) (node (lf 837764100167843978) (lf 837764092583657516) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107603027) (lf 1130491477466808342) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 6125039690877872898070) (lf 1941693) (lf 1941693))) (node (node (lf 2214731789) (lf 774702702281457688) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 1117009263874179124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120410684874907) (lf 1130534359360454692) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 12349390886) (lf 3195163) (lf 3195163))) (node (node (lf 101715094462601) (lf 13422362678) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691405487) (lf 8486403096093294919738) (lf 106115691405487) (lf 106115691405487)) (node (lf 195720318058532) (lf 1130525565817438282) (lf 195720318058532) (lf 195720318058532)) (lf 3490133)) (node (node (lf 1008911880453079184) (lf 94561624227880) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 954875284611965060) (lf 9150593986731289870426) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 974947) (lf 7231916385199915925512) (lf 974947) (lf 974947)) (lf 1138695))) (node (node (node (lf 900799099506311300) (lf 102263909990454) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125901) (lf 8486457131592242069548) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995625029) (lf 1130493676758532122) (lf 51132995625029) (lf 51132995625029)) (node (lf 9408965512754617893054) (lf 6272631660065350516762) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1812127763) (lf 7822338305145354944536) (lf 1812127763) (lf 1812127763)) (node (lf 65425170161703) (lf 864793387331960886) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825498701855) (lf 138001058709546) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244331) (lf 104465953390654) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897410068490) (lf 12483117114) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 8486457142587358347328) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870067985174806694) (lf 5903624711100845686792) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381)) (node (node (lf 8338730055520019054755) (lf 136347495333928) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 1130488177992351752) (lf 13490512069) (lf 13490512069)) (node (lf 2023635) (lf 6051225687487578062860) (lf 2023635) (lf 2023635)) (lf 327691))))) (node (node (node (node (node (lf 548869) (lf 425995) (lf 548869) (lf 548869)) (node (lf 29139809902597) (lf 123151745204264) (lf 29139809902597) (lf 29139809902597)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 828755799320117260) (lf 1859763) (lf 1859763))) (node (node (lf 221195) (lf 123154362794038) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 8486484153190006341676) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544200349672429731860) (lf 1130507970409906202) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2105593) (lf 6493992592248802672672) (lf 2105593) (lf 2105593))) (node (node (lf 14161191059) (lf 8486511163792654336024) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503480342) (lf 1035930175722176566) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101321435) (lf 16845717546) (lf 15101321435) (lf 15101321435)) (node (lf 3522861) (lf 108864805060676) (lf 3522861) (lf 3522861))) (node (node (lf 837756402512576650) (lf 116561118134336) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691323553) (lf 9150566950839874437184) (lf 106115691323553) (lf 106115691323553)) (node (lf 16644882632) (lf 7010429355525432049672) (lf 16644882632) (lf 16644882632)) (lf 3424615))) (node (node (node (lf 1597579) (lf 14228217940) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 954873077803057192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 1130534357481406472) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2089207) (lf 6125039689778361270292) (lf 2089207) (lf 2089207))) (node (node (lf 112711552868493) (lf 1117004866834595916) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 7113982004) (lf 7449468967) (lf 7449468967)) (node (lf 135254830006422) (lf 1130507970812559392) (lf 135254830006422) (lf 135254830006422)) (node (lf 3514795) (lf 6494019616045590200356) (lf 3514795) (lf 3514795))) (node (node (lf 116558232961156) (lf 11543150636) (lf 116558232961156) (lf 116558232961156)) (node (lf 105016045559963) (lf 1008918473160097846) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051105) (lf 134703329247300) (lf 53332690051105) (lf 53332690051105)) (lf 3522871)) (node (node (lf 10805829787) (lf 123158993305676) (lf 10805829787) (lf 10805829787)) (node (lf 6644392003) (lf 954875278302806092) (lf 6644392003) (lf 6644392003)) (node (lf 7315742765) (lf 828750301493461000) (lf 7315742765) (lf 7315742765)) (lf 3424627))) (node (node (node (lf 10000343173) (lf 16644137080) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1144050653250650152) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1130491477332590612) (lf 6375989319) (lf 6375989319)) (node (lf 1007725) (lf 6494019607249497178132) (lf 1007725) (lf 1007725))) (node (node (lf 1433739) (lf 116558433779736) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681343016) (lf 109958276907060) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 51133398212635) (lf 138001058660388) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293455) (lf 7305793448880598712356) (lf 3293455) (lf 3293455))) (node (node (lf 48929945346057) (lf 13422362676) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565801365676) (lf 1144040757645852726) (lf 105565801365676) (lf 105565801365676)) (node (lf 6913024035) (lf 16845930564) (lf 6913024035) (lf 6913024035)) (lf 3260743)) (node (node (lf 10625756950164884619280) (lf 126458870415456) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 112713432342723) (lf 9150566961834990714964) (lf 112713432342723) (lf 112713432342723)) (node (lf 17114718439) (lf 7010510420318724866056) (lf 17114718439) (lf 17114718439)) (lf 3441021))) (node (node (node (lf 1630343) (lf 900814492534374444) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 7084387488397454164012) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 138001058545686) (lf 14698586323) (lf 14698586323)) (node (lf 14093884496544902529118) (lf 828752501456273430) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9731940489) (lf 981868287690702872) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 1117012562409111604) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956382669815962) (lf 1103486373450989606) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211553) (lf 792726998811541546) (lf 3211553) (lf 3211553))) (node (node (lf 720660063086346376) (lf 15435874358) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 140200551866543) (lf 981886980462428218) (lf 140200551866543) (lf 140200551866543)) (node (lf 13208400242012121219110) (lf 16846143582) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473755)) (node (node (lf 6644080675) (lf 1008900880973791272) (lf 6644080675) (lf 6644080675)) (node (lf 12027736546106405347334) (lf 1144034160576118874) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 811091) (lf 12349145096) (lf 811091) (lf 811091)) (lf 83571943850008)))) (node (node (node (node (lf 548899) (lf 442379) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 900822184887795752) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 134702523547656) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007253) (lf 882782498684698636) (lf 2007253) (lf 2007253))) (node (node (lf 1269899) (lf 954865384912748602) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486540) (lf 8486511174787770613804) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098995421161226388) (lf 16845586458) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105537) (lf 855785095008075808) (lf 2105537) (lf 2105537))) (node (node (lf 14161240211) (lf 442408) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261784) (lf 954868679756480566) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101321375) (lf 138001058758704) (lf 15101321375) (lf 15101321375)) (node (lf 3309873) (lf 14898937944) (lf 3309873) (lf 3309873))) (node (node (lf 8043618172539877081226) (lf 12885770304) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 1116998268758081600) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930565173291) (lf 5903633718300100444168) (lf 59930565173291) (lf 59930565173291)) (lf 3391851))) (node (node (node (lf 7158066364012550996100) (lf 15033171975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95668720124038) (lf 981901273039798312) (lf 95668720124038) (lf 95668720124038)) (node (lf 12249124504285601153092) (lf 1130493675819008012) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 25233924214) (lf 6125057704176870785044) (lf 25233924214) (lf 25233924214))) (node (node (lf 7527046280383705464964) (lf 1035951068658057312) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 102261695397940) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332377) (lf 16845635616) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 765702102512386084) (lf 3211529) (lf 3211529))) (node (node (lf 10256524826167014998022) (lf 109962706092076) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276715) (lf 1035944469373550646) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738600517664) (lf 2056376) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3473723)) (node (node (lf 10671579287) (lf 139651667968076) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 8486484170782192386124) (lf 15235326147) (lf 15235326147)) (node (lf 1941709) (lf 6272631650169745866760) (lf 1941709) (lf 1941709)) (lf 3375481))) (node (node (node (lf 11074117765) (lf 9060122664) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 918828887084269612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 1103486372243030036) (lf 14966972619) (lf 14966972619)) (node (lf 2056429) (lf 101165002588180) (lf 2056429) (lf 2056429))) (node (node (lf 1695879) (lf 10201415704) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 1008918473160097844) (lf 106114751783085) (lf 106114751783085)) (node (lf 104576584825608357357961290) (lf 1130512369127571492) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277077) (lf 891802892078989348) (lf 3277077) (lf 3277077))) (node (node (lf 48930482233353) (lf 15033172020) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823350956087) (lf 7822284280641524072506) (lf 69823350956087) (lf 69823350956087)) (node (lf 7315677221) (lf 1130514570432561222) (lf 7315677221) (lf 7315677221)) (lf 3293515)) (node (node (lf 106113677861009) (lf 15435907174) (lf 106113677861009) (lf 106113677861009)) (node (lf 112713432342661) (lf 9371954912317672259668) (lf 112713432342661) (lf 112713432342661)) (node (lf 1958125) (lf 6494019600652427411464) (lf 1958125) (lf 1958125)) (lf 3359103))) (node (node (node (lf 79790579942186610048679940) (lf 112159246352436) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068262641749675245580) (lf 7822284272944942678060) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728707) (lf 1130514567211335702) (lf 1728707) (lf 1728707)) (node (lf 141304358756543) (lf 792716003695263766) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11879456905) (lf 1143997876691959832) (lf 11879456905) (lf 11879456905)) (node (lf 29140480991253) (lf 1117015860944044084) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510321749) (lf 1130514568285077542) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 7305793455477668479024) (lf 3227943) (lf 3227943))) (node (node (lf 828750302635262088) (lf 105565599039546) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1144019871287689374) (lf 9371981919621785370682) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15504007367) (lf 6051162634893771505672) (lf 15504007367) (lf 15504007367)) (lf 3408225)) (node (node (lf 12013838499) (lf 1144008871808172072) (lf 12013838499) (lf 12013838499)) (node (lf 15503843527) (lf 1144040757645885542) (lf 15503843527) (lf 15503843527)) (node (lf 2023669) (lf 882780299661443080) (lf 2023669) (lf 2023669)) (lf 954846692946640920)))) (node (node (node (node (lf 1204357) (lf 12483387450) (lf 1204357) (lf 1204357)) (node (lf 11544076420) (lf 1116994970222805032) (lf 11544076420) (lf 11544076420)) (node (lf 99740291233317385788735498) (lf 1103489669972656136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147447) (lf 6051207677487115059220) (lf 8121147447) (lf 8121147447))) (node (node (lf 24740152582149) (lf 954873081225707592) (lf 24740152582149) (lf 24740152582149)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 14161600663) (lf 1103472079396962336) (lf 14161600663) (lf 14161600663)) (node (lf 3195139) (lf 108862389141536) (lf 3195139) (lf 3195139))) (node (node (lf 46732801122309) (lf 13690830888) (lf 46732801122309) (lf 46732801122309)) (node (lf 1531963) (lf 105560230330422) (lf 1531963) (lf 1531963)) (node (lf 17114587355) (lf 1130514568956166192) (lf 17114587355) (lf 17114587355)) (lf 3424565)) (node (node (lf 4228128799) (lf 119860189937736) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545760) (lf 8265096218100487585864) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 58830516477995) (lf 828744803935240200) (lf 58830516477995) (lf 58830516477995)) (lf 3211631))) (node (node (node (lf 2483101701) (lf 15435874311) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1117009263874179112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713499443340) (lf 1130507969470382092) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056315) (lf 738671708655091732) (lf 2056315) (lf 2056315))) (node (node (lf 647215) (lf 1144050653854679160) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 981890277923356724) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769417) (lf 1103473179177041956) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 7453277329477995986980) (lf 3195149) (lf 3195149))) (node (node (lf 10671562903) (lf 123156845821996) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150620029098) (lf 1008926169741606966) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101313184) (lf 1130512370872401982) (lf 15101313184) (lf 15101313184)) (lf 3350935)) (node (node (lf 14966579351) (lf 14227947604) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 9150593979034708475980) (lf 14161633475) (lf 14161633475)) (node (lf 69826438324327) (lf 7231862342004387381256) (lf 69826438324327) (lf 69826438324327)) (lf 3473785))) (node (node (node (lf 13221798021) (lf 116553870016519) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 1035922479140732972) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 16442884116) (lf 16040845519) (lf 16040845519)) (node (lf 2105533) (lf 9932832788) (lf 2105533) (lf 2105533))) (node (node (lf 7600842271574581133446) (lf 83566373699608) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 1008922871206674484) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066955) (lf 16845668388) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 7305703377987562766374) (lf 3277079) (lf 3277079))) (node (node (lf 101715094462613) (lf 17046683700) (lf 101715094462613) (lf 101715094462613)) (node (lf 96114251527134608856825886) (lf 864793390150582330) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 195720318304292) (lf 1130534361642156102) (lf 195720318304292) (lf 195720318304292)) (lf 3375445)) (node (node (lf 864779649745617040) (lf 17046683754) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 918844288368394372) (lf 1144030862041235540) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2105521) (lf 8781415865796572561416) (lf 2105521) (lf 2105521)) (lf 3473791))) (node (node (node (lf 110511187435657) (lf 126452897726516) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292621) (lf 918828889097732140) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 1130525562327777302) (lf 1744981) (lf 1744981)) (node (lf 9445881521099734106302) (lf 10067050518) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1543675923) (lf 8265042148516679974936) (lf 1543675923) (lf 1543675923)) (node (lf 169328347742228) (lf 136347495776308) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332690034767) (lf 1130525563401519142) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457321) (lf 891809489148756016) (lf 3457321) (lf 3457321))) (node (node (lf 10404224882845061103626) (lf 119859250413626) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1581121) (lf 9150503900445091135552) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 7305541231908302716936) (lf 16577781959) (lf 16577781959)) (lf 3375461)) (node (node (lf 15235080355) (lf 119852807651368) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 1130484879457419272) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007219) (lf 6051207673089068548108) (lf 2007219) (lf 2007219)) (lf 1143997877296545816)))) (node (node (node (node (lf 1335431) (lf 13422878792) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 105560230330408) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043708269824413548682) (lf 16845438984) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114800375) (lf 7010438369321756573716) (lf 17114800375) (lf 17114800375))) (node (node (lf 9887797105876965343236) (lf 109960223342664) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3154468903) (lf 116553870131252) (lf 3154468903) (lf 3154468903)) (node (lf 135254830104774) (lf 1130500274231050272) (lf 135254830104774) (lf 135254830104774)) (node (lf 3293443) (lf 7231871364596804927524) (lf 3293443) (lf 3293443))) (node (node (lf 117108257235077) (lf 15435874344) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957909018) (lf 1008916274136809526) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114587295) (lf 1130525564072607792) (lf 17114587295) (lf 17114587295)) (lf 3359031)) (node (node (lf 6375596059) (lf 136352864600136) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1035937872572366920) (lf 5033730115) (lf 5033730115)) (node (lf 109412288167125515646877738) (lf 6051225685288554807304) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3342703))) (node (node (node (lf 2483200005) (lf 868363) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 1117012562409111592) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 16845471756) (lf 1695823) (lf 1695823)) (node (lf 1007675) (lf 7305658332095684329492) (lf 1007675) (lf 1007675))) (node (node (lf 1302673) (lf 10200989720) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 1116998268757737524) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 1103478676735262756) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 891813892295540772) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 139649520484396) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 1144034160575987766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843875) (lf 138001460691006) (lf 843875) (lf 843875)) (lf 3522881)) (node (node (lf 53330676293663) (lf 126458467762266) (lf 53330676293663) (lf 53330676293663)) (node (lf 5167980613) (lf 1144026463994724428) (lf 5167980613) (lf 5167980613)) (node (lf 69826438291503) (lf 738665111585325064) (lf 69826438291503) (lf 69826438291503)) (lf 3219847))) (node (node (node (lf 581639) (lf 123154362794024) (lf 581639) (lf 581639)) (node (lf 837765199679471754) (lf 918828887084285996) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5704933395) (lf 1130493676490096662) (lf 5704933395) (lf 5704933395)) (node (lf 1153058959936815292) (lf 828750302432985110) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 3288473613) (lf 83566508015640) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1144030862041055284) (lf 1466419) (lf 1466419)) (node (lf 1126021967331868874) (lf 1130496976098770982) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244315) (lf 107763280150566) (lf 3244315) (lf 3244315))) (node (node (lf 101715631349909) (lf 13690830902) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115691405471) (lf 9371846811632964010042) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892455) (lf 1130534361910591562) (lf 1892455) (lf 1892455)) (lf 3539285)) (node (node (lf 1008911880453030032) (lf 837764092583575592) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1630279) (lf 9371954915616207143002) (lf 1630279) (lf 1630279)) (node (lf 974931) (lf 7305703361494888349704) (lf 974931) (lf 974931)) (lf 10201653272))) (node (node (node (lf 900803497552822404) (lf 105557411676171) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915728511141) (lf 954857686116761644) (lf 103915728511141) (lf 103915728511141)) (node (lf 51133264076821) (lf 1130494776270176282) (lf 51133264076821) (lf 51133264076821)) (node (lf 17249067257) (lf 6493992588950267789338) (lf 17249067257) (lf 17249067257))) (node (node (lf 5570224147) (lf 8265096191712208519192) (lf 5570224147) (lf 5570224147)) (node (lf 11437260579116744491030) (lf 918836583665713206) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825364451407) (lf 1130507971483648042) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260715) (lf 13289062470) (lf 3260715) (lf 3260715))) (node (node (lf 102815008776339) (lf 136351925076026) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926222913568) (lf 9150539929242110165056) (lf 175926222913568) (lf 175926222913568)) (node (lf 2040039) (lf 6051198663690790535176) (lf 2040039) (lf 2040039)) (lf 3506533)) (node (node (lf 1351717) (lf 139646432870440) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 1130491476527284232) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023603) (lf 6272631652368769122316) (lf 2023603) (lf 2023603)) (lf 1138728))))) (node (node (node (node (node (lf 286731) (lf 1138740) (lf 286731) (lf 286731)) (node (lf 3557105701) (lf 126450682740776) (lf 3557105701) (lf 3557105701)) (node (lf 58829174317131) (lf 1130496974085505032) (lf 58829174317131) (lf 58829174317131)) (node (lf 1728691) (lf 765688908372852748) (lf 1728691) (lf 1728691))) (node (node (lf 352267) (lf 126452897726518) (lf 352267) (lf 352267)) (node (lf 6936768500368374268044) (lf 981879283881033772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544200348022960848916) (lf 1130511268944838682) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17249018081) (lf 6494001599448057430048) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403111059) (lf 1143997876692402200) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184537) (lf 102261695397942) (lf 136902151184537) (lf 136902151184537)) (node (lf 140202833862875) (lf 138000118513706) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178801) (lf 13154058308) (lf 3178801) (lf 3178801))) (node (node (lf 981871590588432522) (lf 119859653066816) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557171377) (lf 9371927879724791709760) (lf 106115557171377) (lf 106115557171377)) (node (lf 61030211084387) (lf 81372987424776) (lf 61030211084387) (lf 61030211084387)) (lf 3457383))) (node (node (node (lf 1335443) (lf 14630469639) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 954875276826345512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 1130485979237498892) (lf 1679437) (lf 1679437)) (node (lf 2023655) (lf 828750302298767380) (lf 2023655) (lf 2023655))) (node (node (lf 112711552835717) (lf 1008922873824018516) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 139646432886836) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568218308758) (lf 1130512368859136032) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3547567) (lf 7010528450110397169700) (lf 3547567) (lf 3547567))) (node (node (lf 116558434312324) (lf 11543167020) (lf 116558434312324) (lf 116558434312324)) (node (lf 103916399648939) (lf 1035940071326974006) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690018337) (lf 138001998348358) (lf 53332690018337) (lf 53332690018337)) (lf 3359035)) (node (node (lf 10805829783) (lf 126457528238156) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 9150539935839179931724) (lf 13356277955) (lf 13356277955)) (node (lf 893005) (lf 87970057289736) (lf 893005) (lf 893005)) (lf 3473779))) (node (node (node (lf 11074084997) (lf 17046757502) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 94561624293420) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1103472078591655956) (lf 7449731143) (lf 7449731143)) (node (lf 893021) (lf 792714904183635988) (lf 893021) (lf 893021))) (node (node (lf 1695883) (lf 119856968712216) (lf 1695883) (lf 1695883)) (node (lf 11215841098488869093392) (lf 1117002666804314164) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232909905947) (lf 1103486373316771876) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326223) (lf 107763145932836) (lf 3326223) (lf 3326223))) (node (node (lf 18143619751945) (lf 13690830900) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 136347495776310) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 134703328460868) (lf 15504007363) (lf 15504007363)) (lf 3342663)) (node (node (lf 87046201075363972919787536) (lf 15033253984) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111478853827) (lf 9371927890719907987540) (lf 117111478853827) (lf 117111478853827)) (node (lf 17114718415) (lf 7305658325498614562824) (lf 17114718415) (lf 17114718415)) (lf 3473789))) (node (node (node (lf 1122313) (lf 9060139060) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 7527109346167288709164) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916739) (lf 1130507970141470742) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529086) (lf 747680007421476886) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805715085) (lf 1008889885857579032) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 1144034160575987764) (lf 12550824099) (lf 12550824099)) (node (lf 6510321755) (lf 1130507971215212582) (lf 6510321755) (lf 6510321755)) (node (lf 3244321) (lf 7305793452179133595690) (lf 3244321) (lf 3244321))) (node (node (lf 828750302635278484) (lf 868406) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 140200551866527) (lf 9150566947541339553850) (lf 140200551866527) (lf 140200551866527)) (node (lf 13208400238163494748198) (lf 16846274670) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490139)) (node (node (lf 2886000675) (lf 1035922479140667432) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 9372063002007264231514) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 811059) (lf 101164197281800) (lf 811059) (lf 811059)) (lf 837753102634795032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138742) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11544076450) (lf 954865381221548072) (lf 11544076450) (lf 11544076450)) (node (lf 58829979607107) (lf 138001058430984) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023543) (lf 108861046964236) (lf 2023543) (lf 2023543))) (node (node (lf 1400971) (lf 981886982408585274) (lf 1400971) (lf 1400971)) (node (lf 8707709974640019669132) (lf 1008900881645305900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134154714382484) (lf 137999044771866) (lf 134154714382484) (lf 134154714382484)) (node (lf 17248821441) (lf 909828290536620064) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220629) (lf 12482723880) (lf 1220629) (lf 1220629)) (node (lf 16644513944) (lf 981890277923356726) (lf 16644513944) (lf 16644513944)) (node (lf 140202833862863) (lf 1103486374122078256) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326257) (lf 15972810840) (lf 3326257) (lf 3326257))) (node (node (lf 1302559) (lf 136352327729216) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 1144019866924957760) (lf 141300197695665) (lf 141300197695665)) (node (lf 61030076801099) (lf 6051207670890045292552) (lf 61030076801099) (lf 61030076801099)) (lf 3441003))) (node (node (node (lf 1089541) (lf 15033491552) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 1008922871206674472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939107644646129676) (lf 1130494775330652172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 206716307161176) (lf 6272631656766815633428) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 647185) (lf 1117015861950873696) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 1116994970222805044) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865737) (lf 137999447425056) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 828759099465662500) (lf 3227913) (lf 3227913))) (node (node (lf 10256632915856673923078) (lf 112161729380396) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015911276699) (lf 116555346772022) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457348640) (lf 138003608961118) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522875)) (node (node (lf 12819095707) (lf 119860995244116) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 981896876067078220) (lf 13624729795) (lf 13624729795)) (node (lf 1941677) (lf 6493992579054663139336) (lf 1941677) (lf 1941677)) (lf 3408249))) (node (node (node (lf 13221601413) (lf 9328558120) (lf 13221601413) (lf 13221601413)) (node (lf 96218878664867) (lf 954857684640104492) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 1130507970007253012) (lf 16040714443) (lf 16040714443)) (node (lf 2056381) (lf 855765298966937620) (lf 2056381) (lf 2056381))) (node (node (lf 1433759) (lf 136349643374616) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 112157300195380) (lf 11879702701) (lf 11879702701)) (node (lf 104576584825608357357961242) (lf 1130514568150859812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162391) (lf 11006574628) (lf 3162391) (lf 3162391))) (node (node (lf 10330573015638421454868) (lf 15435874356) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 34638576148527) (lf 8043645209526441345082) (lf 34638576148527) (lf 34638576148527)) (node (lf 6644342821) (lf 16443293766) (lf 6644342821) (lf 6644342821)) (lf 3457357)) (node (node (lf 123705863905425) (lf 136354877866086) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111478853765) (lf 1035944469642133588) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105583) (lf 7231889363602151653384) (lf 2105583) (lf 2105583)) (lf 3383707))) (node (node (node (lf 79791760533807327459983364) (lf 116557292929076) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068532859376786243596) (lf 900814490588217388) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728659) (lf 16442900502) (lf 1728659) (lf 1728659)) (node (lf 140204310388959) (lf 101165136805910) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11879587985) (lf 83569997692952) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856932) (lf 1144037459110920244) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510321741) (lf 16443031590) (lf 6510321741) (lf 6510321741)) (node (lf 3260711) (lf 107763951239216) (lf 3260711) (lf 3260711))) (node (node (lf 1269787) (lf 109963645616186) (lf 1269787) (lf 1269787)) (node (lf 9371810785588751483038) (lf 1116994970223198266) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16577847527) (lf 6272523563778688778248) (lf 16577847527) (lf 16577847527)) (lf 3440993)) (node (node (lf 15235063971) (lf 3624304680) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 1144050653250650218) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056437) (lf 108860778528776) (lf 2056437) (lf 2056437)) (lf 1008889888475185176)))) (node (node (node (node (lf 1335429) (lf 12886007872) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1144016568389681192) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 1130512367248523272) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523800679) (lf 6124994653782087483412) (lf 8523800679) (lf 8523800679))) (node (node (lf 42334217707533) (lf 981894678989979720) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719399) (lf 1116987273641803820) (lf 3288719399) (lf 3288719399)) (node (lf 16577716423) (lf 1130493677161185312) (lf 16577716423) (lf 16577716423)) (node (lf 3227907) (lf 10738139168) (lf 3227907) (lf 3227907))) (node (node (lf 10182981044251920580612) (lf 14227767336) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576115739) (lf 1116998268757737526) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967070879) (lf 16443113520) (lf 14967070879) (lf 14967070879)) (lf 3473717)) (node (node (lf 6375612447) (lf 123158724870216) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595480224) (lf 8486457146985404858440) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 109412288176133265261609034) (lf 7010438362724686807048) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3260783))) (node (node (node (lf 4630585349) (lf 15435874315) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 1144030862041055272) (lf 26940786663461) (lf 26940786663461)) (node (lf 129756131049612) (lf 1130512367516958732) (lf 129756131049612) (lf 129756131049612)) (node (lf 1040507) (lf 8191093040436098662420) (lf 1040507) (lf 1040507))) (node (node (lf 81605370723245044590002182) (lf 10200875032) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 1008911876090232884) (lf 12819226791) (lf 12819226791)) (node (lf 53332287234073) (lf 1130494776941264932) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244301) (lf 96768029491236) (lf 3244301) (lf 3244301))) (node (node (lf 711652314142883974) (lf 126455380754476) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224227824150620029082) (lf 1035947767908483126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668512) (lf 1130514569895690302) (lf 140752589668512) (lf 140752589668512)) (lf 3375425)) (node (node (lf 14966841503) (lf 136353669906516) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 9371954907919625748556) (lf 15235375299) (lf 15235375299)) (node (lf 61030076833871) (lf 7305649318299359805448) (lf 61030076833871) (lf 61030076833871)) (lf 3506553))) (node (node (node (lf 73735) (lf 116557292929064) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 1116987273641361452) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1071978770998051014) (lf 16845537300) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007277) (lf 122055723565076) (lf 2007277) (lf 2007277))) (node (node (lf 1187857) (lf 83566507917336) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 1035944469373550644) (lf 11879686289) (lf 11879686289)) (node (lf 122610245066907) (lf 134701180977188) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 792724799788285990) (lf 3293463) (lf 3293463))) (node (node (lf 88520954929289) (lf 12482723894) (lf 88520954929289) (lf 88520954929289)) (node (lf 96114251527134608588390430) (lf 9150449853951027707962) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 195719646969892) (lf 16845979722) (lf 195719646969892) (lf 195719646969892)) (lf 3391829)) (node (node (lf 1008894837821472912) (lf 139654620758136) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 954873085387358340) (lf 9372062998708729348180) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 140753462198448) (lf 828759097586614280) (lf 140753462198448) (lf 140753462198448)) (lf 3506559))) (node (node (node (lf 684626317392527492) (lf 136348502523956) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 9150503889449974857772) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369477) (lf 1130534358420930582) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445881521099733975230) (lf 6125039693076896153626) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1812111379) (lf 900803495471939608) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 139646433312820) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825498701915) (lf 1130534359494672422) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522857) (lf 11811881008) (lf 3522857) (lf 3522857))) (node (node (lf 10404368998033136959498) (lf 123157785346106) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356162593) (lf 8043735284817523802176) (lf 35738356162593) (lf 35738356162593)) (node (lf 15503777959) (lf 630578720528236552) (lf 15503777959) (lf 15503777959)) (lf 3391845)) (node (node (lf 12013887651) (lf 123151745187880) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1103464381204840456) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056439) (lf 6272568601973985820684) (lf 2056439) (lf 2056439)) (lf 327687)))) (node (node (node (node (lf 1597575) (lf 13691347020) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 1116998268757737512) (lf 56628540137507) (lf 56628540137507)) (node (lf 927853687049044106) (lf 134699301928968) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712130791) (lf 675621313871790100) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017446539126980612) (lf 1117002667811340360) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 119852807667764) (lf 4228243499) (lf 4228243499)) (node (lf 122059885166742) (lf 134702523744288) (lf 122059885166742) (lf 122059885166742)) (node (lf 3318163) (lf 7305658340891777351716) (lf 3318163) (lf 3318163))) (node (node (lf 83572884127876) (lf 868392) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957843482) (lf 1117002666804314166) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9371954918371161129118) (lf 1130534360165761072) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3408183)) (node (node (lf 4228112407) (lf 139651399532616) (lf 4228112407) (lf 4228112407)) (node (lf 5570601027) (lf 1144024264971468872) (lf 5570601027) (lf 5570601027)) (node (lf 1941613) (lf 6051252706886319079432) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 1138794) (lf 4630683653) (lf 4630683653)) (node (lf 1333091880732508196) (lf 1144034160575987752) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5302214727) (lf 1130525561656688652) (lf 5302214727) (lf 5302214727)) (node (lf 2089211) (lf 91269397528596) (lf 2089211) (lf 2089211))) (node (node (lf 1433745) (lf 102264782405656) (lf 1433745) (lf 1433745)) (node (lf 35737416622121) (lf 1144019866924613684) (lf 35737416622121) (lf 35737416622121)) (node (lf 52233044189211) (lf 1130500274499485732) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211535) (lf 12349374500) (lf 3211535) (lf 3211535))) (node (node (lf 48929945346069) (lf 442420) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559227) (lf 1035951066443415606) (lf 12953559227) (lf 12953559227)) (node (lf 876643) (lf 1130525565012131902) (lf 876643) (lf 876643)) (lf 3547567)) (node (node (lf 53330676293657) (lf 14630600794) (lf 53330676293657) (lf 53330676293657)) (node (lf 5704851525) (lf 9372062994310682837068) (lf 5704851525) (lf 5704851525)) (node (lf 13503516619794991923246) (lf 8191093033839028895752) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3375485))) (node (node (node (lf 1122439) (lf 126452897726504) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 954857684640120876) (lf 1417261) (lf 1417261)) (node (lf 6107586579) (lf 1130494776001740822) (lf 6107586579) (lf 6107586579)) (node (lf 2089087) (lf 720658409657204758) (lf 2089087) (lf 2089087))) (node (node (lf 2214731785) (lf 837753097467363352) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 1008926169741606964) (lf 3691421747) (lf 3691421747)) (node (lf 1126021967331868826) (lf 1103478676869480486) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277083) (lf 882796792335859750) (lf 3277083) (lf 3277083))) (node (node (lf 101715094446217) (lf 14227767350) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200686117051) (lf 918836585679126586) (lf 140200686117051) (lf 140200686117051)) (node (lf 61029808136231) (lf 2007128) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)) (node (node (lf 1335331) (lf 918828887084204072) (lf 1335331) (lf 1335331)) (node (lf 12027628456416746422278) (lf 1035947768177016922) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 974899) (lf 7453277314084833198088) (lf 974899) (lf 974899)) (lf 10201686040))) (node (node (node (lf 900803498022609030) (lf 109960223064118) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390243469) (lf 9150539918246993887276) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1130496975293464602) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105599) (lf 93468823470106) (lf 2105599) (lf 2105599))) (node (node (lf 10134659219) (lf 8486457120597125791768) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 954865381221548086) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913153249393756454942) (lf 1130511270018580522) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309867) (lf 108863999901766) (lf 3309867) (lf 3309867))) (node (node (lf 120407194820755) (lf 139650460008506) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691421881) (lf 9371900858127027437632) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892553) (lf 6124985639985762959368) (lf 1892553) (lf 1892553)) (lf 3539301)) (node (node (lf 3557072931) (lf 102258474139688) (lf 3557072931) (lf 3557072931)) (node (lf 13490512009) (lf 1103472077786349576) (lf 13490512009) (lf 13490512009)) (node (lf 2056419) (lf 7010501415318493364236) (lf 2056419) (lf 2056419)) (lf 11543085067))))))
set_option maxRecDepth 524288 in
private def p29233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc7439387cf0e22421610382ee8f631ecc3d846c58d8a02da841cc85031a319a3abc7c30ead41fe17082f0a0fb097467e4f3986ea190c83f907d1e71420602d86431f66088c80d8c7ea0ff18fc83f834906a22e3a83fc63f16920d2c58a4737a0de0de439b8726a0fb0d34583507b85c20bba83ccd37088635027cfc08d0c86096c12c8027019e3e7a350c6a10c9141de0d28fb4a0eb14f4792418d835a0632839c08d0c82190c8384c4f811a19043218033189e41c6080818aa0df0b941a8831c8f9b1f3c3e68f92a0db0b847cc506b98fe164c645506981d6055c03b4f339e662fea833c295052e3372821c4450882410a832c63f0c8606cc1b95063835e0dca7fec0e51ff9415e82b82bb0c7e190c1b982bb0bee18fc30080d1036606dc830c5cb20bf15c4253505d80c206cc09b4fed8c7e172c21e82c89eb70aec14b805b0c7e3fb421e85cb0aba3d6c80c505b8c9a175a82cc05b0d861bbc05b85bb0455415e15e9008a09f092c05b8fdb0df140ce8279033186141560728076a0a719046818f5f1a011a4e02d829b016e1af434987070c8618fc1b583750595414611b823b1801413e1348263197541360ad8076a0971b9c824c7ab0d5d40c602d823b2061411e02c812ca08b19042218447208733b47af8cea8d33016434c50418f9e1c9a81fc3a9087540f60688372a07719047af8d50a073038c0708bfca06f0bbc81acf890c5940ce1308c2ca06300cc036502f8c8618fc0d48372a05b33b42af8d4c8d6b1ef435a4faf9f5e0b1a794c64118fa322c2af8f5f19111aa62f586491e521e82334c6a90cd140ae3548f92a053354424c8d649f8317ac7e08774a04f1ef437c5025832202dc04e90238d7a1eec3594ffd81163ff2810c443088e353280fc69f058d407602d805d19d5406e0ef825ca033079c11250178abe40561d083e6a027190422184471a2a3d7c68950118b260e842648414831b02340c6500f9ebe354a806cc891ebe322a805c06d000204aa804c64d0c96175a803cfb519051c363d586d28d3302dc36086990da604c2164c0b70d8a0b2434fc69f0e1940162c98c6ca00702140438c7ea003038460e4fad81163eb27ffc7bb0d9d3ff602180a89fa701647e94ffb856e3fe6031822c9fef1e6436f4ff58aba0f9a7f9c6430c7e0e041b54ff182b6128a7f7c2b306e53fb614b805b0c8618fc7d88feb86ea0daa7e1cfc30dd53fa634986cf02593f9e3dd86ea9fcb017c03b4fe38f7a1b6a7f0c64f0c9a190c1468291011e0acc7ee4fdf85223f760f5825c9fb71ef435f4fd98352190c31f82ad070a0dba7ebc6e303893f3e07d80591f9d3f5605e82da9fa703ec7e8c0b71f9f1b047e6c6990da604b27e5c04d01513f2607f81369f8f1b543cc86ee9f8b04ac03686cf1f871eec35546c98f7a1b227e0c7cf0f413efe3218215811e08527a2c0911e893ef67af84a69f771f447dcc7c30f193ede37880b70d3e1b120c6c6430c82063210ac2b304b1083e107801704293ed63218641031302340c44fb383ce088a0c6c10703193ec61618faf816e1c1c3dd86bc9f5b012c0544fab8c8211142208fa99aaa3d7c6ae4fa78c8618fc7d2c0bd017e0dca03ec05f00f93c7e30886671e3e18aa7d1c6171f43199c354c7cd0d521efe3df86489f3f190c3208f9d811a06327cdc3dd09453c863088f2086db18042fb83ef08a212821b5c36d019e0daa392c60d07961222353c6a70e493e6618e8f978e4e1aa43d6862c9f073e0c39346a58c1a18ca0fac1f303ea1822317c75b0c5e1a943db4f958c2618aa7c9c6111f0d3de67bc87269f131ebc389c7c30e251a8e3d886a30e760de2297c6490a5e3e243e047378d521cda7c8c6190cd13e3e0df837a9f1b0dec1808f8b8e6e1c763e7871c9f131f0c3b64f878c6e19a238ac71506f61a8c39d4f858f9a3e0e3e787109f030bc47a3c6491e8e1c527bfc2df043a0bfa3d2c7a50bd53df631f861d0ce91d563aa875f8f9e1d7a7bdc75f1ef31f3c3d64f778d461c841804f758c860cdc19c82e704ad3dce3d987149ee30e5c168c2d905a203527b7c0270052152a7b6c1f9056a095a7b5c2b104ad3da6295876f8f621ecc3b74f678c320d3417f4e0d9c1a09a47784f6583da07ac7ab4f6386be0cda7b0c05f01da01da7afc09108960ebc2124f5d82a603fc08f4f5b858e3d6637587bb0e0d0cee321834106753d5e321833a9eab18fc34183430cb93d4e06080d103ad3d463cc86d49e9f0194225857587de15b42ba8608911b023c19d888c9e9b031c066802c9e97156c7a4c6490ef23d1e3d987c483df07b40f78608893f189c24f806508960fba7a2c44d08493d0e22a80d49e8317e430184a09e7f03ac02f816100ed077605d80c903b507660ee80bd03b13cf6305861d0c653cee06781da9e7318fc3218b709e6f017c076807a9e6b017c200807a894b12942fd849e9e6730642648c229e6306ac0ea81d70d1e1972797c64906f21f043e187388d431f1435187150f821a843d78f149e5b13ac31d840b0b461334795c6490ebe3ca63e787be9e4f0ad412c459b8c76168c205859a9e4b18b42aa8f238f5e1dde3e187769e4318b43338f1f8f5a3c763e787cc821b04340c34f1b896a18c278cc6150c5d3c5e233846900593c5631785df05dd3c4e31e82e506920c6a11ac1f1056208d2788c21d047d) (ReplayFast.packedGroup 6 0x1094675839b07520f7c1fa8ce898b719048214c4f854e342a621c37705951cde0d8818d019e03242fb86010e6e08ca613c3f507c121f62ae822e83170344067863f01e715cc2e5400782de1c9c0d281b1035e06340c780cf0186015c32086430316001c62d8c6718ea037c15190c910fa432c62180b7184e1af435f86c100621eec3de87ab0d661a543768c4f047231741388c6103ce03ca627c0cf0186190c7d982232036318243ec18d035e001c63382a3034a316c06f818b00ae193c325839718c608ec1bb887d219d001e0d28067000e313c06f90391939313e003818b02de1c9c0d281b1031e03440678057189e08ec11c8c9d197e430c3cc90d4989f062c0d2818d031e030c3208643189e0a8c5059095028242827e2c0cf0186190c7d982231f3f406c64d4a0b80ae31143b586f1044600240018fc4800f062c0d281b1031e033c06180570c863e7c62782a31416001c6588141188a1dac3788fb30446406c6844c4580ae1ac436b900a94173e7c62782a3031606940c780cf00ae037c06c8c2b20e642e46228c9b027a03d47d98fc70255001e7cf8c4f0546062c0c780d1019e015c31f8a0b0f321b0c37782230452001c2ae80b70b963eae2248faa94173e7c627818b0c7e435450581a521b1313e0c581af034a063c02b8c4f194a037c0a0909300d93e7e0b78727035e08e47cf909f21a2332284fc0cf1f3e069411c90db031605bc39381b1031e034402b909f010e079c861879921ae164c87190e104fe336286bc1a521aa435a872c6410c7e190c59e834b1601438e02b81a50472436c0b78727019e03440c781b10316427c861879903ce021c06186410c9a164c870888b1ab54386151818b034a063c02b8641089202dc36087ab0dda08ac2af90d521bf32a47af8ca6a1ab1b540c78057028204ba84fd0df19a93e7e0d2823921b60dd486a909f21be32ec16a8f9ea1bf09c468250dd8f321cca64bcc9b04e2325a86dc0df1959427e151818b02de1c9c0d281b1031e0344067805721861e6436a873306ae427c65890d98cc6435e2e88cb2a13f063c06180570c82190c0a0909ea1ab062c0b78727034a06c40d7818f01a2033c06180570c82190c6528cc901be05041388cfd21861e6436a909fa13e04aa0c5c1af0316434e17c8d3aa1a309c467e80d1019e030c320864d04fe17446a085931a6e222e210903f0849062e0d281af031a015c327863f0c96190c62d8c6701be0a8c0c58397218a08ec1bb90cf11160d4444950cf831a069462d81af18ce0ddc0d88c752192063c866c0b720e31af43dd87070595062e0c681a501861904321818b212a41c20c5c18d1886309c01881b118ea43240d78c670546069462d80df031e015c06790cb016e1afc3de86950d7a1eec35586b302de1c9c06186410c8601b410c80f38316063406880c30c8200a40798425001e31b4204809c988706340d88c75219206bc63382a3034a316c06f818f00ae033c86580b70d7a1eec3559073188600cc0a3806d0472422462e50cb810e020c63090b9184d43263208441088a31b47af8c6aa15342a412e50c7888202da862cd1105f2318a861c29d03ce021c31f86c30dde02dc115855d0b6e172c7d58d6aa0c718fc32182ad20c5430638686dc9fbb3ce45aa4fdb801e02dc7ed86948dff1dac37f4cbf8c8632fc67c808f1fb909c60f58270a17f109468a50bd83d60a3285dc5d119c142d607f905c85270a4c85c8cdd054242d285cc08b0c8609d412c50b7a08a42d62e88cf6a047408c05b50b3809a09dc0f5820ca0ef037c83b8c98a163023c83242718c86023c138825aa12b04f484a4aa5a096070a483caa5120d42be07d8141213542b618c8174a15703ec09550a9804e062a853c08704914296160837ca1470d2c1bc50658c864192838d071188542868388c44a13f03cc0c5509d8fa21ca63e18728a137015c06f8193038604ac84cc70d0dcd425e3cc86fca12b051c62d50938d561eec367812e8d771dac35d509198f609fe074827f05b5422604580e904fe3f2a843c7b10e7541960f882b104b9401e4a88f99919a044c4da4caf855608b2639c62d184319243d787c30f812d1e38b86f58f3e1bd239bc577094d1c9e4b387270e6e0d4431f89d4962b17dc300849c954b2a9462d814d17f12a960a2814317f9241e6398caf02823082393c7270e6f190c4bd47278e4e1cdc4838aa5162a0e045a382bb20112d1e31f85f70c8618048328373036e1282552c727190606bc80347279a46241c55290830e6e241c58a863f169218d4170831d0e4e1f3c38887ad05e234345a3830711de04fc69e4d0d8c2218b25c7c53b0a3d1d863e18760920f241c6868635171e1c7a686c2e50c3218d4180812921123e443e88b8f8f861ca4837490785ca18d431f890717de18547cc490785ca1cdc31f8b8f123e18d4321831d0e4e1f3c38889071a46320c0d78373056e0ab457b8ce31a1a08dc17749078bde18fc300830715ee241c178810f0226122c5ea4737923e18d431f864306ea0dac8418129210e0b9418e87270e5e1f3c39f87110f5a1f6484790910e6e421457b47378c6a0b9418e872b0f661c8439387cf0e22247c39b8f67046e0874177857d15e1424631a863f17de42247c8508f8c2a18b2846c5f72117180425050898bee180427984a0a10f247c31a8aa505c2)) (q (ReplayFast.packedGroup 6 0x190c12e82590056097c2128fb10886356a114c0d1019e18fc2e5855d185e08a21a9c2a3000e063c06780c30d9e420437586ed0f761eac383873106ae198c64985d11902038416541c7800e323411c823b05f20a8c0c780d1019e015c31f8643010a071c64e90db192e079c18c8b0b06a61cc439987ab0f321bb482c822b203632ca0e3c1ab038d222e4458d3a998b0a9402b80e1219932de14b80d1019e18fc2e5855d044a30be7ac82ca9117033c0008c8f11161c2c001902f196e30bc6628297053a327464d8f9f85aa3efa662c00718f202140c780d1019e030c02b863f0c86328c1c08c9d01c2331465985cb0aba0b2c38487ab0dda089480c8f9e998b32742248692996f08ec6518ff319391c2e000870b038e323e0d581b71949316e1f783f100e11e8e3e187a30bd530be31f864306d5241e7e286f18de21dac36b8130911734fc8178cb08e170dd40018001000e0b0c36786ef1ac91aee04282a3019e030c02b86430632342412e82592172077c12f8c3f04460364018809b0d761bc2377c08505f20a8c094818f017a033c02b80670356241c85586d50f321bbc37e8fc5047608e464e8c9705b6079c18c825f04911b3e64881ab18f10b261a5896a858713cc0e3c1292119000e0008129000e033c32085f70c0231f464c902f0356339c67a81c70006089e320863f0c8643941a4834d16d1071e0008c99035633d462d80cf205e339c0038c7d010a063c06880c300ae190432181c719ba097412c802b04be109467684c904360b5467080e105320b2210dc6410c7e190c5878b8706a22d3a0e3c001193206ac67a80cf025240bc673800718fa19042fb86430c020c640e38003169d071e0678001193240bc673829f035633d462d81c719c20e3467141c7800e31f4042818f017a030c02b80e10592097c1318261185e3f2c65b400389923ef46764001844e0b0c00080031fe6338a001c2c3036e0344067863f2012172c09485f70c02417a000c1b70282037c003818f01a2030c02b864100061c2c0e386e70dd21eac3cc86970d5e1b4c361800100da08ec10d82191902347404280fb016e003c220839b217d00060a0818f00ae000409641c78e16037c0e386cf0f761c1c4458d19052e0b2a445c23b1a31071e0c780df0282071c0db800700ae222c6488527191d222e0c780fb02591c2e0db814101be001c0c780571fe6320c69780fb0e1633147f486b88e17001c64180850282037c0c7805704e233ec7e7829d016e1104222903b1a51000e003818f0b6e42bc6408c830702000a35cc057047200d403642c38586089c0a086b9000e323235cc0fb21350b0e86982c319cd0d3e824870885871ae4617800718fa089c0a080df031e033c06180570c86070c14986e9069e0c643cc8cdd0e16097412c90b903d6097c6708cb7047a0b0a35cc00718fa0214113814101be063c06780c300ae190c0e182930dd20c643cc8cdd0d72222c12c429381f6021462242278c7e190c1ba822706d6434c1494fe99fd21aaa7e6c0cf0186190c0ef81e720f90a4e1ba86430c7e089c1b58ce706920d341494c4582ea1b767e686dc852718fc321897e844f0dd40a080df000e063c05e80cf00ae000c63e808521561b3c36a87bb0f321acc35586c3044e02dc6228cb7006a01b411e8ce105b60a4c12f8cbb813630ba622c0df017a030c02b8c4500da00bc0188c2f211202a4670827720cd31160038c7d010a0dd406f80bd019e0afc670908905b630bc445c25f04ff00c404d422798b633d40db8ce706ee42dc6704003800e063c06880c30c82193413f85b700063204393822718f609c42e88c93111641aa113c14101be001c0c780d1019e015c31f823903c2282c62282a50ed6324c37882268007063c2db827f0282037c02b808521561b3c36a87bb0f321aac36186ef000630cc8098031047201b22dbc14101be08ec14b8a0a8007015c0a0818f21561b543cc86ef0d9e1eec35586b304fe037c06880cf0c7e32ec2db8a0b00da0a94001803519b6089e113901b8aba172a2dbc0df017a033c02b823905b6097c80d85b7054a174466d501b810a033c061864303be000c12e809b186116de3618085031e02dc37780d1019e18fc115855d0b96336c2db905913a9336e685827119b532ee02b8141031e42ac36a87990dfa1bbc361808501be034405e80cf0c7e079c14e80b70456157416d85cb04be092c12490c30b6e0c640db8d4084ff050406f818f017a033c02b901b010a42ac36786d50f761e6435586c30dde1bf4821823b0472404c85c82db04fe097c65d81e7053a174412580b7045616dc66d5013831e0344067863f197e079c14e80b70456404c2ae85cb1a3d410e0a080df031e034406780570c7e282c0368297053a0a940018035197e089c85c855d0b96342a80dc14101be001c0c780cf2036282c14b829d190242e463f501b800e033c11d823921223202805c29f052a34427e3c0d1019e18fc21f84431aa635ac39bc5790b95001e39b81b1000e33d48588d0902de1c9c06880cf0192030c320822d0056062c2128d6b1f67164c6ad4737800e033c06186410c861cdc7d990a919b93ece0038c5b035e339c83b816f0e4e063c06880cf00ae18fc043829f016e1b043d587431f6633b42c98cf70b96157480a857119d53ece0038c5b01a2030c02b86411ebe) (ReplayFast.packedGroup 6 0x224c6334fb79e52316c4ff8031000e00048589003031e015c0b98fb7016e1d14648c1b719fa0a846a04745800242c40c780d10186015c3208d670542326c6308d090992324468186d5084a1e641cd83a90e8a0f7c1fa8cfe9f6f316c0c786c10f561b4c43e84f3036e323c7accc9106ad21f635e87bb0dc63ca40c58007031e18fc32181b91fe6328c43e8c6982823fac0e1487d9e5227fc00080d1019e0324061864118ea1324636842510fa0ea46344f2998b627fc0188007000242c4801818f00ae04a40d9835719fa350415080b70d7e1ef43a48d49202234da6a4c007000242c480189ff031e015c62d80311a8233f415080b701a2033c06480c30c82109443e83a91a6533166488c648a07198c28143598cc60d6262dc0010062001c858900313fe063c02b8b87016e316c64e4cbf8356299264ec9ff0062000400380d1019e03240618641185e109443e83a9190d316e00090b11a0a001c00090b1200627fc0c7805700622e1c05b86bf0f7a1b6c18c81750016316c64bc3f71ac1324602b81410259316e00380012162400c4ff818f00ae00c45c380b70d821eac3a180cf01920f842ae8232989f0dd416d4c2f800242c40038c278e4e41ac64944158b261052149c007000242c463f818f00ae06d4630814121560a4c1a481c2970f0a7c6274a6587ba17dc30084a690fb1b043d58743073600ac02b83f510fa0f824ffc031120f111c6b348939fe6319239bc63f0e6d222e14f8319001600340bd840f04991aee0a08292845b00ac11645918886190435d84490b211c2e07d81748b23111c0d585908ddf3d7c6ad46eba042355421f8d5c86af34fc0da8c6686a71af405b42f786ee0c64532418ba01200c60c580008007402c14c8cfc800333c4067803106a6069c00180c300ae190c00082f71962037c37585d11a3a0ddc65b81df03ce097468442f785ee0344067863f0062172c2ae8353034e001c0c780c300ae190432186eb06ae31e406f86ef0e16097401581df084a08a40448c8a8e17400c63f81e704511bbe3208441088a40321abc353034e32b406f80850dd6000417b8031031e015c2e886ef06ae02dc1bb90708ddf0344067863f0b96030c3218441088a1bbc1bb8cb703be079c12e90528ddf15c468946eb84760d5e01885d11a31000617b80d1019e18fc01885cb0aba0d4c0d381b3000600040c78057210632947e68d3f010a037c375822904760d5a375c6410882111469b8f5f1a690bde018835303660bdc151829706af174468842f780620d4c0d98ce7053242ea018c353036600c40e3c1c7054a0a9c67341c799ee0a8c6a040319ace0d5c1a981b30006001c320803119ea34fc64881c71a120c6417b8443088e16468078d5a85ef071c68481e7000e3244042818f01a2030c02b8641016e1afc36087bd0f561be43a1824d0b26356c7af84251aa60e6c1d4855f184e35220e3c007192202140c780d1019e032406180570c82190c12e802b03be07ac2128cd91ab608e401a8443045202dc2ae855f0d7a354c3dd86ea80630d5c1a981a70366063c02b864f0c8218fc325844900620e5c0e38591010a02dc36087ab0e860bdc3778c9919ce33b467086630e151bbe06786ef047608e465f470b86ee13245c346ef8892063c02b8085016e1af43dd87070c96193c0d981a7072e222c33186ef0e1632a426482269117033c061864319fa344412c873184be0b1a377c6630e160ddc37782268e17021422486410c7e2e1c66286ef899234522c8c64b0c9e0d4c0d981a7072e1124003818f0c7e31f46428c791902198c11d8377112633120e3c3530366069c0188449000e063c04381c718fa321463c8c8104760ddc662403188920d5c003818f01a2030c02b86410b221c9c63e8031200631fc83580b70b263d7c21286c11e5232241cd83a90f56321c3a18c268063001c0c780d1019e032406180570c86097485c82710056077c6148c7b010600c411c80b704521af42ae855f0f763224375c6ab18b516462248357031e015c04280b70d821eac3a181c705ee1b0c3cc87690d7a1eec35983530366033c06186430dd6198c2c884c91a06096485c825f04fe30e2375c085019e030c3218cfd04b242e412f827f186916460c7850285f7190431f8cfd1a06198c2648be085ef034406780c300ae19043218405084a00ac1cd83a904ba33fc66e82fb20a5071e2248357031e015c04280b70d861e6439986bf0f7a1d2436d8353036619042ff85f7038e3d7c2bd82f685f7157c61342f786a606cc224818f00ae021405b86bf0f7a1b6c3a486c30f321ccc0e3863f0c8634ec331831916da40ec2af8cf0838f0214224818f05ee34dc2648593038d0bde32086350c7e190c331831916d20d645b884c9098e12fc2c8858b19da0bec17b86a88d9f164c5b2435786a6069c86d435380064232114cfb70449071e20a800b02ed000e00081b518e1000600080030e16222c11481c68587063c37841c785f2071c1a981290d9e0b0c1ab46cf831e0be415181c706a603ec02b81ab120d1aee3208443088e437a1abc347000e190c0dc8d2f1a3a0e3435d8afa84530004001870b11160be40e383530546015c15e80e104520b0c36783571ad51b3e17c81c706a60d1c327864b03560e5c3774357810a0a8c32183571a120c644ff4357831e034406780c30c82))) (q (q (ReplayFast.packedGroup 6 0x1c1c35582a70002015c3218d1304761acc12f825b004e077c0f58223199a0be435c8c6b027204da359c2a7058d09fe04780010c9e190431f864b0c9a190c12c825d04be00740f5829104fe114428f80d501ce14ea13fc6bd0f761c1c1538d1304760b1a006c2a7010a066c02b80b70d821eac376874307ba09fc676902d1a2a08ec112800d07cd09fe0428057016e1b043d58743074209fc1ef83f719e509fe1d08057016e1b043d587430e15026e047808500ae02dc0c580010c860aa4138874904b2097412f801d03be09fc04d86410c7e192c228851f01aa03bc29d409b8d7a1eec3598085199a30dc01a809a84ff021402b80b70d7a1eec359827f006a32ec02b855f047208a213fc6bd0f761acc042827f185931d615380850336015c05b86c10f561d0c6818cdd194e340424c8c74994f015c80b4c39831630e46b34c9d87ee35a264dc6c10f561bb435e87bb0d56342c047906519ee0d1c0e3800100ae190c66d82a90472078435c825d044604e400e802705f204dc63b4c398c7e115461c8c91857203ca61cc4550336174414c8c39191e12646348cdd1a0e33e463081450476282e17c8a0a991f354462dc43f1aad0a6614c82a319c130e62e884550336021402b863f016e1b043d587430dda30e46478d0118b60ad480d4c8f88aa066c042849918d2337463ac69918c131a631f82b50ae2172a62dc0570c8633ac6808d13011e0ad412e823b03be089261cc63f08aa015c6ab83a107ce0f7c2ae83f70b960ad4683469981f60be434c418b83163592617ccf51ad617fc2fb86431aa62e1e2bd89ff8abe2daa3a4c2a921711d16000863f0c863fba399c24d001205d2385c55f07cd1b8e7f98d2c8dbb00d403846bb9fb232b20c5c6bb03151b1e074843a8d7719047af8b148a03015c67b8d551a3e352c11d803707ea01c220acd5d0bfe17dc31f86430af640b45b642f787ea3512149cc39051a063e13182f6831713246ab417385760dca018c2bb1a75001e321808f056a09740158641089e1092000c0010356069c8464001a1b6000400380d1019e19043a2803119123d7c39b8c2e80631d1400380012162400c0c780d1019e015c0b98031034e06a40d586e318b602dc35f87bd0db605dc20a8cbe806305cc3a28007000242c4801818f01a2033c02b86410c7e190c01881b7036a1b8c0c586dd1ebe0a4c20a86db0f7a1afc05b8c4f20f20c645b48b650d7616e4659441582ee05e407d831918cd0a4e06780d100021d140db86e3000e42c4801818f00ae1ccc14980b68317033c068800100621cdc36e4031800242c420a8031019e03443a286e31ace0a840c58ff319f51056018800103161d1462d8173000e42c4801818f00ae02dc2808ff30366359c00380012162400c0c78057016e1afc3de874902e61904363870b1ebe27fc00580fb082a31b24ffcca3000e00048589003031e015c05b86c10f561b4c662470b8e8a349a363c001216233ea280c6bf0f7a1d2436d9003031e19040bc81770016140418c8d351a823d7c20a8d368a031b0c3cc876919fa326c6848d0b0cc614042938d06845b1b1c05b41738e8a001c00090b12006063c06880cf0192030c02b864102e6069c0d481ab11261b8c43e8c5b063202dc35f87bd0db608b47af870b0b2331d42648c6c86ab35ac26489fe845b19046a984c91a9a08b421241738e8a00040c780d1019e19041aa81b7036a1b8c0b98b870dba3d7c39b90790632313c35d8590989f31dc2218c6c8d77015c35d46dd836a06dc3a28007000242c4801818f00ae329c6358c4f01f6050436e4b87a162340439b87328dc71b8c14f82a11a6a1cdc6a046e3a16233f46808737170d05ce1aa81b5036e1d1400380012162400c0c780d1019e015c32080b70d7e1ef436d86f9189e3d7c39b829302e605d400480fb049a401463b417386aa0a4c36087ab0da606dc279818f02e60c647ac8ca485271b043d586d30d7a1eec37181b7000242c467e82931935313e6358d011a6a03ec85645918b2232ca399d0530886342a1aac745000e00048589003031e015c31f864310fa316c1aa81b90e66359c15080b70d7a1eec3718c4f18ea31a46584c4f800242c43a2887d000e0d543998d670542316c801818f0c8213246478f5f1952313c6364c8f8e8a001c00090b12006063c6538c6b189f05047e947338316000400381b91fe61d1406880cf0e6e349a1aac0010e8a316c858887d000e400c0c780570c8206cc4498319053e02dc35f87bd0db61be4018817500120924126825f06aa354c6b58f5f1f650d5600380012162400c0c78057016e1b0c3cc87330e8a062c05e80cf099227fc3318c4f06a9316e06880cf0c8229947d58d531f8e1bba532c7371aa127fe3208fa89127190469a8d3f1ebe132469b487da0a613246844745800e00048589003031e015c01889ff0e8a324c63f8c9d054202da3a2cc5b0062000485886410c863244449874516ca21f40db8cfd1a8235242c98d3690fb3ca453247459922224c7948c5b031e015c3a281b7191e1aec633474599223ca44ff8031000e00048589003031e015c6b3887d016e0a843a28cbf81f6318243ec87d19233ca465f48939e52316c4ff8031000e00048589003031e015c7db8893016e324453248939e52316c0c58007000242c4801818f0d7e1ef436d817701f6) (ReplayFast.packedGroup 6 0x34c2288455089a026c1268cf11aae15ec2af8bdf16c62f842c9834b18ea2e0416a82588737066c04280570ba2071c05b86c30f321da41cd8d6503360014281439b8336021402b80b70d7e1ef436d800519360c640bc436d811e0aa406a418b812210820b9c6410c7e190c6a98d550cc62da445583191a020aa4321808f04b203ce16b80d480d30f741ef83e507360e845ad902d1ab9002e61a874919f90016005800501be038469d86bb1a31001631f8069000a30e41f182b701e64022002c005031613cc1f3817306da02143208cf11a32354434c823b1ebe06646ab84430d250db60b9818b000201a41b6417387ce16cc002800b0c8234d40b98f5f20f10f9e6b3803107c7002c69d4173838e05ca1b6c6410c7e147c3258fd90a7505ce002818b0016021402b8d350932319c69e80fb033205147e84031800218fc3218172800b01a461c80050e624022002cc39201230e4320806907ce001421f803107ea0db4048842507523512018c0691872002c01883e70002015c31f86430b96157469d8cf11a3228341b7823b07c60dd438743e799e20a5c68c4005987218fc00080690016015c321800507ee34f415d836f0b960dd42ae8a0d19e234641f3823b0e1f1d1c16587350e1d28361cd83a116b6355a002cc3900d2021402b8a0d016e1af436087bb0f561aac3a183df073600141d08b5b00e2345411d8cec941b002c0b88d19006218fc32185cb0afe283411d8cf0987319040c5863f000201a428f800b170e30b261bc63f0c8606441b98ca4985b192c29d4b879fb234ea17bc44707ba015c17b839b07422d6c816836d07c92d6e32087378122109217bc44700ae0f7c1f383f70abe33ca034c18b08aa192c32685d7000218fc0698643001634ec1b783811a59002e0c580010016035c07080d91a3202bc18c8c3d011601a4126873720760bda478c2f90f1b164c58342f789e6190c6ab869919e20be42e88b070b26359a126c4511aa101a600580d9187a022c0708d19015e0c6406b800100ce19042ff85f70c860f7403487370ba209346b3857b084233c4218855f05ee100c5ad473780c60aac06a406983161134034424d8ba200366ab8d670b260032057cc3d0e923412034c00b01b20384057818b00ae026c6ab8d19187a0e843a48d050632164c09787bd0e820f7c3218069142504be36d86f9049900361ee85ff0bee190c5c38cf08017002c81d812f031618fc005844d001a111c6b38c910d230244320844d084a0ea41cd8029003e1744042800100ae33c468c8d4503ce08ec01b83f500e21aac3dd8691001e03dc07d8c5718e204dc0aa8d2c8e67024432084250752007c210864d05561b1c06a412f80160244320818b089a10941d4839b001a0a7c042819b00ae02dc36087ab0e8640ec02b82f707bd002e00683190336062c04280570016316c0978d4d093231b46ac80fb028a31122b0c2b90e6d04be0c5800d0016316c21e8319088610342b08d67057204ba2b0c6430c8218fc000843d0a3e1ccc2e8856119ee0be45834733868e13cc327864b0c863ce45aa839703a223c434c81451ac11b761bb8b54825f18fc2e585711aa1002e006829f0336062c0428057016e1afc36087bd0f561b6c37c86d3001604bc1268d4d093231b407d812d028a3562097c00b001a0a7c042819b00ae02dc36087ab0da6062c097870b0dba1cc631f8c908e17015c2b080fb025a05146b446dd8316003414f80850336015c05b86c10f561b4c279827f0d67140434cd02918e115866aa849918ed14060cd80850d3104be22884551aa9002e006829f010a066c02b80b70d821eac3a186bf0f7a1be436d8319025e09341b6800b07bd0db61fb8d5880171b6c042800a849b0c6414f819b010a164c399400b801605d2097c18b0c7e09340978d5d08aa3242097c00d053e02140cd8057016e1b043d587430d7e1ef437c86db111604bc15c836c849b1404006829f010a066c02b80b70d821eac37686bf0f7a1be418c818b09e618d431f86430d6633b468a81e70476093412490190b4a15042cb85610f1a1f0c3e88665142d1ace006829f010a066c02b80b70d821eac3a186bf0f7a1be436d888b192e0f7a097c00d053e02140cd8057016e1b043d587430d7e1ef437c86db0316222c09745018a0217446ae4501801a0a7c042819b00ae02dc36087ab0e861afc3de86f90db6062c445812f055e0db664e83de825f015c31f809b07be0f9c1fb855d0b9635a204dc4551acd00360cd818b010a003404d8d05000e241c81d409b8c821134048842507520e6c00f802b1ebe0d1c02b86431a0a4194003825d038e0aa405b86bd0d821eec3d586ab0e86140404d86b319d5026e02b83df07ce0fd42af8ce8801b30e400684431aad003661c82a70336062c0428057016e1b043d587430da600348588d030136340424c8c6101f604b40a28d06813742c41d0805707be0fdc683400d98720a9c0cd818b18ea026c006818b03360a9c0428057016e1b043d586d3025e09fe02b8ceb0932317c07d812d028a33ca097c08f054e015c05b86c10f561b4c35e87bb0e0e0d1c321827f01961acc24c812f04760db4398825a86db1b043d586ed0d7a1eec35580570056077c0f582250446157417c836d18ba0fc436e412f80ae431468d8c63028a04ba359c08f0d821eac37686bd0f76)) (q (ReplayFast.packedGroup 6 0x2e32684371a0a0c6412686410c862c1c580840b15f900260428005203a174437580091a6e339c6b38d351f9a0e842af803118ce03ec034859319fa002c1388cc9007609fa034c5f719ce17446b38d350abe17fc2bd89cc8063339c2e88d671a6a157c2fb85ff0af619040948357099226f2004cd570ba217dc2ff857b006201a43a48d67001233c417c842506323182004c64300120c643c640698bee17fc2bd8d6719e2193421b822b025a027a018c0050ba2033c061864f0c96190c0d381b500d211140bd825d00620e5410d84c91ac905ee0bd8d08800b001469d427f801e1a543de87412029001600282fa825f03b400e801701370ffc03d4005800a023c32182a904ba007404d801701da03541f4807a806303b4018409b8ba2001404d8d570c9a1d2421b85f70bfe15ec6b3812f049b33c4115c2f918e104be04f812d19e1027e320809f166d04b62af8d50813f2d0c2058b268137190c002808f0552097417d80ed006234b2034c5f70bfe15ec00086410c7e30146128c171e660f8c6114031803a005c826400da046027a002c5ff0bee190c00285d1184e066c0cc827f1a6e339c67e8d6718ce12642c9857b1a6a00c42af817116d5001680180010c8218fc325800d0ba2309c682809b000a304c69b8d670b26348c034824d171e0f743208893137d01a6076838d02c20752002c0050c7e190c18c806919da31b46ae805b03ce03ec17c8b0b160e16d404ac6f1045501a618c80050c82190c21080ed012a09340968b6500d2164c17c8cf6825b0c6421080ed012a190431f86430492147c2078cf718be33cc2c9812f00b203ec79c87bd19c62d54368838d025a050c64c440f8632192c32182f900d2319479c8b55071a14ea126c45104990bde12482f704360f941c68d30849313242c882f919e9025618c86410c8621e443d8b01160e10340348593081e03ec67b81e70a0204c436a87990d361bf40078249005e025412f80a91881026e006809a884b190c17c8c6b18ee01a44ff44218002190c6028bf911e2309220ac6410c7e342443e83e78cc62cf2004cd0b0c8217fc2fb86350c7e190c680857b00122c1459b8b4516860e6e18b84cb098a19842c785890d51055e00086410c8630145fc8c131e661092006cd050ba2309c006815709320f74320839b1a6e224c6b38593137d0e6e613839b1aae0c641ee81290c82190c2c98b6509921a621cdc31909320f74320864306aa25d20abc3e7082a055c030839a882b17dc2ff857b082a108469b44158c8218fc3258319088e357420a8663171e356a223c6410c7e192c5c78445863218fc3218d670b262dc43318c2e801b355c2fb85d10bfe341412684990af613cc006842199ce34d46b3855f0b262732006c1290632003434c424d88ae0f746ab8d65099209321f3c0010c8217fc2fb8643180a304c60c8c250632164c5b28f33093215ec4ff8c16873704dc00a906885f7000460e417b9a1617fc2fb8d010af6002417d4005800a0a7c14e8ce6800b001467e40d9899234ba059c7990d9902be22a873080d301a463b409b8bee18042514003a016000c67c40698b263182004cd0b0abe3372002c2a319b9000600280011f6a3232002c00901c23464002800901be026a018cce71ace19042ff85f70af634d42af8bde800b0004002800901c2036401886410bfe17dc31f86431a3234ec6b380af06320f945b28b691aca164c2da8d5716c63d7c226839b0af500c600480d901c2035c00280010c82190c68c8d3b187a02bc15783190116223c06a845508a62c52004c50300d200240bd8031087a02cc00280850c82190c68c873119e208ec7ad8a11048e28ea0bdc17b0a05089e1bb8b4e82f705ec004843d000a19043218d3b0e620c6467882271aa23d7c6ab844108421a62113c009087a1cc421f84451aae1a446b2421b844e086a0bdc503001234140bcc43d000e31a4647400980d2002480440318e8a3412004c0310a060f9c0428057088e01a40bc90b1000602dc35f87bd0df21b6c3498d3b000a02143208643063222440bd800901ee092412f826304c2315c61e8cd50e62014406080a88d2742c4682417982f2140e034900887cf066c69d417987ce111c00286410c8633c40bc8d3a87cf111c3218cf11a0a34ec151808f056a09640cd825f07cd111e0348d18884b0c64210c2f9160105e611d817887cf021402b80050476089c7d843e38cc6157c5f0417986322842034c00100d20aac0bc843d07c629946b3844307350f8e21e843f07371ccc6ab417980d20aac000817903362e1c61b424d849a0e6c68283e31a760bdc1f2c6410c7e190c18c866316d10f8e6b3839b88a635420bcc6e300d242c40028057010a34ec0bc8d0485ef19043218d531a1235ac7af83190d9e356a0bcc319053e02dc35f87bd0db605e213fc19b033a34fa034c0010c7e190c0348173855a0dca04dc0010c7e0ab4321836f07023f6465140699a76001400086410c7e01a404d85d1120e35447af8499189e359c82282f9167a16e459c409b887a19042e88fab1ad6111c22186ef02e501a60cd808500ae0e6c04d85d1038e02dc36087ab0e861b4c03482f704fe0e6c04d819b010a015c2e881c7016e1b043d587430da601a417b84f30d650f7e0a681c480d3015c3858c9d00d1026e00286410bfe17dc31f8643018e) (ReplayFast.packedGroup 6 0x31ec00a802f0086012413081791852321c62c80dd0856067c0064031a162400c6428c79032a055c644805d18fe0a7c64080e3016e1b043d5874306ee0ae4031803103d23fd411740319902055c644805d057242c463f900318f609842b98fec800700c46918031000a000c01d8d110002304c07590b119fa34dc031864f0c9a0584097807719920a24021804904c230d40568d32807700040348c12806302bc00180050062025410d8227007634c2113c2b900c615cc119421b81d6192c0b081d903aa071e0d58532812b000c01880eb000a0254031864f0c960e4c0b0807f00ee005c031830f0b0208c20bcc063034e04da018c0af063202540019009000a00c400b90b102f2039c045864f0c9a00c40f48289015100c615c8063006105e60008c0b1832193c320864d0c860a345f8826314d629a421b824c815f000c00290b1012a018c67d8001180e03ac6818cf90c9e19340b0812f00ee0a240218049186240cc67f80ad887210ac497403b807634a204ac00500060bec034c063043603bc155806305ee08ca018c573045d000e69d864b0c9e08ac1cb80052162018c000863f0c86000c60c8d151952340c13f83770632010c0728b5916aa0a4c0578d5d0b6a0bdc5a94003845640240028157057208ac325864f072e00c40cd90b10006400c031864d0e62031c060845500d234140bc8043012a1afc36087bd0f561b6c37c87431116071c03d822f080207a421980ac838f055c0bc80630aba071c1f8807a838f071c1f08d50806342c40008c0b044e02bc018422b800a0bec07682ab00c608cc17b821b802e32ba0efc3eb0945071e21f8d5082f702dc36187990ed213fa0bcc05d1aa1055e2298560800b0014646412d811e3c9a002c0051a75027e15a85ca8077190c18c812c8017023c327864d0c863f7c12c40058c960014005905a806300043218c25180e2ff42c983190db9002e00280010c9e1934321800b011e0ad412c825d002e00740f58291006200ec04f8c19038e34a201dc64d0c9e0014005808f056a190c12c825d03d60a4401880e703be007414c863f01a2172c2ae803b06aa069c0008c0520a22fe402d822501f60be4161409f8c9a193c002800b011e0ad4321825904ba07ac148803101ce007400b8299033602140bc80d508aa114c80e815702f6071c06c809e82f7190c15a808f04ba07ac12c825f0002301480090511f5d055e0008c0b04563472018c00b0c860ad4047825d03d6096412f80050532066c042803119da34546678ca900b608dc1bb80e302f23ec2018c0050016023c15a864304ba07ac0ef801d002e18fc01880bd01a2172c01d82f7000230145fe903920a2016c1bb8cb68077007400b800105ee302a018c64d0c9e023c15a864304b209740f5829103be007400b825f0532066c042800102f200ec22a80d501ca00c4605403b8532066c0428d190062039406a8453203a33c4042819b0532025436087ab0dda192c32783970076086c264824919b208dc111403b810a066c14c80950d7a1eec383803b0992063c04f403b996233640718237188500c60008c0517fa40e4828805b06ee3ec2005c19b000a18fc01d80cf01a2172c2ae800b19da340c0ab81a7006231b20abc001183218fc06880cf0b9602f4064864f0c960e5c654835504fd002e31f803b01a2033c2e580bd0192002c0d381ab02f60d5c1aa815686af02f4064800106aa301a0bdc00506ae05ec0ab43578c9e193414680010c82301c67c8cdd1a12318426482f9013e29840979032801718fc01d80d1019e172c05e80c9000a193c325839706ae06d40058d0506320d540008643180a302c5fe8bf906ee0be457d400b8076032405e80d10c7e033c2e58357036a002a1abc64b0c9e00141cb822700d20d5602182f78afe01ea01dc03b1aad0a4e3208643169e18fc5ac864b1ab613dc29b8b5084ff340c68a864f0c9a190c14940ad851202b2138c6c3016d063e0ad905480d3193c3268643051a341418c806904e21324658818f187d09c63208643169e29a41bb8263185501a6320864300d23472113c0010c82190c6038c0b17fa3ccc18c82268077001417d803b04e2010c79f8d2c84e31904327864d0c860a3421b8d050632346461e826314d629a4126c40b14cd08ae264809f038f058482a417b8c9e19043268643051a341418c817b1a32359413184c914d105ee327864d051a19043218c33187e13245349033013e04be0238f3e813f193c32583930435025668c8cad1aca038c863403b8c96190431f803b0c82190c68283191aca01a62648974807711545c74005800a3232004c1a70941001669d8d570ba2071c0048005019e030c3218069012a06ac04f82710e9209740978085000219046028bf9184a2ff46008bf100b60be4221803b01b6259c812840b12c1027e03485d1013d04b62c98fdc813f190c0968319013e190c67b8c7705f2255a096c6410c6a18fc3218d0b19ba318417c896112ae259c1cd896a812b01a42e8800907ba001406780c30c8606e404a825d025e0004320863f180a2fe46128f3318460be41f34095825a0c6417b8094825b342c66e8c6105f2105204fc59312f502563208643160e2c042c9835480d300140da85d10012033c061864305f601a4097825c80d334146b284c907ca359a018c2f901f60a8c02d81e70129)))) (q (q (q (ReplayFast.packedGroup 6 0x2c9e39c837a962b01647e84b0b8a160daa583c2d3068616c4582c0a505192bf614a81e304c2092a455c44b11552a961a3824505ed29ae7b9873a94d3074429d4a67843a3b62532c53d0aa928462808774941b1a2432e412782020612090c127002a04824ffc4650e49241e159837091e311941ab48ab875e0e6a1edc67b0f1d0f4e1e9801907b5224e342865c91230b7c33982ee911f18cc26f488d88ca0f9a3c6c5a10f1917963ab87770aa61794241488b88ca0cf243ec34b063d21ee345853a90f30b7c1a683008f9f132c2f5859c8f97118c1f347c9868e0cda3e3c3b906ad1f1616e82f089a313dc26847c38c2218aa3e0c7af0c551ef6346865c8f7711941d047b388d60f92079c2cf01e51eae1a0865c8f0313a43c047a98b9203523d3d08706f51e96192865c8f4318941f7479f868e0dea3cec7bf05c24104190479b8a2a0fba3ccc2d50bad1e4617083208f1b022404387848f171ec43c74787984218aa3c2c53f0b391e0622d84d2884b1894212477b8116039c06a4779809e02aa3b9c18b207e1cda3b8c05104211dae3b58ef507f23bb23b5c3f507ee3bc23b4c04301551d9e289875b88d60e823a9c1ad020e061226bc4d702191d4607680491e691d3e0aa81368257067c17c812a8e93407c36b4747806a015a3a2c54b0c110ec606781d487230ecc1d8860887170e441c5865c8e87118c1ab47418b8e103a35cc1e10d723f0c111473f87f60e6a39ec0e91f591cd603081b301a91cce1c3865c8e631894340850b07dd1cbe02886be8e4f06d409b47218baa197238dc1b706d11c2e0db870a89c7071427184888e1f118c39246e5838a027435a86e48e170aec7a146798cf21ada383c6c9022d1c16170831a8e070bbc389873906f11bf60f78210850b411c7a8848885070a14141865c8df34264823435386a63f5a37bc47f022d1bc682390c102ed1b8e3718368816702cc24446ef82720752376c48b0e211bae0238fe48dd30dac1b486250dc70aec20746df84be02a236ec625081d1b6e07f81368517066407d9046850f0a2c32d82868db319c415d83708dab3d242ac46d386ea0c2a367c70d208d1b36270867706f50eae1d683ab0c111b2e33e8f3c8d871a04312850b081d1b0638e87108d7f03fc35ec155023d04c607d81308453016c11446698c6e19a235dc61520d915d60328574893f127c25046b3875e3d3a357c63720551a9631b8f208d3b0234446435580be0d5204dc065013516de0c985b68d3718f483746998c6e3c7a34bc6371f2101c63218f6280af015c038406d80ae01b2037c05700dd01ce02b80728b3b18e42ce45998c7216622cbc6390b2d134631d84d0899b18ec2664175810a05d2111c05b0445028604180a08497021c1254177810a05da209c0890825089602d822482630164098412b80b204aa208c08908210276041809c8ccb18dc332431b8c7a0c6a269c63b09a5133e31d84ce864318f4190431f8c7a0c7a18ec63d0639199e31b86668cd718dc33546958f661e92349c7b30f091a463d987208cf71ecc3bc44dd8f86137222bc7ab08ad19e63d586ca86a71eec1a946778e7e1cf233ac73f0e5d19ce39f871a8cc71cfc38246618e7e1bda325c73f0db119263b987708c6b1dcc3b346338ee61d6a300c7730ea117ae3cf87908b231e7c3c3458f8f3e1d3a2b0c79f0ef5122e3e7848a8a071f3c3c545018f9e1e0227fc7350f3913963b5879a88c31e6423044e38f321ba2270c7cb0c91137e3e4864889bb1f0432444cb8f8e1922262c7c50c91123e3d485ea891b1e9c2f5448b8f4217aa230c75308c1003e34e800e89131a6c00744578d2e003a10dc0df00ae086a0c7c191031d111e07280431fc9111631086a4887f023c7b6442b811e3daa20ec0910839107e048841e88470244211423180c608c2117c063045d08ce031823284bb023c12e4255811e095212bc08f04ad096e047825a884b18fc33d44218c7e19e220ac63f0ce90cde3218336881f18fc33943ef8c7e19da1f3c60d09150f9632084de87c7190427043e18c82138a1d0c64109b90e6e03283ee826f018409b407980be01e203fc05f00fd02ae04580aa8153022c05443778c1a123a1abc60d09110cf6306848c80f7017c03d43398c1618ca19ac64306790bee321833885ef190c19a410d811a04320c3c08d030d06160468184858719042724069880a01a214fc15521690a660238f36846b018c11a42938002306213fc001182d09660008c0a849b0004602424980023002115c00117e9089e03081a702b204da10dcaa500d9054e0d3806102a63f220c7c08501ee05d20c6c6af0f561c2416541798e2e1e7c381415781c240c206ec68b0a6503661a18288816f16c414440af808601840c740ad846e0b1a04ac51f08d6138a03bd0970dbd01a60019063000618fc321836b1f3e01a43938003055a3fcc32089bf000618fc3218373036e0362034c0031fe6320c00180691fe618fc321836b0c8233ec16a8975048e24ca034c003055a18fc3218373036e3fcc06c403b808e3d82006c18d0bee18040064003800600ec0d885f7031a422a01dcfb5000500c60008c0e805f081c792400d9f6a06c425040058b060c2a001c0052162000c6458c2702ae322402e843f074208ac0188c81190a320c0008bfb01d642c463f829f2006018c0b0812f00ee) (ReplayFast.packedGroup 6 0x38c2659cd93027e3602426c62119451fbe3108cb300c6018402f801b00220c1c42687ef1b96399c65d813d1c82328c0914cbb8fc61f840318011003a08441038ea28fdf006c0088ca30246229c3f787ed0952160c3f448a780c6018402f88a71b22052c70b48a780c6017c0a2813f1afd21363108cb3060e21344538ca380ca01845acc4630945229e5ac8581114e1fbc3f684a90fd1229e45384b1095a2262453c8a7096e22525accca316b232dc2568cb9915208744414cb7910a08744564b5990ba12b442b484d80be37c46598cb7060e0194030801b0022188425184630246387c426857d1945213603081471cbe0e345ac823b109a044c42b4cb7860e032405d806500c2006c008857d194604f40a086210946118c09181d71c55328e3f08ca30fc932ce5a980cd019201940308c130cfa147c3108cb188d6128a657cde702863652656c13b1b2932a66548141028e386a654ce27027a3972653c34d0d2e0de4652c6770fb1328e10e87f0993b0d7c62dc33f072d309662d87dc90c7309410388629937315c83f4c99847608e47574c9790a6324643f821d1135323e11d87e0991b00443a6c01d042108a614b8228833706640cd8f8c8e83180c30381fa88a70d0419b40798086039403c441d88a60e6a209c67f0e810d661d4841c854f104c2df84e50e99068e0d182a706b104c60cc81308d8b01640d086c4990f0e0c1c482f6990b039c0544c8388da0edc3044c8188321d9a378c19901f604ec3784c7b81ca01ea63cc7a70c6131de0e9853898e3113c1db841e98d7142c340853298d3132c2f5859698cf17ac3b24c638a061c42630c06100be07440b24c5b9006044c4104c258412080c4264c238f5e1ddc2a9484b8c860cfc32e48458b8a188c20748258b4e2092022c04500f920fe1df88338a7e154a415c5dd0bbe316a412c3bd0aa5207e0d48b38902b14f42d38553085a18043be480f89ce13dc2664801869a0dea133c10f05e507e640a81f904ce2112135c2030ab5099e0118c0083f3203c40081f9107220ac13586150c7a1ff440f84eb18e507e640082671066209434681f90b371ff440f41f984d60b9431e84f10f7e140c41f824703f20d1c1a8884b18d620ac22d8f2d0b3613cc2d98420891f123c427c6330905101e319848e84cf200413388390c7a20ac273826b09c219cc403820920f509ae2d2883e84cf008c40786150c7a022c047882509da12ac403862b0f5e1c4c26e907b04d6099c70240238046101a3fec5ad18e11f6e17884098ce61ee43154407843220021bfc5550633158438b42198686022c04782d51849077e16f82f08047008c40a40998c4e077a04bc2091e49008e40d802307060e3418c40819e8e41ea011c81b04be319c0098023041a31841bf8c2318c603140118ff90122022c040808f0d1a31a42d6883f109e3a947558dfd1d323a0c7308297101e1f6c3fe881f080e102404b8099032603ec10c8fda98c3318c06280231ff2023c1c0884f18c2203a63ac7af0e2641ea611cc63011e023473f437f86fe0e1c18cc25f0026008c10680c51ff2022c047880f0ffa201c1008c2318c20c646ff82631d61213e1048203109d31c6048808b086d31b629f855498d70244046850707c531a632e80130046084404788070ffa20fc10082471971319e06280c30122319631f83730005318e123883e98c33a9c73082f91d31317e2568c5d88b6121241cc091011a20e23efc7df100e044c4124c5b890a31661788c578ce61d72611c08b011e02346fd8e7b04c639f241cc46507c1206e40d8c230042030c09b88391802211241cc3071089206e40d8c23102a00840618129018a008c1b4880f05ca21143fe82eb100e20e4180871f0e26421241cc6210c16024400186190c36212c41c867d1efa0fbc249856b8ad61822627c6851825206e61188150042030c40d8136988b0d0c621c08b0026023c0118211051d30962d7828c9037203c422834906a2206c61283071825310626585610aa530fe2f58598987b0a3c0098023042130e61808c35986218b2161c46b0a2a0b0a0fcc63d03f1308e6148c23105530ce30a8c329847308c3e58815186a203c094861505ca18f4412881b08b613a41a483010e3e1ca43d184dd1e26163441f4c358186008440a8137025230d434781d10a6e30bc279880f0c2a0b9442583511f2630de7bb87d2986b308c40a880f0f961854172863d1066209440384e708b612ac78c87af0e261e8c26e854d20f530ce180862b18631a9c3dc4c2f8a1614da615c2e11f0130a6048808d184f11ac1f04c2590361a0c4254c23900e043c40a82e1101e307630a8c19a06a0bc260bc61505ca0d247c64c138c420ce2607c6950fa5302e1a182d50731223e4478482980f18ac3d78c058eee13742f08554980318843448338944b289c1de8a2497fb18dc2d285b51f4507e62d282470f7e410418d41f783ee07e4304473f874e1cfa5fdc0ef071a0b6a5fcc1af066206125fac6170ccd2fc607781a901a92f8607781ab01a92e3e15482568dd703ac37547cd8f9a1eb25c3cf230c592d4e0308b5296d714fc2ac4b63967203540468f5696b304f40a58e6c96ab0c2419c4b5380ca1292182c453081d0bf617e85df06092d3e02881229687066407d8174967b0ab41b446f7855a0b6a01fc03f0ded2ce604782b301a9)) (q (ReplayFast.packedGroup 6 0x7da153c443054d1aee31e86ba902b0ef440a43df81be0f7a62fc0ef19f1288e2d08a22985f13a462f483f8b4220fa5f8c2ad17e11a063408c2e89a3139c26841f383e608c235ac1b10d69302e3468c0a96d716845b546d9869a1a5a2ffc1b70db10d560728354813703b404d4071867e01c2003c0850c8202246458f5f1912021c63f90b118fa001c64985ff0bee3422632c6430196032400f8641019a1cdc6324c7b8d0e304a422c67f1089010e0218c7a9a470c1c60044d78362135a68fc67d1ef934761d4833c9a370f943038f569a33021404387909a2b194c2994d13817e030412b802b083d344622a82b501a9342e6858db904763ad2685c2370472377a684c55f0af620da683c5fd05ed341608782f49a071ec43164d018a0a14ca67fc2030b522992155c2ab046533f60138015042133ee07f801500521dc267cc38d03b533d62d687cb07a507a60f4823099e7189423585150939337628a87b280a3014409242a389d20a8a511c3c316d50a8e27889a284470f0c1df8a2283c3078415182228ed303943b44cbf88ca0f92647c1b1024d318630483ab0a9315240164c238d1a175a1b9c37306e20cfc7ab441d8ae21072215c1f108552fee0fb825c9417189424e47ef8fde08ec67a48b19162080c103892491632424104890a915b006408f486181fe1d3a3f0c04f01511f762d385528e43184c29e8c230c591be616f86a88dbf169c792409d8a7a18b43d787770f4619142a9400180c2027400086df07ee39d236fc06100be366235cc4e908b6120a114c1e104511ad626c818684ff019403085f304fb17b4253422583261b7a10dc1c5032603d437c4001843603d4430809d021e0fc4031806100be1ad41fb83f5027a22c43ee8ee30fc2059463080011dee03840ab823b052e1aac7ff8fe7191a3b3c35c81e1044a09fc65f8f0c8003000406580630ba61c845fd827d19e21fe23f0c3f10fba027435a83f707ea018c458821b027a000443080cb0d1614ec4568ef70ba61c843f08bfb04fa33c2456c0631dc604f464747dd84361ad404e83f507ee043c1f88f0719ba018403284a5019a03243ee47078e0e1b423eec88d115a147a3b8c7cb07ad1ad61f8809d0d6a0fcc02f8deb0436043c3e58cdc8dbf038c58a46b580be37c2358c1930d5b03d4823427f8342411a04eccf300ca1dc43ee8cf300ca09fc7798cf9043633cc0708cfb027a0274505823b052e055c358869f0dbd027667d813d01c200cc1f880651416055c35686b51c1e007c008809d084e0f5267dc06500c239ca67cccf300ca33e213fc0650ba6353c13f4cf99e160fe4782427f80ca017c13f80cb0e422fec13e8a0b1d9608e43fc47dd8fba33e236fc0bb00221b7a67cc0651d2933de1a58ce699eb08e475946cf81ea1b3a3eeccf30436051c087806100be1f72679c05f00ca37ba08bc03901b6045a399c7b50c610e3e1c7873299db078411145f98bf2129a674c5fd094d086e10d8ce389e62d4a66dcf8905e121860328cdb0ee33bf41fb8f00843733a43b883f710c2086c3458ce31e0133362d4820905ea156e18c855a916322c46a3477190c2086c674868b00ca018400e8a0b19da3bf47398771028a14ec765815d199933b60328ce31dfd33a610d886119b61a2c6714ce78f9a3432671c53b02ba32da66dc05f1bc908a611b822898bb40d40ef48b1803e004430683d685272d6c034c069052522be2748c5c8813102483f421b90c2086c66d48858bbe0bc210dc21b0dda22bc45688731162343444287af0e26077a505c06500c63b82430c86100ca394a3eec1650fb92186671805f1b0d1ef6315848b0f59086e290821a8c0714fc2d085548b6f180c2fc84a28437086c376805f19d237c2298c3430f79086e673801d19da0fdc43086310f6e1ee432486770a621dc40318cf101be018c0308e751dc63c347678141032600d40f0806d04361aac1ba8fe70b6e0de41518a0a8b6f018c77180611cea0a5c2db8cbf0449218667683f719ce1bb4031801d0ee22184678cecf04723b8a676c6ed19d201947854ceb8c4e328a674c4b51081212e346884a99cf01947298ce387ee3952670c1931ced337600f801107ad336e00d801102491b7e36f82c699b3050470f4cd5865e0baa667c6110cc9333611c87e099730d2c7c9485d819a007c42e4cb78036004408f4c9183323f4a456c6251945225e3d788958e260bba33cc20720f5045e04e8679022d21762d6841e84d716a413548579972215a381c2df0e0521462be889a8fdf3a7c11e8ed48ddb0194031805f16a618843f7885d10a21bb46e48ee107ee160c65188949107019403084a28ddb1884032806109461884658885d10a215f444188850dda22b2441c621196221742c1857d10a212a443f889b0ddb145422c8011003a08442c1847500c6007c00883d70dda12a44398207077e3a72376c61b10d6225c16f82070a7a18ec37682ee90bb188442e88831153160c42948838952328c42b485190a2220c2be8cb70952328c45448838aba087465b84a91946220a428c57d0b0632423f7cb530fde2142664c2370472378a42fc31905dd21460318ee300220074108857d00be214476782391be121464288cbf10bd33161a782c6997f032403280611cea3c2c17c855f1e061b647874cb1819a032403280611962147a65dc23b0296) (ReplayFast.packedGroup 6 0x379622d863b0afa160c48f899b13aa25ec4e68207077e0b8429e86171f82155a3cccd930cfe1094159825d00561cdc068879906d1364e22782b51b25377e15a84249b3310146944d9384ba00ac39b479d8f3a1f4a6b5cf850ccd35a60d68107030d359e2558786863f18ac3d787130eae0c7a6b2c8970c61358638a81de849f18dc1274d5d97de2f8c31b8d589a07340c3c7488589ba13143d78f73110a18b26accf2b15ed319e6338af69aaf188424e4d518e220bba6a6c11311a109d61da80290c4204dc25341b9807209d40dc4af788b6203a57ac45b101e18446ab4aeb8c4a104a571c02d05d211bc304481f8c3a104a13ac44f082e034406683410c8617e413a8d4b1ebe207c128837105d2114c08384a48eab2b8c5758af515ee116c255880f0eaa120a40fcd4b030e09442ea8643068219742fa881e8bf3104c33f8d5084eb190c1a088931a96094c7af8091080a175c328867f04ea10ec05385f90059349e2da86a48bf30ba412885f9103f0dc422945f985d2190c122816f021a041c2fc86090c1e09fc6ac89b484eb10c41488055042106e601c81b904ea1cda0dcc25300721cdc00c8211037109f632183671aa906e620280391ebe352c39b801f076a00a400c812504fa190c1a088930522024412880a501aa06e41a086430d1614e432e881f1a9906e61a08291014a06e440f81a719d2114a0dcc2451aba06e41a383670616358413f8d269ac3091413f8ae315d62bd457b84f719cd35760d984531ab717f424e427584ea40fa449c60b11250cce00c821084fb00e439b8029030e06b4199816f076e0ed41a086431ebe0914202827f04f914e6345853884fb09f432886850c1226d43078d59937e274c3c08d579ef618b26aac67f07de35462f6865c84fb09f432e4d4b8682094434682d51a921cdc00f80290752352c6a8843a9aa715bc04f4d5185aa35243218091014a0354298835d1a9b17d42294d4b8662061c0d283969a93113c6114d4787d633ca6a2c01d01960972506c60b141935063c88f8320f534fe0798290807300e43d947cd8f9a18aa69ec5d704e6197269dc25d019600b269cc67305e134de2f587d50ccd03be3d38f18807303bc01c479d8f623432077c68b01dd0b5e05d80a50f3903be20c80ef0d7614e40d28185004e006c12e836d1a1109e616a8c2281df136c20c841b0c8202441a0818304a6197413c8c21005a029429c843b01de0154148424f89ba1ebc6864039849e0b5c01c47cf8c721f3a435c00110d534d63c58f949a6712a4255899c9a63184479242d785ae2fe405086bb0ea61014346812b1a5e0914342827f0616349e0b38d269a5f10141228d2984fe2542693cf991c9520ee67e8290903b000440e42d78876195420c841b01220b5c12981830876106c1228091080a0f34016827f10750b5e1eb801100aa0b5c61040399a4e1aec5fc8038987706fc45d4bf9802e005412e80cf03091aee05f80bd04ba009c0c246b78c3a0fba050c101024900e604884190642093c21d8d2709b6106c320842707ae00e413987a1014104ae0d281da8143175c2bf809e80730244190875302de197430585ed07de34a401c8bf905aa25cc4dc89b7130a257c1a586ba80730c843a9825f1a5e0aa412e802703e2049461d8c550072044c08880a10d6e1c340954d2f852234b60f58210825733bc69c812b18dd34a604883210cba17b41f7832112aa250449f83511a71349e12784db0832106c32080910682060c129865d04f230843cec02d0876015416bc2d7052109e62f68aba849f106420d8431014e02941278091048a10144178c2104f205bc12289c712ee16843ce4d09856a175a13ccd0904f22baa610c25103020352127c24f048a101413f89b497f317b41f785d7056a4182190c2b317f206bc00d80d484ff18e413cc5a11a4d093e13c827502de0914202824f04fe009c0c1810102fe097415a8c2303b62ab461085a106413226644872a864325ec17083210bae1cac33f86850f6227543e189d2863f12142f482f084ff049418f827e98431e74694897a8f3b18f43ce431f8ca2136c0b78641048a0244202868d0cfe1a146108185019206940168aad03ee183c6968d29063d34b62d0831f931a274c4ea897b069618ac7bc831e984309440c080d503b62ab4696883b0c72211c61088409a5b168441d427f89b61904048827f0cb934a631c8d278f7e140c3c24c7f93aa31f631b8c218c221e1a55dc06100ca129a2cecc210c6109fe5fc85ed07de175c15a85cb0ae209fc3a984a684ff094c13f802c849f09d426d816f0c820914202824f004e060c083810102fe097415a859d0bad2ab663f8f090a4e3a4a2cecd090d1a19fc34281db1a4e16746948abb0c221854553424f84ea2fe40928c7d0bae1094645865102de091404884050d1a1a14401802d03ee093c129860f01aa1d4c0d28d27157616762ce87bf2082140c3c28aac95772aec694862b0f5e1ca42d08aad955a21f457b4d298b422bd255dc5a11575349e4758c9302ca0ffc2524d098c7a18e45564c7d84f20ad45fc80911a12194433f85cb100631f2684c65d0bda0fbc2e5857104fe035467cc1ad094d324e25484ab158d322e31b863915ed16763468abd15762afc3e1853f0f161672644c7b10f8531fe23f8e570a4e38a2475c4ab095a23aa63ec02d0c4e))) (q (q (ReplayFast.packedGroup 6 0x122c23b8b6a9e7f168431c859d09da272c49a8611041218ac3d787770e262dac24082f48c97192c4a84c2391621552325c2d701ba2494325875d89da2532325ce730406242a1adc33f109631dc2fa81cb05a20354611835b1e7d05463ae864b02a13d0e2d088849e7f0ad417b414f8eba192c0a74f3d95de16d45744f3986fe180279bc61d081d3cd631c8c69098a16cc7b9840f0c3a2cc477e8a7e9e67186c7924d0989e23422796c5611065364e19f8d929e53184c3164f27949a356c52a4d318a7e34c2790c3b51aad3c7e15e8f0f8b66175a784c3c31e113c36262867b0ab214f42be89cc9e1318dc7a54d27927a349c49b4f01935a346c4d34efd8412180616f82ee885f0f0c2d184df098a09fc300867b085e09945114d3b899617ac68d48998182226226dc0d30182136a68dc5410b6a165a684c3c30a7e18e4610c4c50cf61f72448c89109c12aee10483c31e9529d62d485a714e90aa61548d0891331a1406984db85b639ea16bc6430682226416b867f1aaa09f43d585f30bda0f942078331157634ea16bc8990832136c32183411126191c04882d71a36060477e89b9136e26d44108c209dfb191c27686430682224c04880dd105e271c4e489cb184303cc30882890a7e07f479242d79132106420d8e770682024412982d71dfa20846104eff800221fa77ec4db09da226404883411cee106c12982d7083203744178c2198421eca77acef3134213bc4d84ef389e213b44d24eed809a02aa44cc05109b622644d084ef01ba26c244cc4f109da22644d24eab9d623aac1b84ed9840e287a76ac20714893ad61038a2089b700e40288cf309b5341e15e8288941712ac4b1482b89560c7a26dc3410072282c7558eb109b601441a08aac863f20ac18f4aad955a12741b88d069d6302fc06982cf083e0a3400c80aa9d571a3416a8e7b05120a3420f804d0056084226dc60709b60cea753c611095618e43c34d61869a3582752c4ab1d3f16842ce4e9987861f7479187c29d2b16d46344e838c22359a73fc68b0f5539ee22785d69cef11cc0c183e49ceb081c5324d938c860d7c6aa4c7f8bfa01c2505c03900a2282c63f4d5b87861c82505c46b141533a62d3872098ff091401c8051080a11ac63f827f174a2f542d3824f1aae2f4a63fc46b048a00e4028840504fe31fc24e85ed0c421eac34589d30956271a63fcd5704fe26a42d38c7f13a5226634587ab0be617b424e4051875e112c20f4039807201447af834119d2226269dc091089e0aec582489980720d040288f5f11323d5c3038d5a99f3341c1f74ce981a21cdc1da8aad955a06bc0d98c8b99d23d5a556c2f705f617f467c48998c860d0401c80510506061c01482e90e6e0bdc06985f906e10a0e1a086430d1a0b54144828d1a920a0c39b85f500520cec17b874d835e061a0f6c0011131014601c83411a36060420c8051136a20841a0809101e604ae14481fd1ce5014601c83411a36060469d874d00a2032c095837105ed04ae1a08d1b00ca018426d8ce880a3024401c84190682346c0c0874d01ba322c0c184db0c86224c20d80f3160a2c1c144828d017e07b40fe8051086204ac17b8d930ca207bc3078aad1ce718e429f85a11caf3d242aa4aad938e2ab44b389d30c56225e16f88969b2703cc58282bb0bad322e4a48091007210641a08d1b1a76254464581811b2621cc29f85a101e6132c144856103fa15526c9cb5300720d0404884190c86224c68d8183030234ec3a6895101e62c14144828d017e0144218812b155a25544a98d3d8b4231f2583c0f3005a029c146474d88320d0432180910a620b5458385f30bea0a2414683e505ee029c0c0835b0e9a035269dc6430682106401c809104fa19fc6aa83650f5617cc2f68abb160931a631c853f0b4231a2582c0f3160a03523d5c6430f55054e0a984a48bef18fc69d417f82fe36646c9801f1ebe1834231849d06ae38a42fb843103d634f432a85d505213666129809102fe007c6ef8f171b313476048802d023e3472714c70f01220d5c25283d1075233ec0164d9982fe094c6cc4ddf87a2029c21d4d99803e0244392835707ce0f441d4802d01fe127a3b7c52d0ede18aa694c0911a520d5a69dc6250c1134a61d4802d02020f9a5fcc01500321e460c380d10e6d1aee1a18a0c86431e3c33d883284e7040408f417f88ca0f9471484190d763514139802702fe040412e836d067a0ad421885d70caa20ea139c6410c1a11941f28e2901222fe40b7841b048a101469d81f70c1e09cc34287911b3109ce23283e51c522fe420d84190c1a19040488d3b03ee183c190816f048a101432e82731bbe34a43c8c27f13a625ec7cb87909bbf187c04f85d6864311941f28e290832106c32080910d762fe41908e57004e377c12e4e578c1a024469d862503ed394e33e86b69c53106420d80911c5237fa725c001114138a62328e278e4a2072707c001113d38161a680ee913b000444e4dff8306094c610802d014a0f4421d4b638682094400f841307de1cdc196836707522d8c052843a8f33043c178401f803e1e626fec60b0d0e19723c2c5a10f0934be30c834d0ccd1e660668736837303cc2eb4039807206e43cc8d2e9bf7189c24e4de58c4e15ea3ccc245080a09fc4da8799137e364c1228de513a627544bd8279131a0d2c6868f790e09) (ReplayFast.packedGroup 6 0x2bdc2d48f2a84eb348c13a4af19e42108a562cacf15e220545624b45977a2fb440a8b9e95eb2a441c2868b0a72136c2c74a9185ae05d44ea89bf09d2254401c86371352247c2d383c3040e3d2a543c637111e2a1c5f18bd90b523a0a325ca75111e2f945f78be9177a18ec22d84ab0c95288e57a8d5c911f13a42768bd88c970f0c447448389520efc241417582ea0b5c5f3864b070a1ada325c4050b42192c511853f0b4222c47a8855509da1dd45488b449447288c559464b929a25544a58c670c952f9e0ba8bdd8d0a182c3d54bbf9e7e24ea5a2cf3f12652ace79f893c82eb03740ba4aa58cf61cea54dc53f040e1552545c27f048a11da3ebc6130c2a2d12332c5b50c2e19923dec5a10c723caa3c9c2df0f791d6622d853f0c2218e457b84f70ec61d9431a86950bd61f5c16e8785154a3e4a370c2031e491a8656f8acb09563a62216cf2d0eb2120a0bac42d05ae10140ba86a1151613a431c86e10b421efc3af8af713911b8622d84e90c7218442d0853f0f26131463e86a908fe19ec3704a8b9516191c2768bdb15662a0a545c9c10c7218442d0853f0f26131463e84790cf61a5423f86e185da2daa350cd090d42168431c86e11ab22bb2370caf512991a8668485a10c722b7c7418ae482eb10144aa86a113ae116c5118639062a1684634827f0f2613143df82a102221ec43af84cd0f0211240ce81750dc2139479485c28d43288c31c8bdd17ce2a2c25585a104121a82151c40505462a6c6988bbe887b13a427689ba885b0b5c21e842d05ae344c01c84e91375344e2768038885b10145db8d130b4235242168bb49a93168431c8d59085a2ec2689cbb70b42093a684c4e909da2b7a5dbc4e909e213b45d5443d85ae255421e8039144713a42768bdc887b18e4202818b087a2edc5f38bbf0b4213a4262867b1daa288a5dbc3151a2616846848bb69a27097c2d084ab09da18e413f84c518d23dcc3d882a11f2a170c3ca9027214e078c78a42a38c720a8c75289ca97a712ac2ce4bcf8056095a548c75f15ed1ade5488538870b0cfc34680910d6e212c29c80d301a235242fa83851eea0bdc0c38b2f804e095a548c8990b1f1cdc2c7877290bb2a2457b8a908f2718e47a146b78e6e00643b98c770151163e00c8c8488ef061c1b882fa85af0b5c2cf86530cae16bc2d684770b1e211435b8793126225244d9895f136e082429f8f328f2729f456c8bcf165e2f4c104861b20e9163e23b89b50b1e0b5c23b89b90f2626dc20285af126208242cf8f4e8f2714fc2d78931041216b44d086110dbd1e3e3c7867b14c9163e4a4847785ae16b432b86530b3e163c42286b708ee26a44e98d5b139911de16b85ad0b1e194c32b86b708ee1e4c2d6840510ba34c44d5485d908a16b42cf84050a7e082469889a71e6625723c9c5af127621142d7859f0f260f0c390893688ef194c32b85ad0d6e21142d7859f080a217431c8477128d21767938a568f1716b442e85af0cb6194c048842119f2113c2e48d1301a91ade321861d0d6e207c207841f18e20ed41f2832f0c11163e16b85ad0b5e167c2c789d512a224e44d4820909e23c222c7c4050c72163c23b858f0f160b5c2d684051e023d1c2d68209135a184429f859f1e493c062d6859f134e3c043c7867b19fe24527a3c57d1355163e7a382d70b3e1014216c3c309e218e4265858f08593d1e3c982d69b27081c4f647938b5a16bc497478b8f1618e416b840508ee1e4a698c4f10c7210ba3c9c5ad128d1e2e16b85af124911de278842e85af11dc6c98793108a0b5c3c58a7d179e2cbc10486011e8e1c5a3c5c67f1eb216cc42286431a620f6e202878b0b4a14fc104859707b6180a3c5ca7f14f6168429f8f290f16165a7b5cb3114be2cb42d2853f1ec308247b04d938f2611dc7ac85b3108a0b5c2028a4f15b22b5c2d285410b2e1e3c33d884515ae33fc4f94325864a1972495c4ed12c50c963128cdd064a0fba3c9c477108a0b5c3c98951127227344b3879f8b52082429e8f388f273d642d98d93080a3dac31c88450b4214fc2cb878f0cf61e4c495898b12b2082430d82df18d22dac23d86948f27168429f85970f2619dc3c7867b0f62211433f8c6909da3ddc49a8f6d0a721adc0dd879e9eef08243014f6d926e24ec493861b0c593dae4228405124a253c2d0853f0b2e1e3c33d8cff12153d8e29e8f618c263c927adc2df0c36122a7acc67f0c86109420785fb0bda1e941f24d318d6e224c1928cdc88ef11dc16b8405129234c44dc8931136a16941048f4f8a7e15f42aa8f4f136534c623b89b505ae11dc4a489310b4a26e44db8ab3841234c21adc5390d1621bc1ad8ab29e8f158467f8a329d2b3a5453d4f0d86320bd223bc0dd08ed192e68d857d129d11de23b82d70c9625444e389d51272274c2768637041216a478683bf0b06266a325c47705ae10147a3864b04123cfc27689c913963d4629f85a10afa15544e28f4f8eea140c68d483f8226230a325c5a10c7224f449a84ed18d2132c2da8561107e192a7a3c5a10c72254c4a684ed099615842c1883f128911de16b847701ba3d1a44bc8971e313d1e4e389d5127213b425586370b52167279fc2091ce5192e496857f126d11de32582d701ba11da611c7af0eee308a23bc53f0c723cfc25589cb126a258c308820905be180438b87110ac2)) (q (ReplayFast.packedGroup 6 0x18e42d084c50e4a1ec478d899e83db16bc1a0809106ae1c9421881ed01e60a32133c5af007218343d5867f1cfe119431c827d085e168435486a1098a3dcc33d8ed916d60ee458b833d05be099a354c9ab09de2722350c5a1068218e420284c50f7e13747b986911e3a1ce435089d712d2210c36c84fb05be0d3430c8f670a7e09fc27c86a905e20c041bd829d01f204ec0e08b148d4318e45f58b4104fe22441a6824503fa341c797442f84fa00e430685af1cfe1a8421780390d4211941f28181080a0d042d7860d0f5619fc2d086b700a218e42628c6904fe3dcc2d985b5048a3ac475582f70bfa1814173888f16260d6e1ad81de8d6f18e458c84c505be3dcc75a82ee8d4316bc01c860d0f5619fc73f86a10c8e0b5c308853f005e1adc48d470381c608a235bc4ef12ba0d3435185290a460dec65286968d470d3478c8e050f5a149478e86968d4316bc01c860d0f5619fc1a0846507ca060431c84050b4209fc26282451ee63aac44682f7021e1f122c7c10f111910be4c4842589de260a1edc02f12350e1629f802f12290d6e08783e685af272c27789ac84fb00e430685af0f5619fc4aa846507ca18342d78e7f04261eac33f818100a20d042d7840518d209fc2d985b5048a3ac475582f70bfa1814173888f129d084e4a684ef128d05d67c9816f0f9100e60ba80391369025e1a68f2e8073025c01c8213067e190c2d68a0c8427213c1098097007205d416b857d0b5a1adc269840504fa16cc634428385823cba13ec5ad113217e42d689b9080a1adc2698e950b4a0a0a109c0970b5a2f7401c4097807205d416b84050316108c227881f005600642be827d0b06063c10980970316108c01483a9089e15f4069802b045e160c0c7833f0b42207c0688091080a0d6c141838505460d1c0c38f74870b2f0c2758ba286b72ea45408b3317322f4451b83bd0412087474e42838c720a0c69d8f3f14f50a8e2da8d1b1f762fd2141cf3f150109f616b818b01a600e440f80d108460dc47af802b04fa095c44c865b05ee17f4217427d8d0a182c13cc5af0f55025e56e8ac90b422b5c5608d1b077a0c8201cc09702ea0b5c13c85ad007209f41c28283178a29fc5e584e71e7d0a0e16b85ad04fa0e140ba84d30c720a8c30a862d0f5e1ddc14185a509b90a0e4f085a1153509f62d68d4b050500e613c85ad012e1a840ba82d7080a2b4c56d8add0b4200e41c28ad509ce13dc3de8ad70afe2b0425a8d3c80730b5c0ba8ad30b5a1a341ba809105aa39ec01c835b09ce2b5213cc0970d4205d416b8f5f0316108c069844f005600a41db818f04ae252413c8bc5174e13ac0c78f3f14fd09e6227818f0b421014069894901a20cfc31c81871eae0b742fe888f04f209f41ed84eb13410f6e2628f7304120bba151cf3f14bd09f6540863514f509e65e386351785063e2d78278812f05d4427818f07b62df40ba8b0d108a2dec2a0861505ae1684151827d012e29b21edc84f031e05d416b82a304fa19fc4228f6b054616b41ed85390b1e113c2098e7b084a183c15e83470d461c0c1048a7e87b719fc20283db178a2f2c2d084e71e690f6e4228f6b0546185435185b307b5134e26989ae8d4716b433f84250bf20d1c73d82bd0d4618b20c7c0dd031d18d630885a11a06346a0c7c175109e0b5c0c78b7f16fa2de4308817505ae2ddc27385a10b8718e4639418f8b4218e40c78bc517ae2f2c27b84e70f7e3c7436c8b30831f26bc2028815031e134e27389b083470d34381418f8a7e168431c87cf18d2131415087b1031e34345e6418f898a1ec418a8d0d09be18d426e8739098a3dcc2ae8c730bba063c26684f50b85063e3cb90dd0f2a3f8c2ee85df0c2a133426982f10346063c1bd485d8b422e1c41948158b42205442e8bd1179213dc27386af069a2cb240ac5a117822f1c5e188150b6a1ef42918c6890bb168431c86130c5a1ebc7dc84dd1a36139c5e6484f82ea252240ac5a11a6a346a3decd1b1f7619923acc5a909b91a8633f82d706be192c210827d0d4110b61df842c8d8f213c3be46a1889e062a2fcc737075216b433f801f012210941b2836701aa1b1c2eb427d8b5a19fc16b801f0c8602441a087ab0bf2355413e85ed06ca2d8c582464b8cfe0cfc1af842119f2113c2e48bcf0e6d05d616b81751ebe18942098737085f0ed424e42a395d6062a13acf49106505d616b8f5f02ea196c2d785ad0316108c069802b04ae09d429c83b50052034415181d1030e04dc64542a3805211da13ac1750b5e0b5c2d6859f080a0a8c2be8275085e192c31b8bb70d420f0c3aa8a93102a160c537475584123d2a350c637176e2ecc6ac8bae8c972edc2c18ac4885f2edc2c18b4484eb0b5c0ba82a30b5a196c211818b1ebe03440698bb70052101413a8a8a85470b5c0ba85ad176e16bc2cf84050546192c31b8a87085e288c5478abb176510be5db875507862b3a151c40505ae05d42cf865b0b5e16b415186a10c722edc3ac8a630f7a217457b842f1769298e5d88d3115111d6629f8639176e1844541845b0eb2298c21786a905be2c92531c53f0c721be45314a83976e3a9c5d58d311505223e7fc857a8d4318e45db86a115a210bc52b46a18a7e18e45db888f0d421d642178acc911f294c3ac8a5082eb0b5c57a82d702ea101454889d50c6e223c4e389bf1272) (ReplayFast.packedGroup 6 0x177c42f401f81ba007a095c6370c2200e62d38c72803f007c13e84da803f04ac4a8803904fa16b43068643003e19fc32e867f0c86189420982f2803f00e413e83730b5a377c00f812b08ee0c8c0bf844e89a3081c48f44778256271a1b9c12b007209f41b9847717ca2fa42338a990c76139c26282091ee618045a4447793a6118c4e38477096a1c944cd44778cf60c8e27389be803f007c048874d04a63c5a13ec0dd007209f423284d104fa00e423287250afa0c8a233c5a9153109f601c812b04fa119c4a889c708ca0f940c0860d10961e2c2d7859f13aa24e44d48637041213bc2628f731a0a2232233c12b12a200e4095827d0c1a119c33f827913a6211449c89a9139a082429e86130dbd119e01c827d08ce0d0402884651cee22341ab80530752107c0698f4d04a62ab2233c12b13a600e4095846504fa01441ab83b91bf611da13ec03908ca0f9430685ad08ce189413e47558632299223bc9cd0f2a24e2233c12b00721e3c23283e50e4a227420c841b1cee190c04889c708ce0f44218802d05ce11dc1dc889d08ca183404889d50eaa1adc4e984b5173a29bc3cac5a90e411d564e9867b131a1a8c4b346a18b521d5233dcc7d0ab316a449c44778b5a06041a080f31bfe0a32233c8f1007104ae095803908ce3d7c57883738c1a16b423b83730e6d119e01c84650256119c268c0511aad11de342884b0f562262233c039025611941f2860d0d0a190c2d6865d06521c9473b88f107a2119a234c209040e2792233c4650c1a024442684670c3e3182233c465064722ac6ab412b81ba04aa0c5c18b09d6139c5da418b97b613bc5d8412b8256062c26d4267861e0e520c5c18b12a604ac0c5803904ce16b4306867f0f5610bc5df4267807216b40c5812b0c72101421785a104ce0d046cc874d06460cf4087842f098a1efc7b9875f0cf61a844eb84f7101e13442ee816f0ab219a2133c42f0f1e16b42028c6904fe16cc122826708ce11a439b80d30182034423b865505b6175a133c42f04cd1a860ef8b408cf7077c59d464b8412081c4f5444f86ae0c8e3c78322885f272427389c087b72b342758ade831700e4095818b08460dce1d483b506ad062e0c5812b0c72101406e83730cfe0edc2d084dd0f5e31a42d9840f0c1e18b21b9c0390f1e04ac1b9802700561cdc06980d107b60d04129847687b704ac1b9802b0e6e030400b818b01ba16b431c83b701521684262843b0cf610ba1c2cf57066e0acc12b43738072062c09580dd003e024420283b704fe09141ed860708ce0e1478b873717f2034c068837287b73d7c01c801f1c510ede4a684e71295062e095801f00720f6c3c7818b0846113c015802900320ed40c786a10c960eda350c53903a234721dbc78f0316113c0c784230056034c12b83b70052034419f8f5f012210140c38f751eae0d1c2fe888f0d42113c0c78f3f1a4d1a862d086a105ad1e3e30685ad10950f6e09583db09b7108c1d483b506ae00e21edc12b007218342d680dd0b4214fc1ed867f108a1eac26d878f09ce24cc7b089bc8f1f24d47b089c487b704ac1ed46358412278a1edc03901ba16b43c783db1b3218d23a6c60708d20e143a6833a8f1f03741ed86390b4213143d88d0d15650f6e29f85a10f1e184401783db0f23139c48c478f9396139c4e1463586461d0a2fcc98709ce262226dc67f0b5a101463485b309b617e22acc34705f50e16303846708d21e4419a4323868216b41d484310e6e0a3c06980d119fa11da179c73707de0c8c641412b870a254c1c2803908ca04ac306884b0b5a16bc2cf86391276082429f85590d52131417982df12d115663068d1510950bce7b9867b05e607b42ac4385807211941f2818102561834425878b0b5a0144202838512aa18d46fd894e870b04ac1c280390c1a212c2d7859f0f1e184429f8795005e24223cac60d109611942cf853f0c720824262867b0f8e15623c7c46507ca0604306884b0f1616bc55945539e4618aa1c2c0390c1a212c2d683851a2a084a1c2c68d0a6600e423283e503021834425878b0b5a16bc2cf82d70c220e14277893512c608242a946a18f1e13bc49a86a113891e3e4d3892f0d430824350478b86be1e2a2a9c2df05de1c5c2b085528d431e3c68d43258c221f5a13ec6430cfe1e941f7412b80721194095827d12a624ec1048357111a0ee408786a084fb04ac13e8325007211941ab888d0772043c45886a19e1a2daa192c6470072119430686a10b5a1c944a2832512aa1e5425a853f0c8e308c3e14795807211942d6835707a203742328357077214fc1f28e770c1a190c048840510e634a417388330eea140c2cb85b31eb23cf435bc62718c11a8606e8212864b190c33f83248aa716842328357085f0ee4419427d80721194133c6390b4214fc262867b0f8e154a0f6c3b9021e0cf2095c03908ca0f940c080910b5e0d04133841b083207b4095864712a6210429f8dff01e60a34144843103fa0cf4087837f05e904ae0f68267083216bc01c846507ca06040bf834101222104079812a83db099c01c846507ca39dc0f686470832106c2d7860d0682060423286430122389c6ff80f3160e0a2429f81fd03de183c79241ed84ce16bc01c817f03d904ae2d7812a83db16bc30684190f5619fc73f846507ca060431c81ed04fa18442d08c7284fb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x208408f87cb0fd92086030805f061605aa3f3cf8520fd1dbe3b78c228fcb0d24298476f99c6033440b86250c1e18ac3d68f1d10161b6442345fb8e5214c207ec0fd01ea1212298c2e10639070e17282fe81bf037c0e1904b00dd099e0b7869a819b188413380cd10ee188444482df105e189445a86371c1e1c3c3e588a5021e13bc2d38f80819b099c31286270bf620bc3b78001019a22cc443889b0c6e1c3c45184ef0b4e1522066c5fb0c4e1894133876f06ae03342f683b90002319439085a90b3e14c443240cd8c4a0334064870f16a61f2c28f810f11e20ee43f282df19b63ca23f2cce911011dbe06680c910ea2d4c28f88f1077221ac3878ce910d9099e4178c23185e2d4c27986250c42183c3b787e50fda1fd427684ab0f9a18ac1a887e7067e099a3b7c76f00c2017c00d8011024a05923b7cb53037613cc307882109da12ac3b74c2f905e308c06480bb00c2017c00d8011027212e409181d7028d308e3108840894f1894032806108d614542534bf98e2618f4170847709152846508856697df0b941a482fe97db134c0fe824505112b7e30384a28d6304ec3584a938cfe2b7a2cbc5a10b2d134e2d08a92887b10f426948338b4220ca5b4c63716d12fae31b8b70833706440cd4a698d1e29a25f4c23919750b4e0428c90859b0b4c16680d48f2f105415a879705f6042c0c347a78f4e18b23d4c5c70f510d8e2878412855f0abc5f0436186c60d8406a4be783a60e5a535ca6b173d2f967268de7027a39ba5eec4f70d2d2f6e024807c97b3023404883e08faf2e8425043db8fae0f6a5ebcfd900052f4622d8486972313cc29b48458b6a2b5a40ac81510892d2e5a58b9096ef2ddc2eb42cf851e0a44167825c979f0d2c6b5907a979b14143d94bc7995236946568d828d6f118c35b4247848e2e6c6318598978b0b845db4205840a41ea5b8c63d0c722dc25b4c63b0c7a2da25e1c5df1f0d2f06046808f1ead2ea60488ba8977f06dc19b4bbd977a3b9470482651d712ef65de826104d2381a5dece0304c63ab25dbc34b06390b6e12c90570005031605c80c505b52ed604a83e29763034c5d84bb3819e3f525d8c0c105b506b60d68107026d2eae1238d4097530ea40164147828e38ac66c8d88974f28bc10e8bc8974b0b5414841479636366c0a38e5e963704ec09e8da8902b205425a8b1a8e2b1c5417744c78e521e8c263831c845f0adc11742bb8576172a5d0c45107352dce30c887896972dcc1a48b4a973f0d2c1bd4b798ed6378207dc0fb04492c7e30086c110f12c6e58d8b1d09562c7a5b1cb791c9d2c5e5b18b1696632cc46d88c991d352e76100823e9737080483d4b99836e12925cac0bf017a0dba5c3c3250f0d2dfe068839a96ef02fc06085ca96632cc45bb4b57857208ba47ac8f511e612e45ca48f5896612ac47a4b1796ae0d4458b4b7d89360592598c23d046e370a427cb7f16fa213a422c84516612bfe2558afe96ff2e845eb84a917d52df625784ab17352c266978b090ccd2de6738813d1bd12dde7698c991bad0eae17583aa969b014c0914b0d969a0d445864b63869a2c261a58b0896931a443e94b45820604143044b3b85c20b7c5814b3398ea3432556caad1a5d2cb6304810909452c663ce8cce8ee713cc2994417886e1dcc20b8f44962b0efc13a455b8ab60bba583c4a30e4e1272412c53f10490bce10482f2960b02fc05e83708b2f14fc2cb4af7855a0dc257ac34d06f12bc61dc872095db0d7c3984ac99c1a3b22560cac9077a2b02547ca8f04dd2bae652866695bf0d942e484148843143c210479786ca1e5c17b4ad38d1a0e5a2a4c2df07ce043c7c0417f82fe15522a3c6270c12151c2a446e18c2a1b820bac7af0f5a1d8478e8175099d1b8629f85a10dc1099e34687ad0f6e3c743248f930a5a0d1c0dd82668f9b18443e647338e66155242fc85f16d52b461a386cc959f16b421d4acd8b52168454b4acb8cfe1052399c5610e650c861908a928f2718543c94a7d8b52168453e4ac798ae121a561c209158518d61038634958b0ba41c24ac39b26296255dc13d1cd92ace36c8aad9f0a180254dcd3715252a662d68892952714fc2cc4a918cd2177c7c04a8b840e2a2a13ac63904e92a3e331877e91ab080c46a4a8b8c020c646364a8984122a1e42f8c6c9507132c29f8c3e94d729ac1784565843a1592540c37f05dd29fe075807e885b12a42164a758b4229d253bc04b024529c62d983471a3d29b60898c59185d241e7ab8907066d1e961af87a494c718dc31c8bee944713743e8866a941b185455149bf822630ba4d3c2df1f0122760f184570df6429a44cc4f307dd21ce31287948c5f185431786b88b5721cc2d585a314f921ce5d285a514e1213e5e684b5173121165a084a9163d207e40f8ac715da12a456d481f903e324c25a8ac0903f2b0c2578ad4902b2cac2578b1c8fd300043f4480f8f8e0bda3ebc4ef09ce2b2a3e7c33705f6023c3e347c9811a023c17d47c785ce0ba401647a585f60cdc04785fd0f491f1663f87948f4b1a0c1af8f7505f61e5e15a84148f2b1a0c1af83ee8f1718443ed474d8e9a168c2d28a768e9b2a5c2d58bba88ef11642f484768cf7080417744db88560bea23bc7990679113e1008600884718543c343738752108a191c67d1e6d0bce686827d9e4a1ebc2f3889482ff) (ReplayFast.packedGroup 6 0x93c2a687a2895f182c23e84af1ce6274a257c0df013a17b42f984a10d5a11f423c847f0946220c0e484af02fe39cc68a85a90b4e24b42cd84510ca2195c07985d70ae22732383c615206a1802356c0df013a073c0e8810f0c1617c418581690bda195c2f984a307fe010c03d80491a4a10ec23f8ac08be3037c04e835582b234aa06fc6510a76037a0bac9f70406294a06fc0df06aa182c4a684ab12a5037e356809d02ea0d5406f887b0be2081c48d44cf8c16133a2f8c60b0956133e103892081bf043c0b2813505be2d1c305816d0616045423f8061025204e42fa84cf095212ac69988950e3e037c2ed86190c36155c4eb89cf0efe351c3398d6920f601c44be40df8c1624841ba85f10bda196432885f306020c0c1a38217043a0e5c06f87df139d133e16f810f02ca04a40b684cf0c2a211461a891b06020d1c38344cf85be182c0948651139214dc635870709e6133c4eb4845821e059409a82df0c1605b41858375168e04540308129027217c42f686590ca217cc2578615186a0c041818347042e08741cb870701be271418b87df841e0fac6f28b3305991ab635683548e0f194432c860b06160e5c09a8b4700c214dc28482d081bf2ffc64a80df198d1ab630587070a421ab23c4c5e705dd1c1e328853b08f211fc305860d102a2d0468a857f167d1ab6505896886ab18344af809d021e05d40b6816506aa018409485f10bda17d432c860b0c1a17cc1858b470d5a2b6c09a849d0c2a13cc31687ad1e3a1c743c4870715ba3e4c1a88b19155216cc17b81f11bca211456c47078ca219641cb860d13e617b428d8415059a236438347898c1a182c56d8615068e339c1808add05ca0d7c55446ad8d5a33e2383c455059a083c66846ad85be0274087817502ca182c0b6830b0252185431687af0f5a1c4c38e8301068e180456983ed8412183410389e086ab21ec04e810f02ea0594030812902da1964328860b0c1a0f741aa813506162d1c3568bcb15aa2cac30a82df0e0e0fb461a8301068e3dc2383cbc9174e14f42b383030dd71a9c3c444cf868e22ca1aac09d021e05d424c816482eb02740ba847f0bda17cc1aa83ff08023fc469243558ca214ec18bc60b1a662724257899682eb32ac0ba809d06aa31bc01e809d027203d438386b082eb3344023821103d6083c0ba83168533011c10881eb041e196432b804305320a3218bc09d062e0d560ad8d2a862f17b42f984a282eb196432b83ff0136010c146409d8c1602740a48175061e327a0bac09d02ea12cc44184b90fbe196432b8355088e1bac0758317099e002468181d501a622c4166829091b3080c52744cf8c1a28bc1038ad486ab02740a58c0d0c160c3a18bc6eb19a105d65ce8cf8813b027430588ce813b17d432c860b0c1a0d5447188eb11ce11fc23c847d095e31ac47088ed11f21844279850511ca15fc4748d0d19ce02743d781750ec2237c18b84ce86ab23d430688d9040e195c47b83b911fa23fc2bf88f3077a0fe447d843b06aa306a47ec60d1ec6168448048f78c1a236410388f711fe184c68a85e9206d23de306857f11e612d447e8c6b1206184442e890091eb12bc23f890511ea184442e88f6920b346c23c847f1a2a15fc4824d1b88fa11e42fa865918d623e42798505116e234446387c51a1a05d445f48f98ca214ca47ac60d11ea31ac47c47c18b521f0268ac53d0c2618b404e87af05da1ddc2ab4d038ca2340c06a4b9d8c1612cc5ce4d1387f2350a356ccab0a4e358a0cfc19f0d59310629e8c409a131944683c1c90a1a14da682c6511a0509d62d082749583183456047a78c2a1e9a0d5c51b082500262f685f303560022681c5090a6533e6305860d136d241625584b31209338e4db8b9d8226254a3efc60d0fbd2d1e2fa8659168d220e2f685f311052d1e5e0881a9667115424e47c5840e2cca2b2c61b0ac913565a38b9c834b06ac0d287c4876b0ed426a873699b70f8464783a08f8308240bf45e58bca1f020fac57b03ea3fea66cc253067533166dd83f71d9532ee103817e855f11541574c318c4a14741f741c386a218540e18c311a192efe0d88bbe838708740e14caf852a09c2179c6110b520bca656c60d0c821972654ca49040e277235ec4630f961af41ab462f895618ba652c61110b932663e5805306ad324e1a882e506350b1e38482c6820b040408283e4856b0ad412e4c918c3608745f74801994a2002645c9fb041227aa641c2070406291a0a0ccaf029a05047374c7f804e047a35ec0ff00a61af2636c053023d319e0fb825498c70b9418e4c5983620612548c6371521217e42f891e875700ac01483aa987f267c4cb84f713290ac64b1891b043a27120f8c1f105623fe215cc4630941016602c805b060503662d780d884fb0ae4119417f84fa176c0bf427d84fa18b261bc0e1198a015a603cc070bb6176472b4c0f981e3e1a617c6070bfa1282496c93707d624b23eac5910fa9308e2d9818e97db14fc2b085eb17da1552569c34305aa2b4a5d4c05517512eee2d7884a963f186458f48b38c3230dc34b48a58b42169c5dd48a383ea08c235ac0f7032205da083c1070d69069e0d3815903ad17ee2fd873881bf065406f48998b5e3d52432c3471131211e0708056904313b4415476f85c21e2a066c621019a0774417876f108212e4255801b0022)) (q (ReplayFast.packedGroup 6 0x2a6a543c5a1150d2d563428b54885b13b42164a898b4a2a2258dc13f16352e961a18ba48643168419047a5867e1e9263bc68f18ed340e073877899f3047c090805311e1330626c8f44920b330448283f707e637aa660cf0b1e0a0fe46f742b7856e08ca2f2c4ef078612ac2f24cab8a2a33cc02887ba993f0f5422245198d220bfa209c51908252cce2d782d516662e9264ac5b316310cf608e83cf06792a9667f8aa5214931d626b84a298bf094c7ab47ab8b621eaa62cc53d0ac930d62588e50950718345414c0fa10e2e7a606c6bd09452fde052841684db0d0c346826c97e708245324a25810e413a132ca2504ca37da175c2eb07212f9625180ff160d1d3e1728c0e87ab118c3e5835700a60f5401483a7093a128c0da874e97ab3e2c17f4bcb8c2a31ca1cac35f072a1e525e4c6f304812ed61038554975f18f417287a2974f1a4c2b24b9d8c6e13743578c7d0e72149c1bd452399ce148c2928c7880ef1c145db807715f9155626584e10ac219cc2aa47898b5208243bb87130aab1e242aa4b51869631f43e187cd0f7214945a84b9985c218dc1f3810f0bf614a47c04b65869618445a58f870f9a1f642948b518cee2e7a5a3c8b30fa21f6438987290cee2d1c83f4b4b89e614943d9816f00f521e630c834d05be18dc26e84e10cd23e0438f87390cea13dc43c8b47973e1bc45db4b4398ea1f0a5a0c4ed1acd2cce10782110b5e42f217cce9b1d760be47324b2b8226261258ad07b05ea044c4b94b11962216844664b11916e081c2be88cb14ca1dfc339860111792c362d08b1496070d8447a87a895ff184c81b43958d060e541c982af08291cde2268736944b024c1328e6104d239a21d8c0bf0761088e1118a248dc71b8c1f7429f82aa0a7c618813695d706a40ed80bf06d12b6e1a185af19592b6602580aa959718945654ad5840e29ac17a46238c4618742c24ac195822b546d182391d0d2b5611e82371b412b067428d9f04763a02554c04700f92a3e5478554951716b4541c68b0cb929e62d385a1175d29b62d08a828bc317847924a6b8632155a51bc6551a0d1cde1d48736946b073c29a48ad805222b2480cbe51202386c0a58d949203051409f8d8284db0b541c94141828224020bcc26d02f20bba03bc07702ed2866080818682cb05941844a0f80ca0354012839a925b0e9c49648478476211a0f0c2f903c106ce0d98b9894170e441cd49f380be03b406a40ad84c202b21dac44d07690aee33882ba826304c48608b428ad715bc2b5492d87f61072482cf0707ea37c2479c63911e5232646288c90956233a481c5a90b4e29e22bcc57904f924067488da5028a397247fcb171695207e58b88ff0696207c1a68afe91ff2c342558b1106a22d4247ec53d0acd23ee0a2814b029a384a47cc46b09410cee1a0833a84cb23e413282611bf123e66fa82631cc523de45c89310226249247ac67f186123ce31d863d16c923b638686b091d700641cd48e999ae002462343d980aa0f62473c05302492396025812491c7182c16a88e1861634aa46fc15d00122fca44ac60b0616303219dc33b035e0bda441c1c90a69216e46589b30226253a422cd4d12a9207e1a5834d160520562768916830b042c0c2480181da01fa046c091011e023419a860707c11b761708a6c818f200436c40c38c82031c0618091011a2ed2356c26504c638c234ec34b1f4117ee1708a6a8bdf17bc2fd8d6d04c235c22fdc26304ca36ba2f8c08f011a0cfc17d45ef9ade36b41348dcc8bbf22ac21b42eb805600a4175459b8b5e224a2bbc5a115150db6419885d0efe177c69c428f851e0a446a2836c8aa725dc2768972899f00a423884af87c231641d043ed8aa620ca1aac9b709da272218bc64719750bb64ba84e912e506364ba84e712ed05fe01681830f9d037e14780e90155027628a86dc81170d2c5758b9e80f70d2c2fd8b9e802717d432c8657011e022c5e0828d03f1002604e810f0bda17cc2f8807b001205a41ff84a280130bb406f80130012317a0b0c77702af22542f3855680df169c0bf401381be02740b08c1b00f617c42f985ed09460fac32886570bae004c04e81390066067c03780df013a04e4305830b04fa0dd41c1818d02ad067e0708d16831b1aac7ff819f18dd055e6878ce501c208ec0ab8297031901ee00982ed0c1a0c5c4c940138be20fc430585ed0be6128c2c2857719de17c41f8809d01be000430582ed0c1a207c00485ed0be612842518451002601ec1aa8383071a205418b83ed047628d425a8a2e87db343c17c8c6e86ab17c41f8809d01be000430582ed0c1a207c00485ed0be6128425184510616004a03dc5f30bda0bb430584a30b0a15dc06f809d02c22fdc601830b02c2182c3068383102a0be46084013821e196432b816901d6010c14c807b1982004c0248d2508fe34fc1f642ed81be02741aa809d01be07440e481cf11061ab42f685f30942142c251845109e60bb4267860d0b3605fc2d485a10d3a17bc25789e08d3b18345ea45ef89e617d432c85ef0ca2183432b8b190f8a16cc34e85d701e629f22cdc2ed19f1133e305860d099e081c51a44cf87da081c257c5f50cb2183442d8a19146e035467383470696283c12882f685db17b42f984a10a161ab423c847d095e0bb426787df0b3634323efc2071245166e3d786370c22) (ReplayFast.packedGroup 6 0x70c16b83430682014403b808107ca250c4b689590c6e11ac1338549096a10920e1c2d706860d0404081c3081226220e1c2d706860d04028807703720f943138ae915562a840e189f688132cec4b1888d15de1e6216bc341030a272c1a18341030a26441a18341097a11ac0288077030a06e4307808107ca0b5c164897e85af25544c8897f12d618f4170854905ae1c3c4cf84b50812137c07786f118650f960c289d71392254c4c784bd0a2625f427d8968810306e4313860f00ee0d0c1a080510a5206141f280810b1e154c26785308b1f0d544c7897d10f225a22a9c6370aa613b42558b868aa725cc4c28b65173914c631b8b17103e2e1a040c953010212ac4a44529868225dc0dc834100ee01440c2860f0c4e0f944e489c512c6070c48d43e59396275c5b88b41137106e603b8341030a01440dc83e513ae06144e5897f137218f42768bd287cb0d0c1a0805100ee06e41f281850f96043c4c88341139625544bf896b0c7a41fc16482e10c2a3e0438987db0a522c9a1f2c18513ad06e62988077068606e41f2898e8a27144c4be43e588d60d0403b83e509e625f425e851392a619d44b441b988d614c41f284f300a20d0c1a081850c6e154c2c78c0f09ba1f4466785b30a2e144c5ec86550cb634a40dc458f8aa60d0c1a0896d0b1e16e42a983430cca12d44a182e10cd21096212870f130119a631b80511f0119962a983430ede250a2dcc553068626222a9c46b0a620f942798343068206142a985b90f3a2ada2dcc5530c6e11ac29883e509e60d04028894119720d2c3e886af0b72084c4a4870f128a12d45a845538682154c33284ef09da2d944b989710e1e25bc25a86a312ad19962a9846b0a620f94279866519720b840d787d10e260bc4087847d111a26c2332c34112ed154e028824e8a630d04028816f0cca13cc64786690a62093c1a183410aa625344bb8989197242745e245538aa62234607455389da154c44689488aa72d9444685528a630d043328c8f030a14c44e584ed111a26e2298c341030a25fc1a08343030a26441a0818512aa18f40288341030a1efc820816f059214c2334c34100ee06144eb83410cca323c279816f00ee0d0c028888d0c6e0d5426e87bf0fa241044be898f06962f0c5db466586821d4c47c408192a602044aa44fb969621e226fc4df0c2a18ac3d7872909f625fc3f2899089f71a6c351896c89bf255c4b587cd12b103f61a48c62810325045a8894280ef0d04040818500ed0206310846b179a14146924077868201dc0288343010225041a1834100a201dc0408655106a154c4bf896d102625dc31b87bf1e3a1c744ab82df0db222441a68f67121e13e427d8f2f0d9a087438140818caa18f441a8081042625544a688051292250c1a585b90d9a3cbc3df84df0e3e1f440df90410c6624fc17286d90c3234bc789830109f2149c15080fd0449020631e88350cd2160c4bd80810f7e138438e867712f60b843328a1b1442272c4b1891b214608dc7b34a218952267c43c895a94372604254898892f73bcc33248358c4211ac3a187cb088a303466d83d508960fac39f466985c218f423586651de602043df84e109be3e0438e90410cee192433487bd840e2442334c6690fbd1ad664889d08cd33bcc25e8bc5173e05bc37883e516e613cc29589628ccb26844dc89851362257c27788788b731d7426e44cf981e0d2c2a9407786860d04028857d00ed09c61038a8680ef195468085831902133c310846b097a0e6c606849d094613cc3a98c27080a01dc1388c0f17d61efc78e8bb50cc909c655f8ab90f7a254203bc405143601dc4a8894f0f7a255203bc405144201dc20289b50f7a26ca03bcbeb12f601dc27689c70f7a271203bc34b05c21efc27090410cee19cc040907f178a34648518b9f0cd2288c08881910d6a038c15f861700ee3fdc41a85b904e125ee4bd87bd12f128864dc8beb139613b45da4a1b924624743de891e8ccb286c51086651439303e4c284ed13111f366448bc485930d2416447b3981e1f0a133c61906a21f3431584f30f5e1ecc3948266968f0d0c4c749d592e6044c45f467586920b945a386d880a3014424fc5a112cd10ee28280dc80a3127c4ea80510b4211ac1a0825f12a22bbc4bd843b1a6a0f9224fc3430b42263221dc61906821d4c0b784cf08d6195432d83510d3619d43ec86970cce13cc2d983a1093e12942eb83fb050210ea4eac5a1068227540c2c46b0a2a349c66e40518caa19641a085a708d601440c289ac80a30d0c2d389830b4e25742d3894704be2bbc0288d3589e61b643e987d90d2219dc69a405188d60d043d983a10ea601442524aef869a186432a865b0e221c4c78e87390cce3c7c1bc41858a2a027457781849a6b0b7c300834d16e6329c1bd8f6705e21ac40718237052e1d22699c46b19b61f2a606c621181a1112638c779050d127e23587b30ea6127a3f3c7e719712bbe63883a0835f0d2c3e6418588d6145466e862507de17dc0d78184956f2aac55b8cb915dd34c631386210b0934a60668cb09a4f1894692c75309410c1628d83049a3b046c08e802c9a371f247ba429f81fe0a7a241c4ed0905133e20d84ce95b71a3456d4d158b5a10ca06cc2d501b12e962d78ba4835718940d54d0788c63262263c63d098d1ade30686b68f2f0d943cb4a9b8b42))) (q (q (ReplayFast.packedGroup 6 0x20b44e5834b0c221ecc0d787c30d3213f45a187cd03221ebc3dc84bf0e5213742638677063607942c390a3052a038c51241318c6202b4028807b01ee04643d787130fbe41ea07bc2e1104e20a44dd89c306961ecc0d787c309f21f340de81c10f5e1ee407b81770e5219dc7fb831b195e428a077c2e10c7a03ba08cc4f7035d03ee31887b70c92195463c80f590ca14b2077c6310b3a1ebc3ab86b90aa23592056c34112ae020603d8341010202b407784ab12ed03be056808100a20d0403d818d12ee25d44a0862f0c76225c2a88422815b0d04040810f0f9625ca040c07b0686020408780ad0f9626242558984815b01ec0288343010217e431e80ad130e250c22d8897084615343c940ad8686020408787cb13090206172861504be0d2404080fb1e3203bc61987af0f5a1ee409d80f503261ac439487610e3a19dc36886d70e1a3c4c63182ff06f2409c364869f0dce021c378829d03ce038c112824b038a103427384cd08b602b444b811881f70d24087807b06861f2c3d382e50c2a0d243148149119230e40dd810f0252022e1858166810302043d7908e8103014403d810f01161f2c21e834905ca18f430a825f0e5213747898c6301ee066c040837b182e1cec09f828b0d221b4417f90271fc60a740f3824b0b1a131c0bb408180a201ec087808b0f9610f431e84dd0c2a149c4d884790101022e1a482e51e3203bc61987af0f7204ec0cb80f50d621ca433b870d1e26318c1bc86e7010e0a5437880e3044a13d40e240818e522ebc789858d138d01ee02883410686070c0ae8081054e03ec32a807b069205c429d407b821e1f2c32a81a916d2254c4eb807702720d24172861902622e7c03d808b018e1ce433b89c1097e131c270858713a504c61a482e50a4206ec29b84f3194e22cc0718193043503ee04081c3054e0d24172865506860d0409881a902ba0ec44a982f10e221c4c78e871d20821ce47898c631a32275c30c85fb16121b645b990a308920a840a180fa876302040e182a7068219541a181a9074a18541a487a70c5a06ec3d685371e3a13cc65c8954874b0b9460e439d8ce61ee484742a78682070c32a834303520574040897f12fa0d3415384f319cd0a9e32a853702e306ec3d3408183860d041a18051026205744ab865503522da44b5808109e624fc0b887e712d105c649f8521021e1f2c170834b12c22034404896912be184465c84b308fa116c08881150fa21f4c3ec86950e261ca43b0867705de13345cf90a3074a05c20d4c625035105761a083430caa18840ae82a712d606a628583ef0d0206a437142a782ba070c1a08343054e31ec32a8309146e07543988955124615f41ce871f0d690e7638987df0c010a9e0ae8131068202042858ab10b062d7450b82070c021c5c37a8591054e15f45b642a78c36087429e856707ee09020aec6550ee60d0c63d8655054e1f2c184815d0a750a9e0e18655054e031c0dd853a854f070c1a082a70696255a153c341026201441538957127e257c23e847912c224341ce8f1d0ebe410433584cd0e0a164c4b3439d8e2219e2153c34112ae070c0288961127e41fc38887190e263c743af86330e7219ac7c390a30c2e257c14d845b09d22a4426684870b120e7421482a686df36140a28e1c863b2c4445d430d828635e2176c84513710b262c1896e84cf00a400c812483c7004400d805f03c5070e1a1834103860b24176865504ce1f2c0878c6b131e0bc433987b91a1a2642176c2df05c22bea16bcba10b6d0b261a1894284cf1d0c231862118f6303435e83fb074e12842be8ba083870204285834313220d0c1a0896d068601441a0850b16d213cc0e1898712b2250c4c2891108b613a41648c9305da0b5c26682670ec50bb630c874e85af16544c642c98e56099e7b98678829f18a418541318262195429d81bb0a6613cc6358341146e0d0c0ea8267029e25fc0638956829f053c4b583491e05099e4b6899112b20d4478141e3824a05a20eacb0b0dd105ee04284c9088205ea0e1c2c913220d444ac413186820d0c09881c318d625520e1c6551282250c1a5865f0a6614ec28683b106de3c0a098c05106820d0c32c864f0caa078c32f80810a1a04c45ca81d50a7504c632a853b06820144040850d0312195432786590686078c0e181bb05ae04840988267029f0d2c781413192ea0bb44b989d50262116c2428129029d0b5e0dd85090caa118c1ab8d070f96043c08f810305ae303418e830d12ae25b41a68efa85af118c32c864f092e0b5c304431d85c217ec3c5898e84cf261c4c28b2b037104c64b689d51c3e393c710834d0261078e13381e318d625fa133cc6b1385078e17085330a1614240f189b908c60d5c68387cb021e047c17880ff020619cc3dc82670c122d6416bc56d0e7d099e30786210c56275a0f1c8450371070e46388bf038631ac46841c39182070c3108c7b03c61af423187430f96303468384a1115a0fec08f8451020615d20f1c34b05c218ec46284e90a7606ec5cf86cd0e2a1ce43ab85510d71070e46088cf0f6606bc0dd8b9082e3038c0b841b9993622ba0b8c31d063605c40f184e281031954299407799c6233a028c6551a020d0c1a0807700a211ac0dc862701020f9416b86370386099c204842512ae0d342918548884b2e645a8440986ae0ee4390894e84cf) (ReplayFast.packedGroup 6 0x22d46b088888283050405d87e308ea078a0a0c06100be0504087816908ea30920f1c06103c5050606580bb08ea01840a081e30fe505065a984f300ca01842db8475104220bc28581e300ca018c00d801102461fd47248e3b055e1fc42af8b188177018402f8141019202ec37740cb902e032c06485830d960dc416b857d05e20d3472542f18002018c44d8a6710a50b5e2c18efe85933af474d855f1d850afe11e8dca855f01940318c951bc90a9e19f835f0f920e52145c6130c2a281a125c05f00c205a210dc6c1060508165818361159505d6234817483cf293c52584a914a507060e08f9c83cb0d0417b41c788e611c401641358d0a15f409a41c5838e14ea0e1c04d04210666277891a8323070c0c881991cb5070e6708e588383061c19a41bd811e34420dccb93077e2e8a0d7c53d040e155a0d4c60d0cb905c619f82f682cf007c3dd415d85ae3d020a8c9fd0406081c52c41318d5a37ca088c36b0f8e241a077c415055e0fba058ca05141212ac50040818b520b041018a8e80f710dc3f0843280d7081c3aa867880a30d0412f807b010203bc098816700d627244be89cf05c201444db87cb021e41fc38887130e3a410439c80b1037e07044b4861b069203f41808bef19220de414582210e9102c6087907f0e261ce41bd834912d10146040806b01de273c02889c1068225f403d89c902ce04c449080b112d103ee5ea837a80d706bc0b381710caa193c32c834101de0474098806b038603ec2c1895a81f703d407d80b1059103ee2c1899881630d2422d82df0c76186c648821d0e3e1c8c35386910e261ca43d185910fb21cec30082f1040a346478985450a8615045ee837902222bf415f86fb0e02115c27f80b100ba17042b440f58b06244a035c65500d604e40d7816702e2014403d864f0cb20d04077811d087a04c407a890f0ff6245c48e890d05c20d2425480fb0c3606e438f87390eda2fbc180811106f20dec110822509ea14aa07ac655035e18ec0b3817100a201ec3278659068203bc08e843d026203d422d84a903520b7c0a889790c3605720d4c95702a3081c2418c5720f503ee0b881af08b61d5c24140f5936625cc0d4895e80d706bc0b8805100f619543278659068203bc08e843d0c42059c098834303b204840e281bd00d6231425b80f50e26081c58a40f5837e1ce407a80fa80d70d0409881670caa193c32c80ef023a05c40d781c500f60d0c0ec8121037a0c7425481bf00d626fc0898150838b243c45b86dd122d06f60de81bf038612b40898e2a8387160c4c941bd8b06230a0d7c16700a20d04077813112ea26f448c8961035332440cdc71f031b1c4c0bbc2070c0105c6028807b068203bc0b38131137619543278659023a25dc31d89b1138a116c0b8896320fe246c388871d192105c6418882d05c2045408889630c360d2448d8c910e3e1a4438987290f461cec3008f130a8a150c2a084570df62bf41bc416780a20d0c4c386550c9e19641a18341010203bc0b3898f023a26120b3c07b0686059c0b88583143505c60408b4682cf02041a1898f06860d04028807b01de04c422d863b0bf225b4170898b12b2186c2c1898102bb14f41df848e823b18842318743181a04741d583fb174104c6098807b00a20edc07786550b0604d44a28949161a254209ac583026904763108463023904d631084630e86303422286bd07aa0f243eb41318102254a08ec4450d7a128208cc4ad0952230a07dc973173e26e2077c08101de15f44a940ef810215f44b48081124215dc4e940ad8c4a0e9c182839a810302b404080ef074a01ec4b180ad010203bc83f86730f723c6c05680ef05c218f4040805101f60e9408c895b0e1e047427384ef134504763878f810b4e257208cc081015a03ec028807b087a20ac077899320fe19cc3dc8f290afe26ca07dc0ad01de020403d907f0ce61ee479489c500f615fc4cb40ef80f60d044bb8051068201ec0c680ad010203bc07d84ab12e503ee1a0831f12e503de1d38ba081df118c028834100f60634056808112ea18ec07784b512de1c3c4b885a70a92255a077c0f70f5e1c4c07782f081ef3c644ab40ef85be255a056c07b00a20edc1a183410c9e250c4a0894d0c7a02b425c84b5095622ec4a289490f96046c3a1870f128e169c26e871f0e1e251c1dc8463067a200c4038ce9129e026435b893f02520b7430a8349060102b6028894b00f625341a089410686250c1db811912aa189405680fb117502b632786590686020403d8341128201444a58943129a04644aa86251286242c314893f061618541a48f190f5e1eb43dc87570e3a19dc4578bef06f2252411b84630f963b0408e86fc810302b4040893e815b02041a18959021e1f2c056863d01de245c028807b087a2ed42d089b481df014403d810f0f9610f405680f71376246c077847f02621ebc31685db040e29ac83d41318e2619e207dc1bf01f503d63b68739037e03d47c740f7822603dc09884ab09da3da431841318c4a0204087862900f60d041a1865509e60fbc45e830b0dc62bac09a816681ef043c03d80f70f9604c44e584ab137104c608787cb015a014409884ab19ee13dc4d741318c2202b41a5805100f6043c3e5843d05c2343431e87af0f5a1ca426e8f1d0636199c2c589c681ef02b4170863d00f6014412f80f70262)) (q (ReplayFast.packedGroup 6 0x94c1ea455180621854315854f8f5e1c4c4a884c189a21802018c03108f724fc486853f0b42081c39943e3855609f42eb42d7857a174416b8378850308ec1f140318982185431587af0eee180c2a788b10c52185431587af0eee180c41983b908f60a042d08fb90c720c440188bca85030c44140454f8c2a18ac296c7af09871ddc41984a787721d0a140c1d9094e3a42018c5af0d1614ac68a8acf080a111c2cb80310b66175c14088e30cb911ee103847b122d03f630a862b0f5e1ddc30188331f7216843d6871d0e521c4c31c87871dfa11ec07e44c18c2a18ac3d787770c061ef44a1448984262f2a23dc5a11e321eb431c861505be11ec3c344618cfe09e207ec0410f1a14fc31c861505be077c0ff879300b20e7c07c800f09121bfc23084c10986165c3c280fd0542429a18cc51d0631141e41f8944841b14b44d1417d912e0ee42a7820c804300840be43458b5a0d1205dc4ab0175048e283812282ff17640bf447d907211f2286c50d11050c16312830487cb190c1f2454d8c42327a2a4c5a9151d151e06787968a8b18e4536417f8c8a1782046c08d02fd10b62d0842c87ab1f241ea44a798762532226c68b04f1107e2d78a82824f129c20f80d1024e1132245c3bf164511ee29f885d08f6122a267c6411852133a2a1c95f09d2258229bc6530caa0a22299caa109562a72298c9b309da2712296c4e7134914ae4a484f1128d05ae0b680ff02d514a61a0890687c70a5c61b4181830214a41f18607177d14a60c083e082fb0d04014801507aa0e54128817d01a9148e31280d50e6a147425045218cfe30c41d88aca8a2718f431c8a128a230d9c47a41bd8ce206f2287c1831589140e31383eb08c62f943e544fd805211b458344fb930a13c44c144f99256257a0ccc199122913de2d0855889eb25742778962898f131c48b44d389a6205451741a98b6206a2212c60d0849138e21187ca86c31cc42858c7706c1137e388871d1ecd134e276891a899f11ac20644bf897e0a22266c75d1291132628a875a898f13c448a41b7836e147a25fceed051912f67b78b44895b169c2d08bb888fb223423e88f0889b32fc22684a788ca336a24bc63513e9123e1a18b32890f10dc1d080a3038d0a4e1499008890b29d426e447d878e108a23ccd2f1e3e2bd2239c4e908b62b1c83f44718b422fb20e1c28d03de070a234c91312b625142bb899a868b0b642eb401d85be2bfa008c99d068a11c400883410039004633f80110b3e18fc0d443458cfe004431f84710b3e0d1431f867f0b3e11a2091c50f024511c64a28cbb12250d161a281a888d301440d444458c4a1e6a214c7750a06134a212c463081904160828cf8884302fc79d43198a360352106c4770f2506f63418511037a2f9c1d841bd85b21a0c0de4205835608120dec2d107621082083c107094500460088992819b0c640d7401198d603341068011098a3dcc4a28913040e18044ad4001800206f20e3c001038d0a9e00082a681df0004077442380023472088c001022110360008546840b0004102440980022ea20bfc00102fd0f960008ae287ab000440742cd80020b321b0c00106c10ec600087a8874b00043e3439580021f3a1c5c00118c10dc60008be08697000459c431f80022fc2079c00101e50c76000877a85e3000438542d180020b4206ac00101a900b6000802c85af0d1c56542b58002142c39886c306ce28d43d4420d89da265a0eec5b10d7502ee27883c30176176c2ee86c70fb9053e103853d05be3d6c6a8412380021ff42d6867f0a2203cc2eb8bf70f5103362d0899a8193097415a82b30829017e03d805f015101862d680dd0a76105c0738c8500f6017e00c8f44803b16a42d08a6e8037042482e40118c72266a002c5151ca5000600e80011152007400080c910a203240a780cd0022001400e8d23003621340918c8d00c2017c2c0885710ea044c1038d7d1c2a051471a40c9829e00742ae85830191053e0668011000a0074691801b109a048c61282d6819b00740028d2303b903260008c9680cb0fd476e401d803a1fe2031c5ad0351007640e801d029e129c00e80cd105e328c031887710de219c43884ab1e321ebc3ab86b90772019402f840280c72104405908f003a053c3d7871300c619e44084071846e300a031c0c90036129c0c38625000a01940308adf00e100760028c6505e200741a182d50b5e2a0c6468cb7184a018c02f831d041a35fc11b8d80841b08e411e8e38803b0c7c00882f10036047c00e820d000a31942e9886306963094623838f1c650d2e0028c650c1a0e2c43d431f80220bc400d811f003a0834431831d0f96309218ec06300be38b46be823b1c610c6e71c8d81047238c2178ca6900090b5e03188a71c810abe55d8e468497364411b8d8e83c7052c0a28e1883bb160c3f441419fce1aac42340058002001443f8141113e21ac0008853102e00045a984f30dda142c4508169840e2aca0a7c0cd00ca018465884a48177169c2f24005800a02ea0a0c14f0175032e2d3853d184102ee40e80cb017605040b487f30fda1c3c3a18ceb0fd60ee467487f082d305a40f181dd103a092c087806500c21c3c3a18b5919d60ee43078c1905be2204674888683bb2074387874319d621b41dc8ce910e905a602f806102d6092c0ee80cb10ee06ec087881718d6) (ReplayFast.packedGroup 6 0xd7c2f8833f0d0618940d582050a220a9c168830f039a0e5a0e8c50b017504ae42e87af0f5a0ee45fc40bb817604ac4d689230b4e32ea05dc26b03a204ac05d826d15b6093c1ed8198817702ec09585a10b4e24543e28b5e817709ac0e8812b017618345dd40bb9a1a1ebc38986110c6e3bd463985a10b4e02ec0bb8b2884db32ec263824e83a309ac0e88629061e09b41a38c230d49074616a85af0d1e074456983471e1e1a92095c12b12a909660c785b308e102ee5208a29017628ca095c26b04b2084c0954259868616bc16a80d9174a1da41798a8321620964124824d046e242a179c52b025704ac4a3426b84d60bcc48187c1197627b20bfc17f091231ca179c95504d709ac17983170a86277a18bc2f31212169c179853884d70c5c2818d0d0f5e1ddc31b890b04d60ee425c4503949a169c29c89d8862f140c18b82f30a8714e42d3892e862f0c5c68687af0c6e1d644924503898e140a25cc8f109721d6218bc3170a550f6e1278cbb07b514e665d89248a5b16a428485a702ee293212ec04b04b90ea63f784fb1b6d049e699888d11e20ea409345299a062b4a285c50b0d862bb40fc8519839614d20b6c51510e505ae200816d02d6239a0e9c0ed0521072e0e581d288f717f4303847a8a1b09a4708425d81be2b6405f825c8a13169c2d48a5c8a0b169c2d489de8a07184431b8d0d18e61ebc3ac85a713bd102e5b0840b16cd03c62e880f08077111c01d828c89f71fbc6e382371bb903c607883b0885310a430144f596ea2e342058b8489d7186c10e8a1119fd032631f81f701910c660e6831889d3270427589aa81970f0c06544cb88d617da1f7c53d0a9109d613a8a96842b1c9c1f7412d825a085420a43efa0ba0fba261c1311c5d12d67fe8436894f024405c807a8913176c72b4485926213a4499447f8b4e16a453941bf931e06fc4e4413d84ca04f42f7447b8a0a127223cc6190cce14643e940df81be0a221c8c3910945105e073843487db18545a043498692128215fc2bf1dc50db677b8de107f23bba1b1c35111a107560ea8a4286b70874465434f9afa08dc6bf434981a21b6a173c37300063f847d38eec857f37241fc8edc856b0ad46648dbd04763ae215aced7057e3a8a0e9c1d307610abe15a823b055d0ad6720813d1ccd090e14b8242853b0a741528dd48487038411d806d85960d3c036406580ca37220ebc0bf019e075a032c0651dc107b61fc83f70ed608f476241d59456102c51e41cf81a640f20e4c6f30485048e0918538816713bc27589ba8043246427489168023004401089668163257427589608023008400880b1016610ec2a140fd8f82249a059cc6b0f961d0c08783b906d902c601080b10b42093c4b540b198d60046059864700220084314847b01fa14cc65d80b081fb258c25a84e712c227fc4ad40b381fa008431c8629016614cc2d08bb5016103f62538274816718e474f4011804213d401085a10c7200442ce853304ea2ed4442847f1401004601086390b42167407e8011049e18e4553827508c607b444240118c7213143d8862d0c2618a4059801081fb18e42d084cb0ac212d44128b24816718e42bf8aa3176a281a030c7c11271008601086150a9e18b202fc63d179500f602182908063007c3ad402180be03f4018802100c200f2010c0fd0b5a185402f862d0f7219dc3d68f1d0062008405982b510f61a2c0dd847906f60d244bf4021806203f42d680b3089a0ad443d868b087603742fa8d0911c634140e785d70bfe14a40108186816700c402f803d8b4204e429680b3007a13320bec15b09490186345843b00c1017e0e480fd0b5a00c40be887b087603740e7805f082d072602880fd0b5a00c40e2817d10f61a2c15a80dd039213cc28480f30bae16cc58c899082fb075460784b281fb05f401882e70c2a18b43d78639090a130c07e433b8a8216d42b2417d85ce18e4018817d067603f609c852b007b00f407e42b58d160ad20e2c5af188505f62d7817d0e86155c1b981c4856b14342d780510d861894285873106c61b8c2e48535146a0d2c15a831d18790b9e0ea84fb0c7218542818c7283ab1f2c08782e6838b1834028868b150611340e281d5000505f60be863906b63bd45e585a3134212ac4d2435b8c72185431687af0e26118c19d835b042505f630a817d0c723bd42d0878682fb3c643d787130c7218542d083ed02fa12222abc61511e20ee442e45038b46260a25fcb050baa12fa25dc68b00c10a863c685970f0a0a8444e44b9928e13ac4a5403f86822f0401f8422896718e419dc5a117950c961a0803e85cf185431687af0e26077c4a1403f85ce094c7ab833b143100c601f88cd007e00c425989b5006212ec01f899b0e860ee43878503135233a44e6403f807e22f401f80310966257c01884b9097600fc2ab874318d60ee41928ca516410c963a183b918d6140c192885c86db21741b68611154d155e58e85a10a061d0c5788b3e8aa313cc06e40b38c2a170a01fc031007e22ec01ec6150c5a1ebc38981df0e0e1eb438e82df00b200f201fc031007e14b405984b3129212cc30a862d0f5a1c7416f8c19027e2dcc63589b8816712cc4c2403f806212e4259852d136100f601e862d0f5e3ee431c853f0f1a21740ff87a301f20e7c059803e8a5b1854296862c806300c42a889668aa7)))) (q (q (q (ReplayFast.packedGroup 6 0x16b43208341006202340c080910cba238c05082910512029400085d6814302342d683410c82024432e8031014209dc21b40a191c617d41a081c50b5a0a340f280a505e2175a048c341038e1944046867f0d16030c21381810062094407980b7014e024426b85ad0c82028431381c2814319041a08a990d1619fc34681c70ca202340618427014a06040188251002203cc05b80a70122076c2d6830b042207bc2c284330e1e10040b580a11202233a128c08d0ecd071e046867f0d16030c213834103020294128876701a902461a083e10c0e317c0e3408d80620d042d6864109b2106404682e901221972174c3410bea238c5df84531eae0d2c052841081231064018809105d2145c07942e9811a106c01884d901220d042d682e91eca00b420480a7159d0ba61a082910a6e029c129802c811b00c420d841909b202441a085ad004e0054174808d177e3d5c1a580f3014a20ea213c5ad086d10461a085ad051a0a44567825308110fb647686e687b716b42eb43c39c6e390c11c8d8a877700845e684d283a72aa40e9439d94ca1dfc33982ef0bc6155206dc55501b50e662f18a8086df367473c823b1cf90da64f58a43142a080c5d589fa86c323fc74642bb88aa0aea1adc2df09be077a1aac67d0c3a0c8c38d8414824710f477a8641005e0d542d6889302461334269802f06aa13e40bb87170ac233fc2be85308247014409143458a0e264a199c3e10e82071a18ec45b0859025e31b8096862f1274252846f044d04f609e81318262130a18ac01718fd080e64582030c96295a186c61905fe2d2434b421b85be087410d844e85e7113c16084d4848f169412342e5998a3b3a170c969139e087449042d18c6e0bb462542cf874a0cd2153c297046e33b2150c40117b50a2e11b8dd8819b033433c41ef8926126c0f7426d817e02f41b440e581ca10d2135c14b17d2051470b4147828e23ec1358b1b02923632135c8fb061a35ea12ece6b02863a2212ccdd31dd60fd4774421983da08641f98dda849f0d6c45e422f96c60dbc0a5813f1b2d07c60f882ab050d074e22381d300fd086627d8eb284270adc13e8d1e841b08bc5ab8d1e83bb19040ee4205837a0a320fcc20711b1048e09189348397125c31a820314a104c66f9813104d23912095c12b11a6081c46d41bd8ca6196c1cc40cb89e2032a0dcc53d0da906660dc83c3033105fe0fb80de82a305446208a9482a31a846208af28257082446a412389da24c207ec17f02a1036e7398950816b01241eb406f81b61b92030c02b066500be008806100de00bc30680b50b623d5407e806f016a16c4017860d1eaa01840e581230a7e18e442e83b90c5a1ebc38984770f460b7c4b5412380de02d42d8802f0c1a3d5410c40b5805e01bc3c781f90f8202d430a8926816b072c0fc87c1005e02d449440fd8c2a25aa05ac53f025618b2017c1cb024606f407e8205016a14fc2d0863912be185401784d3179502d612f83150a7e168431c806f084e083430a82df0c5a3c9442e87af0f5a082c0ff83bb1f721e8c38e878d08b6117402c845705421bec3a58411016a110c8538598841b14fc2d0896309560834399420580de03f40de81cb099a12cc299863104261ed207ec1bd039603f40fcc1cb127e2494370890a837b048c0fc81bd00dd07e60fc81cb00c225ac29f86150b421f7c79241bd867e0d7c3e4868f0c862a2c2f68795037a10520fcc06102462bb44aa4123839607e4091857704b2245a091c1230396168431c84f912c62f4c4af41f98246072c2d08639099a2f2c49f4123840a01bc0fc81cb00c2093c2bb81231245096630a85a10c722f2c62e848110b9093e4ab82e1150e0836103890c840b07e40378205024618540fc81cb0a7e18e4030806f15ba2ac410982e5091a116c21d8ae6840b0184434824f154d07e60e581f9040a03f62d0863901fa185416f8a89126a2d044984205840a07e60fc820d049f06ac1b0420d80c208344aa41cb92a2093c4b341238b62311409181cb031d093e2688706843301844aa420d8f8224f2102c925128224fc4a4894d0b5218f41f640619a1a0814030834300de16c410687b484270d0c2d8820d85aa0962102c96712a234343d787130981018668687af0eee22c4301806112a1075e3c8891a83a315fc60581d71ea6172c0c741cd8052061a0dbc6370c7628fa037c1b700de06740fe870712b906de4a3806f836e06740fe806e836f24fc30a819d03fa254429f86de834b0974167419d803a00420a8cc7d02a2301a0ccc3bd172d05fe63e8ac3180d05ee29e84ea816702cc106411d8d1a0d12082c6411ebe2f5c001863f08a230b40db40bb8c16047205cc0b9090d017e0ce817a80730414446401d8176017c06c8ba5034a00740cc817f048a063c2d985c50a8a144c14580391451007605d805f01b209140e68207031e16cc2e284291976169c256801d1651073605d805f05aa16bc1a181cd0b6617144a884710f6a18b47948a0c839b063c02f41a584320d0c0c781bd0a3105fe1af825115a6069418e85c7031d017e0e880bb039a017c0bf8505033209aa0bfc2051975017e05d81d1039a084c0bf850513e2017c4f7417f83a202ec10981cd040a093c101817e849f291c30a824e84d71f044ee805f13b5093e639817f0c7a080c65442058a5a0e7428441cd8c52) (ReplayFast.packedGroup 6 0x1fc03e8aa9017a03ac00a8137049e05ac11b8e231c6a050c70a40c18c42300418382570182063a12bc8ad02420e6c5d084630691063e3108257092a300413582750052063a13acc01060e089c82e8ad284d70c1c0d6822b0c1609ac09b905d019e03441cd82eb067e346a135c22b0c16009c01481090e89097600a801916fe04da12bc1ef1802095c0a3838d0393072411d8d8684af07bc6008307049d09461b188bc83df188460083070c1609445ed824d04ae0e9c71f81ef18d9095e600830717b618840c08d7f1c8238f41fb88c3029a05147128e1719f6089a128c62118020c1c1288e3f03030604090425184a2030603f807d018223aa128c2bf118609441cd8ba101a238fc09086db0571094601488ad1afe39040a681451c4a089c70b424b856a05240e341c383860ad210bc2df0c361c742808f5b0606159c22c81291f35008e3e4802283eb0fe476341f1804e00547b783e4831f10740c741ef81fe05745a241e599fa2d3a077c31f01dd078e178839683b70ec406a8415055a175a0e4c1c91966378a0e4c1e3055d070e0e3826b038604fc12541c786360d3c11e823b1c59070e1358cb283070f7447e418188c62f920b5c25d1d1639b409d8e4682c70c1450541579d2e369c1fc8e9282a308dc6da41418ba2347c1568354808b0a840228376824f14f40bb820706fd04962328725024d04762d384ef1769042e3bb820702ad03f625b84b1136103ce48b81131215030e15a83a907ee37141458db28173042c66a40a783d207c2052c3af08962d6c35940a3842e33c2050c64105cd02562368390811f116c2038bd080f700d40a082a680c7081c16087890391014e3418c9c8093298c57c8049157a1a74557404b8b6a0cec3ea8d2e809325442da8af88063102c5b7401f86ba316a000c001009216b4031808f00f600c4345867f00c6006400b86850d1a004453180010caa012c091801f09e633041c282dd159a131426e8f730fa2080c177805313ae1b6455e408f81462b3a025c0491116018c0258ace80c701242d6806308650126018868b0cfe030c02483d10792000432a83cb011e0e943428651099e1612047c0270a1d018e018868b0cfe1a3432a80a0809301243ad8001006216b4345804900f6030421b804f0caa060409183b90cfe030c34686850ca219040478095074a060c2678011139e298c5668c40809300c42e7804907ba1a2c000867f0d1a1a1432a86510c82106c0508017079a161400f8cc1076a0e142fe86050af607d426d404980621a2c09183b900021a3434285d500c6015400880490616080c13a898f05823aba031c063003e1d6c031c06300621754000868b0cfe1a3434285ad014a023e018867f0d161954000868d011e16b403d80bf0b9e1a1401583a7078a0eb42c28d31111d029632a8651011e0604320807b018202540c1846b0246030c1d2802d081a1cfc05283d5085607ac1d48011139e287c52289eb148628241a68bfc814b2c1403d406380620004345867f01861a3432a85ad1ffa10dc031801e8143007c047c0c300c7145c20d8cc1074a241a018c0310002083a029c01112d101260088920806319042d68031011e106c00f8cc100c6212c024801f076a014c03180a10bfa187c15b8334814315f44514091990627bc10489da80930004458804880a7004406d4049814216b4018808f003e106c6608063109610640008091159e02e42ff8335059e014c02483d10022029406d857d0a2a172c5e68420814b17442ff80a7014902e604e80b881b7254c4e989690aee248205cc5ad0bae00c4047801f08363304031884b000202e458286f6817316b40508acf0062023c00f841b1982018c425800101220b3c1e685ad159e175c3a885ad1d7e0c2c2be85df05ca11a2053c49908f6334c09184f701b50286047801f000210c47fe80a1093224142018468814300042d680311ffa023c050801f08363304031884b017203a437b873d066a0b74053816505f22f1c0b188ef150e2372053c41b1982029a05cc0010b5a00c47fe808f0142007c20d8cc100c6212c04885d70bfe0b3c051804b014a029e5e681da814b059417c8b31178e058c46b40a1811e145c00f408f8002023c048c5ad094d023e26485ad086e0004018807b01d2175c047857301220e843a080b8812316b421b8433009e00c4000807b01d2175c04785730666060c2b7864109ae024432e809f91623342048c65906520e2a047c5ad086e01ec0748b7680c719642fa8f568063018c19386590062007c1da80010c82023c3878091171e34c40fb40918c8210641da870f07b610fc2b586090c46027a047c031003e145c2d68063067e19640188091003e0ed4000841b08320aa4047864104ae005c01381f7014219bc6a940a1824a03542d685d706e227cc0748acf07720f5c2bf853b0b06048c66e8b7d00220c2c1688acd02a1018e018809119ba190403185ad00620004048865d003e106454c8405179a17d45df83370696028408e8906814316cc04f857f024617d419b834701421a9442780fd18d2119a050ca63159a080c06d409189b2007a018c5ad0c8200c432e832b184d00c600085ad0be618341f08183006210e447388b111d102360048cd6806317cc00083a10b5a01ec21980bf018203a405185ad0bae183412b802b07ae15fc28a809e8003)) (q (ReplayFast.packedGroup 6 0xd9c0e281f1030e00b2013c70f004632ac31283c708c60cf402884a3026635a401381c5005b00b41d28cd8804f008c3128463093a19b428d84a303660cf438780510c1a032440d80df0f961af47ae804504da2cf463840238e1e0fec0d98027007e073c011403f87f6009c3e58051038a046c0d983c708c60cf4001870f00a2108c1d28253084a037c01f86bd1eba01342e981bc809b2c1457b8c70808b0b340de403f8b6e0adc0fd40278f96009c1fd81b308c60cf401f8045039e0dac534851e808b0c94108403f8e1e0144306812508fa07ac2d78adb097e09e2013c3fb03660f1c387805108c6129424e85fd0f961cbc0a9802702ce00fa013cfa5039e0dac0b9877906960812011cfa502e61de41a5828680071c3c02884630c86193431f864107ce1d0c1b98003039e3e9c0138ad90522008c14740278c820dcc001863f0c8602840b9802380d20ff40d94017834a005c0bf401f837e233a00dc5271da1003e26b8c9904e60f9a005c00b0046300418388b7004e007c3e580f3003615f40228a311402077c38b87110ac2003c4f085a917e5003e3e58c01140228c429e885910aa188418388b706ea097c02881dd0b6228b431d8f5b042e0e7c22f821f0442160c48981d307820b54115800f1bfa1a7c07e82c51c8d011600d8583077e244a00dcc01060e009c00f88b70f9603cc00d8c531ca2011425880f4808b1f2c66689e100a216c46fe80fd01e9006e6008307116e009c00f87cb01e60ee42be801b035a0eec4868917123a0b7c30d853d199a24240ee89190c76023a00dc57d18020c1c31082a1077222dc013801f0f9603cc0a383830712011400d84a30c0e11ac48b8919066e11cc4874045874e0fec1cd8ba101ba3d4a00fc6210c1604840c084630e1e0d5c1e88045009a1afc2b6801f0941013612b8180804f009c2c1868918020c1c45b854d024203cc2638a01144e0f4c11185a718a2269a013cc01060e22dc23a81130242160c48983d3044630d2011c90b001715f4005401f88c6047c0818b45014a041416d401b835a31d4252400b8b0630041838023021e029c0058aa9003e006c02a848f041d007e005810f009a007c0308770803f300400583071552029c087801b86ee216c1a2801b043a0afa00dc8bd12be044c49f400b80360b5408787cb003e029c60083070016111c15a801b10b60d1401388bd0962257a013c1290d1230041838447056a014410e824d004e2b041cb8149068e22ec0cd82fc804f01440738227034e0054055827b1bf9007e60083070016111c053810f038622ec45e801f031a1e0a00fcc01060e188408780c110b61a240058447014e070c45d88bd0c360b7c10e801b00a2007c1cb834703360bfa00fc62118020c1c0058447014e093408780c110b6006c07385af030609d200dcc01060e002c22380a7021e006c15a87cb11ee007c0e18026803f014c560885b003e23da029cc85002a089a00fc129029222ec45e861b0435006e6008307088e024c08782bd071a03a405487e10f96216c1a2801b04ba241200dc10f0f9623dc0a3812b07dd002e600800b060e20045d2860b1162174c124838e80172e94053810f0c423004183801b0016030402981c300fe01f453f80bf002e007c12a405391ee009e45d80b70e2e113c45e401f867e30041838621021e002c06088f710b6006c053868918b6014c198832d05da185c00f807d002e0e1200fc85b021e0ad40e18ac11176093c46288bd040236ac0c8811904360fb41ef400b8036029c344862118020c1c305800b003e089c82e8c5a803f182c3448c01060e1884053801b00160cfc0d6802702120e12005c10f0016009c12d400b842a04dc82e8095019e02f446188bf0016319c03f849504a2030a00dc0a7021e1a246008307003e06b400d80d301ee089c82e8095072e22ec32788b9017603aa07bc10f002a01f415a80f711ee17bc075814b117503de23783e681a7043c45f8095002a01f415a814b0bde24a204ac227026e02f403f824b1581006e19f8f5700360bea00fc10f0c42300418380c111ee2ef4132813f117603ac45f801f05ba034c33d401f8c423004344860b0c860cfc643801f1eae02540ae860908d60432075cb9b01a71c5c05bc561016d03062318377094603dc25040b799fe216a053c10f18020c1c109823503e608c415b81e904660aac00b802702e202fc067807d015604dc05387cb05da216c47b813d200e22ec45f85410b6a091a011c62118020c1c3058023042609f411a81f304620adc0f482330556005c013802b062a05c405f80cf01a601f409b839b0526128c25287cb08d62da405580a70262121445c8147045e063c2cf80b7148e29241a88a58816f30ac4d38a5a815702a40558051016d008e0f780c118020c1c310818101d608ac27e860b02860e1c1c68381004605ac16c8521036a009c2a581c6836b2c1c0e4846b08c6093c0a381b5078614d461f80fd1ca9072609b81c8838f11bc596416b85aa083a0a1cc01060e18840c080eb0456071c0a1826b04ea09dc0b584a484ef30043108307030230041838cfd0e4e072213ac62118020c1c305818f062d09ae2d7820e8393051c127418f87123cc20b5c6210d123004183816b08de089c82e83970686083a0b5ccfd160d050e0c081c7017a050c67e81368287072412740eb9002) (ReplayFast.packedGroup 6 0x22412280810ca2195c2eb85b3005e023a030c061216610dc1ec408f8c160c845214089810a15fc00e807f057606c404486590bea0bdc04086590cae0a24038804102de182c0178368811319642fa82f70be633f425781c0810f00d4201407f8102194432b85d680f7182c03f4071810a194432b857f07c501b63058057805e080a01ac03501021964328805700da0e5c44a406d810a194404086570bae15fc15d801c80af02043288657010a175c2bf801d057600d460f80810cb2194430588950726237c18740378616348201acd5f010a0fec04380350102194432b85790bad00d604283f1006a083c12f803700ae01c201bc0371a85015e1408cee806b182c01a807100ae33bc0a682430da634aa02bc08507e202040cf804100ae1aac7f3860b00e233bc6688c6f052e0a040f0807b028a01b412f87a70405021e24c801c810b02146af846918360fdc6a740859abe11a460d80810ca2195c2eb892d1a2501b6070806c81070204672823b1a1d007600e8d5e80e3020468b401d8bda17cc00e812909410076637801d0012315200ec0ff0c1a01c45a6801c80e30554695401d81021964305860d0cae2d3c53b8d2b19a22b3c1488313003a080a020c04100e22ffc11d8cb480e308f403840418102302465e823919bd00d601a8c1500822ffa01ac037006a332a040c8e3041e027a03fc02f11fd01f61018c4680df182c470403989ba13843e8803880ab16a414140318b422542001c2070c2e015410e82df069a000c58f81a306b600c407d4003869a0b7c30b853d17ea2ab43e887d30fb2082c0ff87130f461a4434986770ac6077c07c8b7306f60e8c09d8193000501a6270867309ba1f4438f86170a7a1be469781df069a2dcc3668097006303e42de85bb027600c202ac14f0c8a049a029c44509960cbc1614051861600441708eda807334bc36c8449069a0b7c33b86730d4e0de41bd86011ece038c0cb8038801b0824006404d8a7a186c0c6871f0f063dfc53885648093191c1be837904de065403740058d06189419f88730f4a0d7c0b685470a3a061c59780048007000c142404580060d4a01cc003045100c60018224805b000c3624023800608b200cc0031f5d003e5bd84a9171100362d48554800f009c107857d0396001c51c8027000e278c007853d005a280a003c0070016009c0628bb31762003400c867d0c3a174c0ed80ed05c90066003802700162ec4006802307e20e6c0158019041a026c75180a31b79003e00382bd004e2b8452885a914ca1dfc330800e8047001c15e800b004e00341f8867d0c3a1b2c2be85d10ba6083c0628bb117660c8c0ed80ef01d203b466280ad1156126421a802302ca1dfc08786610ce60bd4570800f93ea3c4454f40078016009c0038ab514a2083c0e5803113e9001e01c853d001a002c01381cb000e16a4532877d0efe18cc33980450272003c5408c6b0bd20b7c17182f5166a2c3c50184830102047408b8aa4808b009c0e58039000e16a4532877f0ce6083c00583091dfa3abc58782c11405001e01389e30396083c01c853d001a15f41098a61031a186c003821d0f06159c1fb8ea2807f19f430e863f0c16058a01cc57d15c2002c0138b81150a08241078a3900630b0475b402d8b52082479c4017835618fc47a8511002e06ca013c63f00a2166a011ca7914ca008c1de8bac80472dac5328bde802b002c5aa400f8c8a0e62006c02f132a160c4e04007843a06341038bc8800b06240c38015001d000e017880d100a008c40c80030ffe1fec16f8083010e0b0410081788007003441880030eca17ac3c6883c8007210c34380051052001c04280890f02000c411400d907a0014414808909ce021c13f4005900a203416f800d1092210c33e861d000a145404e834711f216cc67987fb02520f742b888370c36087418086eb0ad10036006883d004e1cb42f5878c804f008c0428087102621f440c400d8682210c2cd8007801a001a011c00b1085005e175839a800701440d480030a99003e1ea81cd05f5000e001800f0c1a2262001c00f0046005c0018051083e0c3c0e8401fa17a0a42007c0510006107c3878023005e003c0c5801703b2007c00b8311194200bc3a18051038a16bc1e783c700061c3c30687cb0cba047c33f81030202009c06883591d1e00b41ca84f5114a2b42016c36b06c1003e017874300a207142d7801706220f3c1e3888d195a19fc01c81d9023e007c00785170206009e088890706c1008e3a1801708c618843e583fb17c9005e3a1870f0046009c00b85291749005e01183c708c60cf402880310aa60494387801706e600c401380230772118c19e800300a2183401681f70b5e037a016c0b3033a183c31086250c4e00b200bc0170f96118c19e8f5d10f5005e3e5870f004e008c001805108c6183404c803f0b5e005a01fcc6b0e1e04941b9819d0772183c31084e9005b00b44e74031878e01440e284e2804f008c1e38463067a01440138d2d07a9009e0018463067a183437e86210e1e049447981fd005e2294013402d914a23fc18580491df207540668030804f189c31089cf0e1e13a41dc81b88047118c19e80030c1a008c31286fd0e1e008c6558625078e118c19e800300a2183401383e907d600b40e2803f017e09b45fd80d8807f1de429182ad05660a1a016c62500a2))) (q (q (ReplayFast.packedGroup 6 0x11a4010820f009a084c30e8015002e0d9c1a380050cfe003c2d985d10ce200941ee892d007e0b7419c8b55185e04a4430815b06ee006c48f890d0a82186c18086eb0ac5009600f861d000a2d5433f8339002e003c338817d0047007c2c184690042008a007c021116219fc00f861d081e160c2348021041e01341098015002e0d941b38005004a0f7405688ab08a22e845078499007e00ac06b833916aa0b7405c832d0272009c0af80e506ee003c0294027857e3b3c0fa8db91b3a363c14e8dc108860b4a012c01f0b0611a4010820f009a084c00282c9061200d4234867f05ca1d440af8cf50bad007e00b804d000a0adc02840178cfe1e84001863b004201346358acb004a011c01e80170086007c3a140258b9a06ac0018005004201346358583026a083c2348025004e00d41ee800f006d009e234873f07a61cdc25a82e4804b00844584017804a31ac0918021002d001601080050029008e10788b105c900860108014803f0ee46204009873622ac1d98008802f015c7394015805e187400a802f0b0611a4030800b0c3a013433f863f1826017c00b86e3004600c401384a31036056c0ac890519ea007c1eb804f01e2175a013c02f0b061874026801708d2002c31f867f0dc6008c013820f00c211b401980b5116200d201bc917123e0c7448d4033805e160c30e804d002e11a4005863f0cfe1b8c0118027025a124c23684590062083c279805f0426304c0308185000618ec6358165006606ec1eb804f003601641078123177a17bc1fb804b02ea12a453e852e806300bc2c1861d009a19fc013805f0426304c0d5806118d6057c14f863f006200da019c459092200cc5bc803b00b100de107846911ca099c473839b094600cc01b845900b1018609a802e8047008c5d0405f80160504017400b801600ba00dc01b056901664f089e9085a2792029c22310be242a026c57d005d012e7548e0104c63aca017c02f01b5011e01789ce808700bc5664041805e1d3201ec02f085d00a601786a8804b00bc4e9401b8afa006c635894d13620efc08586f30086083c1f8867d0562084c11f82411d3a0af403383f7015a0ea200dc00b095226142be8c6b0086048c10783f10036079c53d804d14bd006e2d482c1180a1ce416b8eb6801f083c0d583f10c3a19f4635863f182615f400b873f042622ac1cd803f004a00a401183b305ba2a4c00480d50006035c31d800f00b600f421a80e5082e099c0c3815701d2342c0b282b506da126402182970476006c6df805f06dd00f62be8c6b0246083c01e80410086011c25485ab1e95011e4a6847f0ab5010e0ba84a903f101060518ec91bda08dc4f98ef0807b0fc401e821d0331003e2be8213041e003c76f8ea3077e07e2007c213041e003c0488ea0801f31ac020800f00860bcc4a684a915ad010e54684a914f5010602683f118d605ec0f3403d877a122a01dc03b007a01041308ec507ee3b22020cee707ee096201ec03b07f20fd412c82611d9900ee01e803b04c2374c1f98dd0807b36d41308dce806f2de401b803d1b6a09a46b9403d807609a46bb83f31ae900ee6db83f31b7900de01b83f907ea1434766403795920fdc76282691c1500d67678ec707e63b2a019c065056a0ea410c81ed07e60542004c00900a500c600484bc802f002400b402380120baa010c00908c1007e00483aa8033038c00c40118c6e00d2003c2df069a1c52001c0330022000c57289f5000e2a7c2be89c315c2012c4a840038066000c008801f147a001c501857d138606dc51c8069026a008200fc011138215f44de8007138618dc00f8003024e01ac5da8b01006e02c2001c003004616845c140038022000c2d08be2800700c400f803b000600f42be8b370aa205a2001c03b000600f62d08a3a80071914413800312c100ee00389c280730efc23440378012113425d401f9296007c00389c30c6e00dc339803909c204d40914039806e1c4c39c87110e3a3c7400f8007138618dc01985a10b52258416f834d0c321b646978b731ece0dec1bc80590892068415280e3003a006400185be806f25840bb8918806b01a401c40338046261a008c023002100b600487aa8047002c00fc02f1381007627f84e5004600b402d82fc8027038c0cb8018801301fc00e86570cb234ac004820f008e08442f98081003e02bc2f684a1003a34ac32b86590012083c023821103d600ec0af812f002600ca004c0350012357a01ac033005e34ac00e85ed0be60ffc7f8801d01021964305860d0cae111c090829100f900ce00e80810cb2195c01a803d006500d614c801c80670074021801d1a5600cc0af802f006a00dc036808c806f02046238c4904d237ca01ac60b127500ce0178d2b003a020432c860b0c1a195c5548079052201dc019807c8027007403a8d2b02b6020432c86510c16022c00981e280670074306815f0241007604086510cae175c00e8033010a15fc15d4033806a182c01b8081006a343c0388ce5052e30440708083010a0fc4306837505961c2482488470e8e01cc0198cc70272079462640358cb20204328803515961724037839707260074040860b061e004c18c40358bea010432c8337006a02042f686510c1617cc03d839707260c3c0ac84a28083007402080350bda17cc0834041810a021c044860d0cae018403880410772) (ReplayFast.packedGroup 4 0x8429e8637004a085c3ba8013035e0052012c21d002d0066535860080270184004803900350046094801309e6004439c87a308b21282008c37b00220de2009c0c7194e00460c98018801f1a9c34887d90e763e1c1bd801306f1000e29e82df069a185c00182ff061a065c38f87230d221c4c2c8873b02ee159c1bc805d00310016002834d05be082400781390022329c36c830d1166031c3e882210326038c38981df0d9e0b1a008c005001e04e43fb853d069a1864012837906f6247c0cb80e30b4216d415180111536110429282950089009627982df0c3218dc39c873b0f461a4422c8b730252008425040238d0e00ba010c621005d002e0058958803f002c4c5401b8016261200bc00b122100560058a1c801f002c184400d8016250a004c583005d0016627802e80070b7c30c80fa80030024000804d0b09000600a800300020084002804d18d6160c020820f008e00a402b830b0a7a330c72b4009802a000c026867f0c3a160c209800919e5000e635804d00420014007800d002e0d1c001863b003629541db80551571006e635804d0042003c006801b00ce007c0318936803f00840028c6b009a003c0068b130aee2e2a006c0030c76075c4f3800d13f1006e00f800f0b0600840268023007e0b7449b894f15122732007c01f0b06)) (q (ReplayFast.packedGroup 3 0x14f401c8ad480272434002c009001a00e400980030032005c3bb8161000a005200bc00300321f4469780168033042c3c18c58802700e429e80011246081c00c400d801a242a007c003043a0d3469784790fa6179c5d3400d801a00044aa400d801e0034026893f1a5e1f4c3498c59129d004603089b8800f081c0038aac801f0134001891d0006007c0078003129e001e1a6800305be05dc10381690e22001c0d184490e3a065c14d80e3003a09c42df400f800601344b240038b6a259c00185b512a1000e2dd85bd0c2e18dc16f853d0f3e0084009834d0006016c10e800f00222dca009c5b5002500560d780168027) (q (ReplayFast.packedGroup 2 0x3400489d1000e2592004c00312390016001804d003d000e0308003122e0184001801b000a003c4af4005800600040084003800200340048113022a004c103800512d6002c31b861700062f3c0658957093e01844ae800b040e39d41ce877f024613b433b8663004600b449382c10091002600680130012) (ReplayFast.packedGroup 0 0x1402680010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29233 : (runProg 6 (evenMask 217) (s29233,get4 s29233 0) p29233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h40 h50 h64 h78 h84 h90 h91 h104 h107 h108 h110 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u114 := (R u50 Z2560 50)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have good : Claims4 f s29233 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4056 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,(R (R Z5092 u84 84) u91 91),Z875,Z875⟩,⟨(R u116 Z1860 116),Z5976,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2959 121),Z6952,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z194,(R Z4326 u91 91),Z194,Z194⟩,⟨Z1116,Z5276,Z1116,Z1116⟩,⟨Z2154,Z6252,Z2154,Z2154⟩,⟨(R u126 Z3293 126),Z7398,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4864 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R Z5423 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2425,Z6468,Z2425,Z2425⟩,⟨Z3525,(R (R (R (R Z7759 u28 28) u40 40) u104 104) u108 108),Z3525,Z3525⟩⟩,⟨⟨Z641,(R (R Z4979 u14 14) u78 78),Z641,Z641⟩,⟨Z1637,Z5627,Z1637,Z1637⟩,⟨(R u116 Z2700 116),Z6737,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4082 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R Z5126 u84 84),Z935,Z935⟩,⟨(R Z1921 u117 117),(R Z6016 u108 108),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7064 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z272 u14 14),Z4510,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u7 Z1145 7),(R (R Z5320 u90 90) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6311 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3331,(R (R Z7496 u40 40) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z4919 u14 14) u78 78) u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),(R Z5453 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2454,(R Z6534 u28 28),Z2454,Z2454⟩,Z3575⟩,⟨⟨(R u7 Z723 7),(R (R Z5002 u14 14) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5707,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u50 Z2777 50) 62),Z6780,(R u62 (R u50 Z2777 50) 62),(R u62 (R u50 Z2777 50) 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4114 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5174 u84 84) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),Z6100,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7103 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4738 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1193,(R Z5353 u90 90),Z1193,Z1193⟩,⟨Z2300,(R Z6362 u28 28),Z2300,Z2300⟩,⟨Z3385,(R (R Z7527 u28 28) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z551,(R (R (R Z4938 u14 14) u78 78) u90 90),Z551,Z551⟩,⟨(R u126 Z1535 126),(R Z5492 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2518 57),Z6600,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩,⟨⟨Z778,(R (R Z5034 u14 14) u78 78),Z778,Z778⟩,⟨(R u50 Z1728 50),Z5761,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R Z2849 u56 56),Z6805,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z5214 u91 91),Z1077,Z1077⟩,⟨(R Z2105 u43 43),Z6188,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3229,Z7203,Z3229,Z3229⟩⟩,⟨⟨(R u7 Z340 7),(R Z4787 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R Z5392 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2345 u110 110),Z6408,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3447,(R (R Z7613 u40 40) u104 104),Z3447,Z3447⟩⟩,⟨⟨Z589,(R (R (R Z4958 u14 14) u78 78) u91 91),Z589,Z589⟩,⟨Z1588,Z5540,Z1588,Z1588⟩,⟨Z2633,(R (R (R Z6676 u40 40) u104 104) u108 108),Z2633,Z2633⟩,Z3735⟩,⟨⟨(R u1 Z814 1),(R Z5063 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5831,Z1788,Z1788⟩,⟨(R u57 Z2942 57),(R (R Z6834 u40 40) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4061 u14 14) u78 78) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u50 Z882 50),(R (R Z5100 u84 84) u91 91),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1877,Z5986,Z1877,Z1877⟩,⟨(R u121 Z2964 121),(R Z6988 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4362 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,Z5290,Z1124,Z1124⟩,⟨(R (R Z2183 u108 108) u110 110),Z6268,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u126 Z3303 126),(R (R Z7439 u40 40) u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5429 u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2432 107),Z6484,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3547,(R (R Z7809 u40 40) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4984 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1644,Z5633,Z1644,Z1644⟩,⟨Z2722,(R Z6744 u108 108),Z2722,Z2722⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4091 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R (R Z5144 u84 84) u117 117),Z942,Z942⟩,⟨Z1930,Z6040,Z1930,Z1930⟩,⟨Z3071,(R (R Z7077 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z294 u78 78),Z4570,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1158 71),(R Z5330 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,Z6328,Z2253,Z2253⟩,⟨Z3341,Z7505,Z3341,Z3341⟩⟩,⟨⟨Z493,(R (R Z4923 u14 14) u78 78),Z493,Z493⟩,⟨Z1479,(R (R Z5460 u91 91) u117 117),Z1479,Z1479⟩,⟨Z2467,(R Z6548 u28 28),Z2467,Z2467⟩,Z3591⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5008 u14 14) u78 78) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z5716,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u50 Z2790 50) 62),(R Z6789 u108 108),(R u62 (R u50 Z2790 50) 62),(R u62 (R u50 Z2790 50) 62)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4119 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,(R Z5194 u90 90),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z6126,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7130 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4744 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1206 u56 56),(R Z5363 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2310,Z6368,Z2310,Z2310⟩,⟨Z3413,(R Z7542 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z559,(R (R (R Z4942 u14 14) u78 78) u90 90),Z559,Z559⟩,⟨Z1554,(R (R Z5505 u91 91) u117 117),Z1554,Z1554⟩,⟨(R u121 Z2548 121),Z6620,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨Z791,(R (R Z5040 u14 14) u78 78),Z791,Z791⟩,⟨Z1743,Z5769,Z1743,Z1743⟩,⟨(R u120 Z2860 120),(R (R Z6813 u40 40) u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3878⟩⟩,⟨⟨⟨Z160,(R (R Z4256 u90 90) u91 91),Z160,Z160⟩,⟨Z1088,Z5227,Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z6204,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3234 u64 64),Z7227,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4794 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z5398 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2354 62),Z6420,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3472,(R Z7663 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R Z596 u108 108),(R (R (R Z4964 u14 14) u78 78) u91 91),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1600 u91 91),Z5565,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2638 u52 52),(R Z6700 u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3754⟩,⟨⟨(R u65 Z840 65),(R (R Z5069 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1796 107),(R Z5849 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u57 Z2947 57),(R Z6852 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4066 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5107 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1893,Z5994,Z1893,Z1893⟩,⟨(R u57 Z3019 57),(R Z7018 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4392,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,Z5296,Z1128,Z1128⟩,⟨(R u107 Z2226 107),Z6284,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3317,(R (R Z7449 u28 28) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z450,(R (R (R Z4908 u14 14) u78 78) u84 84),Z450,Z450⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5436 u91 91),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2437,Z6500,Z2437,Z2437⟩,Z3563⟩,⟨⟨(R u7 Z707 7),(R (R Z4990 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1652,Z5652,Z1652,Z1652⟩,⟨Z2732,Z6751,Z2732,Z2732⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4095 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5152 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1957,Z6056,Z1957,Z1957⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7084,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z313 7),Z4670,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u71 Z1167 71),(R Z5339 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2257,Z6340,Z2257,Z2257⟩,⟨Z3357,Z7513,Z3357,Z3357⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4927 u14 14) u78 78),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1487,(R Z5471 u91 91),Z1487,Z1487⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6568 u28 28),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3609⟩,⟨⟨(R u71 Z746 71),(R (R Z5014 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),Z5730,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2818 126),(R Z6796 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4130 u84 84) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,(R Z5200 u90 90),Z1051,Z1051⟩,⟨(R u71 Z2021 71),Z6139,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3200 126),(R Z7148 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4750 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1217 120),(R Z5371 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2319,(R (R Z6382 u40 40) u104 104),Z2319,Z2319⟩,⟨Z3424,(R (R Z7558 u40 40) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1566,Z5514,Z1566,Z1566⟩,⟨(R u50 Z2579 50),(R (R Z6636 u40 40) u104 104),(R u50 Z2579 50),(R u50 Z2579 50)⟩,Z3677⟩,⟨⟨Z803,(R (R Z5050 u14 14) u78 78),Z803,Z803⟩,⟨Z1756,Z5782,Z1756,Z1756⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6822,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3882⟩⟩,⟨⟨⟨Z164,(R Z4282 u90 90),Z164,Z164⟩,⟨Z1103,Z5258,Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R (R Z6216 u40 40) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3257,(R Z7261 u108 108),Z3257,Z3257⟩⟩,⟨⟨(R Z386 u104 104),(R Z4822 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5408 u90 90) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2365 62),(R (R Z6432 u40 40) u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3505,(R Z7708 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z615,(R (R Z4968 u14 14) u78 78),Z615,Z615⟩,⟨(R Z1604 u91 91),(R Z5583 u117 117),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u116 Z2645 116),Z6720,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3762⟩,⟨⟨(R u65 Z849 65),(R (R Z5074 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z5956,Z1818,Z1818⟩,⟨(R u121 Z2951 121),(R (R (R Z6874 u40 40) u104 104) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4071 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,(R Z5117 u84 84),Z919,Z919⟩,⟨Z1899,Z6008,Z1899,Z1899⟩,⟨(R u57 Z3031 57),Z7042,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z266,Z4486,Z266,Z266⟩,⟨(R u7 Z1137 7),(R Z5309 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2233 107),Z6300,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3322,Z7489,Z3322,Z3322⟩⟩,⟨⟨(R Z463 u14 14),(R (R (R Z4913 u14 14) u78 78) u84 84),(R Z463 u14 14),(R Z463 u14 14)⟩,⟨Z1461,(R Z5442 u91 91),Z1461,Z1461⟩,⟨Z2441,(R (R Z6516 u40 40) u104 104),Z2441,Z2441⟩,Z3569⟩,⟨⟨(R u7 Z716 7),(R (R Z4997 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1658,Z5671,Z1658,Z1658⟩,⟨Z2741,(R (R Z6759 u40 40) u104 104),Z2741,Z2741⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4104 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R Z5167 u84 84),Z973,Z973⟩,⟨(R Z1975 u110 110),Z6080,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7096,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4734 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5347 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2261,Z6354,Z2261,Z2261⟩,⟨Z3376,(R Z7518 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z546,(R (R (R Z4933 u14 14) u78 78) u117 117),Z546,Z546⟩,⟨Z1497,(R (R Z5484 u91 91) u117 117),Z1497,Z1497⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z6582 u40 40) u104 104),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3615⟩,⟨⟨Z754,(R (R Z5020 u14 14) u78 78),Z754,Z754⟩,⟨Z1712,(R Z5743 u117 117),Z1712,Z1712⟩,⟨Z2839,Z6800,Z2839,Z2839⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4151 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5207 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2083,Z6172,Z2083,Z2083⟩,⟨(R u126 Z3206 126),Z7175,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4758 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1228 120),(R (R Z5378 u90 90) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2336,Z6392,Z2336,Z2336⟩,⟨Z3439,(R Z7588 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z578,(R (R (R Z4953 u14 14) u78 78) u91 91),Z578,Z578⟩,⟨Z1579,Z5520,Z1579,Z1579⟩,⟨(R (R u50 Z2585 50) u58 58),(R Z6660 u108 108),(R (R u50 Z2585 50) u58 58),(R (R u50 Z2585 50) u58 58)⟩,Z3712⟩,⟨⟨(R Z807 u78 78),(R (R Z5057 u84 84) u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1763 u114 114),(R Z5819 u117 117),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z2938 57),Z6830,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3886⟩⟩,⟨⟨⟨Z189,(R Z4313 u91 91),Z189,Z189⟩,⟨Z1110,Z5267,Z1110,Z1110⟩,⟨Z2140,Z6236,Z2140,Z2140⟩,⟨Z3261,Z7307,Z3261,Z3261⟩⟩,⟨⟨(R u1 Z396 1),Z4848,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1358,(R Z5417 u90 90),Z1358,Z1358⟩,⟨Z2409,Z6452,Z2409,Z2409⟩,⟨Z3519,(R Z7735 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4974 u14 14) u78 78),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5610,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z6731,Z2658,Z2658⟩,Z3778⟩,⟨⟨(R u65 Z856 65),(R (R Z5083 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,Z5964,Z1833,Z1833⟩,⟨(R u121 Z2955 121),Z6906,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4050 u14 14) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4058 u14 14) u78 78) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u50 Z877 50),(R (R Z5094 u84 84) u91 91),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5978,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2961 121),(R Z6955 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4330 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,Z5285,Z1119,Z1119⟩,⟨(R Z2157 u58 58),(R Z6256 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3294 126),Z7399,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4867,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R Z5424 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2427 u43 43),Z6472,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3531,(R (R (R Z7787 u40 40) u104 104) u108 108),Z3531,Z3531⟩⟩,⟨⟨Z644,(R (R Z4980 u14 14) u78 78),Z644,Z644⟩,⟨Z1638,(R Z5628 u117 117),Z1638,Z1638⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6738 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4083 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R Z5127 u84 84),Z938,Z938⟩,⟨(R Z1922 u117 117),Z6020,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z3055 121),Z7068,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z286,Z4534,Z286,Z286⟩,⟨(R u7 Z1146 7),(R (R Z5322 u90 90) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6312 u28 28),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3333,(R Z7497 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4920 u14 14) u78 78) u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1474,(R Z5454 u91 91),Z1474,Z1474⟩,⟨Z2455,(R Z6536 u28 28),Z2455,Z2455⟩,Z3577⟩,⟨⟨(R u7 Z725 7),(R (R Z5004 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),Z5712,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2780 62),Z6782,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4115 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5188 u84 84) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z6104,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7104,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4739 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,(R Z5356 u90 90),Z1203,Z1203⟩,⟨Z2302,(R Z6363 u28 28),Z2302,Z2302⟩,⟨Z3386,(R Z7530 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z553,(R (R (R Z4939 u14 14) u78 78) u90 90),Z553,Z553⟩,⟨(R u126 Z1541 126),(R (R Z5499 u91 91) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2521 57),(R (R Z6610 u40 40) u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3645⟩,⟨⟨(R Z779 u14 14),(R (R Z5035 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u50 Z1729 50),Z5763,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R Z2850 u56 56),(R Z6808 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4190 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5215 u91 91),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6192,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3231,Z7204,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z342 7),(R Z4789 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),(R (R Z5393 u90 90) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2346 u110 110),(R Z6412 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3469,(R (R (R Z7623 u40 40) u104 104) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z593,(R (R (R Z4959 u14 14) u78 78) u91 91),Z593,Z593⟩,⟨Z1589,Z5561,Z1589,Z1589⟩,⟨(R Z2634 u52 52),(R (R Z6678 u40 40) u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3737⟩,⟨⟨(R u1 Z817 1),(R Z5065 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u43 43),(R Z5833 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2944 57),(R Z6835 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4062 u14 14) u78 78) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u50 Z884 50),(R (R Z5101 u84 84) u91 91),(R u50 Z884 50),(R u50 Z884 50)⟩,⟨Z1879,Z5988,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7009,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4371,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,Z5291,Z1125,Z1125⟩,⟨(R (R Z2185 u108 108) u110 110),Z6272,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7440 u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5430 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2433 107),Z6492,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3548,(R (R (R Z7823 u40 40) u104 104) u108 108),Z3548,Z3548⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4986 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1646,(R Z5643 u117 117),Z1646,Z1646⟩,⟨Z2723,Z6745,Z2723,Z2723⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4092 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R Z5146 u84 84),Z943,Z943⟩,⟨Z1931,Z6044,Z1931,Z1931⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7078 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z4646,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1161 71),(R Z5333 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,(R (R Z6330 u40 40) u104 104),Z2254,Z2254⟩,⟨Z3351,Z7506,Z3351,Z3351⟩⟩,⟨⟨Z514,(R (R Z4924 u14 14) u78 78),Z514,Z514⟩,⟨Z1481,(R Z5466 u91 91),Z1481,Z1481⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R (R Z6550 u28 28) u40 40) u104 104),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3593⟩,⟨⟨(R u71 Z740 71),(R (R Z5010 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5725,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2792 62),Z6793,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4120 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R Z5196 u90 90),Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R Z6131 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3195 126),(R (R (R Z7132 u28 28) u40 40) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4746 u14 14) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1207 u56 56),(R Z5365 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2313,Z6370,Z2313,Z2313⟩,⟨Z3415,(R (R Z7547 u40 40) u104 104),Z3415,Z3415⟩⟩,⟨⟨Z561,(R (R (R Z4944 u14 14) u78 78) u90 90),Z561,Z561⟩,⟨Z1557,(R Z5508 u91 91),Z1557,Z1557⟩,⟨(R (R Z2556 u114 114) u117 117),Z6628,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3665⟩,⟨⟨Z794,(R (R Z5041 u14 14) u78 78),Z794,Z794⟩,⟨Z1749,Z5772,Z1749,Z1749⟩,⟨(R Z2877 u117 117),(R Z6814 u108 108),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3879⟩⟩,⟨⟨⟨Z161,(R Z4266 u90 90),Z161,Z161⟩,⟨Z1095,(R Z5231 u117 117),Z1095,Z1095⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6208,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3235 u64 64),(R (R Z7243 u40 40) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4797 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5399 u90 90) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u62 Z2356 62),Z6424,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3498,(R Z7669 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z597 u108 108),(R (R (R Z4965 u14 14) u78 78) u91 91),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1601 u91 91),(R Z5577 u117 117),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u116 Z2640 116),Z6708,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3756⟩,⟨⟨(R u65 Z843 65),(R Z5071 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1799 107),Z5852,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z6858 u40 40) u104 104),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4067 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5111 u84 84) u117 117),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1894,Z5996,Z1894,Z1894⟩,⟨(R u57 Z3020 57),Z7038,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z247,Z4467,Z247,Z247⟩,⟨Z1129,(R Z5303 u117 117),Z1129,Z1129⟩,⟨(R u107 Z2228 107),Z6292,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3318,(R (R Z7463 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z456,(R (R (R Z4909 u14 14) u78 78) u84 84),Z456,Z456⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5438 u91 91),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2438 107),Z6508,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3564⟩,⟨⟨(R u7 Z710 7),(R (R Z4992 u14 14) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1654,Z5658,Z1654,Z1654⟩,⟨Z2735,Z6753,Z2735,Z2735⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4096 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5153 u84 84) u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6060,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R Z3120 u108 108),(R Z7085 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z315 7),Z4706,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R Z5342 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2258,Z6348,Z2258,Z2258⟩,⟨Z3372,Z7515,Z3372,Z3372⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4929 u14 14) u78 78),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1490,(R Z5472 u91 91),Z1490,Z1490⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),Z6572,(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,Z3610⟩,⟨⟨(R u71 Z748 71),(R (R Z5016 u14 14) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R Z5734 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,Z6797,Z2825,Z2825⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4142 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,(R Z5201 u90 90),Z1054,Z1054⟩,⟨(R u71 Z2022 71),Z6140,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3201 126),(R (R Z7153 u40 40) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4751 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R Z5374 u90 90),Z1222,Z1222⟩,⟨Z2320,(R (R Z6383 u40 40) u104 104),Z2320,Z2320⟩,⟨Z3425,(R Z7578 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z573,(R (R (R Z4950 u14 14) u78 78) u90 90),Z573,Z573⟩,⟨Z1574,Z5516,Z1574,Z1574⟩,⟨(R (R (R u50 Z2581 50) u52 52) u58 58),Z6644,(R (R (R u50 Z2581 50) u52 52) u58 58),(R (R (R u50 Z2581 50) u52 52) u58 58)⟩,Z3703⟩,⟨⟨Z804,(R (R (R Z5052 u14 14) u78 78) u117 117),Z804,Z804⟩,⟨(R Z1759 u114 114),(R Z5784 u117 117),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6825 u108 108),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z3883⟩⟩,⟨⟨⟨Z166,(R Z4286 u90 90),Z166,Z166⟩,⟨Z1104,Z5261,Z1104,Z1104⟩,⟨(R u121 Z2128 121),(R Z6220 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3258,(R (R Z7273 u40 40) u104 104),Z3258,Z3258⟩⟩,⟨⟨Z387,Z4839,Z387,Z387⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5410 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2401,(R Z6436 u108 108),Z2401,Z2401⟩,⟨Z3509,(R (R Z7713 u40 40) u104 104),Z3509,Z3509⟩⟩,⟨⟨Z618,(R (R Z4969 u14 14) u78 78),Z618,Z618⟩,⟨(R Z1605 u91 91),Z5586,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u116 Z2646 116),Z6723,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3763⟩,⟨⟨(R u65 Z851 65),(R (R Z5078 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,Z5958,Z1820,Z1820⟩,⟨(R u121 Z2952 121),(R (R Z6896 u40 40) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4072 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R Z5122 u84 84),Z922,Z922⟩,⟨Z1902,(R (R Z6010 u40 40) u104 104),Z1902,Z1902⟩,⟨(R u57 Z3033 57),(R Z7043 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z268 u14 14),Z4494,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1139 7),Z5312,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2234 107),Z6304,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3323,(R Z7491 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z470,(R (R (R Z4914 u14 14) u78 78) u84 84),Z470,Z470⟩,⟨(R Z1469 u30 30),(R Z5444 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2444 107),(R Z6520 u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3570⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4998 u14 14) u78 78) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z5692,Z1659,Z1659⟩,⟨Z2743,(R Z6760 u108 108),Z2743,Z2743⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4106 u14 14) u78 78) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z976,(R (R Z5168 u84 84) u117 117),Z976,Z976⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z6082 u40 40) u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R Z5348 u90 90) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2262,Z6356,Z2262,Z2262⟩,⟨Z3378,(R Z7522 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z547,(R (R Z4935 u14 14) u78 78),Z547,Z547⟩,⟨Z1498,(R Z5486 u91 91),Z1498,Z1498⟩,⟨(R (R (R Z2506 u104 104) u108 108) u110 110),(R (R Z6584 u40 40) u104 104),(R (R (R Z2506 u104 104) u108 108) u110 110),(R (R (R Z2506 u104 104) u108 108) u110 110)⟩,Z3616⟩,⟨⟨Z758,(R (R Z5029 u14 14) u78 78),Z758,Z758⟩,⟨(R u50 Z1720 50),(R Z5748 u117 117),(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2842,(R (R Z6801 u40 40) u104 104),Z2842,Z2842⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4152 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5208 u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2089 57),Z6176,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),Z7189,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4768 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R Z5380 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2339,Z6400,Z2339,Z2339⟩,⟨Z3443,(R (R (R Z7592 u28 28) u40 40) u104 104),Z3443,Z3443⟩⟩,⟨⟨Z580,(R (R (R Z4954 u14 14) u78 78) u91 91),Z580,Z580⟩,⟨Z1581,Z5527,Z1581,Z1581⟩,⟨(R (R (R u50 Z2586 50) u52 52) u58 58),Z6664,(R (R (R u50 Z2586 50) u52 52) u58 58),(R (R (R u50 Z2586 50) u52 52) u58 58)⟩,Z3713⟩,⟨⟨(R Z808 u78 78),(R (R Z5058 u84 84) u91 91),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1764 u114 114),Z5821,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u57 Z2939 57),Z6831,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z3898 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4316 u91 91),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1112,Z5272,Z1112,Z1112⟩,⟨Z2141,Z6240,Z2141,Z2141⟩,⟨Z3263,Z7308,Z3263,Z3263⟩⟩,⟨⟨(R u1 Z398 1),Z4849,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1359,(R Z5418 u91 91),Z1359,Z1359⟩,⟨Z2411,(R Z6456 u28 28),Z2411,Z2411⟩,⟨Z3521,(R (R Z7737 u28 28) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z625,(R (R (R Z4975 u14 14) u78 78) u117 117),Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5612,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z6733,Z2665,Z2665⟩,Z3780⟩,⟨⟨Z859,(R (R Z5086 u84 84) u90 90),Z859,Z859⟩,⟨(R u116 Z1847 116),Z5968,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2956 121),Z6918,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4051 u14 14) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4059 u14 14) u78 78) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z878,(R (R Z5095 u84 84) u91 91),Z878,Z878⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨(R u121 Z2962 121),(R Z6972 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4342 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,Z5287,Z1121,Z1121⟩,⟨(R Z2159 u58 58),Z6260,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7400,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4884,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1366 u28 28),(R Z5426 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2428 107),(R (R Z6476 u40 40) u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3534,(R (R Z7798 u40 40) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4981 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1640,Z5630,Z1640,Z1640⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),Z6739,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4084 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R Z5128 u84 84),Z940,Z940⟩,⟨(R Z1923 u117 117),Z6028,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7069,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z289,Z4546,Z289,Z289⟩,⟨(R u7 Z1148 7),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6316,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3337,Z7501,Z3337,Z3337⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4921 u14 14) u78 78) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1476,(R Z5457 u91 91),Z1476,Z1476⟩,⟨Z2458,(R Z6538 u28 28),Z2458,Z2458⟩,Z3579⟩,⟨⟨(R u71 Z733 71),(R (R Z5005 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1678 1),(R Z5713 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2781 62),(R Z6783 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4116 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5192 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z6112,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3181 62),Z7107,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4741 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1204 u56 56),(R (R Z5359 u90 90) u117 117),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2304,(R Z6364 u28 28),Z2304,Z2304⟩,⟨Z3388,Z7539,Z3388,Z3388⟩⟩,⟨⟨Z555,(R (R (R Z4940 u14 14) u78 78) u90 90),Z555,Z555⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5502 u91 91),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u57 Z2522 57),(R (R Z6612 u40 40) u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3647⟩,⟨⟨(R Z780 u14 14),(R (R Z5037 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1739,Z5766,Z1739,Z1739⟩,⟨(R u120 Z2856 120),Z6809,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4206,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,Z5222,Z1082,Z1082⟩,⟨(R u121 Z2115 121),(R Z6196 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3232 u64 64),(R Z7205 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4791 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R Z5395 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2347,Z6414,Z2347,Z2347⟩,⟨Z3470,(R Z7639 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R Z594 u108 108),(R (R (R Z4961 u14 14) u78 78) u91 91),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1594,(R Z5562 u117 117),Z1594,Z1594⟩,⟨(R Z2635 u52 52),(R (R Z6680 u40 40) u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3738⟩,⟨⟨(R u1 Z821 1),(R Z5066 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1790 u43 43),(R Z5834 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2945 57),(R (R (R Z6843 u28 28) u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z3990 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4063 u14 14) u78 78) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5103 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1885,(R Z5990 u28 28),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7012 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4384,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,Z5293,Z1126,Z1126⟩,⟨(R Z2187 u110 110),(R (R Z6276 u40 40) u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7444 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5433 u91 91),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u107 Z2434 107),(R Z6496 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3550,(R (R (R Z7843 u40 40) u104 104) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z651,(R (R (R Z4987 u14 14) u78 78) u117 117),Z651,Z651⟩,⟨Z1649,(R Z5648 u117 117),Z1649,Z1649⟩,⟨Z2726,Z6749,Z2726,Z2726⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4093 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5149 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1945 u40 40),Z6048,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7082,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z296,Z4654,Z296,Z296⟩,⟨(R u71 Z1163 71),(R (R Z5336 u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2255,(R (R Z6332 u40 40) u104 104),Z2255,Z2255⟩,⟨Z3352,(R Z7508 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4925 u14 14) u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1484,(R Z5468 u91 91),Z1484,Z1484⟩,⟨(R Z2477 u64 64),(R (R (R Z6552 u28 28) u40 40) u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3594⟩,⟨⟨(R u71 Z742 71),(R (R Z5011 u14 14) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5727,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6794,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4126 u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R Z5197 u90 90),Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z6134,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3197 126),(R (R Z7133 u28 28) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4747 u14 14) u78 78) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R Z5366 u90 90),Z1210,Z1210⟩,⟨Z2316,Z6376,Z2316,Z2316⟩,⟨Z3417,(R Z7548 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z564,(R (R (R Z4945 u14 14) u78 78) u90 90),Z564,Z564⟩,⟨Z1560,Z5511,Z1560,Z1560⟩,⟨(R u50 Z2567 50),Z6632,(R u50 Z2567 50),(R u50 Z2567 50)⟩,Z3668⟩,⟨⟨Z801,(R (R (R Z5047 u14 14) u78 78) u117 117),Z801,Z801⟩,⟨Z1751,Z5773,Z1751,Z1751⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6818,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3880⟩⟩,⟨⟨⟨Z162,(R Z4270 u90 90),Z162,Z162⟩,⟨(R Z1097 u30 30),Z5237,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6212,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3247,(R Z7244 u108 108),Z3247,Z3247⟩⟩,⟨⟨(R u71 Z366 71),(R Z4798 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1296,(R Z5401 u90 90),Z1296,Z1296⟩,⟨(R u62 Z2360 62),Z6428,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3501,Z7705,Z3501,Z3501⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4966 u14 14) u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1602 u91 91),Z5580,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u116 Z2642 116),Z6717,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3759⟩,⟨⟨(R u65 Z845 65),(R Z5072 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1808 107),(R Z5865 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2949 121),(R Z6859 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4068 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5113 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1897,Z5998,Z1897,Z1897⟩,⟨(R u57 Z3022 57),Z7039,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z259,Z4474,Z259,Z259⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2230 107),Z6294,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3319,(R (R Z7469 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z460,(R (R (R Z4910 u14 14) u78 78) u84 84),Z460,Z460⟩,⟨Z1447,(R (R Z5439 u91 91) u117 117),Z1447,Z1447⟩,⟨(R u107 Z2439 107),Z6512,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3566⟩,⟨⟨(R u7 Z713 7),(R (R Z4994 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1655,Z5665,Z1655,Z1655⟩,⟨Z2738,(R Z6754 u28 28),Z2738,Z2738⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4101 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z969 u91 91),(R Z5155 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6068,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3124,(R Z7091 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z316 7),Z4730,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z5344 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2259,Z6350,Z2259,Z2259⟩,⟨Z3373,Z7516,Z3373,Z3373⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4930 u14 14) u78 78),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1495,(R Z5481 u91 91),Z1495,Z1495⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),Z6576,(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,Z3613⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5736,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2836,Z6798,Z2836,Z2836⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4149 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,(R Z5203 u90 90),Z1070,Z1070⟩,⟨(R u71 Z2023 71),(R (R Z6150 u40 40) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3203 126),(R (R (R Z7163 u40 40) u104 104) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4752 u84 84) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1223 120),(R Z5375 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2332,(R (R Z6384 u40 40) u104 104),Z2332,Z2332⟩,⟨Z3427,Z7581,Z3427,Z3427⟩⟩,⟨⟨Z575,(R (R (R Z4951 u14 14) u78 78) u90 90),Z575,Z575⟩,⟨Z1577,(R Z5517 u117 117),Z1577,Z1577⟩,⟨(R (R (R u50 Z2582 50) u52 52) u58 58),Z6652,(R (R (R u50 Z2582 50) u52 52) u58 58),(R (R (R u50 Z2582 50) u52 52) u58 58)⟩,Z3707⟩,⟨⟨(R Z805 u78 78),(R (R (R Z5053 u14 14) u78 78) u117 117),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1761 u114 114),(R Z5785 u117 117),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6828,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z3884⟩⟩,⟨⟨⟨Z185,(R Z4294 u90 90),Z185,Z185⟩,⟨Z1105,(R Z5264 u117 117),Z1105,Z1105⟩,⟨Z2136,Z6224,Z2136,Z2136⟩,⟨Z3259,(R (R (R Z7283 u40 40) u104 104) u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u1 Z389 1),Z4842,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5413 u90 90) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2403,Z6440,Z2403,Z2403⟩,⟨Z3512,(R Z7714 u108 108),Z3512,Z3512⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4971 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R u116 Z2647 116),Z6724,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3775⟩,⟨⟨(R u65 Z853 65),(R (R Z5080 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,Z5960,Z1822,Z1822⟩,⟨(R u121 Z2953 121),Z6903,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4074 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R (R Z5123 u84 84) u117 117),Z926,Z926⟩,⟨Z1919,(R (R Z6012 u40 40) u104 104),Z1919,Z1919⟩,⟨(R u121 Z3045 121),Z7044,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4498 u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1141 7),(R (R Z5317 u90 90) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6308,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3325,Z7493,Z3325,Z3325⟩⟩,⟨⟨Z481,(R (R (R Z4916 u14 14) u78 78) u84 84),Z481,Z481⟩,⟨(R Z1470 u30 30),(R Z5447 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2446 107),Z6524,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3572⟩,⟨⟨(R u7 Z720 7),(R (R Z5000 u14 14) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z5698 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2744,Z6765,Z2744,Z2744⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4107 u14 14) u78 78) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z982,(R Z5170 u84 84),Z982,Z982⟩,⟨Z1977,(R (R Z6084 u40 40) u104 104),Z1977,Z1977⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7100,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R Z5350 u90 90),Z1182,Z1182⟩,⟨Z2295,Z6358,Z2295,Z2295⟩,⟨Z3382,(R Z7524 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z548,(R (R Z4936 u14 14) u78 78),Z548,Z548⟩,⟨Z1499,(R Z5487 u91 91),Z1499,Z1499⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z6588 u108 108),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3619⟩,⟨⟨Z768,(R (R Z5031 u14 14) u78 78),Z768,Z768⟩,⟨(R u50 Z1724 50),(R Z5749 u117 117),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2843,(R Z6802 u108 108),Z2843,Z2843⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5211 u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2093 57),Z6180,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7192 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4784 u90 90) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R Z5381 u90 90),Z1235,Z1235⟩,⟨(R Z2342 u110 110),Z6404,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3445,(R (R Z7607 u40 40) u104 104),Z3445,Z3445⟩⟩,⟨⟨Z584,(R (R (R Z4955 u14 14) u78 78) u91 91),Z584,Z584⟩,⟨Z1582,Z5531,Z1582,Z1582⟩,⟨Z2613,Z6672,Z2613,Z2613⟩,Z3715⟩,⟨⟨(R Z810 u78 78),(R Z5059 u84 84),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1765,Z5822,Z1765,Z1765⟩,⟨(R u57 Z2940 57),Z6832,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z3974 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4319 u91 91),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1113,(R Z5273 u117 117),Z1113,Z1113⟩,⟨Z2149,Z6244,Z2149,Z2149⟩,⟨(R u126 Z3291 126),Z7309,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4861,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1362 u28 28),(R Z5420 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2415,Z6460,Z2415,Z2415⟩,⟨Z3522,(R (R (R Z7749 u28 28) u40 40) u104 104),Z3522,Z3522⟩⟩,⟨⟨Z637,(R (R Z4977 u14 14) u78 78),Z637,Z637⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5615,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6734,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3782⟩,⟨⟨Z864,(R (R Z5087 u84 84) u90 90),Z864,Z864⟩,⟨Z1848,Z5972,Z1848,Z1848⟩,⟨(R u121 Z2957 121),Z6947,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4052 u14 14) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4060 u14 14) u78 78) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u50 Z879 50),(R (R Z5097 u84 84) u91 91),(R u50 Z879 50),(R u50 Z879 50)⟩,⟨Z1874,Z5984,Z1874,Z1874⟩,⟨(R u121 Z2963 121),(R Z6978 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4350 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R Z5288 u117 117),Z1123,Z1123⟩,⟨(R Z2161 u58 58),Z6264,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3302 126),Z7412,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4900 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1439,(R (R Z5427 u91 91) u117 117),Z1439,Z1439⟩,⟨Z2430,(R Z6480 u108 108),Z2430,Z2430⟩,⟨Z3545,(R (R (R Z7808 u40 40) u104 104) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4983 u14 14) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1643,Z5631,Z1643,Z1643⟩,⟨Z2720,(R (R Z6743 u40 40) u104 104),Z2720,Z2720⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4089 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,(R Z5138 u84 84),Z941,Z941⟩,⟨Z1924,Z6036,Z1924,Z1924⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7072 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z292,Z4562,Z292,Z292⟩,⟨(R u7 Z1149 7),(R (R Z5326 u90 90) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2241 107),Z6324,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3339,Z7503,Z3339,Z3339⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z4922 u14 14) u78 78) u91 91),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1478,(R Z5459 u91 91),Z1478,Z1478⟩,⟨Z2461,(R Z6544 u28 28),Z2461,Z2461⟩,Z3589⟩,⟨⟨(R u71 Z736 71),(R (R Z5007 u14 14) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z5715,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u50 Z2789 50) 62),(R (R Z6788 u40 40) u104 104),(R u62 (R u50 Z2789 50) 62),(R u62 (R u50 Z2789 50) 62)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4118 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,(R (R Z5193 u90 90) u91 91),Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z6114,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3191 62),(R Z7124 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4743 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u56 56),(R Z5361 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2308,Z6366,Z2308,Z2308⟩,⟨Z3390,(R (R Z7541 u40 40) u104 104),Z3390,Z3390⟩⟩,⟨⟨Z557,(R (R (R Z4941 u14 14) u78 78) u90 90),Z557,Z557⟩,⟨Z1553,(R (R Z5504 u91 91) u117 117),Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R Z6614 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3651⟩,⟨⟨Z783,(R (R (R Z5038 u14 14) u78 78) u117 117),Z783,Z783⟩,⟨Z1740,Z5767,Z1740,Z1740⟩,⟨(R u120 Z2859 120),Z6811,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3877⟩⟩,⟨⟨⟨Z141,(R (R Z4254 u90 90) u91 91),Z141,Z141⟩,⟨Z1083,Z5224,Z1083,Z1083⟩,⟨(R u121 Z2117 121),Z6200,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3233 u64 64),(R Z7223 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4792 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R Z5396 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2351 62),Z6416,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3471,Z7660,Z3471,Z3471⟩⟩,⟨⟨(R Z595 u108 108),(R (R (R (R Z4962 u14 14) u78 78) u91 91) u117 117),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1595,Z5564,Z1595,Z1595⟩,⟨(R Z2637 u52 52),(R (R Z6688 u40 40) u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3739⟩,⟨⟨(R u1 Z823 1),(R Z5068 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),Z5837,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2946 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4064 u14 14) u78 78) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5105 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1888,(R Z5992 u28 28),Z1888,Z1888⟩,⟨Z3018,(R (R Z7017 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4390,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R Z5294 u117 117),Z1127,Z1127⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6280 u108 108),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R u126 Z3306 126),(R Z7447 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z440,(R (R (R Z4907 u14 14) u78 78) u84 84),Z440,Z440⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5435 u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2435,Z6498,Z2435,Z2435⟩,⟨Z3551,(R (R (R Z7845 u40 40) u104 104) u108 108),Z3551,Z3551⟩⟩,⟨⟨Z705,(R (R Z4989 u14 14) u78 78),Z705,Z705⟩,⟨Z1650,(R Z5649 u117 117),Z1650,Z1650⟩,⟨Z2731,Z6750,Z2731,Z2731⟩,Z3805⟩⟩,⟨⟨⟨Z35,(R (R Z4094 u14 14) u78 78),Z35,Z35⟩,⟨(R Z966 u84 84),(R Z5150 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1949,Z6052,Z1949,Z1949⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7083,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4666,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R Z5338 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2256,(R Z6336 u108 108),Z2256,Z2256⟩,⟨Z3353,(R Z7512 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4926 u14 14) u78 78),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1485,(R (R Z5469 u91 91) u117 117),Z1485,Z1485⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6560 u28 28),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3596⟩,⟨⟨(R u71 Z745 71),(R (R Z5013 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5728 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6795,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4128 u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1050,(R Z5198 u90 90),Z1050,Z1050⟩,⟨(R u71 Z2019 71),Z6136,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3199 126),(R Z7141 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4749 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1212 120),(R (R Z5369 u90 90) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2318,Z6380,Z2318,Z2318⟩,⟨Z3422,(R (R (R Z7557 u40 40) u104 104) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4947 u14 14) u78 78) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1564,Z5513,Z1564,Z1564⟩,⟨(R u50 Z2570 50),(R (R Z6634 u40 40) u104 104),(R u50 Z2570 50),(R u50 Z2570 50)⟩,Z3675⟩,⟨⟨Z802,(R (R Z5049 u14 14) u78 78),Z802,Z802⟩,⟨Z1753,(R Z5779 u117 117),Z1753,Z1753⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6821,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3881⟩⟩,⟨⟨⟨Z163,(R Z4274 u90 90),Z163,Z163⟩,⟨(R Z1102 u30 30),(R Z5254 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6214 u40 40) u104 104),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3254,(R (R Z7253 u28 28) u108 108),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4809 u91 91) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5402 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2362 62),(R (R Z6430 u40 40) u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3503,(R (R Z7707 u40 40) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z599,(R (R Z4967 u14 14) u78 78),Z599,Z599⟩,⟨Z1603,(R Z5582 u117 117),Z1603,Z1603⟩,⟨(R u116 Z2644 116),Z6719,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3760⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,(R Z5871 u117 117),Z1814,Z1814⟩,⟨(R u121 Z2950 121),(R (R Z6864 u40 40) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4070 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5114 u84 84),Z917,Z917⟩,⟨Z1898,Z6004,Z1898,Z1898⟩,⟨(R u57 Z3029 57),Z7040,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z263,Z4482,Z263,Z263⟩,⟨(R u7 Z1135 7),(R Z5308 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2232 107),Z6296,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3321,(R (R (R Z7479 u40 40) u104 104) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4911 u14 14) u78 78) u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1459,(R Z5441 u91 91),Z1459,Z1459⟩,⟨(R u107 Z2440 107),(R (R Z6514 u40 40) u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3568⟩,⟨⟨(R u7 Z714 7),(R (R Z4995 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1656,Z5667,Z1656,Z1656⟩,⟨Z2740,Z6755,Z2740,Z2740⟩,Z3822⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4103 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,(R Z5156 u84 84),Z971,Z971⟩,⟨(R (R Z1974 u104 104) u110 110),Z6076,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7092,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4733 u14 14) u78 78) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z5345 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2260,Z6352,Z2260,Z2260⟩,⟨Z3375,(R (R Z7517 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4932 u14 14) u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1496,(R Z5483 u91 91),Z1496,Z1496⟩,⟨(R (R Z2503 u108 108) u110 110),Z6580,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3614⟩,⟨⟨(R u71 Z751 71),(R (R Z5019 u14 14) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),Z5737,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2837,Z6799,Z2837,Z2837⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4150 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5206 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2024 u104 104),(R (R Z6152 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3204 126),(R (R Z7164 u40 40) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z334,(R (R Z4753 u84 84) u91 91),Z334,Z334⟩,⟨(R u120 Z1224 120),(R Z5377 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2334,(R Z6386 u108 108),Z2334,Z2334⟩,⟨Z3428,(R Z7584 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z577,(R (R (R Z4952 u14 14) u78 78) u91 91),Z577,Z577⟩,⟨Z1578,Z5519,Z1578,Z1578⟩,⟨(R (R (R u50 Z2584 50) u52 52) u58 58),(R (R Z6656 u40 40) u104 104),(R (R (R u50 Z2584 50) u52 52) u58 58),(R (R (R u50 Z2584 50) u52 52) u58 58)⟩,Z3708⟩,⟨⟨(R Z806 u78 78),(R (R Z5056 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1762 u114 114),Z5788,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6829 u28 28),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,Z3885⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4306 u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1108,Z5266,Z1108,Z1108⟩,⟨Z2138,Z6232,Z2138,Z2138⟩,⟨Z3260,Z7294,Z3260,Z3260⟩⟩,⟨⟨(R u1 Z392 1),(R Z4845 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,(R (R Z5414 u90 90) u117 117),Z1352,Z1352⟩,⟨Z2404,Z6448,Z2404,Z2404⟩,⟨Z3515,(R (R (R Z7723 u40 40) u104 104) u108 108),Z3515,Z3515⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4972 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1614,Z5609,Z1614,Z1614⟩,⟨(R u116 Z2649 116),(R Z6727 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3776⟩,⟨⟨(R u65 Z854 65),(R (R Z5081 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z5962,Z1827,Z1827⟩,⟨(R u121 Z2954 121),Z6905,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4049 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4080 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,(R Z5125 u84 84),Z932,Z932⟩,⟨(R Z1920 u117 117),(R Z6014 u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3046 121),(R Z7049 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z270,Z4506,Z270,Z270⟩,⟨(R u7 Z1143 7),(R (R Z5319 u90 90) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6310 u28 28),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3326,Z7494,Z3326,Z3326⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1471 u30 30),(R Z5452 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2451,Z6532,Z2451,Z2451⟩,Z3574⟩,⟨⟨(R u7 Z722 7),(R (R Z5001 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1668 1),(R Z5704 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2772,Z6779,Z2772,Z2772⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4108 u14 14) u78 78) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5171 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),Z6092,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z7102 u40 40) u104 104),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4737 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1187,(R Z5351 u90 90),Z1187,Z1187⟩,⟨Z2299,Z6360,Z2299,Z2299⟩,⟨Z3384,(R (R (R Z7526 u28 28) u40 40) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z550,(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),Z550,Z550⟩,⟨(R u126 Z1530 126),(R Z5489 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z6592,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3620⟩,⟨⟨Z777,(R (R (R Z5032 u14 14) u78 78) u117 117),Z777,Z777⟩,⟨(R u50 Z1726 50),Z5752,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R Z2848 u56 56),Z6803,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z5212 u91 91),Z1076,Z1076⟩,⟨(R u57 Z2102 57),Z6184,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3211,(R Z7198 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z339 7),(R Z4785 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R Z5390 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2344 u110 110),Z6406,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3446,(R Z7608 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z586,(R (R (R Z4956 u14 14) u78 78) u91 91),Z586,Z586⟩,⟨Z1583,(R Z5538 u117 117),Z1583,Z1583⟩,⟨Z2632,(R (R (R Z6674 u40 40) u104 104) u108 108),Z2632,Z2632⟩,Z3733⟩,⟨⟨Z811,(R Z5062 u84 84),Z811,Z811⟩,⟨(R Z1787 u43 43),(R Z5828 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2941 57),Z6833,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z3976 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4322 u91 91),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1114,Z5275,Z1114,Z1114⟩,⟨Z2151,Z6248,Z2151,Z2151⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z7338 u40 40) u104 104),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4863,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R Z5421 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2423 u43 43),Z6464,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3524,(R (R Z7750 u28 28) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z638,(R (R Z4978 u14 14) u78 78),Z638,Z638⟩,⟨Z1633,Z5616,Z1633,Z1633⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6735,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3783⟩,⟨⟨(R u50 Z873 50),(R (R Z5088 u84 84) u91 91),(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R u116 Z1854 116),Z5974,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2958 121),Z6950,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4055 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29233 ok29233)
