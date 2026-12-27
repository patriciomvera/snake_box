import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s24488 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150620972045170425880) (lf 57349) (lf 57349)) (node (lf 11879702695) (lf 1008916274136809530) (lf 11879702695) (lf 11879702695)) (node (lf 15101272217) (lf 101164465848332) (lf 15101272217) (lf 15101272217)) (lf 3350935)) (node (node (lf 900803497552822404) (lf 136352864600136) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35738356244535) (lf 1117002666804592712) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214782563847118798886) (lf 891809490222497840) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3187075)) (node (node (lf 13745439023113) (lf 9150485875051465343020) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182341) (lf 1103500665357533196) (lf 125908377182341) (lf 125908377182341)) (lf 2007157) (lf 105562176487482)) (node (node (lf 15235113123) (lf 1026937269984591924) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 1103490773510832196) (lf 7449862223) (lf 7449862223)) (lf 3547567) (lf 7084324427007554584600))) (node (node (node (lf 1597573) (lf 12214255668) (lf 1597573) (lf 1597573)) (node (lf 12953460909) (lf 1026943867054456890) (lf 12953460909) (lf 12953460909)) (node (lf 6510321741) (lf 972878684514615316) (lf 6510321741) (lf 6510321741)) (lf 3244363)) (node (node (lf 13758734477) (lf 126458870415456) (lf 13758734477) (lf 13758734477)) (node (lf 175926223028272) (lf 112158642618444) (lf 175926223028272) (lf 175926223028272)) (node (lf 1621361843598295112) (lf 999917876880851032) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 10201653272)) (node (node (lf 1270031589404983306) (lf 1008900881645305900) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15503777987) (lf 134701985955862) (lf 15503777987) (lf 15503777987)) (lf 2040055) (lf 1035933476472012864)) (node (node (lf 10847144907794593103878) (lf 954863182198292534) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1843401) (lf 828743704423596040) (lf 1843401) (lf 1843401)) (lf 3195157) (lf 83569997676568))) (node (node (node (lf 1409392645) (lf 116560447045686) (lf 1409392645) (lf 1409392645)) (node (lf 34638307581975) (lf 7822338327135587500096) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843423) (lf 12348882966) (lf 1843423) (lf 1843423)) (lf 3440993)) (node (node (lf 1695903) (lf 900814488306352172) (lf 1695903) (lf 1695903)) (node (lf 4765294659) (lf 1026943868799320160) (lf 4765294659) (lf 4765294659)) (lf 69826438324327) (lf 425995)) (node (node (lf 4228112411) (lf 1026920777309929524) (lf 4228112411) (lf 4228112411)) (node (lf 110514274869385) (lf 134701181108260) (lf 110514274869385) (lf 110514274869385)) (lf 1153058410180837560) (lf 1035944471588290644)) (node (node (lf 783720904639398026) (lf 900819988146356278) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311307415701) (lf 7969786148149640167432) (lf 119311307415701) (lf 119311307415701)) (lf 3195173) (lf 1008889885857628184))) (node (node (node (lf 188423) (lf 1032250) (lf 188423) (lf 188423)) (node (lf 136901614297241) (lf 1026926276613275712) (lf 136901614297241) (lf 136901614297241)) (node (lf 55531981545509) (lf 972878685722574886) (lf 55531981545509) (lf 55531981545509)) (lf 3244399)) (node (node (lf 10182981044251920580612) (lf 954857684640153644) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97926090784102505085681668) (lf 1103475376321282056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 974931) (lf 100064618266676)) (node (node (lf 1581209) (lf 105560230330420) (lf 1581209) (lf 1581209)) (node (lf 1679437) (lf 134702523875376) (lf 1679437) (lf 1679437)) (lf 2105593) (lf 136348771008632)) (node (node (lf 792728653582860428) (lf 1008906380545622070) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287332377) (lf 6124985642184786214924) (lf 53332287332377) (lf 53332287332377)) (lf 3375413) (lf 900803496814116888)))) (node (node (node (node (lf 548869) (lf 100067101294636) (lf 548869) (lf 548869)) (node (lf 12819226795) (lf 109959619084346) (lf 12819226795) (lf 12819226795)) (node (lf 123709622493385) (lf 101165002047508) (lf 123709622493385) (lf 123709622493385)) (lf 3522881)) (node (node (lf 352267) (lf 125358016593996) (lf 352267) (lf 352267)) (node (lf 69823216705591) (lf 954875278302806092) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407143297191) (lf 972881985465417790) (lf 131407143297191) (lf 131407143297191)) (lf 3416479)) (node (node (lf 1261056275853246472) (lf 8412634126500250615852) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 8412670170696942895236) (lf 134700106694676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 958517) (lf 7114014731)) (node (node (lf 55528894341157) (lf 1026943867054456884) (lf 55528894341157) (lf 55528894341157)) (node (lf 1958095) (lf 1103512763743715396) (lf 1958095) (lf 1958095)) (lf 3227913) (lf 8412490000317058220056))) (node (node (node (lf 1204363) (lf 13690830900) (lf 1204363) (lf 1204363)) (node (lf 3959857203) (lf 123153758814266) (lf 3959857203) (lf 3959857203)) (node (lf 15101321375) (lf 882786897804951572) (lf 15101321375) (lf 15101321375)) (lf 3490125)) (node (node (lf 647185) (lf 126459138850916) (lf 647185) (lf 647185)) (node (lf 12953575613) (lf 1008922871877861460) (lf 12953575613) (lf 12953575613)) (node (lf 109412288176133265261609034) (lf 7969885260326791331908) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 819738704125280280)) (node (node (lf 1269907) (lf 1026915280154820652) (lf 1269907) (lf 1269907)) (node (lf 48933166964805) (lf 16442523670) (lf 48933166964805) (lf 48933166964805)) (lf 2023607) (lf 105562176995392)) (node (node (lf 127005875298467) (lf 100062672142390) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933972369429) (lf 7969660047360073564168) (lf 48933972369429) (lf 48933972369429)) (lf 3162391) (lf 7084369463003828371480))) (node (node (node (lf 4630814725) (lf 12214681654) (lf 4630814725) (lf 4630814725)) (node (lf 101717107957927) (lf 9150503900445091135552) (lf 101717107957927) (lf 101717107957927)) (node (lf 2105569) (lf 118754235842582) (lf 2105569) (lf 2105569)) (lf 3424613)) (node (node (lf 3288473613) (lf 1026915279751774252) (lf 3288473613) (lf 3288473613)) (node (lf 13356277955) (lf 123153758896224) (lf 13356277955) (lf 13356277955)) (lf 13503584176538181550126) (lf 12885426187)) (node (node (lf 6375858207) (lf 112155286782004) (lf 6375858207) (lf 6375858207)) (node (lf 13490495625) (lf 134702523793446) (lf 13490495625) (lf 13490495625)) (lf 1007725) (lf 1117015861950873696)) (node (node (lf 1417261) (lf 8265060179407863906358) (lf 1417261) (lf 1417261)) (node (lf 134154714382484) (lf 909828288926007304) (lf 134154714382484) (lf 134154714382484)) (lf 3260711) (lf 7822284261949826400280))) (node (node (node (lf 1368199) (lf 123158187999296) (lf 1368199) (lf 1368199)) (node (lf 136351858475160) (lf 8265096218100487585864) (lf 136351858475160) (lf 136351858475160)) (node (lf 107598678058756990325784612) (lf 882796793409601574) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3482023)) (node (node (lf 14295408787) (lf 1116987273641410604) (lf 14295408787) (lf 14295408787)) (node (lf 125907571876035) (lf 1103489669972656136) (lf 125907571876035) (lf 125907571876035)) (lf 1007667) (lf 136347495333899)) (node (node (lf 1335331) (lf 1008916274136809524) (lf 1335331) (lf 1335331)) (node (lf 12249124504285601103884) (lf 1103500667773452336) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 2105537) (lf 10201022488)) (node (node (lf 1433647) (lf 1035927978309894198) (lf 1433647) (lf 1433647)) (node (lf 66526963769417) (lf 7010429357724455305228) (lf 66526963769417) (lf 66526963769417)) (lf 3506485) (lf 8486421091800106762264)))) (node (node (node (node (lf 286739) (lf 112161729380396) (lf 286739) (lf 286739)) (node (lf 16040583343) (lf 1035940071326974010) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930377) (lf 7010510426915794632724) (lf 136904298930377) (lf 136904298930377)) (lf 3162439)) (node (node (lf 1400971) (lf 13691240524) (lf 1400971) (lf 1400971)) (node (lf 106115691372703) (lf 1008918473831350348) (lf 106115691372703) (lf 106115691372703)) (node (lf 1071983720075411622) (lf 972885284000301124) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539325)) (node (node (lf 101715094446217) (lf 918828890439909420) (lf 101715094446217) (lf 101715094446217)) (node (lf 56629748359235) (lf 1103475377126588436) (lf 56629748359235) (lf 56629748359235)) (lf 2023543) (lf 9060728890)) (node (node (lf 125905692565637) (lf 1117018059967332404) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972615) (lf 1103500669518282826) (lf 14966972615) (lf 14966972615)) (lf 3195149) (lf 774702707247513624))) (node (node (node (lf 1597587) (lf 15435874356) (lf 1597587) (lf 1597587)) (node (lf 12282388643) (lf 126452293746746) (lf 12282388643) (lf 12282388643)) (node (lf 53332690051161) (lf 8781541973183208931348) (lf 53332690051161) (lf 53332690051161)) (lf 3424597)) (node (node (lf 81605370723245044590002182) (lf 15435907174) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953575601) (lf 9150611997831264501844) (lf 12953575601) (lf 12953575601)) (node (lf 109412288176132714901618730) (lf 7969903275824812474438) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 954846692946640920)) (node (node (lf 10403094669) (lf 9150620983040286703660) (lf 10403094669) (lf 10403094669)) (node (lf 48933166964745) (lf 1103478676735262756) (lf 48933166964745) (lf 48933166964745)) (lf 1693419988264583256) (lf 1035937874518523976)) (node (node (lf 1035927981061849222) (lf 7822284278442500816950) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51133264076869) (lf 891787497707847688) (lf 51133264076869) (lf 51133264076869)) (lf 3293463) (lf 8412535036313332006936))) (node (node (node (lf 13221568645) (lf 13422362682) (lf 13221568645) (lf 13221568645)) (node (lf 855785096552530086) (lf 9150539929242110165056) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 7181492323) (lf 101166076461092) (lf 7181492323) (lf 7181492323)) (lf 3457383)) (node (node (lf 1812111379) (lf 7084369473998944649260) (lf 1812111379) (lf 1812111379)) (node (lf 15235342531) (lf 125352782151780) (lf 15235342531) (lf 15235342531)) (lf 131407076245678) (lf 15033491552)) (node (node (lf 12819095707) (lf 126450682773556) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 1103490771497566246) (lf 1663051) (lf 1663051)) (lf 2105533) (lf 125352782102539)) (node (node (lf 59926403964965) (lf 8412670160794827784246) (lf 59926403964965) (lf 59926403964965)) (node (lf 135254830153926) (lf 7305793433487435923464) (lf 135254830153926) (lf 135254830153926)) (lf 3195179) (lf 864774699795087384))) (node (node (node (lf 9739988966106397196292) (lf 136352327729216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11585104751532957909034) (lf 954873080621727816) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1099004218327990436) (lf 882806693443436586) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3252619)) (node (node (lf 954846693886673028) (lf 7822284272944942678060) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 117111747322053) (lf 1103463281961631756) (lf 117111747322053) (lf 117111747322053)) (lf 111830139851395718072385586) (lf 864791193073483830)) (node (node (lf 11208532131) (lf 109959619084340) (lf 11208532131) (lf 11208532131)) (node (lf 13758931085) (lf 134703463465030) (lf 13758931085) (lf 13758931085)) (lf 3252619) (lf 116558433779736)) (node (node (lf 7449485359) (lf 954868679756480570) (lf 7449485359) (lf 7449485359)) (node (lf 12691792317210304249880) (lf 7969660049559096819724) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3522871) (lf 8486457120597125791768)))) (node (node (node (node (lf 1106053) (lf 126455380754476) (lf 1106053) (lf 1106053)) (node (lf 1369129474381430800) (lf 1026937269984591930) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1818778) (lf 7305703368091958116372) (lf 1818778) (lf 1818778)) (lf 3293511)) (node (node (lf 9887797105876965343236) (lf 14227947604) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105565935485086) (lf 9150611993433217990732) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731273498697) (lf 972886383511928902) (lf 57731273498697) (lf 57731273498697)) (lf 3441023)) (node (node (lf 14564139161) (lf 9150539918246993887276) (lf 14564139161) (lf 14564139161)) (node (lf 12027736546106405347334) (lf 1103490770289606676) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 8523800679) (lf 954868679756480523)) (node (node (lf 1026915284114751620) (lf 136347495776308) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695945) (lf 828739306377019400) (lf 1695945) (lf 1695945)) (lf 3260687) (lf 954846689523826712))) (node (node (node (lf 872488965) (lf 12214288438) (lf 872488965) (lf 872488965)) (node (lf 1387172460461703188) (lf 8265042170506912530496) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 193520556818520) (lf 101166210138134) (lf 193520556818520) (lf 193520556818520)) (lf 3277145)) (node (node (lf 1302663) (lf 1032298) (lf 1302663) (lf 1302663)) (node (lf 17248559289) (lf 116556689129556) (lf 17248559289) (lf 17248559289)) (node (lf 7315693645) (lf 999907975907491910) (lf 7315693645) (lf 7315693645)) (lf 1116976279532273688)) (node (node (lf 1548429) (lf 1116987274044571692) (lf 1548429) (lf 1548429)) (node (lf 57729259970569) (lf 1103489671851704356) (lf 57729259970569) (lf 57729259970569)) (lf 1153058410315284696) (lf 109959619084299)) (node (node (lf 58827831877675) (lf 864791191127326774) (lf 58827831877675) (lf 58827831877675)) (node (lf 102762974726248130400632852) (lf 828753600028393480) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162395) (lf 864774695634288664))) (node (node (node (lf 13221666949) (lf 15301640250) (lf 13221666949) (lf 13221666949)) (node (lf 1107989974287311014) (lf 1008911876761583680) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15504007363) (lf 855785095410728998) (lf 15504007363) (lf 15504007363)) (lf 3391851)) (node (node (lf 12013756563) (lf 819749697295401004) (lf 12013756563) (lf 12013756563)) (node (lf 46734412161093) (lf 1103463281693196296) (lf 46734412161093) (lf 46734412161093)) (lf 2105521) (lf 16644137080)) (node (node (lf 1581215) (lf 918839882200645684) (lf 1581215) (lf 1581215)) (node (lf 13893214411) (lf 1103478677137915946) (lf 13893214411) (lf 13893214411)) (lf 14093884496544902529118) (lf 136347495776267)) (node (node (lf 97318390292621) (lf 8412724203990356328502) (lf 97318390292621) (lf 97318390292621)) (node (lf 16510599366) (lf 972852293282758664) (lf 16510599366) (lf 16510599366)) (lf 3178801) (lf 8412616101106624823320))) (node (node (node (lf 9740205143287027277830) (lf 123158724870216) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12953559213) (lf 1008916276150272072) (lf 12953559213) (lf 12953559213)) (node (lf 61029942616103) (lf 855785096081817648) (lf 61029942616103) (lf 61029942616103)) (lf 3449251)) (node (node (lf 10256632912558071889926) (lf 864785693569187884) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 125907571875973) (lf 134702523580428) (lf 125907571875973) (lf 125907571875973)) (lf 2023651) (lf 954863185621057590)) (node (node (lf 11476983971) (lf 1035940071326974004) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 134706147819630) (lf 6375989323) (lf 6375989323)) (lf 3326211) (lf 10201415704)) (node (node (lf 4228243495) (lf 105560230330426) (lf 4228243495) (lf 4228243495)) (node (lf 16711885013) (lf 828753600296828940) (lf 16711885013) (lf 16711885013)) (lf 3473723) (lf 8486511163792654336024))))) (node (node (node (node (node (lf 90117) (lf 1035911485635477528) (lf 90117) (lf 90117)) (node (lf 12819243183) (lf 1026930672914726970) (lf 12819243183) (lf 12819243183)) (node (lf 16711885001) (lf 7969885229540465754124) (lf 16711885001) (lf 16711885001)) (lf 3375425)) (node (node (lf 109961364447366) (lf 13422805064) (lf 109961364447366) (lf 109961364447366)) (node (lf 69823350956091) (lf 109959619362888) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407143526599) (lf 972874283515314224) (lf 131407143526599) (lf 131407143526599)) (lf 3219847)) (node (node (lf 48929945346069) (lf 900814491930394668) (lf 48929945346069) (lf 48929945346069)) (node (lf 8412670172896167502018) (lf 1103503963892465676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 991349) (lf 105557411708939)) (node (node (lf 8338730055520019054755) (lf 1035944469373550644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695947) (lf 1103500669115629636) (lf 1695947) (lf 1695947)) (lf 3383707) (lf 7379472332187444281368))) (node (node (node (lf 1204359) (lf 475188) (lf 1204359) (lf 1204359)) (node (lf 105564995961004) (lf 1035951066443415610) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241820749) (lf 101165002719252) (lf 6241820749) (lf 6241820749)) (lf 3293515)) (node (node (lf 918828891447050372) (lf 15033253984) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 21475369022) (lf 1117004866230616140) (lf 21475369022) (lf 21475369022)) (node (lf 61030211084363) (lf 118759604682840) (lf 61030211084363) (lf 61030211084363)) (lf 10201686040)) (node (node (lf 10404224882845061103626) (lf 9150593961442522431532) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15503843527) (lf 16443179030) (lf 15503843527) (lf 15503843527)) (lf 16712130743) (lf 105560230330379)) (node (node (lf 10847144912193109417990) (lf 1008906378532044854) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 123159128408264) (lf 7231790284410349322248) (lf 123159128408264) (lf 123159128408264)) (lf 3227925) (lf 1116976278525083672))) (node (node (node (lf 2483134469) (lf 123157516910646) (lf 2483134469) (lf 2483134469)) (node (lf 11437512784544503578662) (lf 8265060184905422045248) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17248821471) (lf 107759119400982) (lf 17248821471) (lf 17248821471)) (lf 3490145)) (node (node (lf 1695919) (lf 918828887084269612) (lf 1695919) (lf 1695919)) (node (lf 5033730115) (lf 1035951066711900256) (lf 5033730115) (lf 5033730115)) (lf 69826438324303) (lf 1138740)) (node (node (lf 6375596059) (lf 100064014286900) (lf 6375596059) (lf 6375596059)) (node (lf 14564270279) (lf 1103512761596231716) (lf 14564270279) (lf 14564270279)) (lf 1040507) (lf 1117009264881107028)) (node (node (lf 95669055742090) (lf 9150485880549023481910) (lf 95669055742090) (lf 95669055742090)) (node (lf 134154915848388) (lf 855785093397463048) (lf 134154915848388) (lf 134154915848388)) (lf 3260709) (lf 1026904284635545624))) (node (node (node (lf 319495) (lf 109964048269376) (lf 319495) (lf 319495)) (node (lf 105565532897432) (lf 9150620994035402981440) (lf 105565532897432) (lf 105565532897432)) (node (lf 57731139018789) (lf 999900283486847014) (lf 57731139018789) (lf 57731139018789)) (lf 3285391)) (node (node (lf 83418980840614172431630340) (lf 1026915279751823404) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97926681079912863791333380) (lf 1103478674856214536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 974899) (lf 105557411659787)) (node (node (lf 1843353) (lf 1116998268757737524) (lf 1843353) (lf 1843353)) (node (lf 42336231399437) (lf 1103486374122078256) (lf 42336231399437) (lf 42336231399437)) (lf 17249018081) (lf 94568200896536)) (node (node (lf 846773498580123788) (lf 1026920777712959542) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 66526426865737) (lf 6272559594774731063308) (lf 66526426865737) (lf 66526426865737)) (lf 3391797) (lf 7822338305145354944536)))) (node (node (node (node (lf 155659) (lf 11543199788) (lf 155659) (lf 155659)) (node (lf 16040452267) (lf 954875276826345530) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930389) (lf 891794094777614356) (lf 136904298930389) (lf 136904298930389)) (lf 3547567)) (node (node (lf 614411) (lf 126457528238156) (lf 614411) (lf 614411)) (node (lf 69823216705567) (lf 9150539935839179931724) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805189808295) (lf 104465953521726) (lf 135805189808295) (lf 135805189808295)) (lf 3441021)) (node (node (lf 10268876937) (lf 8486421102795223040044) (lf 10268876937) (lf 10268876937)) (node (lf 8412670172895966150788) (lf 1103466581033435156) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2040053) (lf 136348502523962)) (node (node (lf 55528894275589) (lf 1035951066443415604) (lf 55528894275589) (lf 55528894275589)) (node (lf 13893198023) (lf 1103500669249847366) (lf 13893198023) (lf 13893198023)) (lf 3260681) (lf 8486276976612030644248))) (node (node (node (lf 1335435) (lf 14227767348) (lf 1335435) (lf 1335435)) (node (lf 3557187619) (lf 125351439925306) (lf 3557187619) (lf 3557187619)) (node (lf 1827023) (lf 7453376399873705295892) (lf 1827023) (lf 1827023)) (lf 3342675)) (node (node (lf 385055) (lf 15301689444) (lf 385055) (lf 385055)) (node (lf 106115691389105) (lf 9150593983432754987092) (lf 106115691389105) (lf 106115691389105)) (node (lf 109412288176133265261609002) (lf 891820485338775620) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 864774700399067160)) (node (node (lf 1269909) (lf 9150611975841031946284) (lf 1269909) (lf 1269909)) (node (lf 57729259987013) (lf 134702523695130) (lf 57729259987013) (lf 57729259987013)) (lf 2039929) (lf 105561572507659)) (node (node (lf 127005875364007) (lf 1116992771199549494) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995625029) (lf 8191020976244990836744) (lf 51132995625029) (lf 51132995625029)) (lf 3211543) (lf 7379517368183718068248))) (node (node (node (lf 9463472261) (lf 136351656640566) (lf 9463472261) (lf 9463472261)) (node (lf 105015777091751) (lf 8265096213702441074752) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859683) (lf 828753601236353050) (lf 1859683) (lf 1859683)) (lf 3457381)) (node (node (lf 3288473609) (lf 1116987273641361452) (lf 3288473609) (lf 3288473609)) (node (lf 13624713411) (lf 1117015861346893920) (lf 13624713411) (lf 13624713411)) (lf 110621361574202983892762670) (lf 13422878792)) (node (node (lf 1302683) (lf 116553870164020) (lf 1302683) (lf 1302683)) (node (lf 119310502109321) (lf 101166210834470) (lf 119310502109321) (lf 119310502109321)) (lf 893021) (lf 123154363039840)) (node (node (lf 26941055131685) (lf 8412634131997808754742) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967054535) (lf 972878683709308936) (lf 14967054535) (lf 14967054535)) (lf 3309863) (lf 8265006119719660945432))) (node (node (node (lf 1630343) (lf 125357211287616) (lf 1630343) (lf 1630343)) (node (lf 1116998273120780440) (lf 8412670170690432434248) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 107598678076771388835266596) (lf 7969885243834116915238) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359091)) (node (node (lf 14295441557) (lf 94566456180780) (lf 14295441557) (lf 14295441557)) (node (lf 117111747289283) (lf 1103490769484300296) (lf 117111747289283) (lf 117111747289283)) (lf 811091) (lf 136348770959412)) (node (node (lf 2617548835) (lf 1026930672914726964) (lf 2617548835) (lf 2617548835)) (node (lf 13758980293) (lf 134701986414640) (lf 13758980293) (lf 13758980293)) (lf 3187075) (lf 105563317338136)) (node (node (lf 3288719403) (lf 100064014712886) (lf 3288719403) (lf 3288719403)) (node (lf 53332287234073) (lf 7231790286609372577804) (lf 53332287234073) (lf 53332287234073)) (lf 3522869) (lf 9150503878454858579992)))) (node (node (node (node (lf 548883) (lf 116559775957036) (lf 548883) (lf 548883)) (node (lf 8781505959783715651750) (lf 112157300195386) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9150593986187708924056) (lf 7305658332095684329492) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3211591)) (node (node (lf 1663115) (lf 123159530176596) (lf 1663115) (lf 1663115)) (node (lf 864796144030826654) (lf 9150593979034708475980) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1108012517094375590) (lf 999906881764573252) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359103)) (node (node (lf 119309428007061) (lf 8265096202707324796972) (lf 119309428007061) (lf 119309428007061)) (node (lf 12027628456416746422278) (lf 134702523645972) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 8523817079) (lf 900825487650652224)) (node (node (lf 94569074278532) (lf 125352782102580) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714439) (lf 134703731245130) (lf 16040714439) (lf 16040714439)) (lf 3244301) (lf 819738698689445912))) (node (node (node (lf 1597603) (lf 868404) (lf 1597603) (lf 1597603)) (node (lf 12282388627) (lf 8456585274) (lf 12282388627) (lf 12282388627)) (node (lf 1585320401457348696) (lf 909808495569223700) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473749)) (node (node (lf 1302667) (lf 136354877866086) (lf 1302667) (lf 1302667)) (node (lf 17248559295) (lf 1026937271729553492) (lf 17248559295) (lf 17248559295)) (node (lf 7315742821) (lf 909835983359918150) (lf 7315742821) (lf 7315742821)) (lf 1008889888475185176)) (node (node (lf 12684845205) (lf 1035922480751755308) (lf 12684845205) (lf 12684845205)) (node (lf 57729259986953) (lf 134702523777060) (lf 57729259986953) (lf 57729259986953)) (lf 1693419988130267224) (lf 109960223342664)) (node (node (lf 1035927981531652230) (lf 8265006136212335362102) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51133264076821) (lf 972852292208476168) (lf 51133264076821) (lf 51133264076821)) (lf 3326231) (lf 8486322012608304431128))) (node (node (node (lf 11074117765) (lf 13690830906) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651925158) (lf 954868682575216704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504023779) (lf 972867686445547556) (lf 15504023779) (lf 15504023779)) (lf 3309929)) (node (node (lf 5570207763) (lf 7527091331768779194412) (lf 5570207763) (lf 5570207763)) (node (lf 15235375299) (lf 136347898544234) (lf 15235375299) (lf 15235375299)) (lf 2105583) (lf 15436144742)) (node (node (lf 14966579355) (lf 136347495383092) (lf 14966579355) (lf 14966579355)) (node (lf 12175202411205714526218) (lf 1103500667102363686) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2007229) (lf 126452897759334)) (node (node (lf 26941055082509) (lf 954863183674900534) (lf 26941055082509) (lf 26941055082509)) (node (lf 14899937478) (lf 7969876220142187741192) (lf 14899937478) (lf 14899937478)) (lf 3244331) (lf 7527172385566955733016))) (node (node (node (lf 79791760533807327459983364) (lf 12885934144) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11585104751532957909018) (lf 8412724213885960978504) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134155788124324) (lf 101166479114282) (lf 134155788124324) (lf 134155788124324)) (lf 3375481)) (node (node (lf 30238650343447) (lf 8265006130714777223212) (lf 30238650343447) (lf 30238650343447)) (node (lf 125907840344261) (lf 1103472078054785036) (lf 125907840344261) (lf 125907840344261)) (lf 2023669) (lf 864791188308672523)) (node (node (lf 11476967587) (lf 954875276826345524) (lf 11476967587) (lf 11476967587)) (node (lf 112713499443340) (lf 134703731900490) (lf 112713499443340) (lf 112713499443340)) (lf 3260675) (lf 123155503644696)) (node (node (lf 3154468903) (lf 1008911876090232890) (lf 3154468903) (lf 3154468903)) (node (lf 12691900403601361141784) (lf 8191020978444014092300) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3359035) (lf 954846691000483864)))) (node (node (node (node (lf 1138821) (lf 11543593004) (lf 1138821) (lf 1138821)) (node (lf 106114751783085) (lf 116555346772026) (lf 106114751783085) (lf 106114751783085)) (node (lf 14899822746) (lf 792714905257377812) (lf 14899822746) (lf 14899822746)) (lf 3342663)) (node (node (lf 81000834017446539126980612) (lf 136353669906516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 864796144030826654) (lf 1026932873683042380) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66527500755017) (lf 108864000032838) (lf 66527500755017) (lf 66527500755017)) (lf 3506559)) (node (node (lf 119309428007049) (lf 954857687458938924) (lf 119309428007049) (lf 119309428007049)) (node (lf 12027736546106338197510) (lf 1103500665894404116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8523800631) (lf 1008911876090232843)) (node (node (lf 125355869642884) (lf 8456585268) (lf 125355869642884) (lf 125355869642884)) (node (lf 1843407) (lf 7305541231908302716936) (lf 1843407) (lf 1843407)) (lf 3293455) (lf 1008889885857579032))) (node (node (node (lf 1409359877) (lf 105565330604086) (lf 1409359877) (lf 1409359877)) (node (lf 11363716796102272647188) (lf 900825485704495168) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 193520556802136) (lf 104465953177622) (lf 193520556802136) (lf 193520556802136)) (lf 3342681)) (node (node (lf 1433735) (lf 16644030584) (lf 1433735) (lf 1433735)) (node (lf 17248559281) (lf 1117009264277127252) (lf 17248559281) (lf 17248559281)) (node (lf 7315693613) (lf 972888577166475338) (lf 7315693613) (lf 7315693613)) (lf 83571944439832)) (node (node (lf 103364428988556) (lf 900819985864507444) (lf 103364428988556) (lf 103364428988556)) (node (lf 57730333745161) (lf 1103490771363348516) (lf 57730333745161) (lf 57730333745161)) (lf 1153058410315284664) (lf 1117004867103031372)) (node (node (lf 90067113590792198824411146) (lf 9150449851752004452406) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974708232082422267924) (lf 7969741112153366380552) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3195163) (lf 900803493190123544))) (node (node (node (lf 13221798021) (lf 15435874362) (lf 13221798021) (lf 13221798021)) (node (lf 1107989974220161190) (lf 9150593972437638709312) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15504007331) (lf 882806693175001126) (lf 15504007331) (lf 15504007331)) (lf 3441003)) (node (node (lf 97866870849683) (lf 819749698637578284) (lf 97866870849683) (lf 97866870849683)) (node (lf 55530505183301) (lf 134699301388296) (lf 55530505183301) (lf 55530505183301)) (lf 17181819056) (lf 1032203)) (node (node (lf 12953313433) (lf 954868679756480564) (lf 12953313433) (lf 12953313433)) (node (lf 13758980291) (lf 134702523826218) (lf 13758980291) (lf 13758980291)) (lf 14093884496544902529086) (lf 136348770959466)) (node (node (lf 95119232770189) (lf 8486511180285328752694) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777753) (lf 666609712141336588) (lf 1777753) (lf 1777753)) (lf 3211569) (lf 8486403077401597247512))) (node (node (node (lf 83572078723204) (lf 125357748158536) (lf 83572078723204) (lf 83572078723204)) (node (lf 1581245) (lf 9150611991234194735176) (lf 1581245) (lf 1581245)) (node (lf 57731273252903) (lf 101166881767472) (lf 57731273252903) (lf 57731273252903)) (lf 3473785)) (node (node (lf 10256632915856673923078) (lf 9150449846254446313516) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 125908377247941) (lf 1103489670241091596) (lf 125908377247941) (lf 125908377247941)) (lf 2023603) (lf 1026920777309929483)) (node (node (lf 12013854883) (lf 1117004865827602484) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 1103489673596534846) (lf 7449731147) (lf 7449731147)) (lf 3416479) (lf 136349643374616)) (node (node (lf 7449468967) (lf 1116998268757737530) (lf 7449468967) (lf 7449468967)) (node (lf 14564368537) (lf 828755799320117260) (lf 14564368537) (lf 14564368537)) (lf 3522875) (lf 1008889886529028120))))) (node (node (node (node (node (lf 155653) (lf 1116976278928293912) (lf 155653) (lf 155653)) (node (lf 16040468655) (lf 109958276907066) (lf 16040468655) (lf 16040468655)) (node (lf 14564270233) (lf 891789699013197836) (lf 14564270233) (lf 14564270233)) (lf 3408193)) (node (node (lf 106507) (lf 116561923440716) (lf 106507) (lf 106507)) (node (lf 69823350956087) (lf 1117002667207360584) (lf 69823350956087) (lf 69823350956087)) (node (lf 127008828350631) (lf 882809992917844030) (lf 127008828350631) (lf 127008828350631)) (lf 3375485)) (node (node (lf 48929945346057) (lf 7822338316140471222316) (lf 48929945346057) (lf 48929945346057)) (node (lf 7822338331541218279556) (lf 134699570495500) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 958565) (lf 109960223064122)) (node (node (lf 1351717) (lf 1117009263874179124) (lf 1351717) (lf 1351717)) (node (lf 1695943) (lf 1103503967650562116) (lf 1695943) (lf 1695943)) (lf 3178761) (lf 7822194189957278826520))) (node (node (node (lf 1335431) (lf 12885426228) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 123152416636986) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 7305766418486741418004) (lf 1826911) (lf 1826911)) (lf 3440973)) (node (node (lf 253969) (lf 136354475212896) (lf 253969) (lf 253969)) (node (lf 21475369008) (lf 8412724220483030745172) (lf 21475369008) (lf 21475369008)) (node (lf 61030076801099) (lf 1071975470918910040) (lf 61030076801099) (lf 61030076801099)) (lf 83571943833624)) (node (node (lf 10671579283) (lf 1008900882987483180) (lf 10671579283) (lf 10671579283)) (node (lf 8486430125394151096454) (lf 134703328296982) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023655) (lf 1116998269764829248)) (node (node (lf 88859811120685952352403462) (lf 1026920777309962294) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1522262859110170642) (lf 7305577260705321746440) (lf 1522262859110170642) (lf 1522262859110170642)) (lf 3277077) (lf 83571339853848))) (node (node (node (lf 2483200005) (lf 125356540198966) (lf 2483200005) (lf 2483200005)) (node (lf 11437512784544503578646) (lf 8412634137495366893632) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17248821465) (lf 972886377069330454) (lf 17248821465) (lf 17248821465)) (lf 3514795)) (node (node (lf 927837191354269830) (lf 954857684640104492) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 5570601027) (lf 1035951068054077536) (lf 5570601027) (lf 5570601027)) (lf 13503516619794991923246) (lf 475147)) (node (node (lf 4228112407) (lf 105557411708980) (lf 4228112407) (lf 4228112407)) (node (lf 13490512009) (lf 1103478676869480486) (lf 13490512009) (lf 13490512009)) (lf 1007723) (lf 116557293273172)) (node (node (lf 94569476931722) (lf 900819989488533558) (lf 94569476931722) (lf 94569476931722)) (node (lf 134154915848340) (lf 882806691161735176) (lf 134154915848340) (lf 134154915848340)) (lf 3162407) (lf 83571339903000))) (node (node (node (lf 581639) (lf 112163071557696) (lf 581639) (lf 581639)) (node (lf 136352328261814) (lf 1116998268758081600) (lf 136352328261814) (lf 136352328261814)) (node (lf 107598678076773038304280644) (lf 101166210678822) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309935)) (node (node (lf 10268876947) (lf 1035922479140782124) (lf 10268876947) (lf 10268876947)) (node (lf 97926681115941660810297348) (lf 134702523547656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1007715) (lf 125351036878859)) (node (node (lf 1843393) (lf 105561572507700) (lf 1843393) (lf 1843393)) (node (lf 59928551661581) (lf 1103489672657010736) (lf 59928551661581) (lf 59928551661581)) (lf 17249018049) (lf 10200973336)) (node (node (lf 846771849111306380) (lf 1026920779055136822) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972287513) (lf 6493920523659648335884) (lf 48933972287513) (lf 48933972287513)) (lf 3424565) (lf 8265060162915189489688)))) (node (node (node (node (lf 286731) (lf 105564659515436) (lf 286731) (lf 286731)) (node (lf 12819226791) (lf 1008918473160097850) (lf 12819226791) (lf 12819226791)) (node (lf 123709622493337) (lf 81370839957524) (lf 123709622493337) (lf 123709622493337)) (lf 3195205)) (node (node (lf 1155211) (lf 13691076684) (lf 1155211) (lf 1155211)) (node (lf 96114251522628260181950494) (lf 954875279644983372) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1108016365720846534) (lf 891820490707484740) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473789)) (node (node (lf 12416393365) (lf 918828889097732140) (lf 12416393365) (lf 12416393365)) (node (lf 8412670172896167501956) (lf 1103472078591655956) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2007269) (lf 136347495383051)) (node (node (lf 10773348923200854310916) (lf 1117015860944044084) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14966972619) (lf 134703462809670) (lf 14966972619) (lf 14966972619)) (lf 3293449) (lf 774702705905336344))) (node (node (node (lf 1597579) (lf 15033172020) (lf 1597579) (lf 1597579)) (node (lf 3557187603) (lf 125352782102586) (lf 3557187603) (lf 3557187603)) (node (lf 1826975) (lf 7969885233938512265236) (lf 1826975) (lf 1826975)) (lf 3375445)) (node (node (lf 647199) (lf 136354743648356) (lf 647199) (lf 647199)) (node (lf 12953575609) (lf 1008922873220038740) (lf 12953575609) (lf 12953575609)) (node (lf 109412288176133265261412394) (lf 972885278631592004) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 864774695634010123)) (node (node (lf 1269901) (lf 1026915281496997932) (lf 1269901) (lf 1269901)) (node (lf 40136939708425) (lf 1103473179177041956) (lf 40136939708425) (lf 40136939708425)) (lf 13872496543863466164312) (lf 954873081225707592)) (node (node (lf 819750800901554310) (lf 100064014319670) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132995624981) (lf 666607518621007880) (lf 51132995624981) (lf 51132995624981)) (lf 3227927) (lf 7822239225953552613400))) (node (node (node (lf 10000343173) (lf 12214845494) (lf 10000343173) (lf 10000343173)) (node (lf 135802102669479) (lf 8412670166292385923136) (lf 135802102669479) (lf 135802102669479)) (node (lf 6913040483) (lf 828753601907441700) (lf 6913040483) (lf 6913040483)) (lf 3506533)) (node (node (lf 1204243) (lf 94566456131628) (lf 1204243) (lf 1204243)) (node (lf 15235326147) (lf 1035953267077333092) (lf 15235326147) (lf 15235326147)) (lf 16040911055) (lf 14228185172)) (node (node (lf 1564831) (lf 123151745237044) (lf 1564831) (lf 1564831)) (node (lf 14564270217) (lf 1103486373450989606) (lf 14564270217) (lf 14564270217)) (lf 1711434936395595868) (lf 1035953267681312868)) (node (node (lf 26941055131661) (lf 918834386655871030) (lf 26941055131661) (lf 26941055131661)) (node (lf 16577716441) (lf 101164197412872) (lf 16577716441) (lf 16577716441)) (lf 3326247) (lf 8412580072309605793816))) (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (node (lf 136352328261784) (lf 954873079279550536) (lf 136352328261784) (lf 136352328261784)) (node (lf 134155788370116) (lf 891803992664358950) (lf 134155788370116) (lf 134155788370116)) (lf 3391859)) (node (node (lf 117108257235077) (lf 7379562415175108132908) (lf 117108257235077) (lf 117108257235077)) (node (lf 125907840311491) (lf 1103500665089097736) (lf 125907840311491) (lf 125907840311491)) (lf 811059) (lf 9329164340)) (node (node (lf 2885984291) (lf 109958276907060) (lf 2885984291) (lf 2885984291)) (node (lf 13758980237) (lf 134702926594110) (lf 13758980237) (lf 13758980237)) (lf 3195139) (lf 109961363914776)) (node (node (lf 3288719399) (lf 1116992771602710582) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769369) (lf 7305577262904345001996) (lf 66526963769369) (lf 66526963769369)) (lf 3359031) (lf 8265096191712208519192)))) (node (node (node (node (lf 548899) (lf 123156845821996) (lf 548899) (lf 548899)) (node (lf 1450033) (lf 1117004865827602490) (lf 1450033) (lf 1450033)) (node (lf 14966939803) (lf 747678908983590932) (lf 14966939803) (lf 14966939803)) (lf 3227975)) (node (node (lf 1155085) (lf 125358553464916) (lf 1155085) (lf 1155085)) (node (lf 105565935550638) (lf 1008918475173527628) (lf 105565935550638) (lf 105565935550638)) (node (lf 1108016365720617126) (lf 107764488405060) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3383707)) (node (node (lf 12416393353) (lf 8412670155297269645356) (lf 12416393353) (lf 12416393353)) (node (lf 98531217785703672605851654) (lf 1103486372243030036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121147495) (lf 918839886160166976)) (node (node (lf 125355869642914) (lf 1117019159478976564) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040845519) (lf 134704670769240) (lf 16040845519) (lf 16040845519)) (lf 3162383) (lf 83566776451096))) (node (node (node (lf 7158066364012550996100) (lf 16643981364) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140480991253) (lf 136347898544186) (lf 29140480991253) (lf 29140480991253)) (node (lf 1585320401457348696) (lf 972858890352525332) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490133)) (node (node (lf 1433739) (lf 15436071014) (lf 1433739) (lf 1433739)) (node (lf 12953559225) (lf 1035944470984310868) (lf 12953559225) (lf 12953559225)) (node (lf 7315742797) (lf 8191327255104513048646) (lf 7315742797) (lf 7315742797)) (lf 1026904286984699928)) (node (node (lf 1220749) (lf 1116987273641803820) (lf 1220749) (lf 1220749)) (node (lf 57730333745221) (lf 101166076616740) (lf 57730333745221) (lf 57730333745221)) (lf 136905775325369) (lf 1117002667811340360)) (node (node (lf 8486322024707295297670) (lf 8412580088802280210486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933972254741) (lf 74773770190856) (lf 48933972254741) (lf 48933972254741)) (lf 3424537) (lf 819738702179123224))) (node (node (node (lf 13221601413) (lf 14227767354) (lf 13221601413) (lf 13221601413)) (node (lf 1107989974287311026) (lf 8412724209487914467392) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15369789635) (lf 828755801064947750) (lf 15369789635) (lf 15369789635)) (lf 3342697)) (node (node (lf 1812127763) (lf 7822239236948668891180) (lf 1812127763) (lf 1812127763)) (node (lf 1017924579749298371) (lf 134703328747588) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 17248936113) (lf 15435874315)) (node (node (lf 14966841503) (lf 8456192052) (lf 14966841503) (lf 14966841503)) (node (lf 99740291179273090748661770) (lf 134701315325990) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17181868220) (lf 1117019160485757030)) (node (node (lf 59926672416805) (lf 9150539923744552026166) (lf 59926672416805) (lf 59926672416805)) (node (lf 16510599384) (lf 7969885227341442498568) (lf 16510599384) (lf 16510599384)) (lf 3260715) (lf 7822320290746845429784))) (node (node (node (lf 9740205138888510980100) (lf 112163608428616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11585104751532957843482) (lf 1008916274808094792) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892455) (lf 909820590197129258) (lf 1892455) (lf 1892455)) (lf 3408249)) (node (node (lf 84022336846697872777953286) (lf 8412580083304722071596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377215173) (lf 1103475376589717516) (lf 125908377215173) (lf 125908377215173)) (lf 2007267) (lf 900819990092513334)) (node (node (lf 12013838499) (lf 1008918473160097844) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 134704671424600) (lf 1695823) (lf 1695823)) (lf 3293443) (lf 125354526933016)) (node (node (lf 4228243499) (lf 1026926274868150330) (lf 4228243499) (lf 4228243499)) (node (lf 15101272277) (lf 666609717644263436) (lf 15101272277) (lf 15101272277)) (lf 3391803) (lf 9150539907251877609496)))) (node (node (node (node (lf 1204357) (lf 136350985551916) (lf 1204357) (lf 1204357)) (node (lf 11879702701) (lf 1117009263874179130) (lf 11879702701) (lf 11879702701)) (node (lf 1654938) (lf 855785094202769428) (lf 1654938) (lf 1654938)) (lf 3162443)) (node (node (lf 9887797121270128132100) (lf 14228111444) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015575691422) (lf 1035940072937799756) (lf 105015575691422) (lf 105015575691422)) (node (lf 66527500738633) (lf 1071965575314260038) (lf 66527500738633) (lf 66527500738633)) (lf 3539327)) (node (node (lf 972878684850651272) (lf 8412724198492798189612) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 13893181639) (lf 134700107366420) (lf 13893181639) (lf 13893181639)) (lf 7986798647) (lf 1026926277217255488)) (node (node (lf 1368103) (lf 136347898544180) (lf 1368103) (lf 1368103)) (node (lf 1679561) (lf 7969624018563054534664) (lf 1679561) (lf 1679561)) (lf 3326223) (lf 1026904284635496472))) (node (node (node (lf 2483101701) (lf 109963377180726) (lf 2483101701) (lf 2483101701)) (node (lf 1387172460461588500) (lf 9150485886046581620800) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101321433) (lf 108863999754262) (lf 15101321433) (lf 15101321433)) (lf 3318163)) (node (node (lf 1695879) (lf 94561892728876) (lf 1695879) (lf 1695879)) (node (lf 9445602264933595545776) (lf 1026943867457142880) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315497005) (lf 1071975465952804952) (lf 7315497005) (lf 7315497005)) (lf 83571339624459)) (node (node (lf 1302559) (lf 954863182198259764) (lf 1302559) (lf 1302559)) (node (lf 13490512069) (lf 1103500666968145956) (lf 13490512069) (lf 13490512069)) (lf 9445854497302812229816) (lf 112158642372619)) (node (node (lf 90068884478223274941366282) (lf 7822320307239519846454) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726246480931749908) (lf 828755799051681800) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244315) (lf 918817891968040984))) (node (node (node (lf 1105927) (lf 868410) (lf 1105927) (lf 1105927)) (node (lf 106115288719513) (lf 1008911878103760960) (lf 106115288719513) (lf 106115288719513)) (node (lf 1035953273856082082) (lf 891813892429758502) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457387)) (node (node (lf 1220629) (lf 864785690750566444) (lf 1220629) (lf 1220629)) (node (lf 55531042054213) (lf 1103472077786349576) (lf 55531042054213) (lf 55531042054213)) (lf 1007735) (lf 900814492534374444)) (node (node (lf 15100797081) (lf 1008911876090232884) (lf 15100797081) (lf 15100797081)) (node (lf 13893198019) (lf 1103489672254357546) (lf 13893198019) (lf 13893198019)) (lf 14093884496544902398014) (lf 8456585227)) (node (node (lf 97318390243469) (lf 1008906379203444790) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287332425) (lf 5682263784414951669772) (lf 53332287332425) (lf 53332287332425)) (lf 3244337) (lf 900803495471939608))) (node (node (node (lf 900803497552822404) (lf 126457259802696) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1548461) (lf 9150620998433449492552) (lf 1548461) (lf 1548461)) (node (lf 61029808136231) (lf 882802290967740464) (lf 61029808136231) (lf 61029808136231)) (lf 3506553)) (node (node (lf 10256632915856606773254) (lf 864785694911365164) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747289221) (lf 1103490769752735756) (lf 117111747289221) (lf 117111747289221)) (lf 1859763) (lf 1116992772206690358)) (node (node (lf 15235080355) (lf 112158642372660) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 1103500668712976446) (lf 6375989319) (lf 6375989319)) (lf 3449251) (lf 10201579544)) (node (node (lf 7449600047) (lf 918844280247222330) (lf 7449600047) (lf 7449600047)) (node (lf 15101272265) (lf 855785093665898508) (lf 15101272265) (lf 15101272265)) (lf 3244351) (lf 9150593950447406153752))))) (node (node (node (node (node (lf 286725) (lf 11543150636) (lf 286725) (lf 286725)) (node (lf 11745452199) (lf 1117002666804314170) (lf 11745452199) (lf 11745452199)) (node (lf 16711884953) (lf 972854492306014220) (lf 16711884953) (lf 16711884953)) (lf 3440961)) (node (node (lf 221195) (lf 123158993305676) (lf 221195) (lf 221195)) (node (lf 69823350956063) (lf 8412670172889455689804) (lf 69823350956063) (lf 69823350956063)) (node (lf 135805726941383) (lf 891817192172601406) (lf 135805726941383) (lf 135805726941383)) (lf 3391869)) (node (node (lf 48929945329673) (lf 8265060173910305767468) (lf 48929945329673) (lf 48929945329673)) (node (lf 8412634141899923931268) (lf 1103512759985618956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 958549) (lf 125351036928011)) (node (node (lf 55528894275619) (lf 116556688949300) (lf 55528894275619) (lf 55528894275619)) (node (lf 1827023) (lf 134703328591940) (lf 1827023) (lf 1827023)) (lf 3211529) (lf 8264916047727113371672))) (node (node (node (lf 1597575) (lf 13422362676) (lf 1597575) (lf 1597575)) (node (lf 3691421747) (lf 1117015860944044090) (lf 3691421747) (lf 3691421747)) (node (lf 1843423) (lf 7305793440084505690132) (lf 1843423) (lf 1843423)) (lf 3457357)) (node (node (lf 385041) (lf 15033417824) (lf 385041) (lf 385041)) (node (lf 106115691421881) (lf 8486511196778003169364) (lf 106115691421881) (lf 106115691421881)) (node (lf 61030076604459) (lf 130854232637544) (lf 61030076604459) (lf 61030076604459)) (lf 83572212269080)) (node (node (lf 1302683) (lf 8486529189186280128556) (lf 1302683) (lf 1302683)) (node (lf 1646665) (lf 134704670638102) (lf 1646665) (lf 1646665)) (lf 16577781943) (lf 1116998270033264704)) (node (node (lf 100617059360931) (lf 1035927976698921014) (lf 100617059360931) (lf 100617059360931)) (node (lf 1744981) (lf 7453151213295266594824) (lf 1744981) (lf 1744981)) (lf 3326229) (lf 819738698957897752))) (node (node (node (lf 4630683653) (lf 126456051843126) (lf 4630683653) (lf 4630683653)) (node (lf 11437512780695877238806) (lf 918839884214009920) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843417) (lf 108858631045142) (lf 1843417) (lf 1843417)) (lf 3391845)) (node (node (lf 1140957193) (lf 1008900880973856812) (lf 1140957193) (lf 1140957193)) (node (lf 5033746499) (lf 1117015860944126048) (lf 5033746499) (lf 5033746499)) (lf 13503584176538449985582) (lf 1138746)) (node (node (lf 6375596055) (lf 109955995090996) (lf 6375596055) (lf 6375596055)) (node (lf 14564270277) (lf 101166210785318) (lf 14564270277) (lf 14564270277)) (lf 1007675) (lf 116556688949259)) (node (node (lf 95668988559498) (lf 7822338321638029361206) (lf 95668988559498) (lf 95668988559498)) (node (lf 1098997070629994644) (lf 891813890416492552) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3227943) (lf 7379562404179991855128))) (node (node (node (lf 1122439) (lf 116561118134336) (lf 1122439) (lf 1122439)) (node (lf 1116998273120780440) (lf 1116998269160849472) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 107598678076773038304280612) (lf 1071957877524906022) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342703)) (node (node (lf 117108257235091) (lf 94565114003500) (lf 117108257235091) (lf 117108257235091)) (node (lf 117111478853827) (lf 1103486371437723656) (lf 117111478853827) (lf 117111478853827)) (lf 1007699) (lf 136348502523956)) (node (node (lf 123158188507288) (lf 954873077803057204) (lf 123158188507288) (lf 123158188507288)) (node (lf 12249124504285601153092) (lf 1103490772168654896) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 2105569) (lf 100065759117336)) (node (node (lf 846773498580074636) (lf 1035927976967716918) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 66526426865689) (lf 828743704692031500) (lf 66526426865689) (lf 66526426865689)) (lf 3473717) (lf 8412634115505134338072)))) (node (node (node (node (lf 548875) (lf 109962706092076) (lf 548875) (lf 548875)) (node (lf 16040452263) (lf 1026932871938015290) (lf 16040452263) (lf 16040452263)) (node (lf 119311307448473) (lf 828753600833699860) (lf 119311307448473) (lf 119311307448473)) (lf 3342661)) (node (node (lf 1269899) (lf 136353133035596) (lf 1269899) (lf 1269899)) (node (lf 106115691372719) (lf 8412724216084984234060) (lf 106115691372719) (lf 106115691372719)) (node (lf 1108016365720846502) (lf 909834889216999492) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506557)) (node (node (lf 14563877013) (lf 9150503889449974857772) (lf 14563877013) (lf 14563877013)) (node (lf 1630279) (lf 1103473178103300116) (lf 1630279) (lf 1630279)) (lf 2007253) (lf 136348770959418)) (node (node (lf 125905692565667) (lf 123153758814260) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714443) (lf 1103512763877933126) (lf 16040714443) (lf 16040714443)) (lf 3326217) (lf 9150359763266782461976))) (node (node (node (lf 1335443) (lf 15301640244) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 1117019159478976570) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 891794097059708948) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 647215) (lf 15301853284) (lf 647215) (lf 647215)) (node (lf 141300197744825) (lf 1026937270387376212) (lf 141300197744825) (lf 141300197744825)) (node (lf 109412288167125515646877738) (lf 1071964470836527172) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 918817895927611416)) (node (node (lf 1548443) (lf 1035922479409578028) (lf 1548443) (lf 1548443)) (node (lf 57730333745223) (lf 1103475378200330276) (lf 57730333745223) (lf 57730333745223)) (lf 1693419988264583272) (lf 1008916276754251848)) (node (node (lf 1035923583015338118) (lf 7379562420672666271798) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734814781461) (lf 101164196741128) (lf 46734814781461) (lf 46734814781461)) (lf 3277079) (lf 8264961083723387158552))) (node (node (node (lf 11074084997) (lf 12885426234) (lf 11074084997) (lf 11074084997)) (node (lf 105015642841255) (lf 954868681233039424) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181475939) (lf 855785095276511268) (lf 7181475939) (lf 7181475939)) (lf 3539301)) (node (node (lf 1543675923) (lf 819749694074175532) (lf 1543675923) (lf 1543675923)) (node (lf 13624729795) (lf 1117018059967381604) (lf 13624729795) (lf 13624729795)) (lf 16040911023) (lf 14228217940)) (node (node (lf 1826975) (lf 125351036928052) (lf 1826975) (lf 1826975)) (node (lf 972888033719779464) (lf 1103489671985922086) (lf 972888033719779464) (lf 972888033719779464)) (lf 2105589) (lf 1117018059967332363)) (node (node (lf 24741897609229) (lf 8265096208204882935862) (lf 24741897609229) (lf 24741897609229)) (node (lf 16577667271) (lf 7969849198544423469064) (lf 16577667271) (lf 16577667271)) (lf 3162411) (lf 864774698452910104))) (node (node (node (lf 40133852274697) (lf 12885770304) (lf 40133852274697) (lf 40133852274697)) (node (lf 34638576050203) (lf 9150539933640156676168) (lf 34638576050203) (lf 34638576050203)) (node (lf 134155788370084) (lf 972868785957175334) (lf 134155788370084) (lf 134155788370084)) (lf 3424627)) (node (node (lf 14295408773) (lf 7527136367765052981292) (lf 14295408773) (lf 14295408773)) (node (lf 125908377182403) (lf 134699302060040) (lf 125908377182403) (lf 125908377182403)) (lf 679987) (lf 100064618299446)) (node (node (lf 2886000675) (lf 1117002666804314164) (lf 2886000675) (lf 2886000675)) (node (lf 112713566560397) (lf 134703329247300) (lf 112713566560397) (lf 112713566560397)) (lf 3227907) (lf 112160387203096)) (node (node (lf 4228259887) (lf 900825483422728250) (lf 4228259887) (lf 4228259887)) (node (lf 66526426767385) (lf 7453151215494289850380) (lf 66526426767385) (lf 66526426767385)) (lf 3408183) (lf 8412670144302153367576)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125355869110316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369121227842879504) (lf 1008922871206674490) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1818826) (lf 765693307493105684) (lf 1818826) (lf 1818826)) (lf 3260743)) (node (node (lf 9887652990688889487364) (lf 126458065109076) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105565935550622) (lf 1026932872340865100) (lf 105565935550622) (lf 105565935550622)) (node (lf 66527500755045) (lf 1071964475802632260) (lf 66527500755045) (lf 66527500755045)) (lf 3408255)) (node (node (lf 14563877001) (lf 954857686116761644) (lf 14563877001) (lf 14563877001)) (node (lf 12027736542807803314182) (lf 1103489670777962516) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 8121147447) (lf 954868683179196480)) (node (node (lf 125355399856260) (lf 126452293746740) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695949) (lf 5460866824533992112136) (lf 1695949) (lf 1695949)) (lf 3244303) (lf 900803493190074392))) (node (node (node (lf 1089541) (lf 1032244) (lf 1089541) (lf 1089541)) (node (lf 1387172460461703204) (lf 7822320312737077985344) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 193520556818524) (lf 1071938082557460500) (lf 193520556818524) (lf 193520556818524)) (lf 3539285)) (node (node (lf 1695883) (lf 16643981418) (lf 1695883) (lf 1695883)) (node (lf 12953526449) (lf 1117009263874359380) (lf 12953526449) (lf 12953526449)) (node (lf 7315742765) (lf 972886378143219782) (lf 7315742765) (lf 7315742765)) (lf 1035911486239457304)) (node (node (lf 1548437) (lf 94566456573996) (lf 1548437) (lf 1548437)) (node (lf 48933166948361) (lf 1103486373316771876) (lf 48933166948361) (lf 48933166948361)) (lf 141303956054201) (lf 109960223506504)) (node (node (lf 1400875) (lf 8486367065097252634678) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632900) (lf 7305604282303086018568) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3490073) (lf 819738703521300504))) (node (node (node (lf 11074183301) (lf 15033172026) (lf 11074183301) (lf 11074183301)) (node (lf 1107986675685277862) (lf 8486511185782886891584) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15369789603) (lf 828759099599880230) (lf 15369789603) (lf 15369789603)) (lf 3359083)) (node (node (lf 12013707411) (lf 8264961094718503436332) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 1103458883646619656) (lf 1613893) (lf 1613893)) (lf 1958065) (lf 16644104312)) (node (node (lf 1302681) (lf 900825483422728244) (lf 1302681) (lf 1302681)) (node (lf 12175328513094792527882) (lf 1103512761730449446) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 69826438225983) (lf 126453166358630)) (node (node (lf 97318390292645) (lf 954863185017077814) (lf 97318390292645) (lf 97318390292645)) (node (lf 16510550214) (lf 8191246156226359771144) (lf 16510550214) (lf 16510550214)) (lf 3326251) (lf 8265042148516679974936))) (node (node (node (lf 9740205143286557491204) (lf 116561655005256) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11585104749883086422042) (lf 9150593976835685220424) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 61029942616135) (lf 972870984980430890) (lf 61029942616135) (lf 61029942616135)) (lf 3424633)) (node (node (lf 10256524826167014998022) (lf 8486367059599694495788) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 117111478853765) (lf 1103478675124649996) (lf 117111478853765) (lf 117111478853765)) (lf 2007219) (lf 918834388602028086)) (node (node (lf 15235063971) (lf 1026932871938015284) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 16443179112) (lf 5302214727) (lf 5302214727)) (lf 3318163) (lf 126454038577176)) (node (node (lf 7449468971) (lf 1035933474257109050) (lf 7449468971) (lf 7449468971)) (node (lf 14564368585) (lf 8781316788803793485836) (lf 14564368585) (lf 14564368585)) (lf 3440955) (lf 8412724187497681911832)))) (node (node (node (node (lf 1335429) (lf 11543756844) (lf 1335429) (lf 1335429)) (node (lf 12953460911) (lf 116556688949306) (lf 12953460911) (lf 12953460911)) (node (lf 6510321749) (lf 891813891221798932) (lf 6510321749) (lf 6510321749)) (lf 3195211)) (node (node (lf 11610988677) (lf 125359358771296) (lf 11610988677) (lf 11610988677)) (node (lf 1581121) (lf 1117004865827848268) (lf 1581121) (lf 1581121)) (node (lf 1621353597059760200) (lf 111063023288394) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 83571943604235)) (node (node (lf 1269787) (lf 8486511174787770613804) (lf 1269787) (lf 1269787)) (node (lf 15503794375) (lf 134701314785302) (lf 15503794375) (lf 15503794375)) (lf 16712130791) (lf 1026926274868150283)) (node (node (lf 10846928735012479320070) (lf 900819985864540214) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1843405) (lf 6124985639985762959368) (lf 1843405) (lf 1843405)) (lf 3178773) (lf 1035911484024455192))) (node (node (node (lf 4630585349) (lf 112162400469046) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 900825487046672448) (lf 1499191) (lf 1499191)) (node (lf 15101321433) (lf 118759604551702) (lf 15101321433) (lf 15101321433)) (lf 3408225)) (node (node (lf 1433759) (lf 864785690750517292) (lf 1433759) (lf 1433759)) (node (lf 1597507) (lf 9150612004428334268512) (lf 1597507) (lf 1597507)) (lf 1957999) (lf 1105972)) (node (node (lf 2080595991) (lf 1008906378532012084) (lf 2080595991) (lf 2080595991)) (node (lf 119310502125765) (lf 1103503965503078436) (lf 119310502125765) (lf 119310502125765)) (lf 1121531563521802424) (lf 1008922873824018516)) (node (node (lf 90068884532267569981440010) (lf 8265042165009354391606) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726248130400518164) (lf 7305703361494888349704) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3277083) (lf 954846689523875864))) (node (node (node (lf 73735) (lf 16643981370) (lf 73735) (lf 73735)) (node (lf 136902151184567) (lf 1026926275271098432) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876069) (lf 909828290939273254) (lf 1876069) (lf 1876069)) (lf 3162479)) (node (node (lf 46732801155093) (lf 918828887084318764) (lf 46732801155093) (lf 46732801155093)) (node (lf 55531042086981) (lf 1103473177297993736) (lf 55531042086981) (lf 55531042086981)) (lf 974947) (lf 94566456066059)) (node (node (lf 15101075615) (lf 1035933474257109044) (lf 15101075615) (lf 15101075615)) (node (lf 927853687049044106) (lf 1103500667370799146) (lf 927853687049044106) (lf 927853687049044106)) (lf 14093884496544365527102) (lf 136348502573176)) (node (node (lf 846773498580123812) (lf 9150593966940080570422) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 66526963769429) (lf 6051198665889813790732) (lf 66526963769429) (lf 66526963769429)) (lf 3309873) (lf 9150485864056349065240))) (node (node (node (lf 109960357789828) (lf 13422641224) (lf 109960357789828) (lf 109960357789828)) (node (lf 1564735) (lf 1035937873914544200) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 7969885249331675054128) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539321)) (node (node (lf 1253401) (lf 7822320301741961707564) (lf 1253401) (lf 1253401)) (node (lf 125907840311429) (lf 1103492968776024076) (lf 125907840311429) (lf 125907840311429)) (lf 135256306630834) (lf 100064618856502)) (node (node (lf 12013887651) (lf 1008922871206674484) (lf 12013887651) (lf 12013887651)) (node (lf 7449731143) (lf 134702925938750) (lf 7449731143) (lf 7449731143)) (lf 3514795) (lf 774702702281457688)) (node (node (lf 11879702699) (lf 954873077803057210) (lf 11879702699) (lf 11879702699)) (node (lf 16711950553) (lf 891813890684928012) (lf 16711950553) (lf 16711950553)) (lf 3277119) (lf 1026904286380720152))))))
set_option maxRecDepth 524288 in
private def p24488 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x362e2848d8a9a5714846954d038122340a67fc09119fd028e04680a288df143423741ad80d206b21afc09306bd06d603481b4836301a40d841af80d206ba0d9c0690365071e04881c6838302440e041c38122070a0e2c09103890f1628783c4864b01ac192408380ce020a239c50d08e511c62868470878f143c1e343c38a1e0f0a1e4c50f079114ee285853a8a7f142c29f453d8a1614f26f5c51f0a71338e0288ce29ae7032c6b94de984f2077a6d3c40319d917560a080630482369a2dfc5d50b7d172e027807a8b731a042dc4575802e15d42e54de780660c2a6f2c31f07ad36d61c98db4999b0244666407f80ce01fa6f1c345069a0f5a03fc04f00fd3786048820b038e00946c1459980963392058c5990161377e0278ce49bbb0e1c06245a58cc616926edc0230189376630885849b9708246e54dd7858e370230ac6150161350e0f98d429bab184c30fc6830c3d37260ff8dc88b2b017c05885950d02161403a8007033528462608a109ba701a410080c49b6b083c6da4d51848235426e8c2411acd373e01c809a8b3702c42cd863d0cca13226dfc0cb06ee36fa6e6c0cb06fa11ec6df4dcb8122071c0128dc9812203126e3c0910416360a6e2c385018916762ce80b09b87155c1464dc1894e0d5a6dfc3330ae3017c2b84dbd8b2a02c20cdc19b034119b6344866d09e136ee14188389b73017c01e80709b6f16242ee407980be01e26dac48909a136ce02f803f067201ca6d8c557099135be05081e49aa3017c6b7863d0b96067c00880071aa135be02f858d0b6235ba30ac615034517fe33185fe9ab302446ac4dad82e636b26d7c17303c5186e300861a83b7014c0ed8173032536760488d9c9b5b02440eb81c49b57017c063809700e636a62c485929b4f035407a41bb84de06ea6d2c2030531364e2818d929b470a0c1504da18d2e17d634485f48bab198c2ea4d9f8cee181a6cec179040e071a6cdc053027515d631e85749b3308040d64d978a5e36562a686750d121a1a6c9c5130a5d364625f84da8cef19e433b4d8f8b3602c26c6c3f904d918be344862e8c07142411482388be70a8430185f29b1708a411b4d8982a20a726c3c49719953616117828904e51a4e34a86931a4d16862d086830b0d360e1c480c49b0312241ec4d7f82e2064a6bec509045235f22e7c6810b9d171e33885c68b1319c42c44d7380c635ca07bc06101ed359e0308d669afb08dc68882729af71a542f94d79888e059a6bbc0c10539176e28482371a4a14ba2e8c5d10bb6085a6b9c03b00e1164634185909a83350410b455d998e15726b4c503198e349a2c1c5830d2617926b2c6830ba118566b485c68b8b018c6b945778192074c10b456b8b8a172c2b585770b0a18646b245978b2e02c22b8c0b10b2a165c2b585710b0a18546b2cd6500e935d633886149ae705bc0d04d71858e0c6a6b7c071000a03d26b6c5910bb71a0c2ed4d6b81260e0c06245ad8ce216b26b4c6710b2d359e05885970ae216b407e45df8aee177a6b2c009062916a634085a89aab01846aa4d3f80e202c469f85849ac7198c2df4d4d9a9a17126b0c13f01e9357e10682569abb1a042e245bb8d0616ea6adc1e303ce02441048d5982e6071a308c6810c21355e15882989aab03546a9c0b10b2e15c42d680f68b5f16bc33185c89aa303d40388d4f8b52353634085849a971a0c2d04d49868a0f426a3c5770b95351634b86598d1219620cdc5cb016215dc2cd4195832a007c0cd4d4382de067a6a0c0b10bb234fe34085949a7b080c26d408180ce020269dc069041a05c40d74d398a26156c69bccc50a5934d60108d338066064a66cc05119b134c628c8d2f8ab6331e34985830d0b1a142a642978a26331a14ac297017e0a52696c52904ba08c412a45f18a1e0bc41e145818b0217c2688cd110be534ae28783f90a7934a60bd817d09fd15ee2a6857b0d0d349e28985e49a1b34342f94d258cea178e34485e29a2f085415044378a9a10dc68b86869a47148c285856504be14f22bdc57b1a4318fc2194d1f8a5214e628585610a7134760bb80348c07160c3014d1b8a36157268cc2a3048a180c2f6c6950bd9345e344863e9a2b143c1fd80eb078917962a1855c8afb1794151857d0c0d344e3498d118d2a1782687c23919e3153467885e485ab0c8416a45318a0614c2337c5651a1518c633784f08b6f19e4318457f8afe16da686c6950ce5342e28585389a1319e42f24d07843e0312682c4f5199d340e10381c09a0310cc33b86790c8111b6286846c99ff08240e0407b80ce01ea000c007000207b40d08cfd842e171434085d899f7148429f4cf980d614941924cf78c2e33d633185ae816f02dc05e803499e715343248cf18cf21a2a0bbc17502ee13fa677c52507a601ac1c5832499db148429c4ceb8232104a03ec067022e0d3403e4ce9872a0312673c4f907a93396033811500f5338e0338117069601f2670c10f08251506285854099bf019c03f44498892155266ec3d507a6149466dc38500d60cf4164832499b3019c1a4807e99af019c1c28345064933562a682a10d0e1a243024cd38a2e0fb42984cd184fa1552667c27b0aa9333610581c29997140c2978467199319d4323c6890c8d331e297855b198b19cc661c6950d25330628185170a6132fe2a3822f050209c2296c5030a59) (q (ReplayFast.packedGroup 6 0xeda770c67f0a5d3b7e1038179035d3b7619c8edb88c621ea76cc2011da5028e02a80a29daf225444282db10ed34c62a184b7098234c20c0c4b703721a146bd827082ff05fc0c084fe9dab02240f58d8e9da705c40d74ed184fa028a1abc377058e0c6c6ea83569d9f0adc1114ecd86f60b1c23e831a9d97022c1bc86449d9307e40a485969d8f14642ad4ec5829a0312761c14f01891a4e34986729d8333242974ebf889e11aa75ecbf1020a2f6a75dc06b07a537666ec83189d7303440808dbc9d6f015c0784eb58406088a343c6430d0d38960638039088238941d14dfd808e37f2759c4a7098d3ac6048820901893abe19b83b507e1168619b83b50b4201ca756c0cf01aa2f722d0c5a101c135f66be85869aa701846a94dbd827e36f42de81229d57016c01a4ea988b2149c27f4ea786fe11dc18a4e9b87163a6a149c15104120a4a31fc41f086618fc320862f0cee0efc1dc832b09c214b2752c3f507fa0c12751cd090c0d3a861448cc1198a179274fc4350c861a6a74ec5610a753a662858e989d370b3c192430d8142079a181c30300420c3274cc5610aa93a5e02a836f1d2b0b2c1824e93844e17ac11b4e918c6a1a1a726c4b31c993a3e317864708ca13ac1db4e8d87ea0f12745c28304e93a2617d83c89d0f14a41ec4e8585ea0f1a741c227050a0912740c62b0cae12ba73fc2fb08e139f62fb8e7b9a12180a73cc52904a939de21284189ceb0b5c1e14e738a520fec1ea4e7185ea11b2737c457006939b625b84ae9cd7144c2984e6984120a62733c6750a6139962b485549cc718fc320862f0cee0ee427085309cc303bc1e44e5f88ae115401a4e5d87be10ea72dc21d018939666cf82a29caf03ac1e24e5584fe0a8a729cd950a59394611482769c9b022c0448e4c9c9f36542984e4d889e12ba6c4c2091b11392e03186191aea351c2cb800d03413926045837b0c89391e00e81929c8b09bc1464e43862a37666ec80749c83053c6ee4e3f80c21a3467b80fc9c7b14340cb4e3b807e032c19c8074885710ac20b4e3989fe05dc01a8455033138de0a2824101e938d621384169b63072c6d8413982721552719c34d010538c601e8074890f120c24384fe85a30b4427f4d4d9a9a06822eac2410baa16bc0cf4e2f8272386a716c385064936e60b58db91a9a067a715c44102cd38a66d4809889ab13542aa42ab85560a4a713c205044538961b080989c47088c710c0c30745387e13781f50b72173c70e8011037d387613781410245386e26c85549c33080c0aa8ddc99d305546744e1787ee17c270ac2c10625384e13e81e49c23108c2a64e0f83da11e42624ce9842233a2706c22904e1382e1a580809c1300cc0cb457381ee33d42b94e07870a0e8a157c2af04d9381616483049c0700cc1834e01855e155267ec1ed08f233f40d04dff8342173430d83169bfb0ed40704dfb8b4a15ca6fcc23f052537de0bb81989beb35346a14df38a16099a6f8c13f01aa03da6ebc2111b9f0e4c0624dcd868a01fa6e2c211053517460f585d09b830dc40514dbf85920c226dec5ad01ed36c60f5816d0ba317440de4dab8a9a182415142cd859a13fa6d3c10b009a01ea6c2c643086518a631486869afb164404b4d718b9233d407e4d698a52096a12cc5ad01f9094612884fb04b134e601c80969a37035407e4cfb870236c20cdc0630335185603186148abb150c2ae4cef811636fa676c1ed1b9915ae032856a8d2b33bc1ea41bb811206ea348c08b1b811a3e0458dd68d1b0de46b8468b8a8635a2344c0851b550a5e2a182968d07142c67646818a1633ea33cc06b1b8919c60428dce8cd7151c6be46698a8e3612333c5431a7119962a18d1a80eb017c03a407180be01c203bc05f00ed01ce02f80728963151425844ad8a8a12b2257c545095d12ae2a284aa8953151425444698a0a11a2235c50508d5067e031819e8137021404d409d810a02720dec0890379048604381208247021c091431780ca0c5a18ac0650629025e042809686ab022c1aa431380ca0c4a18dc06506350c660328318834b018c0d241a180c606820d1c063034503f603080fc81f3018407c40fb80c203ea07ac06101e90d4e04583528133021404c423b8a1208ea11cc509047108f6284823c8777141c1dd43bf8a0e0efa1dec50707790ee628383b8846f142411b41bf811206fa1abc08b06ad14be281852e8ab3150c2ac42718a8e09c213bc54704ed09d62a3827484e7151c13945338a0614ca1dbc507076d156e2a1855a8abf150c2af44658a0a1192233c50508cd197e2858da68c6319e431845b58cf216d2324c6790c911976344866a8adf19c42b745a38ce2168a322c6811b791876340865e8c171a0430e46098c1618222fdc60b0bf517ae30585ea8c87191432146358c8a18d2314c6450c51195e334865c8ca319a432846278cd2189a325c6690c9513c634a84f08c031a5432b43a58c020e92331c6010ccd195630086548c77180431d460f8c02183a31ec63d0cc9194e31e86528c73198c31c456d8d0615b2306c6830c19170634185c08a9b1a442a646878d1e1532335c6870a9918ae346854c8af31a2c2a644f18cd613c21d2c62b0749005e2bc80168ae715cc00b456f8ade005a2b6c56d002d37be10481c69a87018c6a14d6181aa01846b04ded809601ea6ccc0691b31) (ReplayFast.packedGroup 6 0xde420d83fb1ed9106e03580bd07462f141b88bed010a3eac618806b181601a46098067174a017429b84d90826306407f8ca882670c9c7d5849500d601a401380191f3a0c141b5868d183e106c09985550ac2134c64d86d709223eba20dc4250835308e2f5823c8d1b0c9c7ce84951846019c0138019060a0dac5e48361179a0b1c033806917720df402e835388f60d4c3464c23892a0df4193802700323e74182837106d63eec034805d0666308c64f8c4118ca30040458147018e3e8463d8ca901fe3d7a7d0c06918ca31040138019060a0dac64f805d09ae329c7b781fb1d9a03fc7d04f9d80ce3eec03583c11f3a2e827ddc4951f73109475d4cab8a5e349411c4ca9819607b43228d530b0a0014038474d8e9a32a419d8caa8e9b0cdc3a64cad865a0ccc1988cac9f6f05bc0cd4fb59f562e0a2e2c1f30b893e9e3498d92892b12547d38fb388823aea7d8c47d0d6d3ebe24d86d29f5b171c0d04fab804e0064287850d06113ea601180190a1e03c27d3c4470929398e73186029ebf0f047b74bc587822f125ecc3c117a7044c0784bc582263dba5d5cbcd06562f125d4cbd306562f623a6c339196d125624a86d08e83138c11c463f8cea16d62f18f0887ff14841ff85631a151256033842f092a3a743a085b517521d340338ba900d22e7c5d5806b174a10bc74e8327004e00641fd83cd175a0cac23d8ba306123d7c31f4fa18c2e35d467a8597001603da3a6c327017a0e8c1b0806708263a241e4836b174e019c0348b9f00d62e945d68b1908f61d343aa45b5885e16d23a0c42f1d3a0fa436b4641889e12cc233463f8eaa18fc3a045b5892a3a747d08067087219042da81090d4204340878bca9f4b114c2374fa388f61b4a3a6c49b093a1d327cfc4f907ad3e6613d826c9f1711342324c3583f23542252c5251ecd125624a8f99064e02e40358c351f3e0cec19c8f8b171612927c5ce9d00d63e2c0898b811ed93e7e74e8f9f1f430fa41ee83eb0e8603ac35c4f9f80d62e347c78cb6986b12547cc832d06660cc461a8cad170e3e3e0898f6d9baa3db47324c3586620ccc24a8f99064e3a7405c8f8b172a129608684a39eda39940b344959f320c9c74e80bd00d21254196833306623e8460a8c2907460dac1b08c3306ee0b1c58c8c35186e07ec23e84c50eaa128c252863f0a661d0433a82fb0c8e11943a64c35986a134c618cf9f0aa930b62f1823c96330b1c1bb847506a60c6a24ac3271d3a01ac0138019163230bc19d8339185a309c24a8c3109a615547d186d31f1e0c241fd8f6c9f47126c36b449580d630bc0348c13097e11e43698491892a13e42484dd5817237527d0c0270032143c2868309162d3e7e08c8f6c9f3301ac7cc8f9d983e308e1998c229f333e740878f989f3b01ac7cdcf9b06760cc464d4f99864e3a740358f989f3732641998ca29f33104c1e08f979f2e0ce41968c9a9f2f32341998c949f2b00e47c9c0990b2616240384f918a1a15527c7c5251ebd3e3628985589f17044c1e084129bab04640b343539baa0d4a7c4c2831a4d3e1e16383529aab04fc6aa4f858cea3e0e2f182369e2f3c5c2994f818ad2333a7bfc0b901fe059a721c015000e390a7bec5611e493dee171860d0b0d3de62c2861106253cae291825f1e553dde06f83be8cdf14843374f759e1608da7b9c5211ecd3dc66db82169d3b3a747b5c5210a713d9e03583d69d3b3d9c07f8f6b1eda3a726b8cd7103493dbe011801901e13a761e6850b1d3a14dc2aa4f6d817209ec0b34f6b8a423da603583d89ecf101c3504f65817602e403482510a463cac14c4f6385423616304869c8d371a6c2108d849ec3005418d4f5f80d601a422984929de3154c7784f5d80f6007c0d6456b8ad606827adc2c106520c4a7acc16b1eaf07ec0d0408180960202705c0511c15188e0688120898b0d54262863d0c45370e0a481fd1b85346e09f8d1a9eab07cc0d24f53828a03f22ebc359085506f60de85d70cc613127a8ce590a651ece3d984970f613d3e33a864708c93d3625e83669e9714a427f4f4389723d0a7a4c04d01013d1e16e8f45889e119278fc5291e3e3d1277cc4e109c63be27a2c4171d360f627a1c2db093a11927a0c14d1d613cfe289852c875f13ac1d7846a9e7b114c2364e9588de11b402d8e949e7714a41e84f3984fa02840f14f3785d20be401a4f35850a0a8a799c40d078933c62848cf09e632ee462d832d18b93cbe62a8c5f094e319a796c453063e124a795c5650a7535366a680749e5331cc60081cd18f53c9e20f8507045e0a240c04f258a4214ea791c093011e106a790c635076d3c5613d8f149e3f10141ea4f1d8a623c6e33e8f198c8610ea78bc6750bc6180a78ac50f1cc93c4e11c8e638bd619fc29844359cc610d2788c08d0122078a787c40907853c362338f0b8c96179a784c22704713c1e2928de48b370dec2cd4f058a060a2414b4cf199e2362a781c6750bc6362a780c44f08cd3bfe13d8efd8aca142c2aa44ad837212b277dc4210af13be61dc8637847217ac31b4ef782c209a277ac08d01220792779c03900e13bc671e81e49ddf195c2fc4eed8c56192c2324eeb83ca3ba600d802b032d06062a381808b0316041224ee18bd63b822c0c5810cfd3b9e049808f08393b9601c80731b5219c268cc517045e0a0468c4ee39d22))) (q (q (ReplayFast.packedGroup 6 0x113c7404c698a8631262898e4e988f36542994c4584ca2dd2621c3dd07be25ba61ec543186f15144cd47a387be0f843d144c586f6131261ac3ed1ea130ce28d8ea08887125c2214c3180c63b22617c1471c7d30ae0fa8e448bab07e42ea435381a20d4a5d3c3db1ecd010e0218ba6985308047ae4c2789663d1a60dc50f1e9530661018ec497a703546de41bb83ea06ea348c37b0d211a3e1bb868e8d1300e434442978a060a5a0bdc17b17a5305e2598ebe982b0a143324671818e19c2609c50319a530360258cde981711f42b54c0587ee0f0a601c087011239425ffc395041603125ecc5430c552f5e20283d297ab00bc00e819697a709240d84bd182e206c25e7c2c1062d15ae721856a979305bc7aa4bc1993e329c2538c72977f14a412b4bbb85be0b7443a4ba380722e8a5dbc5af01f52ed60b581f9033d2ece27f82cd175b116c01a4bab8a2634dc2ac4ba982f2340a5d1c0c71afa01c25cec16704461d2613e84488d6714942464687840206ba2a4c4b908c9110e28a844d1e9e14ba089c44d092e14bc33a86470cda152423240bd8d660f7c74e86b8813b11f47ab405d8886027402e80bd06620ccc62440bd80ce2ecc1978bb480bb019c04e805d088602f456d8bb6817b0c9c1968bb71f562c9204ec687017a0274089805d088e0374193874916330f2420947498a162eda343c3271f5602745db805c8b471564662853089471a1c21d449589e60f620e0c19308e102f604e811900b902767d98327017a0e8c1b08443013a0cc41968fb5022604041998cad0382301c0638f94813b044c04e80dd1f660f1474e849507ba0f8c3a4409d80ce2bb402e82b5064e02f4089844309463ecc1d1836100ce033c05d85a3173a010458c85ab0b22027404c81c90192088c5e04b1980ce01a45dd80bb017238dc07c8df9179d168e0338aed064e07045d444a380ce2bb402e80b901fe0ad47d98166856b0ae415a855480bb044c033805d0946168c08081031795168e251844300ce2ebc1988c3e8947017407f85a31646128a2d1c06700ba044c0808ae501fe128e05c84470945017622180670b4601745d545a380ce01740348bb90886168c1b0836b17922f3458c8fa28b47044c06e8327017a009c00c8bd0838302f400c837117a501762218327017a01ac199805d018e3e5c7cd8c0106e2026e22383a280bb0174089803b00e101762218333022600ec19380bd017601ac034805d004a161c2c88f971f3631946208447019e0e8c1b0836b06e2327c60082c70136168c0e481c118e51d3606780f68e7f051c07b444380d6110c39f8f970e9a110c089806b0e7e30f4080803b064e02f422383a306c20dc45ff80c71f251d36221806b1f361cfe221806b175a1d3439f8c7f0676320239fc74d064e1cfc7d5811308862efc0358327017a00645d18bd387462f1e7688448977f2efc08080cb01ba0c9c05e806b00d201745e98bd517ae0cec6368cb303da35cc2c285870b2238945e38cb897af040406580bd00d601a402e8c6b196207b46b985850b0e16447128bc719692f56013801917630dac5d84bd3980a0cec6014bd187463a341824bc7828e3b2a5dfc06b188a0cec623474d864e1cfc7d58bb68e7f110c035873f0e9a2ede08c84471ed92eb639f8bac97630f141824bad9c3609f405d8ece974b051461a4ba386e21d3239fc32700d63eac39f4b9f86722e025cdc2831f4d1cfe5c0833917191a360358019004a38f459d444380d6019c0898443178d168e044816f0ad9110e035806708862f5457581191eda01ac0338443088e2f52221c3270b460e9c013801900d6019c1da8bd1060a0d841f183dd1762040c06780dd01761cfc5cd804108862edc09d813f04fa03dc2d5859101320324346444387b6019c0358aeb025e15547dc806b00ce2f5c2218f730e911cfe193802700320dc418245a381ba168a346cecf177d168e1ed806b078a0f4c2138e9d092b1cfc1f4874286a7010407041338b4616f2089c06b00ce3eec09983530d1a2e7c24a8ba3174a044c7b78f811b192e8e24a8067175a3e3c5d14bad892a019c1958f8f17592e7e1a9813300d6019c5d58bc689b301ac03485250925125603380230032143c5e98ad886a72e7c19c84d902663eec24a806b1f2e01ac617842502260d4c1fc8f6e86a7044c7d4806b06a52f1629283d8974f074c04d4b9f80d604cc26c8c8d1f76309c0898b810d1a3db234fc67b0a65136626c868d888e3eea26cc4d901fe0ccc19681331f761a346148fa91ed91a360358f9689b304cc0358f971f7604cc196833309b2044c61444d9892a04cc19683331886051c1be869f00d601a402e8c69195231f426b84911f6232ba1a9c3d91f0214a413341339f7604cc1938027003202f475283a2826704cc7dd802300322f641a9440b8c5e0eea1a9c39f092a102c09983271f760d4c199835306c20df47d5806900ba3054606836b06e2051c6198bf5011613647668c3709ae306c65480ff1ed91366063808b00d2305405d805d004a184c6ba85910b2e19c40f981c90382305a1a9c06706c20df4034805d173e0dac5d382c706a62eb2222c16b033d106e0dc8cbe881b01ac27c83d8881704cc7dd832708363eac2228555004e00641cf8305081a102c7cc441b864e01ac0998fab1f76125405e83a306d62f146058c2b028e) (ReplayFast.packedGroup 6 0x98c29d507d8312204a208c523082141ee1f687ee982f089c83d901e8477062411d8c1685ab0bac16a507b87b60f1406e8d0ea02b40542334bad88b22eb283cc3e70ee5419e25d90668d27144c349469f8d3e119a73ac4bb0312145c11382370bce17ac325867f08d639d42984f759eea305a833c505031215e411ec6491a1208f411b80dd09da419c1e44f0189663c0283bc3f7078941d6294848ea0e712ec25989348d3f192c34f4cc9999214ca838c4971141399e28b8e66a0df12ec25989169e0314b4664ccc91e0141b62b085b69d9b089c766506b8312207a834c3f907893a7e74f85e48b6f14841fc8d0a87730f8406f85791a1e16dc1dc453f880614fa833c2d708d541966898fbea0c7130447b5061889e12aa7f1c5451fc5417e0c48f751e014176151905b9d4608e26e7c06b1b9d1e8668a87a092130b4c4844f978a0a3e5a82cc46d00b6064a82bc531198a156a537c3eb14dd415606083a2a0a7140c63450518ac2197a827cf3708d934ce02d8d33060941360b8849292e7108420f897295a7150c2a28ad2a0970e341af5049884a10ca81fc453207d411e3599045841e06b2821c2271a1d41061f38fd6a07f0c7c35948d987ba0b641db83670c4e18ca469c8d3097a12d446c48d3939a12dc469503da07a12f425a8916a07b2a2425b89049523240c24d89329243248425a84b7120d248654884bd124140ee44b849b10ed29de53b87dea0730f7c1f183e70fad40de22b819294ef0f841f28a76a06b2ab41f48a7093bf277c1ee89c2a067089c28b82428ffb1ff45254c438a2a265a4b7cc4312de26341ee8984988740cc62183e912cd40ce4b483e312fd1ff61f48a368feb273c1f189be8fbf1ff43ef83dd0fe940c628985170a2a27a2623c503188d40be0598166a05b023c046813a9a1f1424687502b85f640a6165835e9e9b18a47a64aa1954212d425b8910954324dc25e8aa0a04f0fb41f490259a2a1f82811d023096a12dc4875023926a12f454f502181d6103c1e34f4789de3d1a7b1cec9050a3d8a7a3cf470791407e28b8fa0a03b114c238492f888624ba80dc18908d54066289851713d5405e28a8e529f07364c665cccb0cea13b47c1501589c63dd2616cc2d0a65404e1ed901181ba0f12807c4bb088524a625d8928a01b062440a500b87f20f0a804c561099e1244803c20109b524a60c48928a00b149c22d84fea007062440e50018a06393a7ffc49d10c5394e2818e529a0334042984ffd85ae3b027fdccc90a593fe628a8ac49f933f2460b4ff78a4a2eca47ac4b311e93c36786823c9feb0a147ae84311fe70a8c6c286649fe32b042108a9a9fdf016c02b83c8925314244944d4589822a5c6a28ec69fdb12d42598a869fd7142432e4fe983122252760c4b31d823d12152c21505493f9e25d865c9e433c843264fe5831220327f1ccf31e893f662f58fd89fc3016c1844fdf8a2a3e827eec4c10a321562733c2270cda399a7edc2df1d1d3f6627182369faf037c31748f5896e23d231bc4fb09fa12321dfc637077d194e32986189fab124422d8d988c63151428386309fa706147e546318952196c32b8d090c6218ac1d682389fa312ec0c48d87889a14546c3451d844e14742784fcf896612dc4644fcd87be262a7e5c47308de0bfc7374fc99e1608f27e3c52704ad1a0e0c2846e880f101c3414d179a2e136a771c5071dc53e167c28cc09f6b14a41ea49659f6a25927e2c1c11f5d104620885389f5314547d44fc387be3e827e0c1891f7f089c11b4c23984615327dec1851f493a4e0c4823c85a712cc16941c1806600840e04a9788a2130425449299d261532484c909097612e44864909925212f454b42d3896e12d448441c185a60b2c0e0423b9e1608ea7ddc21503bd3ee61ef862f9df218ba7dac4c112bd3ece25a84b3151d3ec625a84b315313ebe1c1835e9f53125c29743bd8bd217ac31a854d09ce0ef27d1c4b908853e862848e4e9d233a441df4f9d859e0e2c1af4f9b906220dc41984c11d8d3e66259865c9f2f151422784b319e6119a7c2c2271f093e56229852509fd3e4e24d88a89f1f30b42984d259a4a14ca730c2fd1cc13dce13c8efc9ceb0f6c73a49918a0614144c84f6f850232ca7b6c05d0e6d1cd602e87349ebf01743894f5d850a32ca399c05d0e653d5e28185090dcd3d5608f8e509e9f0f7c72e85329e8f037411c4ecd81be08e2765c26d16653b2628d82850ab53afe0ab80c49d43037408f813a9cbb19f43218e5c9d0314941e84df98a8a114428a866d1bf139166888e0c9c8734347064e3f8c0634946c94cb185a60b2c236469999621a6253ac3df07c629d2712cd130ab531b61798f3c8c5f14c433a85e30c5e31b21dcc4ef077132a62a18ca89bf319d429747418cba15e433a8d090e8214ba6dece91077930b661686749b2b016c0cb4d8d8042065a6b9c0250176071a69bc0bf02cd340e7288d111b15334e72d81e68d271a4c29844b188a213042584cb9817600d265ac5eb047118fe31f8cc0996739646604cb18cee364a657c5030a0e2612656c14b018932a632e86751b25326e23d8baa8cd70a0c3354c8d8a86197433a8f3e94f70f741ef8a7a99030f741ef8a8098ff19d4296472d80ba1cb2635c50518d531f61a184909447288c2608a2898d715142598c6a98db0ee4277823898d7)) (q (ReplayFast.packedGroup 6 0x236e475891b124a23f46fc860304520eb406f87912092106478f811f11b60a0413941279e4610647438127052a2f4410980c4919f0a1414188ce947b0a0c13949ad91ba362c45f44c586be115474a4297950628f414b849b1d062a0c4f689ad044608040f480b50a1a0dcc66d82ff05da1b747138361038632342628192852f3a0c54189ed135a088c10080b51d6a0dcc17f82ed0dba0a5c10a8e6b0cfe18241509083050642f441c44c594fa32ec65b8c77197a31bc16384a708fa1312646cfcb025210724d6ce23135a14c428a88b4935b3a0c711835115063ad433a85e30cb232340c28ed9202e266c6c58d691359266e4aa89971336233422881b91cd9388e741829715063ad410a8e6b0cfe18246468ed9202e420c15082831ad220e2646c36b08e52a461408942852f2a0c14b8a3d9e7a3e9422982ff032605c426b908c852f3a0c4398e83150627b414b837305da088c05a8a3d1ebe105c212841d206a04a47e948ed93ee23b4437886d037212c214bc0931d0639ac33a85e31c4e2a0c85c8eb521360dac239846d1ba6061480b84f9052e32344fb4297a06a0a5c51a8557194d2a0e7418e2289372a44541849b1169430e4b0860313ed43065cd8f4aa17f04a420c41c383fe070a85ecb9b1ad142ee0e0835ea173030c11150b79e7a34cc7d24bfd98f22ff40e98c4ea07740ec1ef83e310f1426e05f822298d3140c25e8c68a0b305cc0e2501789fa05d482c4e47805e391a7cdc05b08d93d5e16580349e0b0f7c3df4e838ad2370613d8f908feb1fd41f489c28afb15f411b4caf8a1232ba6d0cbbf1cf2329610681ae985b084426847059b2630b43398cc31f35157e512855e8dbb1c1436e4a6987220c92512ca2503a229940dc89fa83a3168c6d081d0946b096c13249f981ca036a4fbc9f7093627ba476cdc111d9049609280da93db42dc0298ca514d2064c4dcc45708d90a5e6c99017052d26de7ab891892cb146c74148d3946a0a044f648d185060a8a256c6750bc620dc6c588608953364c5248675084a17d420b841906a2047c25489b70cd22592254cd930cea196425688dd13ee27e422884b7095112b66c986750cb23c1446989b9095a2342652c50d04fa11240508ca5213629a479e8e2d09f242d41ec50b794d211ca652ca6908d932866448ca10aae329205bc129016e412c20e40b7882e10641af8129016d426e534845508d9418e0938418a06b14cc2d190178cea25842f18d8b12c9270e4de89bf07be270a7efcdc1101d3d5e5288a1d156e2614722c1b91c89393e29283d69377149c5cd84fe935726ac4dd4d318506267a646cd8b1049320601d8072950729c45418a7f14f225c420f8545096e3f7c5424a7d9c9e105a52bc281037227aa427c84f1b7620ea524c9a714911cce1ee8c811a6229f2389c7fd05061c4c84d8a268e5f40d444983e913fd1cb677184b7116d1c4e528828314391c163968f6d1eae017438987050e621cbc399841f13530a0c69841d18a06364c34c8cc70cea295c4b089a90bc608dc0e88c8d084221927c6c5330cfa190c4538a8d086529a653489309b83370440e4e4f879a05da6e0c49b10312a4654889388d371a6c2d14bab8a0640c47274b9b846242da49ac06901763e32498c0551b812406480892307ba246234dc69b1736239426088e68abf405c2af869b198e24d426089308d37418c47c455f9756243c2af869b1245405e4758925127224cc5508547151a405a6fcc8eb127224dc46689330452140c6fc4a6994d23a5c815c383205542de1198034a16b0e1c1d15095a12a0e8a427c2850512213a859c05d0d9542c610781ae94d3143413e8449014242ba3ebc7d70faa0fb453447d787ce0f7c3eb50578a26415a857c42b0745157e2ac855f0a3228bc1418a628b47144c2d150ad88ae11ba855c421087529de0a78166937727ec14489ba900b0fac4024a6f884a105a3efca770fbe29bc55550a99c42071a52bca590982295a512ca251b421a644b1822913f536864b0822912c909d614185e51b4209d2853c4b51485331e6c98bab1f4e19f414186431422288c2108432860b0c1422a846e94932eac7d389b7051225924dbc9b9098226da512c543135229944b18a5b14c629242848fdd084212d466349a99b262eac33a85f504ee25964fc84c113ed25864b28960934f364c7d3867305060a1466189a91fba269a511ca23144928465088a12951b107c2108a8c9ca332fc7288942a14b217c3b483ed10ad428e72083d2a1430994651474b8e8a1d7c1ef874aa13f14a411984fea13b00d407483c4a1370f74503503587c60f7c5004a3d90da126c43149dfa13a426c81a49d593be27524d0c3df13411ff63fe8a3d14a20f7452d47fd8ffa0f8c1ef8a38a13b2a1455d83dd1595426e1f183df14f142661418270a12f0a043e249b193e20a244d849ab850a0a0c4d550958182059a849c10f027539166c582831c8926b67df89aca1233c0c6c95065a0ca3b227c6c0b905320942621c52f1b26310a34cc6991f193c3628985051d820ec4654496d83123c323d0c96d07de1e823c1d09107c60f9c3c1509191fe0fbc3c2508fa11e0f8c1f387dca11f29b41f787f2a11b1494247508b889e3d0a7c1c1891f051b7602e86dca11306dc1a884aea10f09b412b508584060a6a841c2850541420616b8442a0ff) (ReplayFast.packedGroup 6 0x37c37e875f017602e403580690e160a7430182890bc230446128cc308fa3b1a511c27b09e63992508c4fd09f2095a4fcc5e30a8e08a47a384f0936f26dc0c281b703bd27de2b4822109b527b60bf81c693ab1224858457582d615d45da49b9828230aa1b9c0a106e526de2599060819312cc7a240438192010a0e0c543038126462848990935b07f467d41138a0a044a2cdc08b0b3526a62e4858b00e2001c0d049a7810e35521afc39f06bd266e2828fe69333141c748421b843603124cacb750aa9258672c852e91db416c46848d9884e236246dc4050239236653a8a6d07d22aa2469cc211796040461f48cf811a024c1b9480d88aa0bbc2364305860a11ca402c0b519711fd627e84f904a91e9e14187a68f43055414c442b882e1074215815301891cce29384928e271fd44ea4705a05a03ac817469b88ae063c237466b9b3a123c318c4cf038d0096012827d1d0627b4286866b0c6211240c7827d0d36078c69b81c68dbb3b9c05b80348d07234c533466b804a09f44f6866b0322063c36e81e3012235cc341846d09fa115401a812913f11a0e341866b004a063c4f6827d0dba078c6b9809103220bb401a80e5025204ea36ec0250d37143413e8e1a8d07058c4f6802504fa18c40c7850d2152386c0f1466b804a09f44f68631a15a0d660f281e7043a071a012c359004918a61418e251b1518066c9847185063962012c50d004a04be224812f04eb109c20c4025804a0f6c13a860113be0bec23883c715962a1407588048c0309d401283db095a3a0c01282750c02220445283dd113518061ed8601095b0bec1e14275804a09d44ef88bb08e3409c45342759d0600941ed827507861ff43008901095a229213ace8304ea11c2256c96f195e157c38984ad0e66287213ace83004a180477382ef060240ac20b841d084a047c13a83db09f2115c5d3909c84eb0f6c1e280eb0a2614342378185202e3d2c31489a71fbe4294335827503721e82314c86907d20fb43e346018ffa40ec6c9867f0c12234439743599f4a3cf402d8358804b00941cf80251f8a38d2256c2291136223c21186dc895308a451e41d181d63cca093c1cb054100960938025079211b423980ef206d009601281271eda22ec18082ef0a1a3b9c815841d025200d422b846f030a05dc28884ad0a6107062a3854514650096093850d03823cf47d283011c8e405c0c980250c51070609389ed03a20bec1b9809303820f2473080e9216626e401a41d19d060744238c81d10e22294318885e83a339ac3398cc308e207447e28417084a168c69382830a06150c34141d188e207440938e830792037473586750cb218041a881c11f3a412c4768e870951180673586750bc6105c20e8425023e168c8618a2488e307440938e83079203bc07480dd1dce42cc2868fdf0d36109420b81c1006a115c23890c1030a12a4467870483a3150c74182d703a2207481188710c022294318c6310842223a300ca2712a628543008509084210ce1a8865d0866105a318c8350a1208a436e41d1824e0c0417785431d06140c7358673198642cc3188ee7082e1074212811f0252168c693803508ae074466382831fbe1a0e5088a23097a108462441d18b4639ac33a85e3101a07444b089f70d06362a396c1cb1c1918c681581268c03254c50a8509097a10847a645e5836e3832219c4251a41049e09388bb0bca049c39a850d0c023cf42198fa48c5300ac7fb46018bca049c5698e8313da2074314847306e606141a886008c532b4c65782d7114a21c444d841f0e5a13bc36e4601995e26dc3148631083e18044a9899513522662300c8b7096e1a142bc86011a122a5c6c58a2e8dbb217c45b866785060602318ca27131a3914563462994ca258c53189fb096e08a428c8451098218c22f2cfc5215d157e2af8aab08422a2a2afc41f08462a4a2a8c41f11b20d9c2738628898b32146498557192d126e5468aad08462a5214bc0931ead049e28681271eda0a5c79e8fa5216e10ce17f9017032600ac7238ff6852f049c7b6829713da143424d8533086619f4321855106e60bfc5fe8c07098a29f40c945518936105c2128f8c88670a5c74d83511d06049c4f685330cea19f42f185f50cb2190c4cd88db0aa2109421945518cea21cc2fa8a57030a12b2093c1271f4a42dc79e82ff06b3064c0158025202e391c2868ff6824f3a0c73586731986144c14b89ed0dba049c21285a30bca12fc13f84db0aa20e1c1ac83a306e60bfc2629059032600ac0b882131c8113161b982ed083a3b9c0948fca86b3024c0e0904b082a0dac09d847308da015c7238e6e824f105c14b855f217e3c8c2628e830dba39ac33a865906a2070474d835911da3f2c82c8e870cce12fc09346679cd619cc66190571d9236ea2afcfc5082d131674186dd052e27b428684c5084a168c34d8a49097e301c26d8413079a15447739093023e1054094855f06e60bb417f8b9b1c7232322afccc70abd131620b90bf1e463a0c36e829713da070474d84c51f9641643338e8704ca3ca2333d0bf1d061b7479181c1098a3f2c82c818506b23a6c73586750bc60a5c4d681271d0e12fc4678666898b0e0c2624c079906301c0e981cd18a6416463b4bfd9236249420f9049082d10ce45384331507107c44e4a5788323a1c08f829504ca21847288a5717f9)))) (q (q (ReplayFast.packedGroup 6 0x389e08d8e329a630a146984e25904a3f944354e238236020a0ccc30900660662706c41f0c5d34366608d0d197d382617d88ce9c070fb48294df9811a02447094dbb8a5636a61d080249b0b09b412a4d7f85ea30126b9c1ad091d32d601c84a1189219542c74c1d82023072476c22911d928d65ef846317d51e8e26b849089c70324760864f09c632d2280cffb01910da66d48670863b053427a84f309b20da40628323063a12521b4c4f509e60834108848e863b33a42464113863a0da40898b76863b0f6c28041138f460f6c06e84f302261b641eb831d1469355e25c8a928227044c08a8d7301fe0da42858aef16522dac01d80cf0196361251ac553205a28d23d1c36902260f6c280850b1aae143c4b786d909e60f541eb83911afe1e8a6c2c0730b0a16a46aa80f916fe08fc15682649aff2ca427983db0a1e142c1ea83d707221b6427b854f1dce299c51a84db19d2083c5bf825b16aa09043894a3589e613dc2858c19056e374c51a4d739aae044c1b483db09ea13cc2a7850b0a1e0c9c02e896f0db20f5c1ea83910f4604545778337170e3b9c66d8cf309b6374c2474cd3819e03e23d1c3db01ba154c08e8c0d00fe337c599801b00a22dbc1da8cd30f45355e0b1811299f7145c7708fbe996f016c70483089747403444f44ed89da08da3d1c7a30a1e204a3d1c50d0a1e3fa21d2c34107ad044e08983690f460f9c1f683a50a1e224a3d1c3a51746143c285889a874b142c0b28d568227044c285877a82270da41ed850b0a1e044c3cc87a30f360ed41f18797084e0e92089c1130a1e1dc2089c3e3076a32dc1b481130fc2144c76087dc822732dc1b483a107520ed41ed811319f61fe26abc26d16ed32de1b483db0a1a143c3f783b507c60f7c3ec87f70ffe0e942128fa70f860a0c0b287cc874b13cc6ab83d0846b12ec65b4017874a005a089c44d0a2a14bc0898675046a191c2344d57867a2e1a6aac1450e9934962598fe292c3145c4b04a678db214042798a6701892406285850f12de1434480818914f72ac453d8abe9a430f8c6904a7394e629ec5354d2187d22a92689c0511b7d331e286850f1b7d2e8e28583e101be2632553c50d154e0e841f383df0ff2125c3fb4aa78a1a143c1d087f1092e41ec55247f1954e0fb43f84ad58a16099c5b747f987be0f9c3fc46d989e6053c1ea450189e63d9a1b4c3db06d20ed4663436987b61434663836907c60f7c1f385010eda1dd424b8cfb0eed1406279850107ad1896838889e8a0314340b18879113e0c7c838436987b6331c1d9850d0a16140441a88ad01be1dec68988b309321134440815707320da41ce888f0972189419e834515aa2ba43158ba30c96406a312c4f307ad0da628586d70a1a22b436c88350aa6153c062839d111e12e41b486250c9211ac0c28189103a396c26d820b03bd344e28583db198e20d406f877b19f622041ee8163114933ee2798de499e7133c6c14ccb899e136a663c50d09e6142c28788951136127424b88771bca225a65ec32307a509de11481b904ed31066328c410482322a150c281197e0a840db8fba9977143c6684cb981ba180c1ed8d24996f06245494caf9d1e31fa642c01f1c0514de64283c4855f14dc1574c9b8a2612ec7c14c938a520f5a646c50f0aa9321e74683f5190b01641e14c83851208bc1384c77990e11ec62c4c6f83f2068a605c37f1815314e01f82c306c63dec624c0c700e930ae10581c68be732fc14085f2984b22b48018834849b06cc0d7824d1a51308601c807298230e0c8144c0786a2105a5fec01d17f909ce117827297fb00c41834bcb83d608625d3c179040e06b2026c04d01e12ab623c8f590b9a195424f4aab9c960c5454fc00f002a066a54ac2cb2095091e0308063048d2a4e54984df20292a4e665852e951b032c7b88074950b1424733419980b60662491c31f0a4a114c79e8fa505f235fc249453f8a4214fa48cc4590642124a2acc515098215623c3c4fb07a91e16542878707be1e123c7c91912460f843c74a8587da0f9c48949b7889e192c32b89b708cd29f602d829694eb3ec456784b9153d299e720838507a129960a68d5694c7051c3a64a5786fa3d6a071c5ab1a96038a511c091040e03123aac377058e0c4a2d0c03b0b411d2e0a380fc8e6b31841208c888dfb032c03a46f1884212e480046a9883e3ee22dac5b50d2d0f3652b825a853b148436883cd053a0fb41ef8a230d521c5c355cd150d551aa636883cd053a0fb41ef83db0a523aec21286f10d521bde1428ff28d531be468a86a88de31d2c68a86ba8a23344c301429d94461bc43af829d084a14a437e870b182a361446843cd944614443788e9d017602e414e83cd0a521bf43af829b050a0994644429d8a52149475d87350eaa0fdc14e46f18a421c92288ca230a221bc47bf86aa8de3288c28886f1084a01ac5eb8f5e8a231b4402e8511083e108453185290dee1be470b86f494c71bc43688511083e01742128f5d1d761cdc1fb87448a23144478e86d08e03108432e46f1944614a453186f10e521a4c144870094c714a428885310ce6330c5318a650dfe0a0c3774a65982a0a043884a639cb214c2519ca3318c1295e13f86928d6b3e8c35a4a49845209ca519c47d193528be6798548944b107c1ef8d00853b1b9c3a1802300321cd420286b901e2) (q (ReplayFast.packedGroup 6 0x26c41ef89b3051227ca092c939124a0f7c48d410b8f0a1e3a055cb9b1cf1013611080ab009a39bc36c80ab15ca01362858221009a0454136404d809a2dd404bc1171c6501365ae80970a1e042c026410d85823a9a07acb3d02262c32055c1e50a160884136810d04ca08fc07f81dd03b202ac5888b09025a2c2c6b08bd30b6209bc6a38b150496350c58740ab83ca142c110826d0232099411f80ff03ba0764092803d00be044c5af8b27011205b406780ab01ea16ac2b682bf0a1a143c04f80a106162e0c16082c317163e745c841e583ba07640928221026a08745c08b5b164607940b3812d029a2cac5b6826f1d710a662d285c2843b077409a81d9024a087411081c916b605b4589812d02ae2cac068829916da06ec2df8e1c83cb0e84286850f073e2ddc1818edd16dd077618e8125007a08840e481dd01fe2cb40638d7d1891077618e8221039207743448b2c83bb0c742a98125030a07940e481dd0122087408c8a6683bb1a2457c41d78a162992092c1250ce2075c5c2850d0a1e077456a805b073a0c2a0eec50d0ce23ba4092821d063a07743a984d7160e0e041bf8b030d1a39023a9c31d0442025c3388b3903921a220eec1250ce2075c5c2850d1dd208740ee84d7160a1d4c57f83831f5e0e7459f84f509e619e46e9848d16a11d4e26b8b0703ae13d45828af50a1a3ba4279821d094e2cfc33c8afd091a11dc76c875316a20e644004b3f8296053c20c41dd8442025c3388b390392031c0ee8ee49673142c28780ff04da3adc5c78b8083bb049433881d7170a1434774805f043a08841b081dd15ea2bec26b8089007e2c145838faf03ee2bfc1618b2d01fe01cc2c286110c8a3a9c09e867915f92cb6285826d15f107761b081250ce2075c5c2850b044207247d781dd06c61a2407f8a6584da2dba0eec1dd0a1609b45b94671824a08840e48af3063a2de20eec0ff0d11049633881dd03b22cbc046821d09ae049418e8b4303ee2cb459d837f14c92cb60468b2c8ce30774046821d0442029c05484d7063a19c45328b2d80d639b42154a659672135c5a18b4109ea13cc59d848d05823a9c23b8b2d0c3201a431e8e4109922cfc2ab8a65166d19c6046850d0a1e01541b88303061604d41a3833d0732009c5868b3d1d7e041c3384b798d12142c07f8eca96a32d4443e4b2d8a1a143c5a08b43165a2ce423c88a910fa225c1ce82df1115049618e84d70a1a13d4279850f043a0494181833d091a2a9c0d78d9516862cec59681fb18152a9e286850f003e379a2cac1fb0b29200628685531cb637240468eea8ce313d4279848d0a1609b45bb8b7916ea2dc455384771001049618e81c906c20e741b88ad503ae2bcc01c86710b26162403a40978a160884092809701ca09b25dac8770b830f7c43c4097804600a404b8e5b024a0884072839b02cd025e2e0850d17aa2ccc01e81251646008c014802f09e613dc10e81c90182306409a825516da2be40d680c7012e2d242c982410b8e2ed25c7c101164504965c784f702492e3e10e8023005213cc33c8ddd07b102ae11f80ab014a05146dc8b7d04962d4a5c4c50b18892e06285826d16252d760898b128b83170400e8cdf16af13cc6f14b5196a211e423d8b8e96a32d5c23b8b508b83088410e831d15de14345ea8add003a1704018850f16ba0c2476d8ae896bb008c01483991d7d1b6608c810d15da044c56c45c180f639ba18ec2211c4e0c742e0832709ea13cc27b855309ae12345ae8b8717020cbc1998b8315d2388c60686d904ad2d7627a831d09e6135c24682211c4e1704193850d0aa6143c7d5830306e21b6456a809109e613dc12d8e191d0d2b5628685530a1e07945c28fe08db33b7c76c81e48b83142c1328b8916e22dbc1998cd915c90c76713832709ea13cc285821d0442135c18e826516de331c66d801f1ae50c767738e27064e087433c8ad5043a3b9c33c84d71cb2389c19384f509e6154c110831d15d239bc6638cdb00b6123c0f28e650db10c7610e8ee70cf23a3c19d813d047e389c193821d04422d7418e85c101f53a3e71383270aa608745c38cc71ca2007c02d81c703c9389e28582211c4e0cdc19c8b951d1e04641364e8f9c4e399e19c8b769c4f0c9c27a84f309ee154c1108e2715de2e2426b807f181a396424681e5171a3b7c1948b951c46095a713c50b04420cac713826516e239645724e27866a0cac19384f509e613dc2a98e6715d62e2c26b8e2700fe303424682571dbe0792733cee7043a399c33c4e6f8a1609b45724e6d86da3e725c4c50b04ca2dda56ac13d1ca2303410e822115d22e1c19d8b8316ba0c742e080fb0e9a08fc58b810f15a92e1601980211de10c76059850d09ea13cc285850f164e2c9426b8cdb0606331c247839f003e104c18e81ac96bb142c28780ff04da2dd422384128b8316c431e85ab0b820c9c0e4833b1cde39b40ec81dd1ca22d7459c8b83007a05b426b83cb031a2e245c28499135a05345bd4e6f8b5616440638d389cdb143427a84f30aa6142c2878afb1602336c1818cc709ae123c1cf805b082639940f24e67816601ac10e8e4120c539965d38edf01220c7627984f7063a046412a4e59843a0c9c66f801b0cf21b6408b80829ca301546634e4783ee3aca3d3c7a70f51235e49f88d7031227624d1c283050a268a71ccee70189) (ReplayFast.packedGroup 6 0x2fcc5fb85ff1b85092e5ed824102de03ec5f281450112018402780cd004600a400382590ba617f42cb81bf051a130c5fb8205018903ee07d812917b903ee5ed8145019a03ec09141fd809e03340178d6703e708fc0d841bb8466036a07dcbdb028a0224030804f006216f46b185890162068c5f080fb0376336c66b8beb172e071e71d8bf48377083c46c40fb86ea03ea0d1c5bd0b8e05bc0bcc241033d02767b0809c82d70cec5f8415189922fd209ec0230052001c6c140af890a122c27f404f815e07a401781ad015e04f45fb81fd009d04f61c481e901f7008c0148007018902be5f081f317c607a401781c680df08146c1400984822edc637400783462fd40048be1029605345ed8bdd17d20904037816b0baa16c467a80071a8e162c0bc847518dd01be05780cb17ca01bc07d40af815e00245f0813d02a22fb423d8333155607e40a68be882a300245f0814f17e602bc09e815117de022c0a68be91862171c5ed81f90482067c0088d6682a300245f080af027a092c1938343067a2fac01f84c917ee05440f686d882a33af40048be100c604f469f808717ba05440dd44c983f61652125c2cf00122f8406080bf15e23a6c67c847503c22fac01f833900ea16146ae85c513da2f8a0f0c36b1f3902be060814f17e60df41bc8bed17de0b3c057832706722fac1b5835f20a902be054814f17e60df45f680af0b0a0de45f782cf00f201d475e8037007e0d0c5f5836b1d4a41520ddc68d17d102be6ae80af00122f840dd84750b8a06845f18169017e071a0ddc14d17d21e9c05480af00122f8409e837917de3a6c1a1868c8367032c0d1c01f172d05ee0f8821882f301dc19c833317d6336c5f6416b82962f6c6b08bdc81f7135c5fb4009803e0022027c24b17d100260278bf717b62e5c0378008816733d42c5807906762fd2027cbdb017e02cc0d6823f003e2e5c5f3814b029e05345ee8ead17e62fa4027874a816705c40bc8be3029605345ee8be904de135c5f18bdf17ca07840e5880a809f16ac2d98d650c36013c0b4817102f22f7c5f181bb0392072c7678be4809f06bc4ea847517da2fd41be8333063100260a68be9029e2fcc0a58bdd017e013c0d781ad001211d411f8bf71ac216c431e89ac809f05345f4814b17ba030405f80b9016605e45f1826f1d7e1da2004c0bf035e2fd44ea8bed035a08fc23a813d02f600240278b970666053c5f9837d17b605ac18c404f97ea01ec705804f203a28d43ba4009817e06b45ed8bf5047e06bc23a813d01f616cc67a861b0b161f5c5cb833300ee002418b417b817e06bc5fa89d517da06b411f8475027a2fc41978bdb01f616cc67a861b0b160c5c5e7800917d601dc66c8b9680df2fd40bd8be100de2f6a0bec37f07022fb41e58bf282f711e45ed81fb029e05345f98be90482068c2e68663135901be0a68be9029e2fcc2ab838117ce3af403081b300de2fd40bd817d0cc235d418c888306862fb20d9c14d17d207f40a78bf30aae0e040a58bdd010e04f405f80b10b3a17fc33184c908ea06cc76f823f13722f8a0bec14d17d207f40a78bf30aae0e04264817b817e2bc423a8477035e05ec5f6817d057d1f7e0078be3063611d476f46d989ae2f92329c23f0359127e0358ee7018a3ac40f4820d04062f8c5f08be502de1f7c0d080cb0b9a198c70784a70db22fba0fbcee7093e2fa40fb89a117c5127e0f781fd093d07de0f581f7093f2f945fb83891ba505ae30b8cf501f5007e3298bed02d62fd47738067012e33645f582c117ce377c672801f13562a04858849f17ed2a060d590a293572f9c672801f17ea33646ef8a35022a05ac5d38c29036240744d5465397ce04540d2c345010505ae5f08bf502d62fdc32985cb010601ec5ef832700a228d4556416b97c22fd426b8be502d62fb40d286530106172c1a08a3508e626aa0b5c65317ea025c5f88cd917d60b04197847b03da172c5ef816b1bfd11161938339064a0b245f541a58726019c0488f4104162fa406281f902962f6c5ee82411a3616c46a3844503491f7e773847b08f22fb46eb8bf6834b1f7c5ef400b828a0184120800b0b2e359c2e380110349002e005800d1ae129960f4820104062f845f4816f048206942d78d1a91b32fdc1bf838117da2fcc1e58bf107960c7c1e284271bd6277c26188d915022b1c1ee8ab694c307ac0e58216945b0c641998bf493eb0aac5f349b58026005407b85af0341186630b861919ea351c07b8011034107d604481f50b2d26ce1668eaa936311ec5fa49ab97c62f7c5f281e10396205a4d1c2b717cd194e08a8be6893f11dc5f58a3506563a9c329849e837b07dc0de49a1974e092e1258be6900302247db47ed85262f723efcddf17cd1f5e08d8be68f6f0dac60847a7829e2fca3c7cee719d11d4e0a38bda833707b4031819b1a8205a40b781c919fe2f8a2cac4790006165236cc38b00d611e47588be302de171467e8d5d039616145ef8f9d06d62fac71d8dcd172d000e001800d1a991a365ed8ebd1aa11a2673e8a488d071f7c3eb903907de0fa43f64671897612e448845c387ce0fb455245bf913a0a0c42a45a5949a0a0c50c456d93ca29841408a2c879f0c744da828913e90c76142828313490afe1e784fe843b079484b87d083cb1e9c3db41dd93561a0a0ecc1d90506268c14289a083b3))) (q (q (ReplayFast.packedGroup 6 0x1bc5fb8ee7003e2e5c00381fb01b237240628be3001217146ae858501b62fb41bf80cc81b7007c5cb8445003e2e5c03c8075007e2fac75e82c9067e0c9206cc1fb003e2e5c1ba80b3019a0e145f640cd866615aa059c01f009e2e5a037cee7000e01ba054c0071ba5029e5ed81450d19013e0598bdb1dce001c03680090cf22fb419980a9014a029c0278bf31bba01a45f0847b136a186418a404f81662f6c773800700da002433c8bed066602a4066804f063201a423d8be0819b0ccc30b861b19ea163c39f800500ed02ce0d98be5000e03fc75e89a31af100265cb81b317ca001c5ed8be7056e002407f809d9af23af2004c1b317ca08045f0820317d208145fb8479014a0022027c0071dce06cc5f2806f17ee19e40628bed0706013c1638bee80c318443aa404f86663a9a007c00700d2288c5f1858d0bbe161430e805f1dce03146e9820f041a2f945fb8be903660dec724817b050e391a006c00d17da02745ee800f06fa0ddc5f9841517dd003e0078bf3016601845f0800f17e602745ee8bdb009e033420a8bef0116036406d8bf704222fa40a28dd081b7036404e8bdd001e2fcc20a8bef00c22f840068bed17b6013c23e800b06ae2fa4253820917c50366061800f17e62f6c06680a503662f940a8820503fe03f45fb8be30b56187c0794061803e2e5c06d847517b6018406c820117ca06cc027820717c602241068be9028a165c6ba800d145a2fb2079c09d17ba00345f684150d1e2fba06dc0d904022f940d98bdb041a2fa40a2820717c602240fe40d9801e2fcc059c02300523902007c02f01b62f84007820d0ca6036c5f0800f041a00bc059400f81b62f8401780f3001e06cc5f28201016702cc23a81ae801f2fa407d800d17da03345ed80f30e9616cc30d85ad01b62f840a3809d17ba0364030804f005e359c0fa800f17c60c6c10384751cf206d207dc00d17da03345ed80f30e9616cc30d85ad01b62f840a38061009e03ec6b381f50fbd03ee57881b317ca08041268475016503ce06d8be1047e0034212802f178a06c206dcbdb01b609040918be881b7036c5f2800d17da03cc5fb847d01f602ca091c0db17ca00345f680f317ee11f407d8007047e27d207dcbdb019a07fc1018be317d20904125874a81e7036c5f28205027902c623e80b081b706cc5ed8147001a2fb402789b10163392c54f831a813b02745fb8389000e02c40148dda816302745fb80b117c22f6c09f804f019a08441058be917c609bc0d18122813b02c45f08bdb027e00345f6804f08fa0dfc04e80f317ca06cc06d8241035a2fa2079c09d001a2fb40588be108fa2f6c0ff8a6517c502760068bed01622f8423e8bdb000e03cc04e81b301662f9412089f517d102760068bed06fe02c45f0847d17b604fc0438061009e363c2ce8d470c36027206dc00d01b62fb2079c00d17da02c45f0847d047e02ce0068bed17b603340118029000e03141c3838317e630bc5f740b1805e02c405981b30d0e2f92059c11f016203cc01781f3016503ce0068bed005e0dfc5fb820f037606d206dc37f01672f6c043813f019a013c6b340b1801a047c058820f027902c631b80da801b09645cb80fb08ea02cc11f8bdb009e02c45f0824117d22f9c00680a5028e04fc0798bf317ba0ab41498be302de06846ae858500f20f2c0b58bf4801b02c45f08bdb016609045f4804f01f611d40e381ad047e001c5f3800d05562f92006c04f0366071c07d847510022f8c5ed80b304822fa411f819b001a021c14f87ec801b06cc0cd8219001a3eb42ee41ad840608245f28be303662002058c1c7016608fc5ed8061005e36645d381ad17ca2f8c10681b317d205140588ed50502177c5e5425981f60c7c00e8cde838f09640e38be884b303ec0598bdb04822f8424488d8838f0dd407d80230052001c062821111b105465ed80230052001c0a840fb97b603340188385064a0d0c1a28b971d7a03ec05680a901ee353c1c940fb80620e141928345172e0cf45f5803f06863af41938bdb019a03ec5f9814701ee33d42c5807681f70e140598bdb004600a400380fb17ca054670c8be91ba609045f040fb80620e141928345172e2fd45ed80230052001c0d980fb028a2fa4674849f17ed03ee0188385064a02cc11f8bdb000e2f9c0a88be1048203ec5f48bf7055a37120a8c02f036103ee193801f02a22e5a059c385003a071c0598cdf172d02ce07d8be50062071c1928bdb019a001c57880b307962fcc0a380fd19ea096407f8be7056a35e212cc1b308ea2f6c0278af113522f84057848901b22fdc5ee8381134d02ce07d8be5036600c40e38cf917e20f5475e80b30519071e193825919ea162c1a28b9701f62f942458ebd067e071c5f5448b836601e21c9c343067a3af45fa8db317d509665ed8259028e2fcc00f8b97051b2f6c06683cb1d7a03e212ccbdb019a03f2001c0030c2903ee5ed80cd006203ec1028201040607fc5fb8be117d22f8c12c834317ea11e45e48d47068a16c45cb8ebd1c6d096619284751ea6092e2d78bc881f700a40038678816300a400380fb17ca092c5f08dd301f62f941258be104022f6c0a2808900c2013c017837507220e2c1c980b11b1e2fcc5f78bf70bfe18f42538dc30aae08fc26584750369092e5ed814501120184027824104960dd41c883930162) (ReplayFast.packedGroup 6 0x3b401a41f989720a2a06dc52501b505e60fc81788aaf032c03c40b7829e38aa017c02f016d15461bb8f8687030d0c1c040f38ad203ca059c525016513b60638c20899708846f444c980723122263c3fb1925130e2928918893f040c531448b87ee3a12233c4b31e1911162838550877b141c1de4443899a0d7a05bc01d016d0ee625b905e872b08c48024393893a3e4a1c7c2c907910e061c2809a86a70cf470341338c4604cc1a9437f80ae34721bec1cd1a710dd61a182751c0d0436195810c86af03bc0748bac867f108416f83df195d0c964688d9f038d0c6e323850308423d0c25c84e50cb90c660d78ed921590c562958024861f05cc615430d84fa3a62155c27d06190a36292831f07a10a2e2118fda850f140c65442718712002a137c50f0891027613c85690139066602d819884b3110c16b8fa90cea27e4339424d822a020a125c4b3097623e210ec561080d085e14a8c8884130fe46914207878a0f0c02c830705920f5a0fec51703f7140c6cb41f784a234b485841f58a12150c6d541f39f4e10c47a841f18976062432385e309da119a0f2c4711cd5071e1f68e6a837f182446841b59e0639aa0d9c41f1f8506c620f8509077106b6006848e83470994203826283430e54616419b89fa08cc118904e82fb0bcc239417b892e14542ed416f82de222476b816f05b221ea0b7cbbb1dad05ae1408289147d054606885a08293015c6cd413d8af21394232412389563bbc13840fd8ac234aa07dc4b9096a2b42079c2791919036e2028de481b30f7c72940cd8a123352059c45906421232058c7f90fe102a646980a91812041c5d740a9820a040c5d040a78fc61f941ef87ea813b088415e400580d20012037c513078a0f241ed82d70a01018608f826f083a0d446a2404f87f60f12013c1b91905007e3348289023e39dc349400f85d60f22006c4fd09f2094a005c2111d8900260f2821d050a0a243dc400780aa0a5a002c1711365000e006800517da01ac001800917c207b400f8b970366017c003838500162fd477380c504162f8c044800f0b2e20042c484751c76336c5f5400f801600145f6806b070a001c77380c50422003a005cbf500162fbc0458bf7000a2fb41c2800d000600245f081ed003e2e5c0d9805f000e11e424f8be9001e166c7248615050a17640bd400f97d205145ed400b97ee00145f6800300122f840f6801f172e06cc0078be900163a6c1a180a6801711d4004800317ee003c5f4800d17c207b40d9800b17b5003e0028bed070a003400f8b97000e127c5fa400d800a2fb4035800300122f840f6801f172e06cc0038375001a029c75e8be91d622f8c007802717ee336c5f5803f00e216145fa8d5d08f21712013c8d9001f003c5f9800300122f840f681b3003e2e5c00680a717d200145f6806b0f1d003e001800917c207b40d9801f172e00340538be9000a2fb4035800707020de45fb8bef042235aa006c00517da01ac003817d17ee00345f9837917de0d0c6b584cf1d35003600283cb17d9001600680ad0009003600f8b97000606cc0048be103da26c40668bf4800b0c3c001800917c207b400f8b9703662f6c5f3800d08ea003c5fb8bf51dce0ccc066837d17e611040028be919d20ab46ea8f9f09b100161208c6f0b92357467a85851ea6001437e400f800600245f081ed0366003a006c00300122f840f681b3001a2fdc007c37f01610036001800917c207b400f8b970366001c5fa838908f60ccc36a8cef19da2fbc5f98441001a2f8c2e28d5d0b0a01e471d8ebd17d60d1c1b583a2801b371c0138731073a412a004c009000600340f4820f17ee081c5f1820d17d2003c19381b3003e2e5c003804f00c216142ec8079043203fc14f809c80c302240d9801f172e017c2e7860b0c3a1914263814902820a2c5f98bdd037e105400a869117dd013e0f4820f17ee081c5f1820d17d2003c00f8b9706fe0dec1c08bed17de2fcc19e8bf517d638ec2c28e1f082a2f72007c01f172e06cc193808900be129c5f787b717d600fc03a858517b60514322837f17da0e747ce400d8012081c5f1820f17ee000c0d9801f172e2fd40068bdf1b62298425385dd17de16243db8e3b17d50036001800917ea007c5cb820717c607a403481b3001a05c40078a7d17d60ce471d858d009e177c10b81b910a1013e00f8b970f6e2fac19c887e801f05c4001801f172e00241038be3041e2fdc0f480c3016a01a40068bef094e003c71d8beb00b600d41648bed066621fa004c069000e35ac5f7804f00122fb2027c069000e0e1471c400980d2001c0048bf3070e38e2004c06917ea000c00f8b97000e3b9c062838917ee11dc0f8875319dd000e5f28bf5003e2e5c773800308ea00245f080a91db202cc5ef803d070a2fb423b833317ee01d41c7858500c22fba004c0031dce001c23c847b17ee2fb41028dce8007000c369800300d601a43d1400380de2fdc773801f172e001c06d804f17c212440fd80d91b9203145f18009040602242e28be90b8e35742c280f300f22f6c75e8145048205f400140f3803e2e5c19d8bf1079605f46188bf2809f036c77380071ba60dd41918bed07060e1c0fb8bef17e6007c5cb808b06661d4c027857081b73b9c00380db17c202a41008ed917be02cc079867917d903ce00f8b97066600f41ba8dd881b7)) (q (ReplayFast.packedGroup 6 0x100e19288ed12d109d628883fd045e05ac12182730a2e100c74683f50786255c06e827519b9100e0f283db0786337421286f687fb05ac288824304e627bc1fe8a011a2a1eec1f68cb287fb27bc28b8f5d07b63a341e1894701ba33741138275847210942c185e084e7282451f827314f23dbc1f6902484e72824746897101ba1852121c5110a2e05ac30e83fd048609d43fe8c330a62109433a85f504e509d643b85c103c9090e1fe829502d6144430e85170806090c51b895700ba058c3e34243845e090c0b1896704ce2db43a488ff031215f2121c163045e140c14d827507b60f9c84784670b5e125c3ed824308460e7c3e94275845e330433a85f5147a047c13a44038a2e29ac4b5805d02c61f621fec5110c3a280c4ff89ef07fa100c7ae46f988260f4c34a83211d350ff61fe86f907ce058c3dd46f98a2e0a6c8008423073e27f230eca0914e228fc30e89df1edd18764b8851700ba058c3f0405d87ce0172288c9c5133e26bc30e8511137e0c9468a87aa8a2327144cf861d135e24ec74683f501ba0f0c66e84250a21187628989af0c3a24ec0b189bd0a3601743d5461d938607922f7c289198635ec332842504e709cc08f84188a3726f41f387aa8487146c32e855d0bde1a5c21282430ab6067425f868e82d718744d7861d02d627ba30ec61d050234c44e24259889a145428182588deb113c73a46ef85ae0f1a152cfbf030a0a92373c2d70dc33d1c54242a5854a0aaa36eccc910651b6608c8e56812309f46b740198032024236bc0190db118f600c863c86ff00641bf428b80320a2a2ecc0190bb102ae00c80aa8bab00642ea435780320d5a138c01904e1066e00c819a8da300645d646cd803235aa003c019000d002e00c800a8d9700644dd46bf8032397a35dc0191c711ae600c8cf28437006410d46b78032360a35ac0190db91ac600c8ebe88570064215429780320a5a357c01921811aae00c909c8d5300645cd46a580323f2a350c01917651a6600c8f368b2f00647a0454980323b0a29fc019183114f600c8ddc89c3006472044d9803233a2252c0191a0d031600c80c4806b006401a447d884a0f5221ac42305be01a426f84e11e421522206c1f918fd100e3978a0687fb12cc502433f892e21f214ec3df188d0a6e2a385451409049e17583c281e306a483a40198032414485940bb844e008e06e8caa8033008c00c90b30dae02ec0b2859681771afc35083f70d9a037c1fe86a90da1017606f8e628033017436580190176100c36b40bd9f3e124a05dcf6b00321b5a05cc281024e32fa00cc0190a56008c13640a5896a07ea035c0a500e501a625c833e80cf12e42268a2e803342cc29e80b90032008c35c86b100ce102470b83c3094a35fc35782d70d6a1ada033c0b90032008c35890b307ee165a011c163216610142cb40198a7a0064373801901721a9401181630da1008e00c80b90d4a42cc1ef841f00d610145eb8753084a037421a4019817242cc29e80670032037401188db053a1b4435c80bd1ed2109403485130d7501a620f8d00804703741fe806b0ea61ae475d8f9f084a1aec26c86b70e2a01ac0348a331931006629e90b3017202ec00c86b902c6165a00ccebb084a01ac7cf83a70d521b440b1806b00d2008c00c80f10d76307c60784d90d6e11f423d869881770f6c20283fd0d72383436840b9a166019c011801901fe02e41d380f101520ff47bf40b9a16614f4206806701721b9c3a1875f07ee02a406e88ed0e1502e620686ab01fe42cc05d80b900d2059c20486e1047e0a6c29f8735187d14fe05d80b90dc208fc14d8067081a01a429f8105178609045dc46e1817203fc03390b302ce102405480dd081a24d437086ff11da1bba355c0ff00d2019c011801901e21d14054851307b614c47ae867f0df2182472a82508a7f346461d82850e2114f67b2853e8a3f147c29e453f8a7e02ec05c829b081a01ac034805d0dea1cdc14285610d5614ec28f8c770e611c561ef83a10da11aae0348c40881b1ca43d18f5f20a21c943688f5f073a1c5421085130d561c5c1ef85311a0219d42128ebb081a0d1c26c846d0e421c7424b81f88d57144c7af86ab1a0210941fb8eba8d570fb435547a387423d7a3c7c881115a1264459475380ce0472274c22f045224fa1dec3bd047213a42778dbc881f103c742474b88ae05c42374741974620b236cc08f19590b961da804705c91b4e02981968d2330745e1468f99ce4232048c09117fd00060f680cb00022a32346cf030a591a1e6608cc51d91176e2ed8ce68cf341ac41b466b9086212c1ef88408bb3176434d8f368cd313ec27e848e8cc741cc49584b7159d198625c88108ca706146c545778a0a3492021c0431ada15da322c5030e8118f602783fb098e0a2c16483c28c3b34c4504461987b60f143414615850208bc82e460b88523ed22ffc89d11760f8c44145d98bb211b22fecfff10d5176e5348f9e8bb3397c0c884728bab1a6c82740ab816a2e6c2948d5f0155174e0638ef28b9f165474645c9952225522e3c27f04a9171614082728b7b101c83f45b194160f7c50645af8fb212cc3ee45a18aa602bc12d459d90b212cc42e45118a223e222cdc34719b63e7a2b6c2830d250f3e1e7856c8b2f0a747b34595825609d22b8c4fb09ee27b22b5c4fd09f605fc335428b81ce) (ReplayFast.packedGroup 6 0x125c20581f7106207d44364157801a056c1ce80b102be055c109c21307361dd444f8889038e108478d439b892e41c442d8777064a21b2109c213092e41c41f6877684271dd41f6889e82af00340af8513001a056c1ce80b11dce14a468a8405067e084c0ab8425049f093c83881a71a01093e44f8d0103af0f7c44a41a7892e41c41ef889682af10141cc87871ad23b7c0ab824f1ba6069c0eb421392120cfc23e8212867f102c191c6f7113d084e28985430a0615e4829855d1a12084c1ef85a5092e225a0fbc4970972222a058c0b1001a0e840ad415f867e22ba058c0b101e600340ad8e1703ee057c45788890eea227c1f684210645057e24b9071067e13342058e030eed02c600681f702b6057c26b839d016209e40ac8de103ae078c019812d051f3ebc20e40b181620e6c0e08909051d07de77384850366057c00681f6899b125c263c4bb1031130e44484bd102d07de12e81f6890b00340ad440b892e41c4210888a873702c424d8e6b0cea178c10983938842107c442433f892e22d20afc569001a3b9c0ad839902b2057a147c50320a6128c45342138e8241c44c48d8b144102c60588497038b170c3ba415b87260cfc1c9887a81e3133c0ad86b6815f02bc428400d801a0584078418382b20712078c00d01e20e5c0e2839d073e060c2958413029e3ed20e2c5691dce129466580c482bf129426d40f1801a102c1cd8485032a0e6c2428ee702be031425286b9051e06ac109866901e20712242cee713ee133c0af80c48817102c24290b51c0e3cea242c00d063e110c1cc85691dce093c2528cca8817060c2958ee708260d0c205824f088710b4743440b8356133c63e4291883e108c44341839e2a0032078c45b035203c4666818283670a44147824e801b06cc00683cd87ee3c1a127c399018906ce00680db001a0e641e681a9049e06cc006831f081618dc727863107b6109425f85a3073a135c0eb849b0382140c484857b114d102e1e681ab049e149c2958ee7018a05546c243cd849e0034773831f0922133c2a443239212414a127c00d063e149c1ec41d784fa05720d9c3a1001905760ef86d303c502be24e8858801b003429380af097e120c2d184251b02057405784bf001a120c2d184250a5639cc136824e815f057429581b3015e120a0d9ce7307f61e8a057c15d016614ac77380af0c6e1aa40d983cb0f4506ce3c38e61070102be295826d001a149c05784250b8e1a4a057c15d0bfe143c29380af1d0e143c24282be815f02bc1e8415d83661094006815d097e168c241415d890605740eb81ab1dce0c8c2638636864700340d984250d2609fc293815d03ae095408c8e4f0646121426184fe82bb06cc212815d001a17f424185130d2615b43a287310e861c44205871c83af06cc00685270cd20f3424141b38906150c0ae800d03ae12fc2fe851320ae0a0c3a287310b3a06cc42b41d782ba149c2958ee703ae104c22181ab098a1234263c3230d61130e773854f09b6374c244c04d2135110e0ae81d7088617fa241c883093a22ba221c52b19d510a67e7883283af075c773868f197a06ac35841d78d1e06ac0ae800d0a5609b40eb8ca1197a3b9c0a680c483af1ca439787210e221c920aec15d087a075c2938d810986110a127d05704fe09420aec39f03ae003424184cf099a3b9c0ae41d7873e0c0c21484010a5609b40b781d7087a17fc2938489049e16bc262c48507b11226181816f098a20dc39087250ea62242214c39f001a120c2b3860b08521f4c0d58d3d0f75120e181852b04da05bc648435f990e1cd2006c3db0a563b9c006835f0a7a1e8c267848909861e8426384830a1e013c07686ae8f43122413687a08913122472747a18f4209423d1cee70f46131c19187a7035615223d3cee7211a116c31e47a381663b9c13685ff1c9e121428785370d9517fe3348bbe8a7b0f6c29383d486bf129c5da400d87b6149c1cf82070bfa3b9c006842906be133c29e435f885210942ff87d303561eec13f87a71a4d00361ed800d1dce32f43d184cf02b900361ed800d099e1334773835e8fa73b9c29e47bb8cd235a22ffc52b0bfd1e9e13f85670d3a182468b47a387b6182e773868f197a06ac0aec15d0189129e24e83e311290036295826d001a06ac1ed8ee707360d7e30580c4801b02cc1ed908d0922423c00683230c160d7c1cf83031b9605bc6388c8f094e325a3afc3e707c61e5a3a9c42320811d162d2849d13fd1d0e3dd849d0f851cde64383f50e6b0c1c1e14443888638d21e6c42507991cce1bf83c88e63251c24e894e8e5f25c424e89928e532b0424e8a788e4b29c424e8ab28e431ffc24e87e08e3b1fdc02e8a208817037c2988f8f1e2619d423184ef081508162a3899a835b149c101820503591c5e6c58ea31b451c560d487328e23107c7eb470b81d200d237fc0e907911be620f90408def108420f8a868c3b150c69746158a86151456845c19326071c3ce45af857e1aca2c1c09f060d15f629282068a23007c440440385ae09d61fa83c284e7109c1ea42439e12255a00fc2431e2a09cc5da82751106214473586750bea007a1fec4b3136d09d61398243138a058428989bf137a289421286f9082d09ce0b282438a22090c13983fd04ea100c51c8d150f8e071c2f786728807079468a83db078a037420188ed0f2d))))) (q (q (q (ReplayFast.packedGroup 6 0x4292831f017a116c82640bd98560572000c01f004209f400281df174e02f4295800504ca008413e81df174e007c23a81c9064e15f414a819d18f231641a680011785060613e8005063e06020cec0050afa085a0c0c6b30922116c5d3815c815f28642118a0e805f295420f8a4c8043007c1d0801f015e35fc0c085ff1542126c0e0802f000a00845d5401d9ce20bd400e86ff0d7d060600f83a1033a166c0c041c78f5e0f9c4e7419d8bfe05840c085a5015e00140ec83db04ee06743458185084a339c2374181815e17fc002802f2062007c13b8180833b06742818277038216942bc8d091f7e0a9a0cec0050a5619aa0c0c3992176414c4908a6f1a0102be017815f003e0e84057802f02ae007c057818107b617c4484802f02c20f1431880dd033a071c1c9840b1312180c2f785e088170fb421087e6838f24242a185030b8215e44c48e7b1441067624b819d0f160fb448f419d833a071c56186f51315071e1f684210fd106762a185030cba24a433a898b038e1e7a0abcd1502ad0606017801f073a067448486250d4a0a2411781811112108482941818a06125c2058819030222c20cec005206224242a1819d20011a9642c849710b50cfe7ce87b7069d02be00f83a1005e069c1ce833f015d18de00289e5092e27a22e0c5031212150c32e8675182e1702318c0050f660fb44ed849713b1159e55a83df1589075e7e68982834f069c0eb8624805f007c1e6802e833b00142b38421108500be0ce801f1e7a0ba46368ee7005e18dc34c460b92e625fc2118974833b007c305819c8bfb17f43d4419d803e0e840ce44398872272421189ce8873108420f89c6841b297420f8a52833b18c400f8005041a0a542be84a5073a0014295819504ca415c7358c89189e12fc3398c7d0e8217b40ce8973206610e2252ca83114d08360ac801f063e0e6413d8569000a14ac77384a5018a133c248820d0d273bdc15e468f93c20f7c4eb40af838224240574631803e248c31846378e96120a246c4d71faa1232318c5ff1212070400f80af0c170f6c78340218042229a2ffc39d003d0a9e153882a8b8f171c47845fd8f9e1e0401387b88b8f27c40138a4e8b87092c47a8a5e8afb00142be887310c20a04426457d800a213a05ec3db0a4a0c7c05e4567800a20fa253c5430a8a27aa24ed06f122a12dc55744838a4a3cb2057c00520a6400428b884c80430f7c44e401f803e0c540ad401f862a0084002852b003d008601080af0906123e13e826e89070c54247849d094e17f444f848307d23d72247c005015e0e6c29580210db209a221cc83903ca20ea057c315004202bc1ed8439073e15f221cc3e907de127468a87f6872728842108a0e815f02bc2414021862a0082153c833100e20dc4118f27105903c60dc8d0c804303c401087250e5e1c841c98005054e27921c9c005093a2714153c517044e037c1f38f12804303c401080f1091e39ac33a85e3054d03c624180f1000a14ac1c940f18872123c07885fd1eba129e002884481e33b9c07889f6891f14ac002849d003d1216368848e8043129c010876c854f0a9c41788951d9a1dd221cc4830a5600140578393894e007a057c0050a56007c24e80af054e20bc4558817051206e47218e6a854f001441e849d10890a462a3854511cd06ce76f81b284ff083c12d425d8d323cf212aca9700631094603402187ce0fbc43b400d806600c4010800c836706bc10081de8307228420f8896824b0a9c7004005800a0e8413f401d803a0c042b3880d0a1a3b9c23684f90e65003677386990d7e11b2002c52b001a09fc00281251dce066c294818304da09520c1c00d04fe00142948ee70366060c2948ee7033627dc34d90b104b5060e006827f000a097469a8484824b09fc006812505ea4082092c00d04fe0e747738549001a09fc1ce8ee70336097421c85a51a6a101413b81830a1a3ebc7a58ce7084a049408f841c84ef0e4c1484125838214ac281854d086e170c2fd8ac9131e28a413b81248b87140c21b868b10d20a0c42b443984fe00341ce8ee7087215262ec84a3806200ba21cc00d000a3b9c13f819b080a0e742868f4b0382339c21284a3093639ac33e864308720a4614888928947140c2e18aa1094615222e1ce6b20a619f478c892084bb0014006825d04fd16be0d790b1200d166e2cd889307da1dc22cdc3df20f115267fc9000890b3b9c0d9854884bb11cc2cd846e83070034002827f04ba3b9c0cd8484800b16bc006827f1e7a3e94773819b0a5600141cc81828b5f036c13f41ab8a4e133c0d5848e8b4b24841ef903c8adb12d4419455d8d52306a2a4c5691dce1524236805b0d52157412d454989fa15222b3cee708e611bc18086be899b13f4266455d8e9642c44fb81928a93115c12d90b11db2136a29ecee708e60bb435244cda02e11ba1cdcee713ee09c404e425584ae0e6c12a428b88ae0a2a242cda10e962efa23ec39701890e6e3a58ca484ff14ac012800c800b114c293850d1dce427c0029086849f39ac33f86090cea17d414181b50e5a368a109c79d064a253a0fbc2e70d5507d628985430de102c625c8700801b00340ad83a10161055e1cd8775113e2164192886a816302c4006815b073a057c109800d02b6055c0af851304fe0e7405881f5113e222421085291a2a101423e824e83eb) (q (ReplayFast.packedGroup 6 0xfbc28b8001034e3a346bf80dd0a5e19d42f1824281a7145c29786750bc63c2467d86730bda089c12380d28013145c01083db000200242978673198605ac0c082670f321d7c3d28c151d921094260828d0f3d099e0008021001205ac0c085170a5e19fc30486750bea178c13e8fbf1e120a940c282a10f7e1ef43e283b3096a0a1a069c0450a5e19d432c85450a06113c7268ec1030e19b406982c51bf637f2109c79907be1e6a0c0c517000214bc33a85e307b614ac20182670d4e0604109879c830300040c044038a2e14bc33a864707b6100c3cd83e90f2e0f0c17a82d701921e72201c5170a5e19d42f183db04cd05ae28b8001001214bc33985ed0cea178c01083e702d60a9c144c28912950a9e140896085130f9c784810312ca346450f416b80420fbc0008009004635fc0b5896084cf4044784402380420fbc000852b00460e84288402387da145c29786750bc6191c1ed83c50786037416b8f0901922622004c52b04ce0084000802305121f241ef87cb052a00245b687488513145c24787cb07d21f1c6bf8c051ffa1f32011c517004200041f381f50046256c4f88a53195614bc14481030b01008e01083ed07de14ac0118da9034d008e01083ef0a5614441d0802283eb089c358402380420fb428b83db000225744f984e900460f120d3cd7f147106062018ec08043008442480210ef206040d380010a2e14b433f86090cea17d42f18021106602e67df881b017221720c0c0211066069c00085170a5a19fc304867d0c8619d42f180210a560a947df8ecd030a07d46fc818104262aa48558a8883eb000428b852d0cea178c0d38ecd0042226400085170a5a19d42f1867f0c120a9413e826f1172228c45581f51119069e4378021834e008441d8809104220e4127884c834f069c00085330cfa190c010852b030240bc10982d308760a9a169c439038f0e7401241a78042000429986750cb2191c2a28503108a12cc227869f0192061416b865d06e620fc845842103f220f4421884108121b62057c771081a1dba010c0af1b7600820c0c50d0e910086000802105a602bc295826b0302071c295826b0002069a0e3c001038d008601080010a2e14b433a85e30a5609ac2e4818520b23efc4a288bf037231ca2e4c0af0a561186012817d88de11cc0be845708aa0be435a4181815e14ac0c0802485a7061467d8f6f1045008629580af000209ac169826b004a0a540108bd118810b4e0e38024842700942ec82f50dfd071e651834708e5069e2098ca2815f118435c80af1ede253a057c21308c21ae400085170a5a19fc30486750bea178c7df86870b920e7c28b854505a63e8405781a701e214940e345c98e821a2c37c85c914311a1e7df81850a8a09f415282a1015e407c25a8fed1d9a1f9a278c6f71549084e23086b90002145c29686750bea13c4352827d04de264c109898889e3118435c80010a2e14b433f86090cea178c2a28f0901ba3a3427882a50d0e407c25a8f3515351a1e7ae8ff088c3000428b852d0cea191c32084b30d7217d42a284610c621abc6238687081a107c2be839f0e811abe00086b908c218c400085170a5a19d432c85010cfe18243238641030a17d413e82a1129610344a444618002145c29686750c8e032416b86b90cb2178c2a28461180a13c428088292116209a318c5170a5a19d432386410192196433985ed0bc61abc31846b9800221ac28b852d0cea191c35c86590966113c32080c9030a0b5c1b986d28db32e243a446d381920b5c28b86d3180a219c20688648da7219484588628d7321ac71286408d2b38d421386948d6f107c46b46b3896e12d447746b1845e25120e3c927038e24b2357c4b3198219cc2a28517044e0e6c7d0419d8bea0672343c0010a2e14b433985ed0cea19642fa85e30c8e03243208631118a106c4a544f18002145c296867f0c1213c434346a59192106c4a7468b8f12106c3e14687879e0a8a2e4c281054513c600085170a5a19d42fa86470a8a12cc06484f103fa0b5c2d282750b92231c20d894c8b93000461a8ff50b9115f62be88c28c630124726844f0a8a145c1138f09030e2a141238017858a034c00b450189661402312c93d13a208d446a45019e02113c28085ff830a17c616b83728bdf10840fe44619f0a0b5c23086e0835b08040d644c589f2131221ac3df0869056e0ad878e8ad713dc2b5437d818e0df22e3c50913f115d620f8f4e888b107c72e413d8a0a04f202fc05f1a7d018e031857481b3107c06c431985b211120a8c2010631041e08381508a3b142428e45c18a8e33c22d2c77f08361e522bec41b12910dce048908906e513c629986750bc6191c2a2844f0dce03220d3ce351f3a069a246cc2b0921102e00081fa8737140c2278ec1075613c21c9cab3083e2b0218fc9d1083e2762153c1570f5e24fc7eb89ce842f120c822903e83b32ae450f8a530836246a0e3c4c10d0d069e21383d8833b171c529415f905a0f7c4154157838e0f7c1f687ac817b24fc1ef893c80430c7c34d8453208e120a00fcc3b020a2f0a000c001004203cc05e801f000235fc1d0815702bd060617a8472817b007c1e680018bfe007c0108ee70a920084002852b00023bdc1cd4001803e0e8400082770c4a069c00290311e390006002801f0002149418f848c8003007c010818104fa) (ReplayFast.packedGroup 6 0x273425c80b9002e4064253840a8177005c05c89dd002e02e40048d1513a600042ba4049884e012471a40b98012058c05d8017017202f4078852b05a503c600480eb1d1102f605d854b002e002400080f1027a345418f80bd0c4a1adc549413d81e202ec2a580170012000468a831f0c4a113c35b869e81e302ec05c80170012000429580f11a2a19aa078cd150a6619d432c86470a960c7c227869f01b317fc06440bb8176035405c40bb848a005c295866b048a005c2a280010a0614cc33a865d096627642ba89d08173005c00480f1002e091405c80d9096a005c00080ba817300040048247002e002405c80f19a2a10e206cc9c707be272205cc017017215140008245188e02ee143868e817312cc25a89ca802f005c05d88330a2e000429786750bc619fc30485f5017221ba069c52f0cea19dc323813c8177005c28b8001017614bc33a867f0bc6182406982a51065034e004816301a6005c000852b01e220ca069c0170176034c4198517000214bc33f86090cea17d413e8cfb030a0a8450940d38012345400b8517000214bc33a86470cee034c55e8aa909720b7c211813c81a702ec00b80d3106612e428b80010a5e19fc30486750bea09f467d8185054228aa069c4210012345400b8517000203641ef80d303f503662108009002e145c00080d900d218547d0883281b33454419901f01a7151c50d40bb802e145c00480010a56345452780bb073e36a41d08a4714be28ec1f1840c8177005c0048d15149e145c0008a5907be11142964017802e03540048017073e345406981a7017612cc25b849d123a238c1ef8f6e8177002400b80d3034e0e7c68a8517000214bc33a85f50a8a07f40ec80d90176288420d891c8177145c000816b0c6202ea0ecc009002e0e7c68a80d3034e145c000852f0cea17d41338ff503b1069e00b80d30002002428b852f0cfe182433a85e31a2a0e7c15281a7130215d44c441a7896614bc33a86590c8e061a0cec3fb0785061e2278ec10bfe1902069c01701a6035629581c681a7034c2e180170a8a145c00480011a2a0e7c29781f503f619d4339802f07360672069c52b01a6071c00b40d3802e002400085171a2a0e7c297867501a629542ba8a4c81a719642958501073a1ff200bc01702c60022024cf9d1d01005e02480170a2e00240008d1501aa14bc33a85f5030e099c0d380d3120d099e489841b142d061e28b852f0cea17d41ef8187120a034e20d85b08093002468a801701fe000402480d2830f151425a85ee81a7145c29786750bc615140c38fb303fa182c0698f0904870ecc55241878a8a0f7c7f681fd0c16034c37b40d5802e002468a85170002151429781870cea0f7c8538266802f002468a8243002e330433a85f501fe0004295828108be03542be80f199f6061485680f1004903562a284b5034e07f4305842101aa285a140c00112120a2414042438012000412182478a56091c01242438012345413e8017198219fc30486750bea000414081a7051212cc4bb8cfb030a0a841214289834e151428b81fd01b2182c3188a8e834f15140d342818a8a3fb40fe860b0c6213c200bc0091a2a005c35985170002151429681870cea099e281865d01b2108c5214247880a42820c3c5451496290425a80a5884207ea00bc017009314ac2518ee70bb2009200bc001048a151428b8017005e029452240178a2e14b433a86470c82113c25984650092196472686730bda1514729860b044e18fc0c38a85048e0e6c00b42459a2a00220b5c545096605ac7604243896612d450741a7896a108c0fe418d8846241a078c4a301e106062108a0a81e311cc773869881ab33ec28b852f0cea178c7848045044e19cc2f685f501e20a042e28d0d048a03540b6818d053203820b5c3b103f502ee28b80010a5e19d432c86730a8a182c2808023045e03c41cd88c48047252c20f894c804315142818f988013008400480230f6a0fbc1f383ed1382274c4ee8e1704ea0f344e68d7f05ae279c7d189e28047002401080bb00461fcc84783df07421fea05dc02107da0f9c1f78009004629b41d08aa880470084004851707b600041e280bb106500260108009004605ac3d683e30f560e840ab416b8012008c010816b07b635fc1e187ab05de0fa434a87ae82d70024011802107b600043d883c5078605ac3c9402380420fbc004802302ae0e8428d4023800200841ed800907de008c6bf83c51276271406e8e3f133d008e01083db000200241f783ed00460f1406e827505ae06044a089e51c7e26920c0cec109c6144c4a1416b81ba0b5c271402393b226fc25983cd180a42044ed400982d6008c0048517004200040c0852f0cea19cc2fa8cc3034e090c20d876884871e0c3c88ec9097e130481f878a834f0084004816b0302145c000852f0cea17d43238545034e090c25b81fd07620324345424380021e242338790834f0084011816b00021fbc0698798830305ac3e880090002364c33a85f50bf905ae011816b0042000415385170a5e19cc2f686750bc60f9c144416b80420f9c4338023804600841ed852b004a0bd41e1402380460024010816b0a2e000429786750bc60f6c1e280dd03023c243ce41818a2e000429786750bea034c2d2416b8ed6008e01080010a560fbc1f6802302d60a9c6d48d7f140105ae011802107da))) (q (q (ReplayFast.packedGroup 6 0x9b2061c0c300e5055e3bd87690d1a1d920a4ccb11f5d03ae438885f050622ea059c46d08aa3eba037c001013a149c68a806e80f7016c02a835880df01bc07982d500de01ec04e852b04da143c22f83c5072a0e04221827d050205740d68b9c80df01ec05982f700de19e2059c52b05aa117c0ca806904da314203dc13700f5029e54986dc80f703ac07480ef05aa0274287845f0a56029c0ab826d00f60e540cb8297013a11d462880b30ad60522059cca7193e0dec6398bc102da20cc11a81bc80f703ac295845f013a0b54053815704da143c07783c105ae0374267839509aa27b40cb807b18a231cc63d8ca3179a072c0f5816d019600f454685d107de138c3b2407b81d603bc03d40a7878603ac16a809d08be14ac0ab826d014e00b40d440a7813a029c07780e90a1e0e54059803482af03a42878156814f143c04e80e905aa117c295815701d609b422f81a9099e03bc01980a6835303ac0d4902f08121cda0d4c0e901de1aa401a81a91f8d055e0348ee902ad0b562878f151dce398400483570d960d6c16a43579dce3c540048e610da20d5c0ddc1290375102e25985050aee3e5c31582d7030a195c1b942f385e60092201c1850b8110062848c2287d7000429742f987d604ea0f1ce691b4a078a174ced903c502ae17c82e901561a621fec36b083902ae15680ab035d0fae0a58166855b14a4156428b9ce2103c406828a8763142441742ed85da0bfc35440b18a0a02c21d7cab7083e2b1a1bfc8a5083e226a1b4c867083e21a2110c50504410bf622f8741083e0bf4168435f8506214217ec18910550bde419818910350b163b782df0ee1075e0eb8762855b08cc12b40bd87ee02f4153c0ef05ee0f22152cacb083e2aea033c5050846019a13ac1270d560bf407783c684a7263420f8984845f294420f8a5a844309d427284e71e4211aa0c6c2c5031a244a0ebc1890ec9036e295896f01b6075a10fc98f083e261a0fbca4f083e2962053c0a70d6905266f78d9d04a5006e00d802d0612233a060c0bf0182134205ec1f707850276004805d80023c5405e827b00ba027415982b11e720aac6688d8902e6052471e409d82c2017429582690139055e14e837e821715a4682405d854a058402e810b017a09ec2958569043e0ab41af410b8a5608840858157042608bc1dc421f8ad214ac1d7821f054d0d7e1ce841313290a9e0ac80bd1dce11f202ec833203208d43c6891700ba239a109c21307ce0fb44bf42a5873e02f214ec0331b19088615382a5142d001e6428bfd000d02f62b4852b08be01a414e8ee904420ebc05e800b13ed0b4e11a88e0853b065403441d989720b7c069c50301a6137c26e8eec81f712ec25c88c2814f00b40ec40a58a4e1682034c00106d20b340348165014a029c44880fb0382229c45c84210c8a311c2bb80dd07b61bba053ca9b0c2a3fc407d835e814b059403480a500d2059424d82cd153618545608ab301f60a72052c891113a10d4453406985a615a465d83eb06d2059428982cd0a5605840528885014e01a2052cd930cea0ec42898543097202921d8c5431126221c057c423076101a6057806887d70b4c079816106d2059416681c50a2614ac42c8895015f017405743b189723faa1b4c83700020b4c1b48d930cf609e42b48221106636441fe4369859a20ba169c3eb05a60da41d88005046a207a1d8c83706d30b4c1f5800506d2326c40882cd0802001464d83b1102910060028c9b1022001464d8d930cea191c1d0880f2116206a1b4c3eb05a6100c20084bb000a364c33a85430a060da21d9c0051b260ecc33a440185a60fac41480051b2619d432383a10802209a201c0051b2619dc2a18503118612e42018efb118d100e46180051b2619d432383a11182100684588328767150c4cd42d3859a22bc1f58005059a0ecc16685cf000a0b4a1f5c00102ca0b34281840312120fac2a18d930cea10042a18815102217bc404440387660faa053c52b07ce029a169c889112a108c169440199360da61b4882c87d7207c4578235106d0ece44f88890763108416943af84f61a4a18ac18910310c0613e8f90859b11cc18a82f908de13f427c850d09463b9c16642ef987a311a05cc30105de02e2190c03506420f621b4c70110510d7e3229013188d0d761b485d285b3054c06242d38a26150c6c981fb0cea130c4cd866085a3205420f8812859b1afc27f402b805600b422e42c58842107c48242a787da3c12034c85510ae01a442942a587ce1f02033c2df00cd0a8664282cd08b90a36338828c8533107c510428f8846285a146ca9b097a24b2144c4b9097623ba140cd9d091909d631589991dc6192c1d7427394e6348453d427184e22ac416c82dd153109c616d82dd1515007e00f8c8883b32cfc0ec842a84cf0b441eb42478d2230ea122c3f504ea0b241af40af8eea02bc3bd40e3819e038c3a641fd83fa1dec1f4877283fb0fbc1f588a483eb09c415e41d986ba03120e8c5650a3d069e6308105187105ae0b5847908f632720b5cc5d08ee319a09ec059061103c610c8db700e1030e01d8039000502f60618d76817714a4200827281731afc2ae4031851e0b2c20e40178a962a5c0188fdc801300241cf80ba801302ec05c80170012273405e842303a2274a05ec0b9002e02ec29580bd1b52278a05ec0b9002e) (ReplayFast.packedGroup 6 0xb940bd83f282830ed402086130c2e183431c82e107e210841b284368267127c67b8a56825f02046078c61169204bc1b58c5b076a0b3c1c58cf902660f52038cbb9018e01c2099c081181e002c20a8c39189604fc099412f871604bc1d1407198be31840408c0f177200ec005838300e205041d1832700e6161430887b718c2316c52b8f9d18b905060408c0f0076002c1b0836d06d62fe462d833701d901c62178c610102303c5dc803b001601c42c586390f6e3abc62d410f8b2616b4051c081181e002c0874007800e02041e2805506de0b2c18580930146050485f818f0d7e11ba0a0c36f1529001e1b783471d2e001c1fc8024826f0d1c1c1836b013504a60428081181e002c06781471aa607a436b41038102303c0688102824f02046078c4b1772031c068800b18b6041c63083751e6213b4081c5850b0e16e42c88121028605046318c59071a165c29f810280a3316c165805106922ec2087ca631871040e62a837d18ad02062ca808081db13b40638e28810304d45fc80810256369c625832700162ee427685850b5203b2009c6110b520c4c00980f681033df4040410186c20d8c82a8e210d9a317a040c10101023382080c0810d02318408787fd0206277c06e8b4b12de23b42ce8100821f3184040868102c21a0a081c681004904060118d0f208608945df8712814b029408040ed9be230e2040c081020603b4857410381020e0c1d180ed81da0fdc63040ed81da0f6c1e140ed8f6e03b41a48bb9064e02041a98c5d0782318402c8c5f00162d243aa81030c362fe42c78ed10aae386c62b40ed81020d4c1e083a307123194340849102d6039e00088b28103020409b8c8c810302040878081033a049c04080e701da0bc417d8129070a336c67c84d31dce1212094cc6118ba04a41978c648253324c1eb85210a21040e1988101858e0ddc7bc84ec8103385c040836b082e15a405b40819e922ee40058c5b18ca0ce43b6400b82062ee40d3800b088e040c5dc80ff18ca020419c8c5b18720404607813707823a6420940818016111c0408bf902062ee401c80c702b20604094838083033194248816b10f905660408bf902062ee401c80c707120e8c094c4c906c238a2005c08117f2040c5dc8039064e0d0c1a38ee7073204a426b800b18ae31640f78a8d039207340e98c5520b23132094cc5b18ba3194193808117f2040c5dc8c67021a186c2c784c8820703fc71981031b4e303a040c135181e02045dc81011871020609a8c0f01fe02041a6810398c2040c61c40db86723192062cbb918ba02961998c64805f2c742aa40238046056406280db0302106c01781b90be602942fd869d042a158426d84bf1d92087a062c02f03850296011823f037a00241bf402f818a056401181bd01b604a410680a5005e009c6888fc08253060406281590046036c20d85f71a12084c6c540c5837a0da406d8159030212940308e451f7a060a011c023051d02960de81f680471294773802304ee0294213818d030a14f40948472814b036c0e4802304263b9c74c81bd018a42e484d8eb509ae088c6e980a5031b060c0c084c10435029680486690149031610982770ac2136c1cb84bf167e086c06284cf0305008e011800506fd008e13b81c7045e063406d8023086a094c11483b9075d008e06d8235004618040e1418d837a036c01781b7088a06341418e3f03e6090c127422f81b60a941c98235043d086e06d854b02b206040dc84510956196c6848d8b1056107c41641c3881e06f60e181bd01b63a0c191805d000a08d430541c3837a09ec06d81c90386001474185690aaa06545a0821381b6072417e8741083e22520e1c569037a017406d852b04f63e440db831f072600040e180271af60e7433982731e7d06f60de8eff04a506f674181bd1dfe11120e1cabd083e2aba0dec0db031209ec77e85690aaa036c0e48435075e06e410984db038606f2109c0db039210d41d781b9199a06f60ca8b2e8303228c20f889882b3215c20f885481b7036c0c082d11dce06f42a78159056e0c3c4fb4159814209ec0ac82130bae086a109cd5b057906f67c080da836f0a6450c418d9312107c4c0418181b60634186855f037a00140db86750bc6060430582d51b1506f602e843906460b340c281bd0c15036e06d8276836f157c6c9849a827704ec0db8f5481b70ff406d82d1087608ba06dc3fd05a20f3c221827d01b6084c23340db84fa036c109c1850556013470d40db8a962a4c6c380db0425119e2a580a68857277c7838566879f1024017842b14422624204827d079e0e4a215c41f08551116558841f157d110e000822f0abe10ee13e8253086a0f3c1524435943a107c513412398da0092030c2290506152c26084511d8e048c34b85f500c212a2215c40904fa00bc1c98a19079e2602147c841083e210a0c0c181051e28320c0c41f03010c3e155830f1e710ff628585610aaa09f4168412982520ff212ac54b04aa1562213c5230a163cf422982ed09fd103e4ad841f12b91036080835c881309f474c81c687df14246d543cf8506028446886050bc617d43018ea114910ef628383bc803b0074012437b83ba02741e7435b8a9a3f640fd4357844e0a1482e42d5830a01a214bc4970c010a060028c9a837b000467d41ad80020a1a0c7c191031e00d20d4c2630a46)) (q (ReplayFast.packedGroup 6 0x1dec3b481571cc6061406e8e89059901ce28a877708a6026403940a58a6214cc28b80050ecd026e3bd81c70b36008c3be876f0d46026c3b180a38a92009204dcc690ef502663298768812f116c38a40858a4a0c82040c5450735017e01e805e803f026c431801f06be220a00fc097003e08743b6401f812e209c00f808110ee0fe41e2820901ba218c82e822910a10206413809910f2037c20f83e1010210944418ef91d3d02060428826803f209c00f808110ee037c042c419010a2142040c0970a420fe41ea401f904e20f400f887701be109441388830b6a199200fc01f104e20f411380970a42402c1fc83c501ba0f5c82e82c914d2218c04081d0803f20f404b801f07f221dc413822701be4174431809b9dfe025a00fc0ff010603fc04b850b003e0ad4131409987fe025e413809b030a025c43a887f096a2204000829b0146026204dc09710fe2204000809b00120b3443d8883089e144c04a8ec10cea19cc16b816f104e171c42840a39aae21ec210805110f1026e4138881012e01a40c288510002424444140998a060d6a04bc8810002220c04b802510f5025e44088271b2619d432c86470a2608d4407887f0966061a04ac0051b25024e2608628810b047c34440818a1e049203fcb8d065a2e1a03ec42120cd01ce73f82cc80e302c433a406ba0da0092032cf9b08dd014e25b81ac80a30e841ff8024809714347ca4047904220240c48844808b19e4457404183ae1dd201bcc2518a1005641980011d8100360da8e6b030a19d42fa800784fa028409d8090800701040be800b20a20c9c11f82ad000e3b9c0238015000a0034028883500962fec5cc8d43008a357401a8585006e015c03b848b0006037c44d405180820ab40be8ee7001a063c82c404b8082002c00a8005000e08fc22f832700962ef46a185cd0caa1282025c015000a117c1938cb4808b14a40ba8256802b011c0208007047e002c1938bcd002a01146004047808205f477382ad0a52014c35f85d51a6a1aa412b401580162f34020848302fa3b9c003823f08be0c9c0b981db0156300464a8039099236b462985850b0e31ec64f8d5d0c1a07b40cf801505c60d84059404598e637d426440419dce1434020845302fa05c410b909f04b901060be8bd11da602d40b880ab08da05f45e88d3b0fe9002e005847308de0d041a58f9e802722cc0ee801280170d24005401398ee322a005c5cb080a11b41a28f9e800f01040098007067a316a003c041064e02046078045177200ec00580070b0e01da003c081181e011c63083b5001601145dc800718be0b0c020803b064e18346a582e106c62fe409680511bf9011e0208343002501060228bb9008e316c06d804b18c6020460780451772002c5a480a319ea162c64084ed019601045fc404b808e316c0228bb900260204607800b0796047463083c7076a0cdc3ea4047808a2ee4009800718be02046078b4918ca0e1461c804717f2031c025833b18c20f2c6318379028e028c09485ab189616ec311404b8102303c06780451772002c27685850b5203dc07c8df11aaa051c11f8c4b18b2318c035887e808f0dc402a8070808b025c66c8081181e318462d83b5000e317c161804700260d14005804502c630e470380cf06c203842d3860f18ca0cd41704045834a004e009800718be317402285ab0c3e1542022c00718be317461c801300e61d5419382c706ee012c0408c0f019e0194045800b1692334c39f8df11aaa08fc6318c4b18b201fc626804500d60d54310856f02d205b462a829319fe0ac415482b30272079a035c08f09b2001c03540738102303c067800718be0b1c1bb800b0c26185c30f8cf506aa334c39f8df11aaa08fc6318c4b18b2023c26c806b9b123cba025cc3918ba001c62f8081181e002c5dc803b018a012c3aa40138102303c61c800718be31741bb800b00e6316c1b18bf900262ee479880471c2a012e30b861b19ea163c035874c8027020460780cf000e317c1bb800b009604b403e8c4b18c204fc1948dfd0026167a039c36118ba01cc5fc80851772338c1a483d3088242d2042c00718be002c052407398720d840038c5f18ba0ddc0408c0f00162d24498812d189604fc7178c5719b22ee401d80cb00e631841a3809b07120c342488c65004a056a039c33100e6004c2c24071978e381a028c0d11895001e0408c0f00a2316c0238007169201c45fc838306da0e0404d8c5d064e0d34632809318ce0214086409389a604e2042cbb90016186c2c7807680e3001c04b8bb9018e02540408c0f00a2316c02380070126002c5a4844700e2317479882c101da030c1b081010b0a1014093861118ca052c18b816b1af2134c66740718102303c0288c5b008e001c1c083cb06c2318c087809880a304dc00340419c5e315a003c00718b60204607805118960344630800b1bfa167c2dc8121027e30e2003c041000e2fe2028c041025a2fe2020cc610126002c0208bb900a2317419884ed00e2040c625407180820d44038841518c501461a8804100e2318c5dc8c6100a210546254051818e0204607810703c2316a020c041068a04ba020c08100a231746308c390652319462e82c10102303c1da8065008202140058b471696033c0998c63029e05047ad8bcf015a05ac3a680e30ae600642d585b304563154306863b02da) (ReplayFast.packedGroup 6 0xf0c044874707ce02ec35e4089811602240118c6a813f015c02e829f0012028433a809e814317d4050408780ae017414f8009014e021c044875d012a19d42fa8e8b0e11029e02b805d053e002400080a70cb619dc04a80990a661d4428a86d501a20f6c02b8c6d095a1ce41f18746814f015c02e829f0012029c36a8087011202e40688751012a02f433a40d180ae017414f800908a63e940d580570002022c0448d59029231d205cc05700ba0a7c00480a70daa02e43a880d10cea0252068c05d010e022405ec5f51d161c1a05cc0570a56048a053c08b0112114425884af0ea212dc25a86df08121cf204fc0950eb9017605c8057013e02f402e86fb0a2e029c1f540bd80ae029c04a86da8173029c02b80bd00023e9405c40bd830a021c04486c11a061b1205cc52f0a2a1b52053c09f1d0619d432c85f5014e393405040a78dca300c38340a19066300c384409f80ae002404f80510e3e015c3918e4d0cb619dc04a872a813f1c6c05086750bea027a050c0570002028429986ad07be345438c40a180ae0fb46098533000a1bca02bc0570d92021c04486c50db63a2c2fa860511a1027e3818c030dc502460aa86ba80af3bfc37487590e1a300c2fc86571c9a3a0c3a7401780ae024400b84bb03920274002809f05ae0f0c1ed8679014d027e04e8005046a1bb4287900f132e0e5413a83db0a6619d432380c91065024600b805708be024404f80a1153a108405c8675040a28c205ccd151006304c1f686370a6502860378056813f024402b801700de2b12048cfd1002e015c4be900f05b60b5c6028970802f005c78a8056802f015c00b809d0502025433a86730cb2330c048883304aa01bc4af40918766027200bc017000a027200bc5130a5e19cc66186750cb212ec2a181fb1936015c416806f010a254400b8832810b07942188f8880af02740028023097608d44168287130e0f7c17740558a1e104c3418b74806b00d468a802b01e6098c07e800901ba21c445d883506ae212a01ac0f3006200d468a8e8d04fa015c02a80a105f1015e83480310049015668a8e8d006209f404f82f8806b3454746800f212900ce6d781e680630fdc1e28c051c2e04ac018402b8a1e14a40158177010a3fbc0cb402b9a2a021402b85290a1e0154019802b09fd00ce0198c0505ce0a9c83b80e90a52143c01a8d2901220c3402b8529210d024628785290066015c02a8085183600ac05e817f099501561e6803380660f2413e809100ae021428780b903ce015475482ab060d02e605c8091010a015402b850f1d52028418340b98a52143c70981ff13d9027e2c183c8812300cc04280570a52143c04f800f1836024422e409f80660f2404280570a52143c1508c1a806703bc13e8ef50a52143c019809f1a521c2a04fc03300ae306c042830d0a1e284405c809f08ba121c4fb826c813f14a402b825b18362844019827d0a1e116c04f85da817314a402b825b1836284413e850f07ae027e15785548067015c60d827d0a52143c019845904ce155405c8a110a52015c13e809e817309f402b8c1b08b200cc0d9409182fe024204fc1b3055e096a042cd7f061a009202bc231010a14dc1fc83fb07ee321c13e807b013e0d6402b8b18810b32ec13e826f04fa02143548f1105761c12042c569046200b431e80b9046609f406d80d1026a059c05f814f029a15c4128808505d10346118802d0c7a034206dc231005a18f413e80da817308cc118827d05721c1405c803481b70d6409a80d1871e034205cc2b9046200b431e80b920d209b205cc231005a02f4119852901b60bac05c83c1040d036e15c8231005a18f4805826c81a329dc74340cf8a1a120c229800304923d2a066cb130aa903167858f8a81870c2402a81e6816b2f5475b40b38a0a0ec2056c0df077902ae41980010c81029668581a90a810266002852e80e7142406685c10a9a08540c285fb0bca077a020c4ad0599009e3be809b20da1de43b2809900e6026c28580230ac61da41148cd1008208dc2f08d7b0ec63914013876b1e561d9a04dc77b0132152c3b280730eea1de4000844f15260614020877d0a26364c76086750ce60b5c32c809b06e60b1204dc7650b8e1da204cc0730eea02643b784b901361dec0d6877c813702640398775014a0b143b8876f09721d941de80730eea02643b784b901360f6c3be85430a0a1a1405287710eca0ea42b08deb1a161ddc291844d0a3a1d9a052c0730eea02643b784b920da1dec0378777092e0a1c3be409b813615841ff90510b6e1dcc00f87710efa150c04c876f00e61dd425c850508660c6204dc77b013201cc3ba876f0972414c3be409980e61dd404c84b30ef102663be80990ed61da42a1876505060fba04cc76500e61dd43bc84b3013201042e08768813301cc3ba8779089e151420580011ee61dea039c0510efa01cc2b080991e7a11b43bb87790982146423981851e4a026c68281a28137097c3b2876b0c521da204cc0730136158432f852101320f6c011877105ae029422a84530eee38b43bc80ab076e18b46618fdd084a0f62055c77901321dc427780730ac2141c011850d199e0c043b4876b0cce1d8a052c0730a421584286846f00ca05dc180819281373dac0394099a0da01ce04d807303fa35fc00f407381361dec3b280a50cea178c03980010eca)))) (q (q (q (ReplayFast.packedGroup 6 0x3b9c2704011808e00440098391003613cc27b854f0a16143c26d83a1068601b45768adb15ce016c56f825b048219aa008c0130722006c023854f06860cf426d804300da00445bd8b65164a032c0828ee7174a2d3c10784e08023006c1a1833d0086011c02c8b21020a004c1c8854f09b601b45b1803f064e01dc2c285a91aba016c5a28e37002205e202cc03f00260e4400d80470a9e136c03683270196016403a406d8422024202cc58d00360d0c19e804300b2016e023854f1b6a136a02cc03f09e613dc285825b00b22d5458f8b4d020a07bc061829f00b5016627b84f304b6177c06581ed04320a7c02c80ff020a37cc5914059819601645948ba516fd01662ef80cb03da086414f84f709e6096c285805900b700040ee40598a16015e1328b6c8087011c2a784db00262e0c5b48b27172a38ec0658ee70b1a13642ef8b7d03de086414f84e1016e083c07f8ba516a5006e279801b07b6007c02183d706760162021c01f00360f6c0218ae901762bba021c01b07b61434279850f02260f5c0408ad88037006c576805b003e0264021850d0a1e0dc418140438a1e14341818361003632dc56b804715c6154c56e81e7008607b40f58adf17522b8200dc0470a1a143c00d805700b62da45c183031ca20b241b08b01027a3f845938b1b017e2cf202dc3cb0025015e00f83390026006c1e58b948037006c00f850d0a1e0c0c036401b803e01b41b08013008e1434285850f00362e2c5b3843d06e2104c57e80ff06ba07240e981991675006e1cf850b0a1e143400d801f06662e5420980ff0026011c2a7836b06e2029c26d8b6b16522e4c26c837716fe07bc0a2805700662d02009c4f3015a0f4405680c7017a004c1cf801f0a1a143c181805a802702f4063801f015a004c02dc0a5013d004e06080ad018e011c28685530a1e0c0c1b882c906c2006c09e8fe1002603d402d8b01008607a453340c1815a031c00f80bd008e2da419d8b6a815b031c05680c0818f031c1a18494818f13cc1ea40c3819603c2060c4f307aa12541a1801f017a399c27983d5092a0d0c05e80470a1a154c2a7850f16462d845b78e5105920c0c7f08af9027a0d8459980cd017f074c20640bd89e60f5424a8ae5068602b204cc09915dd02ee19a833915d9028602380a115ee2bcc0e58af4815b142c287844719d5016e00f850f006e240202cc5530a9e007c052805b00b2044c01740a7808e032c0638af680b71434287833d1b7d00ce02d80470a1a154c2878195053a38f41858371006501fe02385530a9e07d2036c06d013201fa052c33b066e2e1a04fcb8306722e5204cc099173e2baa04cc32b06662ba2026c00504d1011e286804d032a142c0238b77013e2cca023c2b701320134244850b04ca14340ca8b331c4a011c8428045050a2db204cc4f70132080c1008d688133013411140978a1a143c0e280170f0902366128b0c810301646df407b884602b2025c229010100de1f18098805b0a4400b86148053065401b40139fc2030a001c0030ac200b479585231a16004c01480bf014e012c0604029802600a40168f2b000613342868ee7084e3d2c22b80d0802700b479585610a46342c8288003002642e403d402d8a4200b42b08dc080f701441d140299dfe00a2032c023080100a60148003017a148c26680651d6a096a032c50d02a213147a540298ac20874014866f014900a62b0865f000613342b084db1efa14d4014801300960e24616827f09a1012e00184cd0a1a3cf47d2845305fe064c15f80968027000c0098f3d1f4a0fe46994029843a3df477f82628027158426d838900a2388426840038ac2022401484f90a76000c13080bc800700a427c80030112158429d801304c500b62b085bc805341b4204846d0ac2019432f85211c0a000c1ec401388a611542b0865f1c5a3a1a001c42d0006012c001869b01120344014846f08aa09f434d8089005a002414a817d036609945348012805b00ac13e869b005211cc03d835902fa0dc4182402984fa000c34d8089030a064406880d7005200b404680cf0176078c6b4800881af0224001869b014603462b085210a7616bc0d1825b1b4a068426d40039dce0224001821d01a209940cd802481a3000c10e8025080a176400580d70239000e04480d104da00942ec80030016035c004829503ba091c01340d189fa11b427d808900a2158432f853b04c60bb485a40cf91661c3c3b0875b0dd61c9c049c5190125028e20480a2817b1584203856104c63c92053c22309b502661f488928093029c1cf80050132029c29983db0091026604c8515000a364c0538051159a0e8404c8515000a14cc6c98a7f18860f8c11a8ab5005624ca053c52b01a2029c06880bd0132145400285331b26033c56283ed01b5033e068852b019e009206dc80314fe1d5c14540d1817a00ac002853307b6026428a8d9301a20fa406d8f071266005c56640db90f6005c48140d19582005c49240bd800a14cc1ed80990a2a364c295842a80bf0b4c4a5405780ae017a031c05700c502ee40281ae8173089c11d40a7864e0092050c0a1039e074c5ac40a1965e0734598409f8002309204ac339003d022e1c382d8811315a4180408780461702003c0dd000d01762838e1080af021c02b805d053e0024000809f1c9a196c33b8649012a14cc06483db05ae) (ReplayFast.packedGroup 6 0x4421780090046004c295800107b6166c1ef8855113a1704848903d000a02240058265002a1b3c2ec401581ca00ca000c2cd030a00240e08011085e008c00980010a6619d42f18d8b10a6218428981fb096a2172004c015059a0614009852b0012012433a85e31b161b1c00e40158a56382400e40138a56004c00a86c300390056003882e8027001c4178013106e0044217815f1cd619dc0e080230a0615e42b68828802720dc008842f0046102440380531065004600480070022004c417801510d6001c02486750bea22ac010827d10b2205c11481b9213222ba010c0071156151402486770a060e7c44484b50af2108c1378894802b0594008401380a200460048049002221a442b8471114d0046003889f0112228c4538007113e002441680490cea178c40a88571b16014c0c2802300260b32003c007006a0052003c09d0042001c22f816f000e00b401080490cea191c00280c9002a09f40088893003e012433a831b151100b600a800704fa0044010801f006e012433a8647000a309c0fc888c80430e840118005000e0084143889d03b22242010c4b30972001c446401784f200fa003c007013a012433a86590042152c2278015002e001454981850c8e17c40644007802e027402486750bea178c00380148043005c04e80490cea17d42f180150042001e003885c8043027402480210ce9005e04e80490cea19643238005002a20cc05584b3089e036200ac03900be027400280490ce600b400b804b002a12cc49b847111cd005600b802d0382017c281865d0046005445e88e1015e0e7c46f4015805a017c28181c10cba008c02f809d000a0124339802d002e012c0e0839f009a0052025c1c10a06092c47e88dd117e23e4433865d0a26012a00bc01700be027400281f1073e0052016c02d00aa0e7c00b4055805a0e7c037809d009219cc661800500be117c02a88bd117e23342148059010a20b202ac05508be12cc26385c3126e0a5c473405583821964323850300da197416b83c307920f6c06e8f1711d6239c12a88e4805b01bc0e0809d009219cc661800500be178c323845f121201c403682d70792037402a8057005a180c032405580be191c04e800500de117c484807100da140c0e0865d00b6015400a891111be2434030890a80e30274002805f002e07c400a406d819224ba016c45f002e00b442b80b111bd019600b8503119a03ec41680850cb9013622f850308e20a34026825900de24ca026c28d009a197202dc05f00b623ba02fc6750092027202dc01505120024002823505222374057886700de096447b4057813a005c4798049052201c4477401580ae01bc02f8015117e256402d895e80bf25f4466899700b70154807401580b60e84289801f05b6005202dc949052e25e202bc0571052017c289805b10ce0b7c00a405f930e0b7c211800101a5016e04e8005050e108c300805e80b3140c32e8287186d015e25c84bb073e230a02ac2d705b63c3c00f404d9222108c48d40079b16180c0c2800680230044224404780221d22020c0110d4100fe0088554807b004427f403b80223fbc6fb4009801200e60088f80806702a408e809a805f0e9c06f806480370a0c039401985ba007a009c001008232e4744401180ea00440098ddf0036006400980110a16143c44d883501be0454013401b8032004c00d802f0022046c01c402f8022011c28685530a1637b46d381e70119006e0088da7008e154c00d81e700321434285808c8037006c6f6801080370f6c00d80190026004428684f30aa6153c2858111161a00bc4568463074a2c5a00cc0110032006c019834d172900ce0098011022a142c026401b8026093400840198032004c008811501060f6c0194019802600446ef8115097e011c2a98425029e00640ef801b0b46110404b401b808e154c00980111bbe053c00c81df022a143c00d803b0b32028201dc79107ce246a00dc03b0022006c6d38b1a8037004c00d80108077004c0088ddf029e00642128115007a00ec00dc43f069a006a01ec4bf0226168a01dc0470aa6077c287811316d22cf45af81cb0f22246c06f88cc8073044458d4033802213cc6a4401b8022142c287811b0825004e0088b5716ee007c008801316e20cbc1958b7519c62dba009c0130a16015400f801100362dbc19a811716e9006e008850d0a1e344a009c50d0a16143c1d0839f003e2ddc1818b6f000209c2008c0110026011c2a784db070e01b2008c01100b213dc285801b1ad2015a00dc04700222d8c02c8b4d03da2b9c065801b064e1434287829f043217742c486fd1c6201e401d8b3701fe02d458a401189ee004400d84f300b2011c2a7850b09b60e74773841d067e101412d805b04d201fa008c011011e004c023854f09b6082c0454011802213d427980590926142c0198aeb15be02045774033807e023c009801b011607a41ce8aa7068e0e8419380470a1a154c285850f0066057401c893101422a3440a8813103a0f7c5b44039807600e401e8af302622c3201fc01302a6004427a84f300b2124c01f808f008e142c04581e900ee2d9c5b58b45010311ec07340778036004403b834e807f00ec01f8039162e04c457d40778196006c20283270dfa16342ef8219053e35e203ac0470a9e136a02dc50d0a160dea02cc0470a9e136c009820f0087)) (q (ReplayFast.packedGroup 5 0x14402b400f883e0b5c00785c10059003e0c284730105001e007806f001e001c03c84b500da028a007c00f000212cc003400f801e0bcc085846c801f023c00e8015001e1024046804c803b10240468052802b1024046803e801f0bcc091800708e602140c28092801b41b400683fb003a00c4012815b0a4a003c01a8f1504d60a5403a803b00410036836800f003a001c000800d006a00541e283c301ba0b5c05c8012804b00d400e81951a2a41b40078269004a0074836801700510096007906d04d6007403a8295013a313a010c083189d0076018806a801f003c001800f003a0bd4012401d801e3014048400f801e0fe468f400f8002003c06e801d000e113c01580771c2e00e468a8027002600f401081891d263f242f48095013215fc084403d92da0086029803f11da013200ec00f0056037400e8c0505ae001c00080831f92004a00ec0391a2a14a40158083032a09b459a801d07ea09141eb401d8002004c00a802100fa015a007c01d20d20f2416b8e8d001e000441688570067062403f400fa0d2000400e84bb07920b5c83b8e8d009e1864294805f1cc2003c78a8033205e0624354823d0c0e00f4225846b0c9e17ac6c5806501020a8a019c2d7000214a4034803300b21aa402d88d10c0a00f4323844b08ca056c0dd804080bf01c400084bb13220294019805f08422f642bd8627084a301c1b340a580e200040c490670842012403fc2291eea001a00ed0690056007401f822907920b5c000800700fe3dd2021c0430831028600c8000813f211c0028844813b00d4041401f8622007a04dc3e5003d026619a801e812f0f7400f409180060092047c007096e12d4259801d00be1024000408d896e001a045c2db003d022641688570e82170200bc569002d000600088ac805300040144085800222ca041c0011849020600080ea80ff00048014079800229d203bc0010cc501d600081dc80e30004569406f8002408a036c0010e7501a600086ea80cb00044fd40618002243a02fc00112f5016e000896280b300044a940578002229202ac0011175014e00088fa809b000449c404b80022a8a024c001142900fe00088e8806f0004387403380022672016c00110bd0086000888e803b0004465401580022072009c001106900460008870801b000442540098002226a003c001116d001624c801e8003004421780070026000442c80050046225445783df0c5e0374004800d102e093c005c03910d500260008007000a22bc0098859002222541ef81b5030a39ac034847110d500160038001115e001c0008859002214ac68a809b064a3c54435400181aa14ac01282cd030a) (ReplayFast.packedGroup 4 0xc2a180b30046022432e8605004a0a8c2df88d10362208a012c025005200d40174039807234da01fc039035100061868000807b1044000403b843a000201bc039034500d601c8e24806700e46bc40319bd60002016c261000100ae2b08000805300e443340258072209200ec03910dd006e1ed85390001005e01c826300273df40004003802e000400988a7083e000c82888af012e006400e8221061a0112009c3a1001e22bc1cf88370026227468a801b004d004e0098163004d004e00788af073e2244009883680430ffc000401d896622e200dc8910026005e006889c8027022c25c807a802300040018894801f000c0004007a0a200060068001002e001c7418194800f11840008017005a004c0038083010e05940004009845a018a000c013000200b40048023000e17040c2846101050026016800700220004011807104fa020403940018012004c0078007003617ac01680510002151c02e80470066008200dc055002200b400380510002151c6c58189037e011c02e8020801f003c0084015873e008a007c0090026001c007827d002a008c00e801b05ae0b7c0008473080600dc051401d88120e74050401b80e2012c00d8048802b014400083a10031003e003800f002a000400c83a1003900861cf8060803b001c0118088802b))) (q (q (ReplayFast.packedGroup 3 0x5c06f801b0012152c011803d000a00647c5864d0c6a009427783ba8013008400a8027000600ac00380df003a146422680050032026c7bb86330c5a192c3288cc308d211fc240818b003e0efc004855a802b000c2a1802b08be11d40168007013e0064033883f002a15dc4244015801a0052012c019077600c41df402180420034007882f0076009c000880709760092019c31d00150076260801d1066003c4558033042a217438b800105ed0076260801c8063152c1d683ab018a08e2015c23f005600c2019c4bf0056136a009c03f002500c601b8012805b00b4009402f802600c422381190066052c01c8042804b) (ReplayFast.packedGroup 2 0xe0008003001a001401085090a320074004800f0016205c008884500663d8c83281d50c3a008c211839f11110046007802d004e037c008855b0d2e178c30188588023003c005828310b100260068011000b0034002800300420024000907c80130034014801d0a3218a442a4005801a008400a80270026)) (q (ReplayFast.packedGroup 1 0x1401d80270012006401080030136037c000800b0452180c1df85e70bd2152c3258635077613ac18a846a8017000c42d4009800622a2002c00d112d) (ReplayFast.packedGroup 0 0x1c007802f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24488 : (runProg 6 (evenMask 217) (s24488,get4 s24488 0) p24488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h75 h78 h80 h84 h90 h93 h104 h107 h109 h116 h117 h118 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u110 := (R u126 (R u109 (R u78 Z2384 78) 109) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24488 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4896,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1161 71),(R Z5525 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2275 107),(R (R Z6999 u28 28) u116 116),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3613⟩,⟨⟨(R Z191 u84 84),(R (R Z5136 u20 20) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1554,(R Z5703 u117 117),Z1554,Z1554⟩,⟨Z2635,(R Z7716 u116 116),Z2635,Z2635⟩,Z3866⟩,⟨⟨Z548,Z5256,Z548,Z548⟩,⟨Z1758,Z6086,Z1758,Z1758⟩,Z2965,(R Z4370 u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z5376 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),Z6602,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3339,Z4771⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 Z1223 120),(R Z5566 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2362 62),(R Z7133 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3665⟩,⟨⟨(R u78 Z293 78),(R (R Z5173 u20 20) u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5749 u117 117) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7763 u28 28),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z5294 u117 117),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u107 Z1805 107),(R Z6190 u75 75),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 (R u107 Z3047 107) 121),Z4450⟩,⟨⟨(R Z940 u20 20),(R Z5421 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6738 u28 28),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3413,(R (R Z4795 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5092 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1358,Z5598,Z1358,Z1358⟩,⟨(R u104 (R u80 Z2489 80) 104),(R (R (R Z7255 u28 28) u75 75) u116 116),(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,Z3760⟩,⟨⟨(R u71 Z331 71),(R Z5196 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1663 1),(R Z5842 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2836,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z5321 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1848,(R Z6394 u116 116),Z1848,Z1848⟩,(R Z3123 u116 116),Z4570⟩,⟨⟨(R Z1072 u117 117),(R Z5450 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2177,Z6835,Z2177,Z2177⟩,Z3489,(R Z4819 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1430,(R Z5642 u127 127),Z1430,Z1430⟩,⟨Z2570,(R Z7593 u28 28),Z2570,Z2570⟩,Z3821⟩,⟨⟨(R Z462 u14 14),(R Z5225 u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1734,Z5982,Z1734,Z1734⟩,(R u57 Z2940 57),(R Z4254 u90 90)⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R (R Z5348 u90 90) u117 117),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1924,(R Z6494 u28 28),Z1924,Z1924⟩,(R u126 (R u120 Z3301 120) 126),(R Z4732 u127 127)⟩,⟨⟨(R Z1125 u118 118),(R Z5493 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2255,Z6888,Z2255,Z2255⟩,Z3563,(R Z4848 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5058 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1169 71),(R (R Z5531 u93 93) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2279,(R (R Z7043 u28 28) u75 75),Z2279,Z2279⟩,Z3619⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5142 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1566,(R Z5713 u117 117),Z1566,Z1566⟩,⟨Z2658,(R Z7737 u28 28),Z2658,Z2658⟩,Z3875⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z5262,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1762,(R Z6102 u75 75),Z1762,Z1762⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z882,(R Z5397 u90 90),Z882,Z882⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6626,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3353,Z4778⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1242 57),(R (R Z5571 u93 93) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2434 107),(R Z7150 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3677⟩,⟨⟨(R u7 Z306 7),(R (R Z5178 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u80 Z1635 80),(R Z5770 u117 117),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2740,Z7799,Z2740,Z2740⟩,Z3990⟩,⟨⟨(R u109 (R u78 Z632 78) 109),(R Z5299 u117 117),(R u109 (R u78 Z632 78) 109),(R u109 (R u78 Z632 78) 109)⟩,⟨Z1820,(R (R Z6226 u75 75) u116 116),Z1820,Z1820⟩,(R u121 (R u107 Z3060 107) 121),(R Z4466 u127 127)⟩,⟨⟨Z958,(R (R Z5427 u93 93) u117 117),Z958,Z958⟩,⟨Z2140,Z6744,Z2140,Z2140⟩,Z3422,Z4800⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1369,Z5606,Z1369,Z1369⟩,⟨(R u104 (R u80 Z2500 80) 104),(R (R Z7288 u75 75) u116 116),(R u104 (R u80 Z2500 80) 104),(R u104 (R u80 Z2500 80) 104)⟩,Z3778⟩,⟨⟨(R u7 Z337 7),(R Z5202 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1689 65),(R (R Z5849 u117 117) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2850 u56 56),(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),(R (R Z5329 u90 90) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1857 104),(R Z6410 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u62 Z3181 62),Z4666⟩,⟨⟨Z1076,Z5457,Z1076,Z1076⟩,⟨(R (R Z2187 u105 105) u110 110),(R Z6842 u28 28),(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,Z3503,Z4828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5120 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5665,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2584,(R Z7610 u116 116),Z2584,Z2584⟩,Z3830⟩,⟨⟨(R u78 Z473 78),(R Z5233 u93 93),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1741,Z5998,Z1741,Z1741⟩,(R u57 Z2944 57),(R Z4307 u90 90)⟩,⟨⟨Z811,(R Z5356 u90 90),Z811,Z811⟩,⟨(R Z1950 u40 40),Z6518,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u126 (R u120 Z3305 120) 126),(R (R (R Z4754 u20 20) u84 84) u93 93)⟩,⟨⟨Z1129,(R Z5502 u127 127),Z1129,Z1129⟩,⟨Z2259,Z6892,Z2259,Z2259⟩,Z3569,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5062 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1175 71),(R Z5537 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2285,Z7098,Z2285,Z2285⟩,Z3642⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1585,(R Z5734 u117 117),Z1585,Z1585⟩,⟨(R Z2662 u116 116),(R Z7744 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3879⟩,⟨⟨Z586,(R Z5267 u127 127),Z586,Z586⟩,⟨Z1768,Z6122,Z1768,Z1768⟩,Z3018,(R (R Z4418 u93 93) u127 127)⟩,⟨⟨Z909,(R Z5406 u90 90),Z909,Z909⟩,⟨(R u71 Z2021 71),Z6658,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3373,(R Z4783 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1276 121),(R (R Z5580 u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2455,Z7157,Z2455,Z2455⟩,Z3710⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u80 Z1640 80),Z5777,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2745,Z7819,Z2745,Z2745⟩,Z4010⟩,⟨⟨(R u78 Z683 78),Z5305,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1827,Z6358,Z1827,Z1827⟩,(R (R Z3094 u28 28) u64 64),Z4494⟩,⟨⟨(R Z967 u84 84),Z5433,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2147,(R Z6757 u75 75),Z2147,Z2147⟩,Z3428,Z4807⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1388 u75 75),Z5615,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u57 Z2518 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩,⟨⟨(R u1 Z392 1),Z5209,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1701 65),(R (R Z5859 u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),(R (R Z5335 u90 90) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,Z6422,Z1871,Z1871⟩,(R u126 Z3203 126),(R Z4691 u127 127)⟩,⟨⟨Z1083,Z5467,Z1083,Z1083⟩,⟨(R u107 (R Z2236 u105 105) 107),Z6856,(R u107 (R Z2236 u105 105) 107),(R u107 (R Z2236 u105 105) 107)⟩,Z3519,(R Z4837 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5125 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1469 u30 30),(R Z5671 u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2611 u118 118),(R Z7644 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3854⟩,⟨⟨(R Z490 u90 90),Z5237,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1749,Z6030,Z1749,Z1749⟩,(R u57 Z2948 57),Z4318⟩,⟨⟨(R u65 Z840 65),(R (R Z5362 u90 90) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1963 104),(R Z6542 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3322,(R (R Z4758 u20 20) u84 84)⟩,⟨⟨(R u7 Z1139 7),(R Z5511 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2264 u43 43),Z6897,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3579,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5068 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5545 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z7121,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3649⟩,⟨⟨(R Z269 u14 14),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5741,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2669,(R Z7750 u28 28),Z2669,Z2669⟩,Z3883⟩,⟨⟨(R u80 Z591 80),Z5275,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R Z1790 u43 43),Z6142,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u57 Z3029 57),Z4431⟩,⟨⟨(R Z915 u90 90),(R (R Z5413 u90 90) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z6721 u28 28),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,Z3386,(R Z4789 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5591,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R Z7217 u28 28) u75 75),(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,Z3729⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u80 Z1651 80),(R (R Z5785 u117 117) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u62 Z2789 62),(R Z7830 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4042⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z5312 u127 127),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1834,Z6370,Z1834,Z1834⟩,(R Z3118 u116 116),(R Z4511 u127 127)⟩,⟨⟨Z1032,(R Z5439 u117 117),Z1032,Z1032⟩,⟨Z2159,(R Z6808 u28 28),Z2159,Z2159⟩,Z3441,(R Z4813 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1392 u75 75),(R Z5634 u117 117),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u121 Z2547 121),(R Z7588 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3803⟩,⟨⟨(R u65 Z430 65),(R Z5218 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1723,Z5958,Z1723,Z1723⟩,(R u120 (R u104 Z2924 104) 120),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z5341 u90 90),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u109 Z1899 109),Z6450,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R Z3232 u64 64),(R Z4715 u117 117)⟩,⟨⟨Z1105,Z5488,Z1105,Z1105⟩,⟨(R u107 (R (R Z2241 u75 75) u105 105) 107),(R Z6879 u116 116),(R u107 (R (R Z2241 u75 75) u105 105) 107),(R u107 (R (R Z2241 u75 75) u105 105) 107)⟩,Z3545,Z4843⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5131 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u126 Z1541 126),(R Z5692 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2620,(R Z7688 u28 28),Z2620,Z2620⟩,Z3861⟩,⟨⟨(R Z517 u43 43),(R Z5243 u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1754,(R Z6062 u28 28),Z1754,Z1754⟩,(R u121 Z2955 121),Z4330⟩,⟨⟨(R u65 Z849 65),(R Z5368 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),(R Z6566 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3327,(R (R (R Z4764 u20 20) u84 84) u117 117)⟩,⟨⟨(R u7 Z1146 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2271 107),(R Z6961 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3594,Z4884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4897 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1163 71),(R Z5526 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2276 107),Z7018,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3614⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R (R Z5137 u20 20) u84 84) u127 127),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1557,(R (R Z5704 u117 117) u127 127),Z1557,Z1557⟩,⟨Z2651,(R Z7728 u116 116),Z2651,Z2651⟩,Z3868⟩,⟨⟨Z550,(R Z5257 u127 127),Z550,Z550⟩,⟨Z1759,Z6090,Z1759,Z1759⟩,(R u62 (R u57 Z2966 57) 62),(R Z4371 u93 93)⟩,⟨⟨Z859,(R Z5377 u90 90),Z859,Z859⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6614,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3341,Z4772⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5567 u93 93),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u62 Z2365 62),(R (R Z7135 u28 28) u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3668⟩,⟨⟨(R Z296 u72 72),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5752 u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2722,(R (R Z7764 u28 28) u116 116),Z2722,Z2722⟩,(R (R Z3980 u20 20) u84 84)⟩,⟨⟨(R Z625 u45 45),Z5296,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u107 Z1808 107),(R (R Z6194 u28 28) u75 75),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u121 Z3048 121),(R Z4455 u117 117)⟩,⟨⟨(R Z942 u20 20),(R Z5424 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 (R Z2078 u72 72) 104),Z6740,(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,Z3415,(R Z4797 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5095 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1363 u28 28),Z5601,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u80 Z2490 80),(R (R Z7270 u75 75) u116 116),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3762⟩,⟨⟨(R u71 Z332 71),(R Z5197 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z1666 1),(R Z5843 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2839,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R u7 Z720 7),(R (R Z5326 u90 90) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z1849 104),Z6398,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u62 (R u57 Z3125 57) 62),Z4582⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5452,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2183 u105 105) u110 110),(R Z6839 u28 28),(R (R Z2183 u105 105) u110 110),(R (R Z2183 u105 105) u110 110)⟩,Z3493,(R Z4820 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5115 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5645,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2576,(R Z7594 u28 28),Z2576,Z2576⟩,Z3823⟩,⟨⟨Z464,(R Z5229 u93 93),Z464,Z464⟩,⟨Z1735,Z5986,Z1735,Z1735⟩,(R u57 Z2941 57),(R Z4263 u90 90)⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z5350 u90 90),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1931,Z6498,Z1931,Z1931⟩,(R u126 Z3302 126),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R Z1126 u118 118),(R Z5495 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2256,Z6889,Z2256,Z2256⟩,Z3564,Z4849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1171 71),(R Z5532 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2280,(R Z7046 u75 75),Z2280,Z2280⟩,Z3620⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5143 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1569,Z5715,Z1569,Z1569⟩,⟨Z2659,(R (R Z7739 u28 28) u116 116),Z2659,Z2659⟩,Z3876⟩,⟨⟨(R u80 Z583 80),Z5263,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1763,Z6106,Z1763,Z1763⟩,(R u126 (R u121 Z2992 121) 126),(R Z4414 u93 93)⟩,⟨⟨Z884,(R Z5398 u90 90),Z884,Z884⟩,⟨(R u71 Z2016 71),Z6638,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3355,Z4779⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1244 57),(R (R Z5573 u93 93) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u109 (R u107 Z2438 107) 109),Z7152,(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3706⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1637,Z5772,Z1637,Z1637⟩,⟨Z2741,(R Z7801 u116 116),Z2741,Z2741⟩,Z3998⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z5301,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1821,(R Z6254 u28 28),Z1821,Z1821⟩,Z3071,(R Z4467 u127 127)⟩,⟨⟨Z961,(R Z5429 u93 93),Z961,Z961⟩,⟨Z2141,Z6745,Z2141,Z2141⟩,Z3424,Z4801⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5100 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1372,Z5610,Z1372,Z1372⟩,⟨Z2507,(R Z7322 u28 28),Z2507,Z2507⟩,Z3780⟩,⟨⟨(R u7 Z340 7),(R Z5206 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1692 65),(R Z5852 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2851,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5330 u90 90) u93 93),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1859,(R Z6411 u28 28),Z1859,Z1859⟩,(R u62 Z3191 62),(R Z4670 u127 127)⟩,⟨⟨Z1077,Z5458,Z1077,Z1077⟩,⟨(R u107 Z2220 107),(R Z6844 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3505,Z4831⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5121 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1445 u84 84),Z5666,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2585,Z7614,Z2585,Z2585⟩,Z3833⟩,⟨⟨(R u78 Z479 78),(R (R Z5234 u93 93) u127 127),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1743,Z6002,Z1743,Z1743⟩,(R u57 Z2945 57),(R Z4308 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5357 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1951 104),(R Z6526 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3318,(R (R Z4755 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2260,Z6893,Z2260,Z2260⟩,Z3570,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5063 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1177,(R (R Z5538 u93 93) u117 117),Z1177,Z1177⟩,⟨Z2294,Z7100,Z2294,Z2294⟩,Z3644⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5150 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1600 u93 93),Z5736,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2663 u116 116),(R Z7745 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3880⟩,⟨⟨Z588,Z5270,Z588,Z588⟩,⟨(R Z1787 u43 43),(R Z6130 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u57 Z3019 57),Z4422⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5407 u90 90) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),(R Z6666 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3375,(R Z4784 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7161 u116 116),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3712⟩,⟨⟨(R u71 Z324 71),(R (R Z5185 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u80 Z1642 80),(R Z5778 u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u62 Z2777 62),(R Z7821 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4022⟩,⟨⟨(R u78 Z684 78),(R Z5306 u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1828,(R Z6362 u28 28),Z1828,Z1828⟩,(R (R Z3097 u28 28) u64 64),(R Z4498 u117 117)⟩,⟨⟨(R Z968 u84 84),Z5436,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2149,(R Z6760 u75 75),Z2149,Z2149⟩,Z3430,Z4808⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1389,(R Z5616 u127 127),Z1389,Z1389⟩,⟨(R u121 Z2535 121),(R Z7562 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3799⟩,⟨⟨(R u1 Z396 1),Z5211,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1704 65),(R (R Z5871 u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 (R u104 Z2912 104) 120),(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),(R (R Z5338 u90 90) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1893 u45 45),Z6434,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u126 Z3206 126),(R Z4694 u117 117)⟩,⟨⟨Z1088,(R Z5469 u117 117),Z1088,Z1088⟩,⟨(R u107 (R (R Z2237 u75 75) u105 105) 107),Z6859,(R u107 (R (R Z2237 u75 75) u105 105) 107),(R u107 (R (R Z2237 u75 75) u105 105) 107)⟩,Z3521,Z4838⟩⟩,⟨⟨⟨Z163,(R (R (R Z5126 u20 20) u84 84) u127 127),Z163,Z163⟩,⟨(R Z1470 u30 30),Z5687,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7650 u28 28) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3858⟩,⟨⟨Z499,Z5240,Z499,Z499⟩,⟨Z1750,Z6046,Z1750,Z1750⟩,(R u121 Z2949 121),Z4319⟩,⟨⟨(R u65 Z843 65),(R Z5363 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6546 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3323,(R (R Z4761 u20 20) u84 84)⟩,⟨⟨(R u7 Z1141 7),(R Z5514 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2266 u43 43),Z6898,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3589,(R Z4864 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1210,(R (R Z5547 u93 93) u117 117),Z1210,Z1210⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z7126 u116 116),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3651⟩,⟨⟨Z270,(R (R Z5155 u20 20) u84 84),Z270,Z270⟩,⟨(R Z1604 u127 127),(R Z5742 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2674,(R (R Z7752 u28 28) u116 116),Z2674,Z2674⟩,Z3885⟩,⟨⟨Z592,(R Z5276 u127 127),Z592,Z592⟩,⟨(R Z1791 u43 43),Z6154,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z3031 57),Z4443⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6724,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3388,(R Z4792 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5089 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1312 u28 28),(R Z5594 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R Z7248 u28 28) u75 75),(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,Z3732⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u80 Z1652 80),(R Z5788 u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u62 Z2790 62),(R Z7838 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4046 u127 127)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5315 u90 90),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1838,Z6374,Z1838,Z1838⟩,(R Z3119 u116 116),Z4548⟩,⟨⟨Z1044,Z5441,Z1044,Z1044⟩,⟨Z2160,Z6814,Z2160,Z2160⟩,Z3443,(R Z4814 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1393 u75 75),Z5636,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u121 Z2548 121),(R Z7589 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3805⟩,⟨⟨(R (R Z436 u75 75) u105 105),(R Z5221 u127 127),(R (R Z436 u75 75) u105 105),(R (R Z436 u75 75) u105 105)⟩,⟨Z1724,(R Z5962 u75 75),Z1724,Z1724⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R (R Z4187 u20 20) u84 84) u127 127)⟩,⟨⟨(R u80 Z790 80),(R Z5342 u90 90),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u109 Z1902 109),(R Z6454 u28 28),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R Z3233 u64 64),(R Z4716 u117 117)⟩,⟨⟨Z1108,Z5489,Z1108,Z1108⟩,⟨Z2242,(R Z6884 u75 75),Z2242,Z2242⟩,Z3546,Z4844⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5132 u20 20) u84 84),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5696,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2623,(R (R Z7695 u28 28) u116 116),Z2623,Z2623⟩,Z3862⟩,⟨⟨(R Z518 u43 43),Z5245,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1755,Z6070,Z1755,Z1755⟩,(R u121 Z2957 121),Z4347⟩,⟨⟨(R u65 Z851 65),(R Z5371 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),Z6570,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3331,(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R u7 Z1148 7),(R Z5519 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2272 107),(R Z6972 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3596,(R Z4885 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4903 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1165 71),(R (R Z5528 u93 93) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2277 107),(R Z7020 u116 116),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3615⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5138 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1560,(R Z5707 u127 127),Z1560,Z1560⟩,⟨Z2655,(R Z7733 u28 28),Z2655,Z2655⟩,Z3873⟩,⟨⟨Z555,Z5258,Z555,Z555⟩,⟨Z1760,(R Z6094 u116 116),Z1760,Z1760⟩,(R u62 (R u57 Z2970 57) 62),(R Z4374 u93 93)⟩,⟨⟨Z864,(R Z5380 u90 90),Z864,Z864⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6618,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3351,Z4774⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1235,(R (R Z5568 u93 93) u117 117),Z1235,Z1235⟩,⟨Z2401,Z7138,Z2401,Z2401⟩,Z3674⟩,⟨⟨(R u7 Z304 7),(R (R Z5176 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5768,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2731,(R Z7765 u28 28),Z2731,Z2731⟩,(R Z3986 u90 90)⟩,⟨⟨(R u78 Z626 78),(R Z5297 u127 127),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1814,(R Z6202 u75 75),Z1814,Z1814⟩,(R u121 (R u107 Z3058 107) 121),Z4462⟩,⟨⟨Z943,(R Z5425 u93 93),Z943,Z943⟩,⟨(R (R Z2105 u43 43) u45 45),Z6741,(R (R Z2105 u43 43) u45 45),(R (R Z2105 u43 43) u45 45)⟩,Z3417,(R (R Z4798 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5096 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1364 u28 28),Z5602,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u104 Z2497 104),(R Z7274 u75 75),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3763⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z5198 u90 90),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u1 Z1668 1),(R Z5846 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2848 u56 56),(R (R (R Z4135 u20 20) u84 84) u93 93)⟩,⟨⟨(R u7 Z722 7),(R (R Z5327 u90 90) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 Z1851 104),Z6406,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4586 u127 127)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5453 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2185 u105 105) u110 110),(R Z6840 u28 28),(R (R Z2185 u105 105) u110 110),(R (R Z2185 u105 105) u110 110)⟩,Z3498,(R (R Z4825 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5116 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5648 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2581,(R (R Z7595 u28 28) u116 116),Z2581,Z2581⟩,Z3824⟩,⟨⟨(R u78 Z467 78),(R Z5230 u93 93),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1736,(R Z5990 u28 28),Z1736,Z1736⟩,(R u57 Z2942 57),(R Z4291 u90 90)⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R Z5351 u90 90) u127 127),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1943,Z6502,Z1943,Z1943⟩,(R u126 Z3303 126),(R (R (R Z4752 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z1127 u118 118),(R Z5498 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2257,Z6890,Z2257,Z2257⟩,Z3566,Z4852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5060 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1172 71),(R Z5535 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2281,(R (R Z7051 u75 75) u116 116),Z2281,Z2281⟩,Z3633⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1579,(R Z5716 u127 127),Z1579,Z1579⟩,⟨(R Z2660 u116 116),(R Z7741 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3877⟩,⟨⟨(R u80 Z584 80),(R Z5264 u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1764,Z6114,Z1764,Z1764⟩,(R u126 (R u121 Z2996 121) 126),(R Z4415 u93 93)⟩,⟨⟨(R Z887 u20 20),(R Z5401 u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2018 71),(R Z6646 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3357,(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1245 57),(R (R Z5576 u93 93) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u109 (R u107 Z2440 107) 109),Z7154,(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,Z3707⟩,⟨⟨(R u7 Z315 7),(R (R Z5181 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u80 Z1638 80),(R Z5773 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2743,(R Z7813 u116 116),Z2743,Z2743⟩,Z3999⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z5302 u127 127),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1822,Z6350,Z1822,Z1822⟩,(R Z3092 u64 64),Z4474⟩,⟨⟨(R Z964 u84 84),(R (R Z5430 u93 93) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2143,(R Z6746 u116 116),Z2143,Z2143⟩,Z3425,Z4803⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1376,Z5611,Z1376,Z1376⟩,⟨(R u57 Z2509 57),(R Z7491 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3782⟩,⟨⟨Z387,(R (R Z5207 u90 90) u127 127),Z387,Z387⟩,⟨(R u65 Z1695 65),(R Z5856 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 Z2857 120),(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5333 u90 90) u93 93),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u104 Z1862 104),Z6414,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4674⟩,⟨⟨Z1079,(R Z5460 u117 117),Z1079,Z1079⟩,⟨(R u107 Z2221 107),(R (R Z6846 u28 28) u116 116),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3506,Z4832⟩⟩,⟨⟨⟨Z141,(R (R Z5122 u20 20) u84 84),Z141,Z141⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5668 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7616 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3835⟩,⟨⟨Z481,Z5235,Z481,Z481⟩,⟨Z1744,Z6014,Z1744,Z1744⟩,(R u57 Z2946 57),(R (R Z4312 u90 90) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z5359 u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1954 104),(R Z6534 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3319,(R (R Z4756 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z5508 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2261,Z6894,Z2261,Z2261⟩,Z3572,Z4861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5066 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1182,(R Z5540 u93 93),Z1182,Z1182⟩,⟨(R u109 Z2336 109),(R Z7105 u116 116),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3645⟩,⟨⟨Z247,(R (R Z5151 u20 20) u84 84),Z247,Z247⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5737 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2664 u116 116),(R (R Z7746 u28 28) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3881⟩,⟨⟨(R u80 Z589 80),Z5271,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1788,Z6134,Z1788,Z1788⟩,(R u57 Z3020 57),Z4426⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5410 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z6694 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3382,(R (R Z4785 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1296,(R (R Z5586 u93 93) u127 127),Z1296,Z1296⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7168 u116 116),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3713⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u80 Z1644 80),(R Z5782 u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u62 Z2780 62),Z7827,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4026⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z5308 u117 117),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1832,(R Z6363 u28 28),Z1832,Z1832⟩,Z3107,Z4506⟩,⟨⟨Z969,Z5437,Z969,Z969⟩,⟨Z2151,(R (R Z6762 u75 75) u116 116),Z2151,Z2151⟩,Z3434,(R Z4809 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1390 u75 75),Z5632,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u121 Z2541 121),(R Z7568 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3800⟩,⟨⟨(R u1 Z398 1),Z5212,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1706 u105 105),Z5923,(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u120 Z2913 120),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1894,(R Z6442 u116 116),Z1894,Z1894⟩,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),Z4702⟩,⟨⟨Z1089,Z5471,Z1089,Z1089⟩,⟨(R u107 (R (R Z2238 u75 75) u105 105) 107),Z6865,(R u107 (R (R Z2238 u75 75) u105 105) 107),(R u107 (R (R Z2238 u75 75) u105 105) 107)⟩,Z3522,Z4839⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5127 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1471 u30 30),(R Z5689 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2613,(R Z7676 u116 116),Z2613,Z2613⟩,Z3859⟩,⟨⟨Z514,Z5241,Z514,Z514⟩,⟨Z1752,Z6054,Z1752,Z1752⟩,(R u121 Z2951 121),Z4322⟩,⟨⟨(R u65 Z845 65),(R Z5366 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,(R Z6554 u28 28),Z1977,Z1977⟩,Z3325,(R (R Z4762 u20 20) u84 84)⟩,⟨⟨(R u7 Z1143 7),(R Z5515 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2269 107),(R Z6899 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3591,Z4866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5071 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u120 Z1212 120),(R Z5549 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z7128 u28 28),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3661⟩,⟨⟨(R Z272 u14 14),(R (R (R Z5156 u20 20) u84 84) u127 127),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5746 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2680,(R Z7753 u28 28),Z2680,Z2680⟩,Z3886⟩,⟨⟨(R Z596 u75 75),Z5292,(R Z596 u75 75),(R Z596 u75 75)⟩,⟨(R u107 Z1796 107),(R Z6162 u116 116),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u57 Z3033 57),Z4446⟩,⟨⟨Z917,(R (R Z5417 u90 90) u127 127),Z917,Z917⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6727,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,Z3390,(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5090 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5596,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u104 Z2485 104),(R (R Z7250 u28 28) u75 75),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3756⟩,⟨⟨(R u71 Z329 71),(R (R Z5194 u90 90) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1654,(R Z5839 u117 117),Z1654,Z1654⟩,⟨(R u62 Z2792 62),(R Z7851 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4047 u127 127)⟩,⟨⟨Z705,(R Z5317 u90 90),Z705,Z705⟩,⟨(R u104 Z1845 104),Z6386,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z3120,(R Z4551 u127 127)⟩,⟨⟨Z1046,Z5444,Z1046,Z1046⟩,⟨Z2161,(R Z6819 u28 28),Z2161,Z2161⟩,Z3445,(R Z4815 u93 93)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z88,Z88⟩,⟨Z1426,(R Z5637 u127 127),Z1426,Z1426⟩,⟨(R Z2556 u117 117),(R Z7590 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3806⟩,⟨⟨Z440,(R Z5222 u93 93),Z440,Z440⟩,⟨Z1726,Z5974,Z1726,Z1726⟩,(R u57 Z2938 57),Z4206⟩,⟨⟨(R u80 Z791 80),(R Z5345 u90 90),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u109 Z1908 109),Z6462,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R Z3234 u64 64),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z1114,(R Z5490 u117 117),Z1114,Z1114⟩,⟨Z2253,Z6885,Z2253,Z2253⟩,Z3547,(R Z4845 u117 117)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5133 u20 20) u84 84),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5700,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2632,(R Z7710 u116 116),Z2632,Z2632⟩,Z3863⟩,⟨⟨(R Z519 u43 43),(R Z5246 u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1756,Z6074,Z1756,Z1756⟩,(R u121 Z2962 121),Z4362⟩,⟨⟨(R u65 Z853 65),(R (R Z5372 u90 90) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),Z6586,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3333,(R (R (R Z4767 u20 20) u84 84) u127 127)⟩,⟨⟨(R u7 Z1149 7),(R Z5521 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2273 107),(R Z6992 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3609,Z4887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1167 71),(R Z5530 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2278 107),(R Z7032 u116 116),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3616⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5141 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1563,Z5711,Z1563,Z1563⟩,⟨Z2656,(R Z7734 u28 28),Z2656,Z2656⟩,Z3874⟩,⟨⟨Z561,Z5261,Z561,Z561⟩,⟨Z1761,Z6098,Z1761,Z1761⟩,(R u62 (R u57 Z2971 57) 62),(R Z4399 u93 93)⟩,⟨⟨Z873,(R (R Z5381 u90 90) u127 127),Z873,Z873⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6622 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3352,Z4777⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1239 57),(R Z5570 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u109 (R u107 Z2428 107) 109),Z7145,(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3675⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1633,Z5769,Z1633,Z1633⟩,⟨Z2735,(R (R Z7768 u28 28) u116 116),Z2735,Z2735⟩,(R Z3988 u90 90)⟩,⟨⟨(R u109 (R u78 Z629 78) 109),Z5298,(R u109 (R u78 Z629 78) 109),(R u109 (R u78 Z629 78) 109)⟩,⟨Z1818,(R Z6218 u75 75),Z1818,Z1818⟩,(R u121 Z3059 121),Z4464⟩,⟨⟨Z954,(R Z5426 u93 93),Z954,Z954⟩,⟨Z2136,Z6742,Z2136,Z2136⟩,Z3420,(R Z4799 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5097 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1365 u28 28),(R Z5604 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u104 (R u80 Z2498 80) 104),(R (R Z7276 u75 75) u116 116),(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,Z3776⟩,⟨⟨(R u7 Z335 7),(R Z5201 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1672 1),(R Z5848 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2849 u56 56),(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨(R u7 Z723 7),(R (R Z5328 u90 90) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1855 104),(R Z6409 u28 28),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4587 u127 127)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5454,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2186 u105 105),(R Z6841 u28 28),(R Z2186 u105 105),(R Z2186 u105 105)⟩,Z3501,Z4826⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5117 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1443 u90 90),(R Z5652 u127 127),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2582,(R Z7596 u28 28),Z2582,Z2582⟩,Z3825⟩,⟨⟨Z470,(R (R Z5231 u93 93) u117 117),Z470,Z470⟩,⟨Z1740,Z5994,Z1740,Z1740⟩,(R u57 Z2943 57),(R Z4306 u90 90)⟩,⟨⟨(R u80 (R Z809 u72 72) 80),(R Z5353 u90 90),(R u80 (R Z809 u72 72) 80),(R u80 (R Z809 u72 72) 80)⟩,⟨(R Z1945 u40 40),Z6506,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u126 (R u120 Z3304 120) 126),(R (R Z4753 u20 20) u84 84)⟩,⟨⟨(R Z1128 u118 118),(R Z5499 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2258,(R Z6891 u28 28),Z2258,Z2258⟩,Z3568,Z4853⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5061 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1174 71),(R Z5536 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2283,(R Z7097 u28 28),Z2283,Z2283⟩,Z3641⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5146 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1584,Z5732,Z1584,Z1584⟩,⟨(R Z2661 u116 116),(R Z7742 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3878⟩,⟨⟨(R u80 Z585 80),Z5266,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1765,Z6118,Z1765,Z1765⟩,(R u126 (R u121 Z2997 121) 126),(R Z4416 u93 93)⟩,⟨⟨Z897,(R (R Z5402 u90 90) u127 127),Z897,Z897⟩,⟨(R u71 Z2019 71),Z6650,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3359,Z4782⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1248 57),(R Z5579 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,(R Z7156 u116 116),Z2454,Z2454⟩,Z3708⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1639,(R Z5775 u117 117),Z1639,Z1639⟩,⟨Z2744,(R Z7817 u116 116),Z2744,Z2744⟩,Z4006⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z5303 u117 117),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1826,Z6354,Z1826,Z1826⟩,(R (R Z3093 u28 28) u64 64),Z4486⟩,⟨⟨(R Z966 u84 84),Z5431,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2145,(R (R Z6754 u28 28) u75 75),Z2145,Z2145⟩,Z3427,Z4806⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1378,(R Z5613 u117 117),Z1378,Z1378⟩,⟨(R u57 Z2512 57),(R Z7522 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3783⟩,⟨⟨(R u1 Z389 1),(R Z5208 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1698 65),(R Z5858 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 Z2858 120),(R (R Z4152 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5334 u90 90) u93 93),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1868 u116 116),Z6418,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u126 Z3200 126),Z4687⟩,⟨⟨Z1082,Z5466,Z1082,Z1082⟩,⟨(R u107 Z2223 107),Z6852,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3517,(R Z4834 u117 117)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5123 u20 20) u84 84) u117 117),Z159,Z159⟩,⟨Z1461,Z5670,Z1461,Z1461⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7628 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3837⟩,⟨⟨(R u78 Z484 78),Z5236,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1746,(R Z6022 u116 116),Z1746,Z1746⟩,(R u57 Z2947 57),(R Z4314 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5361 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1957,(R Z6538 u28 28),Z1957,Z1957⟩,Z3321,(R (R Z4757 u20 20) u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z5509 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2262,Z6895,Z2262,Z2262⟩,Z3574,Z4862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5067 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5544 u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z7116 u116 116),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3647⟩,⟨⟨(R Z268 u14 14),(R (R Z5152 u20 20) u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5739 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2668,(R Z7747 u28 28),Z2668,Z2668⟩,Z3882⟩,⟨⟨(R u80 Z590 80),(R Z5273 u117 117),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R Z1789 u43 43),Z6138,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u57 Z3022 57),Z4430⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5411 u90 90) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6713,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3385,(R Z4787 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z35,Z35⟩,⟨(R (R Z1310 u28 28) u30 30),Z5588,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),(R Z7172 u116 116),(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,Z3715⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u80 Z1649 80),(R Z5784 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u62 Z2781 62),(R Z7828 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4030⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R (R Z5309 u117 117) u127 127),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1833,Z6366,Z1833,Z1833⟩,Z3116,(R Z4510 u127 127)⟩,⟨⟨Z1023,Z5438,Z1023,Z1023⟩,⟨Z2157,Z6772,Z2157,Z2157⟩,Z3437,(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1391 u75 75),Z5633,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u121 Z2542 121),(R Z7578 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3801⟩,⟨⟨(R u65 Z421 65),Z5215,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1712,Z5954,Z1712,Z1712⟩,(R u120 (R u104 Z2914 104) 120),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z5340 u90 90),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R Z1897 u45 45),Z6446,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z3231,(R Z4708 u127 127)⟩,⟨⟨Z1103,(R Z5472 u127 127),Z1103,Z1103⟩,⟨(R u107 (R (R Z2239 u75 75) u105 105) 107),Z6866,(R u107 (R (R Z2239 u75 75) u105 105) 107),(R u107 (R (R Z2239 u75 75) u105 105) 107)⟩,Z3525,Z4842⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5128 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1472 u30 30),Z5691,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2619,(R Z7683 u116 116),Z2619,Z2619⟩,Z3860⟩,⟨⟨(R Z515 u43 43),Z5242,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1753,Z6058,Z1753,Z1753⟩,(R u121 Z2953 121),Z4326⟩,⟨⟨(R u65 Z847 65),(R Z5367 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3326,(R (R Z4763 u20 20) u84 84)⟩,⟨⟨(R u7 Z1145 7),(R Z5516 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2270 107),Z6900,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3593,Z4883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u120 Z1217 120),(R (R Z5550 u93 93) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2360 62),(R Z7130 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3663⟩,⟨⟨(R u78 Z290 78),(R (R Z5172 u20 20) u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1606,(R Z5748 u117 117),Z1606,Z1606⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z7757 u28 28) u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3895⟩,⟨⟨Z599,Z5293,Z599,Z599⟩,⟨(R u107 Z1799 107),(R Z6182 u75 75),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u121 Z3046 121),Z4447⟩,⟨⟨(R Z938 u20 20),(R Z5419 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6735,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3412,(R Z4794 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5091 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1341,(R Z5597 u127 127),Z1341,Z1341⟩,⟨(R u80 Z2487 80),(R (R Z7253 u28 28) u75 75),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3759⟩,⟨⟨(R u71 Z330 71),(R Z5195 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1659,Z5841,Z1659,Z1659⟩,Z2825,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨(R u7 Z716 7),(R Z5320 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1846,Z6390,Z1846,Z1846⟩,(R Z3121 u116 116),Z4562⟩,⟨⟨Z1049,Z5447,Z1049,Z1049⟩,⟨Z2162,Z6832,Z2162,Z2162⟩,Z3446,(R Z4816 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1427,(R Z5639 u117 117),Z1427,Z1427⟩,⟨Z2560,(R Z7591 u28 28),Z2560,Z2560⟩,Z3818⟩,⟨⟨Z456,(R Z5224 u93 93),Z456,Z456⟩,⟨Z1729,Z5978,Z1729,Z1729⟩,(R u57 Z2939 57),(R Z4251 u127 127)⟩,⟨⟨(R u80 Z794 80),(R Z5347 u90 90),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1920 u117 117),Z6478,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R Z3235 u64 64),(R Z4730 u127 127)⟩,⟨⟨(R Z1124 u118 118),Z5492,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2254,Z6887,Z2254,Z2254⟩,Z3550,Z4847⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1553,(R Z5701 u127 127),Z1553,Z1553⟩,⟨Z2634,Z7714,Z2634,Z2634⟩,Z3864⟩,⟨⟨Z546,Z5248,Z546,Z546⟩,⟨Z1757,Z6078,Z1757,Z1757⟩,(R (R u121 (R Z2964 u105 105) 121) u125 125),(R Z4366 u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z5375 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1996 7),(R Z6594 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3337,(R Z4768 u90 90)⟩,⟨⟨(R u71 Z1158 71),(R Z5522 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2274 107),(R Z6994 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3610,(R Z4893 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24488 ok24488)
