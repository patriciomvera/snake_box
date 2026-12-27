import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33243 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15435874328) (lf 90117) (lf 90117)) (node (lf 94569074278532) (lf 1080958476085526572) (lf 94569074278532) (lf 94569074278532)) (node (lf 15034056848) (lf 963886875604074580) (lf 15034056848) (lf 15034056848)) (node (lf 8523800679) (lf 1130534362850115672) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552868493) (lf 1080981565829988376) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 131948912001076) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865737) (lf 138002265882632) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 6493929535256949604372) (lf 3293463) (lf 3293463))) (node (node (lf 116558702747780) (lf 981870486714122268) (lf 116558702747780) (lf 116558702747780)) (node (lf 34638576115755) (lf 100062672142390) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690018337) (lf 1130514567211335702) (lf 53332690018337) (lf 53332690018337)) (node (lf 3514795) (lf 8781623064364780814404) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 16107044922) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 8456585274) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177933) (lf 1130514568285077542) (lf 16175177933) (lf 16175177933)) (lf 16644137080))) (node (node (node (lf 1204363) (lf 4832264216) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652258) (lf 1116987273641410604) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933972369429) (lf 8412697199984778100822) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905708437720) (lf 101165136265224) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 647199) (lf 10469457948) (lf 647199) (lf 647199)) (node (lf 132503030849709) (lf 116553870278708) (lf 132503030849709) (lf 132503030849709)) (node (lf 136354476007636) (lf 1103472078054785036) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309863) (lf 765693307493105684) (lf 3309863) (lf 3309863))) (node (node (lf 963870386419851410) (lf 85770363551772) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 69823350956091) (lf 8265123229802647207990) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181475939) (lf 1130511268944838682) (lf 7181475939) (lf 7181475939)) (lf 3457393)) (node (node (lf 12819095703) (lf 868424) (lf 12819095703) (lf 12819095703)) (node (lf 1884374) (lf 9150593972437638709312) (lf 1884374) (lf 1884374)) (node (lf 69826438324303) (lf 138000118644778) (lf 69826438324303) (lf 69826438324303)) (lf 125351036878859))) (node (node (node (lf 10000375941) (lf 116553870163992) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 9150503889449974857772) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834291348) (lf 1035953265735155812) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3187075) (lf 107759119400968) (lf 3187075) (lf 3187075))) (node (node (lf 3288604689) (lf 864776894657495068) (lf 3288604689) (lf 3288604689)) (node (lf 3557072917) (lf 1008922871206674484) (lf 3557072917) (lf 3557072917)) (node (lf 14832853149) (lf 134699570495500) (lf 14832853149) (lf 14832853149)) (node (lf 3244351) (lf 101165136936982) (lf 3244351) (lf 3244351))) (node (node (lf 50031738740763) (lf 11543756844) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144030826654) (lf 105561572507706) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130307497435301) (lf 1103492970118201376) (lf 130307497435301) (lf 130307497435301)) (lf 3359103)) (node (node (lf 123705863954589) (lf 125358956118106) (lf 123705863954589) (lf 123705863954589)) (node (lf 99740291179273090748661770) (lf 981902372551442504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194289) (lf 138002266783818) (lf 16175194289) (lf 16175194289)) (lf 126450682773515))) (node (node (node (lf 1138699) (lf 131948912115736) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 100060390408244) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14967038103) (lf 137998641561608) (lf 14967038103) (lf 14967038103)) (node (lf 3293449) (lf 7969660049559096819724) (lf 3293449) (lf 3293449))) (node (node (lf 12013723795) (lf 918820090991296540) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 126450951569460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451407) (lf 1103500665894404116) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424597) (lf 7969849213937586257956) (lf 3424597) (lf 3424597))) (node (node (lf 18143888236557) (lf 105565330604086) (lf 18143888236557) (lf 18143888236557)) (node (lf 1614019) (lf 116555346772026) (lf 1614019) (lf 1614019)) (node (lf 66527500755045) (lf 1130507971080994852) (lf 66527500755045) (lf 66527500755045)) (lf 85765799510027)) (node (node (lf 11208532131) (lf 16107044970) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 1117018059967332424) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 1130514570298343492) (lf 2023635) (lf 2023635)) (lf 774704900767711256)))) (node (node (node (node (lf 286727) (lf 1032216) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 7084369473998944649260) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 8855446078252865290324) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 134706147213416) (lf 16712130791) (lf 16712130791))) (node (node (lf 6346382602072256233604) (lf 1117012562409111576) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 918839882200645684) (lf 12819226791) (lf 12819226791)) (node (lf 53332287234073) (lf 138003608223752) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277083) (lf 7969669061156398088212) (lf 3277083) (lf 3277083))) (node (node (lf 84022336846697872777953286) (lf 9150539909450900865052) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 483381) (lf 864791188845625398) (lf 483381) (lf 483381)) (node (lf 193520556769312) (lf 1130525562327777302) (lf 193520556769312) (lf 193520556769312)) (lf 3457381)) (node (node (lf 4228112411) (lf 112163071557696) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 963875879145504832) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906480301) (lf 137999850209318) (lf 15906480301) (lf 15906480301)) (lf 94567328596012))) (node (node (node (lf 1597587) (lf 119852807651352) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 8043645201829859950636) (lf 58827831894059) (lf 58827831894059)) (node (lf 1531270608053633044) (lf 9150593984532266614870) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056429) (lf 84669374873608) (lf 2056429) (lf 2056429))) (node (node (lf 1302673) (lf 123155772080156) (lf 1302673) (lf 1302673)) (node (lf 132503030833297) (lf 125351037042740) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224275482) (lf 1130496974353940492) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244331) (lf 882806691967041556) (lf 3244331) (lf 3244331))) (node (node (lf 18143619768329) (lf 11543199788) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576148527) (lf 100064014712886) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789603) (lf 1130534358689366042) (lf 15369789603) (lf 15369789603)) (lf 3424627)) (node (node (lf 1318945) (lf 116561923440716) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 105561572851776) (lf 57729259970569) (lf 57729259970569)) (node (lf 110621361578709332299202606) (lf 1130511270421233712) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 100059450884107))) (node (node (node (lf 13221666949) (lf 136347495383064) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 8265123224305089069100) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856315822162) (lf 125352782151780) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3252619) (lf 1071975465952673800) (lf 3252619) (lf 3252619))) (node (node (lf 11879587985) (lf 1008892084880834588) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 116556688949300) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832804045) (lf 1130485979774369812) (lf 14832804045) (lf 14832804045)) (node (lf 3457353) (lf 720660609754202138) (lf 3457353) (lf 3457353))) (node (node (lf 85232590957989897477251082) (lf 589876) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592289) (lf 119852807815226) (lf 4362592289) (lf 4362592289)) (node (lf 9003074083391570215076) (lf 1103503965234642976) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506559)) (node (node (lf 123708011454621) (lf 14630764634) (lf 123708011454621) (lf 123708011454621)) (node (lf 981896882577490058) (lf 1080981565829988424) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974931) (lf 138003608961118) (lf 974931) (lf 974931)) (lf 136347495383051))) (node (node (node (lf 614411) (lf 1117004865827602456) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 1080963973643681844) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603593) (lf 137999446966280) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260685) (lf 7969687071156861091852) (lf 3260685) (lf 3260685))) (node (node (lf 7748434236364146507923) (lf 1008892084880883740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 136347495776308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105785658228184424664121374) (lf 1130534358286712852) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359067) (lf 7969786166841337839658) (lf 3359067) (lf 3359067))) (node (node (lf 2214830101) (lf 131953610063926) (lf 2214830101) (lf 2214830101)) (node (lf 1663171) (lf 1008926169741606970) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 1103500666968145956) (lf 66528037642341) (lf 66528037642341)) (lf 85769020735495)) (node (node (lf 11476983971) (lf 16107159664) (lf 11476983971) (lf 11476983971)) (node (lf 14832738445) (lf 8855392030659290234956) (lf 14832738445) (lf 14832738445)) (node (lf 2056371) (lf 134703328591940) (lf 2056371) (lf 2056371)) (lf 963856087935844376)))) (node (node (node (node (lf 286739) (lf 954857684640038936) (lf 286739) (lf 286739)) (node (lf 10847144912193109417990) (lf 94562832302124) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698586323) (lf 1035944469642133588) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 792714901499052040) (lf 16577781943) (lf 16577781943))) (node (node (lf 7527046286980775231620) (lf 1080987063388209176) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450033) (lf 1008911876090232884) (lf 1450033) (lf 1450033)) (node (lf 136903762043093) (lf 1103463281961631756) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244321) (lf 828750302298767380) (lf 3244321) (lf 3244321))) (node (node (lf 84023517546408279781031942) (lf 981870487788011548) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532525) (lf 8486367065097252634678) (lf 532525) (lf 532525)) (node (lf 15101321377) (lf 1130493676758532122) (lf 15101321377) (lf 15101321377)) (lf 3457387)) (node (node (lf 6375858207) (lf 126456722931776) (lf 6375858207) (lf 6375858207)) (node (lf 954875284410613892) (lf 105561572573248) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856929871) (lf 138001058709546) (lf 62129856929871) (lf 62129856929871)) (lf 94566456066059))) (node (node (node (lf 872488965) (lf 136347495333912) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 864785693569187884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510330785989) (lf 1035947768177016922) (lf 121510330785989) (lf 121510330785989)) (node (lf 1941725) (lf 972865486348091400) (lf 1941725) (lf 1941725))) (node (node (lf 1433759) (lf 131951865233436) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880016) (lf 954875276826345524) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122610245001371) (lf 1103486371706159116) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211569) (lf 972858890352525332) (lf 3211569) (lf 3211569))) (node (node (lf 48930482233365) (lf 116559775957036) (lf 48930482233365) (lf 48930482233365)) (node (lf 96114251527134608588390430) (lf 918839882200645690) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1876069) (lf 1103475377931894816) (lf 1876069) (lf 1876069)) (lf 3424633)) (node (node (lf 35736342700049) (lf 136353133035596) (lf 35736342700049) (lf 35736342700049)) (node (lf 1663051) (lf 112157300195400) (lf 1663051) (lf 1663051)) (node (lf 131957436235950) (lf 1103503966308384816) (lf 131957436235950) (lf 131957436235950)) (lf 100064014286859))) (node (node (node (lf 319495) (lf 1116998268757737496) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 9150566939844758159404) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967054551) (lf 9150666050922397696102) (lf 14967054551) (lf 14967054551)) (node (lf 3318163) (lf 6051198665889813790732) (lf 3318163) (lf 3318163))) (node (node (lf 1543675923) (lf 1116978477548339228) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 1026940568519524404) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 1130493676355878932) (lf 1826911) (lf 1826911)) (node (lf 3293515) (lf 882793494874718240) (lf 3293515) (lf 3293515))) (node (node (lf 120407060603027) (lf 14630469684) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691323553) (lf 136347495497786) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911075) (lf 1130534359092019232) (lf 16040911075) (lf 16040911075)) (lf 1138712)) (node (node (lf 8265006124671624773776) (lf 15301689444) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1679437) (lf 119853881704520) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 1130511271360757822) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 123154631229512))) (node (node (node (lf 1663115) (lf 116555346771992) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 112155286782004) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769431) (lf 138000118136840) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 7969759128750899150860) (lf 3244303) (lf 3244303))) (node (node (lf 46732801155093) (lf 85770363158556) (lf 46732801155093) (lf 46732801155093)) (node (lf 136352328261814) (lf 864791188308705334) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195679) (lf 1130493676490096662) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490139) (lf 972881985465417790) (lf 3490139) (lf 3490139))) (node (node (lf 88521223348365) (lf 13690830906) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 123152416636986) (lf 15235375299) (lf 15235375299)) (node (lf 61030076801067) (lf 1103512761596231716) (lf 61030076801067) (lf 61030076801067)) (lf 425995)) (node (node (lf 15235113123) (lf 94562832252972) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 9150566957436944203852) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 1130525565817438282) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 426008)))) (node (node (node (node (lf 1138821) (lf 94566456066072) (lf 1138821) (lf 1138821)) (node (lf 100067236438178) (lf 1026915279751823404) (lf 100067236438178) (lf 100067236438178)) (node (lf 14430134467) (lf 1117009263874359380) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161192) (lf 81370839941128) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 253963) (lf 1117024657037197336) (lf 253963) (lf 253963)) (node (lf 11216124826914795126800) (lf 1080969471201902644) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123159866687700) (lf 1103466580496564236) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162407) (lf 720657311219318804) (lf 3162407) (lf 3162407))) (node (node (lf 100066162565266) (lf 8855473069064303984668) (lf 100066162565266) (lf 100066162565266)) (node (lf 368669) (lf 981884780365283382) (lf 368669) (lf 368669)) (node (lf 15101272225) (lf 134702523695130) (lf 15101272225) (lf 15101272225)) (lf 3309935)) (node (node (lf 14966595743) (lf 13690830920) (lf 14966595743) (lf 14966595743)) (node (lf 1026937276964839556) (lf 9150548936441364922432) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826572574799) (lf 1130514568553513002) (lf 69826572574799) (lf 69826572574799)) (lf 105557411659787))) (node (node (node (lf 1409392645) (lf 1116992771199516696) (lf 1409392645) (lf 1409392645)) (node (lf 95669055742090) (lf 963864884029227052) (lf 95669055742090) (lf 95669055742090)) (node (lf 9003002018649834406084) (lf 9150612004428334268512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1720444884563640382) (lf 882798990016725000) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214731789) (lf 8043555121041219354652) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 1080976068271767604) (lf 12282388643) (lf 12282388643)) (node (lf 9224362949183415074970) (lf 1130514566540247052) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391797) (lf 7969714098252183502870) (lf 3391797) (lf 3391797))) (node (node (lf 32437673631771) (lf 126455380754476) (lf 32437673631771) (lf 32437673631771)) (node (lf 864796144030826654) (lf 1035933474257109050) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603336999258325028) (lf 138001058627616) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539321)) (node (node (lf 87046200935750735069642768) (lf 131955623329876) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979623499) (lf 116555346772040) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317723713640) (lf 134702926594110) (lf 202317723713640) (lf 202317723713640)) (lf 117653516009483))) (node (node (node (lf 79791760533807327459983364) (lf 117653516124184) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 1035922480751755308) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804250415255) (lf 1117024657439916144) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178761) (lf 828743704692031500) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 8043600157037493141532) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 119855223881780) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701903) (lf 134702523645972) (lf 69825498701903) (lf 69825498701903)) (node (lf 3457357) (lf 7969759141945038684196) (lf 3457357) (lf 3457357))) (node (node (lf 981870491076804746) (lf 16107044916) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115624206496) (lf 112157300195386) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040911015) (lf 1130496975964553252) (lf 16040911015) (lf 16040911015)) (lf 9328721944)) (node (node (lf 2617548835) (lf 15435907174) (lf 2617548835) (lf 2617548835)) (node (lf 182524098150412) (lf 1080987063388209224) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007251) (lf 1130525565012131902) (lf 2007251) (lf 2007251)) (lf 119856096591962))) (node (node (node (lf 81000833945388945089052676) (lf 981902372551442456) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 123151745237044) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882073) (lf 16845832200) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162391) (lf 855785093665898508) (lf 3162391) (lf 3162391))) (node (node (lf 85771907383428) (lf 8043645193033766928412) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 981884780365168694) (lf 16644571321) (lf 16644571321)) (node (lf 123160269373598) (lf 134702523662358) (lf 123160269373598) (lf 123160269373598)) (node (lf 3375457) (lf 118759604682840) (lf 3375457) (lf 3375457))) (node (node (lf 990878240020267148) (lf 15033172026) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55530505183301) (lf 1080989262411497530) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545428901930) (lf 134702523793446) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 475147)) (node (node (lf 10773132750418740527108) (lf 1008900880973856812) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15101173905) (lf 8855473095452583051340) (lf 15101173905) (lf 15101173905)) (node (lf 8523817079) (lf 1103503968992739416) (lf 8523817079) (lf 8523817079)) (lf 14227767320))))) (node (node (node (node (node (lf 155653) (lf 868376) (lf 155653) (lf 155653)) (node (lf 125355869642914) (lf 1116987273641361452) (lf 125355869642914) (lf 125355869642914)) (node (lf 16107798672) (lf 9150548947436481200212) (lf 16107798672) (lf 16107798672)) (node (lf 8523800663) (lf 134705073422430) (lf 8523800663) (lf 8523800663))) (node (node (lf 95118293049477) (lf 1117010363385823256) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 136347495383092) (lf 11745452199) (lf 11745452199)) (node (lf 48933972287513) (lf 134704670638088) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162395) (lf 828744804740546580) (lf 3162395) (lf 3162395))) (node (node (lf 1237015) (lf 1116978477548503068) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 1080963973643714614) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818520) (lf 1103500666028621846) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375461) (lf 972888577166475338) (lf 3375461) (lf 3375461))) (node (node (lf 4228128799) (lf 16643981370) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 131949851967546) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177901) (lf 1130522264866586662) (lf 16175177901) (lf 16175177901)) (lf 1032203))) (node (node (node (lf 1335435) (lf 112155286732824) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 94566456180780) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 981902373625217110) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437688) (lf 972859988789870600) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 647215) (lf 105563585773596) (lf 647215) (lf 647215)) (node (lf 132504104607919) (lf 117653516124212) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 1130493675819008012) (lf 1794139) (lf 1794139)) (node (lf 3326247) (lf 7969786154746709934100) (lf 3326247) (lf 3326247))) (node (node (lf 18143619768341) (lf 1116978477951549468) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356211759) (lf 981884781439172662) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181492323) (lf 1130514567479771162) (lf 7181492323) (lf 7181492323)) (lf 3482023)) (node (node (lf 14966579351) (lf 16107044936) (lf 14966579351) (lf 14966579351)) (node (lf 15436792002) (lf 1035933474525855808) (lf 15436792002) (lf 15436792002)) (node (lf 69826438291535) (lf 1130534359763107882) (lf 69826438291535) (lf 69826438291535)) (lf 126450682724363))) (node (node (node (lf 11074117765) (lf 125351036928024) (lf 11074117765) (lf 11074117765)) (node (lf 3288703019) (lf 8265096202707324796972) (lf 3288703019) (lf 3288703019)) (node (lf 1761367) (lf 8855473108646722584676) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 111057654333448) (lf 3195139) (lf 3195139))) (node (node (lf 10805715085) (lf 85766739230748) (lf 10805715085) (lf 10805715085)) (node (lf 1387137825643986964) (lf 116555346772020) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305045) (lf 1103512759985618956) (lf 15101305045) (lf 15101305045)) (node (lf 3277119) (lf 882787997316579350) (lf 3277119) (lf 3277119))) (node (node (lf 50031738707987) (lf 12214255668) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015575691422) (lf 112155286896698) (lf 105015575691422) (lf 105015575691422)) (node (lf 1099008066820260036) (lf 1130514567882424352) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3383707)) (node (node (lf 123708011454623) (lf 126458467762266) (lf 123708011454623) (lf 123708011454623)) (node (lf 99740291233317385855918090) (lf 1008923970718318664) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177905) (lf 134704671424600) (lf 16175177905) (lf 16175177905)) (lf 7114014731))) (node (node (node (lf 106507) (lf 136347495497752) (lf 106507) (lf 106507)) (node (lf 1062946280693858444) (lf 918834384642424884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798002144061571222) (lf 137998775795720) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178765) (lf 8191020978444014092300) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 954848888547131420) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1080990361923141684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451359) (lf 1130525562193559572) (lf 69825364451359) (lf 69825364451359)) (node (lf 3473749) (lf 8191327236412815376420) (lf 3473749) (lf 3473749))) (node (node (lf 2214830107) (lf 12214403126) (lf 2214830107) (lf 2214830107)) (node (lf 13624713411) (lf 116556688949306) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 1103489671851704356) (lf 57731273498697) (lf 57731273498697)) (lf 954848888546885643)) (node (node (lf 11476967587) (lf 16643981418) (lf 11476967587) (lf 11476967587)) (node (lf 14832738501) (lf 136347495776328) (lf 14832738501) (lf 14832738501)) (node (lf 2023603) (lf 1103500669115629636) (lf 2023603) (lf 2023603)) (lf 85765396856856)))) (node (node (node (node (lf 548871) (lf 94561490010136) (lf 548871) (lf 548871)) (node (lf 10846928735012479320070) (lf 819749695013699628) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6107603027) (lf 9150593983432754987092) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 138004682096744) (lf 16712130775) (lf 16712130775))) (node (node (lf 7526974222789667537028) (lf 119855223881752) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 954868679756480564) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769369) (lf 16442523656) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293467) (lf 675621314945531924) (lf 3293467) (lf 3293467))) (node (node (lf 84023517438318590189256710) (lf 954848891365916700) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 483373) (lf 7822284278442500816950) (lf 483373) (lf 483373)) (node (lf 15101321437) (lf 134700241584150) (lf 15101321437) (lf 15101321437)) (lf 3359083)) (node (node (lf 6375596059) (lf 119859653066816) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 1008911876090298432) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 1130534359494672422) (lf 1957999) (lf 1957999)) (lf 981879282806915079))) (node (node (node (lf 1597603) (lf 123151745187864) (lf 1597603) (lf 1597603)) (node (lf 58827831861283) (lf 8265006130714777223212) (lf 58827831861283) (lf 58827831861283)) (node (lf 1531272257522401300) (lf 1008923972731666518) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056413) (lf 792721498568917000) (lf 2056413) (lf 2056413))) (node (node (lf 1433745) (lf 125354795368476) (lf 1433745) (lf 1433745)) (node (lf 132504104607889) (lf 131948912115764) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224209946) (lf 1130500272888872972) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260715) (lf 101165002719252) (lf 3260715) (lf 3260715))) (node (node (lf 48930482233367) (lf 105564659515436) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823216705591) (lf 1080963974583681078) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007363) (lf 1103472079396962336) (lf 15504007363) (lf 15504007363)) (lf 3252619)) (node (node (lf 35736342732825) (lf 123158993305676) (lf 35736342732825) (lf 35736342732825)) (node (lf 57730333745161) (lf 1080969472141819968) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192058031) (lf 1130514568956166192) (lf 132507192058031) (lf 132507192058031)) (lf 100064886734902))) (node (node (node (lf 13221798021) (lf 8456192024) (lf 13221798021) (lf 13221798021)) (node (lf 3288703013) (lf 8412697176895033917484) (lf 3288703013) (lf 3288703013)) (node (lf 103367511432038939215151126) (lf 1080990361923174502) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 5534689831825006821388) (lf 3260675) (lf 3260675))) (node (node (lf 1319057) (lf 1026906483658752028) (lf 1319057) (lf 1319057)) (node (lf 105015777091763) (lf 1008923970718318644) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832803997) (lf 1130488178797658132) (lf 14832803997) (lf 14832803997)) (node (lf 3490121) (lf 855785095008075808) (lf 3490121) (lf 3490121))) (node (node (lf 85232590957989897410068490) (lf 13690830900) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 123151745351738) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820014244) (lf 1130525562998865952) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 85763786211339)) (node (node (lf 864779649745649808) (lf 125359358771296) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 112163810721930) (lf 1117010363385823304) (lf 112163810721930) (lf 112163810721930)) (node (lf 811091) (lf 16443179112) (lf 811091) (lf 811091)) (lf 8456192011))) (node (node (node (lf 1155211) (lf 963886874261880856) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 100064014286900) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882133) (lf 134701180551176) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 7969714092754625363980) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 85769020981276) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 8456585268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658228184424395685918) (lf 1130488178931875862) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391835) (lf 792726999885283370) (lf 3391835) (lf 3391835))) (node (node (lf 88521223397525) (lf 12214845494) (lf 88521223397525) (lf 88521223397525)) (node (lf 1728707) (lf 119853881704506) (lf 1728707) (lf 1728707)) (node (lf 62129454227529) (lf 1103503965503078436) (lf 62129454227529) (lf 62129454227529)) (lf 11543085063)) (node (node (lf 12013854883) (lf 819749693805723692) (lf 12013854883) (lf 12013854883)) (node (lf 15906480269) (lf 9150539935839179931724) (lf 15906480269) (lf 15906480269)) (node (lf 1859795) (lf 1103512763743715396) (lf 1859795) (lf 1859795)) (lf 1008892084880637976)))) (node (node (node (node (lf 548883) (lf 963864884028997656) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 963864884029112364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916739) (lf 8855473099850629562452) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 101165002031112) (lf 16577650871) (lf 16577650871))) (node (node (lf 253969) (lf 1117015860944044056) (lf 253969) (lf 253969)) (node (lf 62126769446957) (lf 1026926274868150324) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930391) (lf 1130484879725854732) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277089) (lf 7231844334202947633172) (lf 3277089) (lf 3277089))) (node (node (lf 100615985488019) (lf 9150566931048665137180) (lf 100615985488019) (lf 100615985488019)) (node (lf 532509) (lf 864791191127326774) (lf 532509) (lf 532509)) (node (lf 15101305049) (lf 1130494776270176282) (lf 15101305049) (lf 15101305049)) (lf 3506539)) (node (node (lf 10805829787) (lf 12885770304) (lf 10805829787) (lf 10805829787)) (node (lf 1026932878448541828) (lf 8265096213702441074752) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856929839) (lf 1130507971483648042) (lf 62129856929839) (lf 62129856929839)) (lf 100059182432267))) (node (node (node (lf 1409359877) (lf 8456142872) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 9150449846254446313516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117112149942421) (lf 1080983764853407834) (lf 117112149942421) (lf 117112149942421)) (node (lf 137455329968348) (lf 87967909806088) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 95668115996810) (lf 774704901304713244) (lf 95668115996810) (lf 95668115996810)) (node (lf 3691421747) (lf 963882476215304244) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029675210) (lf 1130507969470382092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244337) (lf 6493974572352735019030) (lf 3244337) (lf 3244337))) (node (node (lf 48929945329673) (lf 119858310889516) (lf 48929945329673) (lf 48929945329673)) (node (lf 96114251522628260181950494) (lf 954868679756480570) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 57731139018789) (lf 1130496975696117792) (lf 57731139018789) (lf 57731139018789)) (lf 3449251)) (node (node (lf 53328528744465) (lf 13691240524) (lf 53328528744465) (lf 53328528744465)) (node (lf 50033081294923) (lf 1117004865827602504) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040902830) (lf 1130525564072607792) (lf 16040902830) (lf 16040902830)) (lf 105557411708939))) (node (node (node (lf 13745036271621) (lf 105561572507672) (lf 13745036271621) (lf 13745036271621)) (node (lf 95119232770189) (lf 8412724198492798189612) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110881943) (lf 1117019159881777254) (lf 122610110881943) (lf 122610110881943)) (node (lf 3482023) (lf 6124985642184786214924) (lf 3482023) (lf 3482023))) (node (node (lf 1812111379) (lf 85770363109404) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1035947767908483124) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034775) (lf 1130494775867523092) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375437) (lf 909815092638990368) (lf 3375437) (lf 3375437))) (node (node (lf 711654513434574986) (lf 15033172020) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115288670369) (lf 8456306746) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007335) (lf 1103473179177041956) (lf 15504007335) (lf 15504007335)) (lf 3489857543)) (node (node (lf 1008911880453079184) (lf 131956697071716) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 42336231399437) (lf 119855223881800) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 1130514569895690302) (lf 2023669) (lf 2023669)) (lf 981902375839809622))) (node (node (node (lf 1155085) (lf 1080980466318344216) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 116553870164020) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348761) (lf 134701985955848) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260687) (lf 765688909446594572) (lf 3260687) (lf 3260687))) (node (node (lf 46732801187861) (lf 864776895194464284) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261814) (lf 100060390441014) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025162911) (lf 1130494776001740822) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244383) (lf 972885284000301124) (lf 3244383) (lf 3244383))) (node (node (lf 720662262378037388) (lf 14227767354) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 1117015860944044090) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 1130534359360454692) (lf 61030076604459) (lf 61030076604459)) (lf 1138740)) (node (node (lf 8338730055520019054755) (lf 954857684640104492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 8412724216084984234060) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 134703731245130) (lf 2040053) (lf 2040053)) (lf 475160)))) (node (node (node (node (lf 1204357) (lf 100059182432280) (lf 1204357) (lf 1204357)) (node (lf 126455515504802) (lf 1035922479140782124) (lf 126455515504802) (lf 126455515504802)) (node (lf 14430134419) (lf 116556689129556) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161176) (lf 693636807732150280) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 385035) (lf 136347898544152) (lf 385035) (lf 385035)) (node (lf 91882494649641645491191824) (lf 1116998268757737524) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1117015867454570708) (lf 1130488178260787212) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211559) (lf 7969732111551181389844) (lf 3211559) (lf 3211559))) (node (node (lf 117658348609682) (lf 1035913684658733084) (lf 117658348609682) (lf 117658348609682)) (node (lf 1564735) (lf 1008906378532159542) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764448) (lf 138001058578458) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3342703)) (node (node (lf 10671579287) (lf 14227767368) (lf 10671579287) (lf 10671579287)) (node (lf 15503909059) (lf 981890278997311552) (lf 15503909059) (lf 15503909059)) (node (lf 69826572574767) (lf 1130522265135022122) (lf 69826572574767) (lf 69826572574767)) (lf 116553870114827))) (node (node (node (lf 2483134469) (lf 100064014286872) (lf 2483134469) (lf 2483134469)) (node (lf 94569476931722) (lf 1008900880974020652) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002018649834406036) (lf 9150621011627589025888) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1720444884563509310) (lf 104465953177608) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 3288473613) (lf 8412490002516081475612) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 1117004865827602484) (lf 12282388627) (lf 12282388627)) (node (lf 15101305051) (lf 1103500665357533196) (lf 15101305051) (lf 15101305051)) (node (lf 3359031) (lf 720658410730946582) (lf 3359031) (lf 3359031))) (node (node (lf 32437539397651) (lf 11543593004) (lf 32437539397651) (lf 32437539397651)) (node (lf 105565935550638) (lf 105560230330426) (lf 105565935550638) (lf 105565935550638)) (node (lf 1603338648727093284) (lf 1130507970812559392) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3187075)) (node (node (lf 87046201075363972919820304) (lf 136353669906516) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979639883) (lf 1080980466318344264) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657386792662138928) (lf 138001461477438) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 119852807700491))) (node (node (node (lf 9740205138888510980100) (lf 123151745351704) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 1116987274044571692) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14967038163) (lf 134699569741832) (lf 14967038163) (lf 14967038163)) (node (lf 3211529) (lf 7010429357724455305228) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 819740901202378780) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 1026943867054456884) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701855) (lf 138001058529300) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490125) (lf 765702103586127908) (lf 3490125) (lf 3490125))) (node (node (lf 981871590588432522) (lf 16643981364) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115221553312) (lf 1080976068271767610) (lf 106115221553312) (lf 106115221553312)) (node (lf 16577781927) (lf 1130500274499485732) (lf 16577781927) (lf 16577781927)) (lf 119852807421963)) (node (node (lf 2885984291) (lf 131956831289446) (lf 2885984291) (lf 2885984291)) (node (lf 13758980293) (lf 1117015860944044104) (lf 13758980293) (lf 13758980293)) (node (lf 2007219) (lf 138001460822078) (lf 2007219) (lf 2007219)) (lf 123154631475296))) (node (node (node (lf 81000834017446539126980612) (lf 1008923970718318616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 125351036928052) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 138001460477960) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211543) (lf 101164465848332) (lf 3211543) (lf 3211543))) (node (node (lf 116558702747794) (lf 9150449837458353291292) (lf 116558702747794) (lf 116558702747794)) (node (lf 4228341803) (lf 1008906378532044854) (lf 4228341803) (lf 4228341803)) (node (lf 123160269340830) (lf 138001058545686) (lf 123160269340830) (lf 123160269340830)) (node (lf 3408225) (lf 122058139566174) (lf 3408225) (lf 3408225))) (node (node (lf 990879889489035404) (lf 15301640250) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042054213) (lf 125352782102586) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630361895557480490) (lf 138001058676774) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1138746)) (node (node (lf 10773348923200854310916) (lf 1026915279751774252) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16174915729) (lf 1035940072937799756) (lf 16174915729) (lf 16174915729)) (node (lf 8121147495) (lf 1130525566756962392) (lf 8121147495) (lf 8121147495)) (lf 14630469656))))) (node (node (node (node (node (lf 286725) (lf 16107044888) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 94566456131628) (lf 125355399856260) (lf 125355399856260)) (node (lf 16107962512) (lf 8412724220483030745172) (lf 16107962512) (lf 16107962512)) (node (lf 8523800631) (lf 138003608305758) (lf 8523800631) (lf 8523800631))) (node (node (lf 112711552835717) (lf 117656200593432) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 8456192052) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865689) (lf 138003205521416) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195163) (lf 7231799298206673846292) (lf 3195163) (lf 3195163))) (node (node (lf 30238650343447) (lf 9150503880653881835548) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584834533905444192282) (lf 1116992771199549494) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1585320401457315872) (lf 1130522263792844822) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391845) (lf 999910174930747466) (lf 3391845) (lf 3391845))) (node (node (lf 6375612447) (lf 1032250) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 136347898544186) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676941) (lf 1130525563401519142) (lf 15906676941) (lf 15906676941)) (lf 94567328546860))) (node (node (node (lf 1597579) (lf 116553870114840) (lf 1597579) (lf 1597579)) (node (lf 58827026571307) (lf 7527136367765052981292) (lf 58827026571307) (lf 58827026571307)) (node (lf 1531272257522516036) (lf 1008923971389489238) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905573990584) (lf 82470351585288) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 81605370723245044590002182) (lf 116558702215196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 119852807815220) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 1130494775330652172) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 792714905257377812) (lf 3162411) (lf 3162411))) (node (node (lf 13745439023113) (lf 11543150636) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956087) (lf 981884782781349942) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504023779) (lf 1130522264061280282) (lf 15504023779) (lf 15504023779)) (lf 3359091)) (node (node (lf 14966841503) (lf 16643981384) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745221) (lf 8855473088855513284672) (lf 57730333745221) (lf 57730333745221)) (node (lf 110620845065368920025317422) (lf 138001058758704) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 136347495333899))) (node (node (node (lf 13221601413) (lf 7114014744) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 9150539918246993887276) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 1035953267077333092) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 999917870841004040) (lf 3219847) (lf 3219847))) (node (node (lf 11879456909) (lf 918820090991247388) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 1080980466318344244) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 1130534357749841932) (lf 15101305037) (lf 15101305037)) (node (lf 3309887) (lf 972859989864153110) (lf 3309887) (lf 3309887))) (node (node (lf 85231410240267290920763402) (lf 475188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 116553870278714) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260004) (lf 1103500666699710496) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3408255)) (node (node (lf 106113677893777) (lf 14630600794) (lf 106113677893777) (lf 106113677893777)) (node (lf 99740291233317385788735498) (lf 1026938369496236104) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507124990128) (lf 138003206307928) (lf 132507124990128) (lf 132507124990128)) (lf 9329000506))) (node (node (node (lf 221195) (lf 8456306712) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 981884780365135924) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 137999044263944) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 666609717644263436) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 963856087936090140) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1117019159478976564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364418639) (lf 134700107366420) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359063) (lf 972867686445547556) (lf 3359063) (lf 3359063))) (node (node (lf 15944730714125) (lf 119858981978166) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 981902372551442490) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642343) (lf 1103492970386636836) (lf 66528037642343) (lf 66528037642343)) (lf 981870486713761803)) (node (node (lf 12013838499) (lf 1032298) (lf 12013838499) (lf 12013838499)) (node (lf 15906480325) (lf 136347898544200) (lf 15906480325) (lf 15906480325)) (node (lf 2056419) (lf 1103503967650562116) (lf 2056419) (lf 2056419)) (lf 85765799510040)))) (node (node (node (node (lf 155659) (lf 94561892663320) (lf 155659) (lf 155659)) (node (lf 10847144907794593103878) (lf 819749698637578284) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107619411) (lf 1008922873220038740) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 666609712007053320) (lf 16712130743) (lf 16712130743))) (node (node (lf 7527046280383705464964) (lf 1026943867054456856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 963875879145439284) (lf 16040583343) (lf 16040583343)) (node (lf 66526426767385) (lf 16845176840) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178785) (lf 7969687075554907602964) (lf 3178785) (lf 3178785))) (node (node (lf 84023517546404981246148614) (lf 8265105201110486532124) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 483357) (lf 8043645207327418089526) (lf 483357) (lf 483357)) (node (lf 15101321433) (lf 1130534358420930582) (lf 15101321433) (lf 15101321433)) (lf 3391851)) (node (node (lf 4228112407) (lf 123158187999296) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 1080969471201968192) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856929895) (lf 1130500274902138922) (lf 62129856929895) (lf 62129856929895)) (lf 94565113888779))) (node (node (node (lf 873787397950750852) (lf 125351036878872) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90067113590792198824411146) (lf 8412580083304722071596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307530437) (lf 1080981566769725526) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007277) (lf 101165807435784) (lf 2007277) (lf 2007277))) (node (node (lf 1302667) (lf 126454307012636) (lf 1302667) (lf 1302667)) (node (lf 864788446912544912) (lf 136347495497780) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558295504352788506) (lf 134702523580428) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309867) (lf 7969903248337021779988) (lf 3309867) (lf 3309867))) (node (node (lf 48929945346057) (lf 11543314476) (lf 48929945346057) (lf 48929945346057)) (node (lf 96111964126363120197550110) (lf 1116992771602710582) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 1130493677161185312) (lf 15504007331) (lf 15504007331)) (lf 3375481)) (node (node (lf 53328528777241) (lf 125358016593996) (lf 53328528777241) (lf 53328528777241)) (node (lf 1477237858288345156) (lf 1116998269160849472) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 16108085478) (lf 1103500667773452336) (lf 16108085478) (lf 16108085478)) (lf 864791188308672523))) (node (node (node (lf 73735) (lf 981890277923356696) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 8486484153190006341676) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564384979) (lf 1117019159479009382) (lf 14564384979) (lf 14564384979)) (node (lf 3285391) (lf 5682263784414951669772) (lf 3285391) (lf 3285391))) (node (node (lf 1450129) (lf 85769020932124) (lf 1450129) (lf 1450129)) (node (lf 101717107957927) (lf 1117010363385823284) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832738461) (lf 1130491477332590612) (lf 14832738461) (lf 14832738461)) (node (lf 3195211) (lf 972878685319921696) (lf 3195211) (lf 3195211))) (node (node (lf 87421711769747) (lf 14227767348) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691389105) (lf 7114129466) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 134700912672800) (lf 1892455) (lf 1892455)) (lf 85771235328024)) (node (node (lf 1008894837821505680) (lf 126458870415456) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119860459298954) (lf 117656200593480) (lf 119860459298954) (lf 119860459298954)) (node (lf 811059) (lf 138004682702958) (lf 811059) (lf 811059)) (lf 9329164346))) (node (node (node (lf 1269899) (lf 1008922871206674456) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 105557411708980) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603545) (lf 137999715434504) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162383) (lf 7969732107153134878732) (lf 3162383) (lf 3162383))) (node (node (lf 29139004497941) (lf 1080949679992553500) (lf 29139004497941) (lf 29139004497941)) (node (lf 136902151184567) (lf 1117024657037197364) (lf 136902151184567) (lf 136902151184567)) (node (lf 105785658223678075989245982) (lf 1130491477466808342) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440987) (lf 972870984980430890) (lf 3440987) (lf 3440987))) (node (node (lf 88521223397517) (lf 12885426234) (lf 88521223397517) (lf 88521223397517)) (node (lf 1859779) (lf 119855223881786) (lf 1859779) (lf 1859779)) (node (lf 66527500738633) (lf 1130525563267301412) (lf 66527500738633) (lf 66527500738633)) (lf 11543085067)) (node (node (lf 15235080355) (lf 94561892728876) (lf 15235080355) (lf 15235080355)) (node (lf 130305886822541) (lf 9150548943038434689100) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 1130534361507938372) (lf 1859763) (lf 1859763)) (lf 1116978477548142616)))) (node (node (node (node (lf 548899) (lf 981879282806915096) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 981879282807029804) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916691) (lf 1035944470984310868) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 909808493555515400) (lf 2039929) (lf 2039929))) (node (node (lf 385041) (lf 123153758814232) (lf 385041) (lf 385041)) (node (lf 62125695672337) (lf 1035933474257109044) (lf 62125695672337) (lf 62125695672337)) (node (lf 136904298930389) (lf 1103464381473275916) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178789) (lf 7453205263087864905748) (lf 3178789) (lf 3178789))) (node (node (lf 118209782145171) (lf 981870489130188828) (lf 118209782145171) (lf 118209782145171)) (node (lf 434221) (lf 9150449851752004452406) (lf 434221) (lf 434221)) (node (lf 123709890961569) (lf 1130496975293464602) (lf 123709890961569) (lf 123709890961569)) (lf 3162479)) (node (node (lf 10805829783) (lf 131954281152576) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276495052932) (lf 9150539929242110165056) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826572574823) (lf 1103489672254357546) (lf 69826572574823) (lf 69826572574823)) (lf 3892740107))) (node (node (node (lf 2483101701) (lf 100059450884120) (lf 2483101701) (lf 2483101701)) (node (lf 96218878664867) (lf 864785694911365164) (lf 96218878664867) (lf 96218878664867)) (node (lf 121510599237829) (lf 119855224012890) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826438225983) (lf 882795691481792520) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187857) (lf 774704902646890524) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 981896874993221684) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675162) (lf 1103489670241091596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260721) (lf 828750302432985110) (lf 3260721) (lf 3260721))) (node (node (lf 48930482233353) (lf 123156845821996) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691372719) (lf 981890277923356730) (lf 106115691372719) (lf 106115691372719)) (node (lf 1603338648727339076) (lf 1130500274231050272) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3473785)) (node (node (lf 53330676293657) (lf 125358553464916) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829174317131) (lf 963886874261880904) (lf 58829174317131) (lf 58829174317131)) (node (lf 1974385) (lf 134701986414640) (lf 1974385) (lf 1974385)) (lf 112155286781963))) (node (node (node (lf 40133852274697) (lf 112155286896664) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390243469) (lf 9150593961442522431532) (lf 97318390243469) (lf 97318390243469)) (node (lf 16577667287) (lf 1117024657037197418) (lf 16577667287) (lf 16577667287)) (node (lf 3547567) (lf 6272559594774731063308) (lf 3547567) (lf 3547567))) (node (node (lf 1812127763) (lf 819740897981153308) (lf 1812127763) (lf 1812127763)) (node (lf 135802505339063) (lf 119853881704500) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701915) (lf 1130496974890811412) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391821) (lf 972865487422292000) (lf 3391821) (lf 3391821))) (node (node (lf 8043492070650799079562) (lf 15301640244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115624272048) (lf 954875276826345530) (lf 106115624272048) (lf 106115624272048)) (node (lf 16577847527) (lf 1130494776941264932) (lf 16577847527) (lf 16577847527)) (lf 3892510731)) (node (node (lf 1008911880453062800) (lf 136354743648356) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 182524098199620) (lf 1026943867054456904) (lf 182524098199620) (lf 182524098199620)) (node (lf 2056437) (lf 1103500668712976446) (lf 2056437) (lf 2056437)) (lf 1008926172627337306))) (node (node (node (lf 42334217805837) (lf 1117009263874179096) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 117653516009524) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882121) (lf 138000520839176) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 7969786150348663422988) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670547) (lf 7527136358968959959068) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644513974) (lf 918834384642457654) (lf 16644513974) (lf 16644513974)) (node (lf 122610245099679) (lf 1130496975025029142) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277151) (lf 107764488405060) (lf 3277151) (lf 3277151))) (node (node (lf 990879889489084564) (lf 14362001466) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55530236715075) (lf 123153758814266) (lf 55530236715075) (lf 55530236715075)) (node (lf 1630363545429098570) (lf 1130496976098770982) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 12214255627)) (node (node (lf 1351717) (lf 963864884029063212) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 9150593979034708475980) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 138002266128458) (lf 2007269) (lf 2007269)) (lf 12885426200)))) (node (node (node (node (lf 1335429) (lf 3892740120) (lf 1335429) (lf 1335429)) (node (lf 126456052375714) (lf 94565114003500) (lf 126456052375714) (lf 126456052375714)) (node (lf 14698569923) (lf 1080980467258097748) (lf 14698569923) (lf 14698569923)) (node (lf 206716307046488) (lf 720658405899026440) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 253959) (lf 94568469331996) (lf 253959) (lf 253959)) (node (lf 11216124835161333678096) (lf 105561572507700) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 136354006221012) (lf 1103469879031496716) (lf 136354006221012) (lf 136354006221012)) (node (lf 3227943) (lf 738671709728833556) (lf 3227943) (lf 3227943))) (node (node (lf 117659959222418) (lf 1080949679992946716) (lf 117659959222418) (lf 117659959222418)) (node (lf 35738356244535) (lf 100064014434358) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 1130507970409906202) (lf 1859683) (lf 1859683)) (lf 3375473)) (node (node (lf 12819095707) (lf 15301640264) (lf 12819095707) (lf 12819095707)) (node (lf 1753282) (lf 8855419045659984740416) (lf 1753282) (lf 1753282)) (node (lf 69826438324327) (lf 1130525563669954602) (lf 69826438324327) (lf 69826438324327)) (lf 117653515960331))) (node (node (node (lf 4630683653) (lf 105557411708952) (lf 4630683653) (lf 4630683653)) (node (lf 95668988559498) (lf 1116987273641525292) (lf 95668988559498) (lf 95668988559498)) (node (lf 9002984002601856041108) (lf 1117015860944126048) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1720444884026638398) (lf 12348882952) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 2214731785) (lf 819740897712701468) (lf 2214731785) (lf 2214731785)) (node (lf 100067571941522) (lf 112158642372660) (lf 100067571941522) (lf 100067571941522)) (node (lf 14832853205) (lf 1103503963892465676) (lf 14832853205) (lf 14832853205)) (node (lf 3522871) (lf 855785094336987158) (lf 3522871) (lf 3522871))) (node (node (lf 50029725442067) (lf 131952938975276) (lf 50029725442067) (lf 50029725442067)) (node (lf 105565935550622) (lf 1080969471201902650) (lf 105565935550622) (lf 105565935550622)) (node (lf 130307497681093) (lf 1103489671583268896) (lf 130307497681093) (lf 130307497681093)) (lf 3219847)) (node (node (lf 87046201075363972919787536) (lf 125358687682646) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979607107) (lf 1117009263874179144) (lf 58829979607107) (lf 58829979607107)) (node (lf 202317723664432) (lf 134703329247300) (lf 202317723664432) (lf 202317723664432)) (lf 119856096297018))) (node (node (node (lf 9740205143286557491204) (lf 125351037042712) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062946280693907620) (lf 100059450884148) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134423) (lf 137998104625160) (lf 14430134423) (lf 14430134423)) (node (lf 3227913) (lf 7231790286609372577804) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 864776894657544220) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 1117015860944044084) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909938767) (lf 1130507970007253012) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375445) (lf 7969786163542802956324) (lf 3375445) (lf 3375445))) (node (node (lf 1286173) (lf 1032244) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 112158642372666) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 134702523777060) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 123154631229464)) (node (node (lf 2886000675) (lf 136354877866086) (lf 2886000675) (lf 2886000675)) (node (lf 15906480331) (lf 123153758814280) (lf 15906480331) (lf 15906480331)) (node (lf 2056439) (lf 1130534361105285182) (lf 2056439) (lf 2056439)) (lf 125352782102539))) (node (node (node (lf 95117487743109) (lf 1026938369496236056) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702695) (lf 126450682773556) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 134703328296968) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 909804097522712588) (lf 3227927) (lf 3227927))) (node (node (lf 116558232961156) (lf 954848888547246108) (lf 116558232961156) (lf 116558232961156)) (node (lf 4228341787) (lf 1026920777309962294) (lf 4228341787) (lf 4228341787)) (node (lf 122610177982622) (lf 1130507970141470742) (lf 122610177982622) (lf 122610177982622)) (node (lf 3440993) (lf 7969876249829001691198) (lf 3440993) (lf 3440993))) (node (node (lf 1302559) (lf 15435874362) (lf 1302559) (lf 1302559)) (node (lf 55530236715013) (lf 1117019159478976570) (lf 55530236715013) (lf 55530236715013)) (node (lf 13355938164155175485482) (lf 1130507971215212582) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 13690830859)) (node (node (lf 125905692565667) (lf 1035922479140732972) (lf 125905692565667) (lf 125905692565667)) (node (lf 16175079569) (lf 1117004866230616140) (lf 16175079569) (lf 16175079569)) (node (lf 8121147479) (lf 134704670769240) (lf 8121147479) (lf 8121147479)) (lf 15033171992))))) (node (node (node (node (node (lf 548869) (lf 16643981336) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 819749694074175532) (lf 125355869642884) (lf 125355869642884)) (node (lf 1728595) (lf 1008922871877861460) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1130534363252768862) (lf 7986667575) (lf 7986667575))) (node (node (lf 112711552966797) (lf 1008926169741606936) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452267) (lf 105557948629044) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769417) (lf 134705073340424) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244315) (lf 7453160227091591118868) (lf 3244315) (lf 3244315))) (node (node (lf 47832447000599) (lf 8855392004271011168284) (lf 47832447000599) (lf 47832447000599)) (node (lf 532539) (lf 100064014319670) (lf 532539) (lf 532539)) (node (lf 193520556818464) (lf 1103503964563554326) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424613) (lf 999917871512141912) (lf 3424613) (lf 3424613))) (node (node (lf 2080595991) (lf 12885491776) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 954868679756546112) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676909) (lf 134701315325990) (lf 15906676909) (lf 15906676909)) (lf 94561892663307))) (node (node (node (lf 1335443) (lf 117653515960344) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 7896071249239915102252) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522515988) (lf 8855446079352376918102) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056411) (lf 720660604922314760) (lf 2056411) (lf 2056411))) (node (node (lf 1187979) (lf 119857237147676) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 123151745351732) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558297154224275530) (lf 1103475376589717516) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195179) (lf 855785094202769428) (lf 3195179) (lf 3195179))) (node (node (lf 48929945346069) (lf 100067101294636) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823350956063) (lf 1008906380545622070) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789635) (lf 1130525562596212762) (lf 15369789635) (lf 15369789635)) (lf 3391859)) (node (node (lf 8191210140627843104918) (lf 1032264) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933166948361) (lf 1080969471202246720) (lf 48933166948361) (lf 48933166948361)) (node (lf 110621361578709332567638062) (lf 1130507971886301232) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 8456142859))) (node (node (node (lf 11074183301) (lf 131948912001048) (lf 11074183301) (lf 11074183301)) (node (lf 3020251173) (lf 9150548925446248644652) (lf 3020251173) (lf 3020251173)) (node (lf 52232641470487) (lf 1080989262411546724) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227907) (lf 118754235842568) (lf 3227907) (lf 3227907))) (node (node (lf 1187981) (lf 954848888547082268) (lf 1187981) (lf 1187981)) (node (lf 34638307581975) (lf 1117009263874179124) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101304989) (lf 1103464382010146836) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 7969714100451206758426) (lf 3350935) (lf 3350935))) (node (node (lf 85232590831888008332066826) (lf 12885426228) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592305) (lf 117653516124218) (lf 4362592305) (lf 4362592305)) (node (lf 1099004218327990436) (lf 1130522264463933472) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3441023)) (node (node (lf 123705863938193) (lf 136354072559706) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410282221763) (lf 117654858416200) (lf 120410282221763) (lf 120410282221763)) (node (lf 974947) (lf 134705074077790) (lf 974947) (lf 974947)) (lf 131948912001035))) (node (node (node (lf 352267) (lf 963882476215304216) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 1035927976698888244) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348821) (lf 134700912082952) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 8781316788803793485836) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 981870486714007580) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 126452293746740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105784551419033653416149022) (lf 137998642249748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424599) (lf 8781623046772594769956) (lf 3424599) (lf 3424599))) (node (node (lf 18143888187405) (lf 125356540198966) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 117656200593466) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 1130514568150859812) (lf 66527500755017) (lf 66527500755017)) (lf 981870490002604060)) (node (node (lf 15235063971) (lf 136355548954736) (lf 15235063971) (lf 15235063971)) (node (lf 13758931085) (lf 8265096220299510841420) (lf 13758931085) (lf 13758931085)) (node (lf 2056403) (lf 1130525565414785092) (lf 2056403) (lf 2056403)) (lf 864776894657298456)))) (node (node (node (node (lf 286731) (lf 94562832187416) (lf 286731) (lf 286731)) (node (lf 10847144912192639614982) (lf 864785690750566444) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430150867) (lf 9150611997831264501844) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 720657306387382280) (lf 16577781975) (lf 16577781975))) (node (node (lf 7527046286980976582794) (lf 123152416636952) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959783715651750) (lf 981890277923356724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709622509781) (lf 138004682096648) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211553) (lf 6493974571253223391252) (lf 3211553) (lf 3211553))) (node (node (lf 84023517546408279848181766) (lf 9150548916650155622428) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 532533) (lf 8265006136212335362102) (lf 532533) (lf 532533)) (node (lf 123710025179297) (lf 1130491477735243802) (lf 123710025179297) (lf 123710025179297)) (lf 3441003)) (node (node (lf 6375596055) (lf 125357211287616) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964839618) (lf 1116998268757803072) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826572574827) (lf 134702523826218) (lf 69826572574827) (lf 69826572574827)) (lf 94567328989228))) (node (node (node (lf 1089541) (lf 131948911951896) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 8486367059599694495788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530389) (lf 9150593986731289870426) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007261) (lf 882793492458504200) (lf 2007261) (lf 2007261))) (node (node (lf 1433739) (lf 10469851164) (lf 1433739) (lf 1433739)) (node (lf 1080961229026328720) (lf 8456306740) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245066955) (lf 138001058463756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178801) (lf 909808495569223700) (lf 3178801) (lf 3178801))) (node (node (lf 18143619751945) (lf 112161729380396) (lf 18143619751945) (lf 18143619751945)) (node (lf 96114251527134608856825886) (lf 105557948629050) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1035953273856082082) (lf 1130494776672829472) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408249)) (node (node (lf 53330676293661) (lf 126457528238156) (lf 53330676293661) (lf 53330676293661)) (node (lf 1477237858288345096) (lf 963882476215304264) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 16108085422) (lf 1130522265537675312) (lf 16108085422) (lf 16108085422)) (lf 1026920777309929483))) (node (node (node (lf 188423) (lf 105560230330392) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 981879283881033772) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311441748119) (lf 126452293779558) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293443) (lf 5903624713299868942348) (lf 3293443) (lf 3293443))) (node (node (lf 1204243) (lf 1080949679992504348) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 117656200593460) (lf 101717107957911) (lf 101717107957911)) (node (lf 8265136760400524181660) (lf 1103472078591655956) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260747) (lf 101165808025632) (lf 3260747) (lf 3260747))) (node (node (lf 120407194837147) (lf 14362001460) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389089) (lf 131948912115770) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616103) (lf 1103512761327796256) (lf 61029942616103) (lf 61029942616103)) (lf 196619)) (node (node (lf 1008911880453079196) (lf 126459138850916) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 119860392116362) (lf 1008926169741606984) (lf 119860392116362) (lf 119860392116362)) (node (lf 679987) (lf 1103489673596534846) (lf 679987) (lf 679987)) (lf 105561572507659))) (node (node (node (lf 1400971) (lf 1026937269984591896) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 4832313396) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348809) (lf 137999849668616) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 738667311682322444) (lf 3211535) (lf 3211535))) (node (node (lf 46731190542357) (lf 1116978477548388380) (lf 46731190542357) (lf 46731190542357)) (node (lf 12886417590) (lf 136347898544180) (lf 12886417590) (lf 12886417590)) (node (lf 123710025195735) (lf 1103472078725873686) (lf 123710025195735) (lf 123710025195735)) (node (lf 3473755) (lf 972874283515314224) (lf 3473755) (lf 3473755))) (node (node (lf 86322065875085) (lf 589882) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1035951066443415610) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642313) (lf 134701181108260) (lf 66528037642313) (lf 66528037642313)) (lf 11543863340)) (node (node (lf 12013887651) (lf 864785690750517292) (lf 12013887651) (lf 12013887651)) (node (lf 8707854107422429315212) (lf 8855419052257054507084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 1130522267282505802) (lf 1728691) (lf 1728691)) (lf 11543085080)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987273641295896) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1008900880973905964) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698602707) (lf 1080980466318524500) (lf 14698602707) (lf 14698602707)) (node (lf 1693419988264484952) (lf 972858889278226440) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 647185) (lf 136347495776280) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 105560230330420) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1117015867454570708) (lf 1130485979237498892) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195173) (lf 7969714097152671875092) (lf 3195173) (lf 3195173))) (node (node (lf 118209782210711) (lf 9150593952646429409308) (lf 118209782210711) (lf 118209782210711)) (node (lf 434205) (lf 864791192469504054) (lf 434205) (lf 434205)) (node (lf 15101304993) (lf 1130500273828397082) (lf 15101304993) (lf 15101304993)) (lf 3285391)) (node (node (lf 12819112095) (lf 12885934144) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 8265105220901695832128) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856897103) (lf 1130511270018580522) (lf 62129856897103) (lf 62129856897103)) (lf 9328607284))) (node (node (node (lf 4630585349) (lf 864791188308672536) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 954857684640268332) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311307415701) (lf 1080983765792981082) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884563640414) (lf 792726996127137800) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1140957193) (lf 7822194192156302082076) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 1008918473160097844) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029609626) (lf 1103492968776024076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309873) (lf 7231844335302459260950) (lf 3309873) (lf 3309873))) (node (node (lf 1269787) (lf 125355869110316) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 1008911876090232890) (lf 106115691372703) (lf 106115691372703)) (node (lf 1603338648727339044) (lf 134702523744288) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3506553)) (node (node (lf 87045020344130017658339344) (lf 126458065109076) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 50032947060803) (lf 1008922871206674504) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856913457) (lf 1130534360165761072) (lf 62129856913457) (lf 62129856913457)) (lf 116553870163979))) (node (node (node (lf 9739988966106397196292) (lf 116553870278680) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577741) (lf 8855473077860397006892) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564384919) (lf 136347898544234) (lf 14564384919) (lf 14564384919)) (node (lf 3383707) (lf 6493920523659648335884) (lf 3383707) (lf 3383707))) (node (node (lf 10134659219) (lf 7084369465202851627036) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1117012562409111604) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701911) (lf 1130500273425743892) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440973) (lf 999887085186564128) (lf 3440973) (lf 3440973))) (node (node (lf 981871590655615114) (lf 868404) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115624272032) (lf 981896874993221690) (lf 106115624272032) (lf 106115624272032)) (node (lf 135805726941351) (lf 1103475378200330276) (lf 135805726941351) (lf 135805726941351)) (lf 9328607256)) (node (node (lf 1335331) (lf 15301853284) (lf 1335331) (lf 1335331)) (node (lf 182524098199564) (lf 123152416637000) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007267) (lf 1130522266477199422) (lf 2007267) (lf 2007267)) (lf 119856096428122))) (node (node (node (lf 80999653353768227677749252) (lf 116556688949272) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 119852807700532) (lf 7449468967) (lf 7449468967)) (node (lf 48934106505241) (lf 16443179016) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326223) (lf 792710507210866700) (lf 3326223) (lf 3326223))) (node (node (lf 117108525670533) (lf 7822284264148849655836) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261814) (lf 954863182198292534) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269373654) (lf 1130500273559961622) (lf 123160269373654) (lf 123160269373654)) (node (lf 3318163) (lf 111063023288394) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084556) (lf 14630469690) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412161093) (lf 125351439925306) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630363545429098538) (lf 1130500274633703462) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 475143)) (node (node (lf 55528894341157) (lf 981879282806980652) (lf 55528894341157) (lf 55528894341157)) (node (lf 16175079629) (lf 9150611993433217990732) (lf 16175079629) (lf 16175079629)) (node (lf 2007253) (lf 1130534361910591562) (lf 2007253) (lf 2007253)) (lf 589848)))) (node (node (node (node (lf 1597573) (lf 105557411659800) (lf 1597573) (lf 1597573)) (node (lf 126456052433063) (lf 1080958476085575724) (lf 126456052433063) (lf 126456052433063)) (node (lf 14698569875) (lf 1117009264277127252) (lf 14698569875) (lf 14698569875)) (node (lf 136905775325369) (lf 792716001010696200) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 385055) (lf 10469408796) (lf 385055) (lf 385055)) (node (lf 106114751783085) (lf 112155286896692) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354476007638) (lf 1130491476795719692) (lf 136354476007638) (lf 136354476007638)) (node (lf 3260711) (lf 7969759133148945661972) (lf 3260711) (lf 3260711))) (node (node (lf 117659959279767) (lf 1116978477548781596) (lf 117659959279767) (lf 117659959279767)) (node (lf 35738356244527) (lf 954863185017077814) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913040483) (lf 1103489671180615706) (lf 6913040483) (lf 6913040483)) (lf 3408241)) (node (node (lf 14966579355) (lf 15435874376) (lf 14966579355) (lf 14966579355)) (node (lf 1884354) (lf 981890280339488832) (lf 1884354) (lf 1884354)) (node (lf 61030076833871) (lf 134701583761450) (lf 61030076833871) (lf 61030076833871)) (lf 119852807651339))) (node (node (node (lf 4630814725) (lf 4832313368) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 8265060173910305767468) (lf 1417261) (lf 1417261)) (node (lf 9003002017000365523092) (lf 1117015861346893920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 972881979022753800) (lf 3162371) (lf 3162371))) (node (node (lf 3288473609) (lf 85765799706652) (lf 3288473609) (lf 3288473609)) (node (lf 3557187621) (lf 981901273039798324) (lf 3557187621) (lf 3557187621)) (node (lf 14832853197) (lf 1130525561656688652) (lf 14832853197) (lf 14832853197)) (node (lf 3391803) (lf 909828289865531414) (lf 3391803) (lf 3391803))) (node (node (lf 50031738724379) (lf 136350985551916) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935485086) (lf 1116998268757737530) (lf 105565935485086) (lf 105565935485086)) (node (lf 125909316706469) (lf 1130511269347491872) (lf 125909316706469) (lf 125909316706469)) (lf 3416479)) (node (node (lf 106113677910173) (lf 126458199326806) (lf 106113677910173) (lf 106113677910173)) (node (lf 99739700883462732043010058) (lf 116556688949320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194349) (lf 134703731900490) (lf 16175194349) (lf 16175194349)) (lf 125351036928011))) (node (node (node (lf 9740205143287027277830) (lf 7114129432) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1062946280693907596) (lf 864791188308672564) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16577716439) (lf 134700106678280) (lf 16577716439) (lf 16577716439)) (node (lf 3260681) (lf 7453151215494289850380) (lf 3260681) (lf 3260681))) (node (node (lf 10403111059) (lf 85766739279900) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 123153758814260) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451415) (lf 1130514567077117972) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391829) (lf 792723701350400036) (lf 3391829) (lf 3391829))) (node (node (lf 18143888236565) (lf 12214288438) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 1008922871206674490) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243941) (lf 138001058660388) (lf 62129454243941) (lf 62129454243941)) (lf 85765396856843)) (node (node (lf 3422904355) (lf 15436071014) (lf 3422904355) (lf 3422904355)) (node (lf 13758980237) (lf 125351439925320) (lf 13758980237) (lf 13758980237)) (node (lf 2023651) (lf 1103492972534120516) (lf 2023651) (lf 2023651)) (lf 10469212184))) (node (node (node (lf 95118293082253) (lf 117654858416152) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 7114014772) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332377) (lf 138001863180296) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277079) (lf 972854492306014220) (lf 3277079) (lf 3277079))) (node (node (lf 954848892909928580) (lf 963856087936204828) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959775259) (lf 1035927976698921014) (lf 3959775259) (lf 3959775259)) (node (lf 1843297) (lf 1103489670912180246) (lf 1843297) (lf 1843297)) (node (lf 3490145) (lf 8191327254005001420868) (lf 3490145) (lf 3490145))) (node (node (lf 2214846491) (lf 868410) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 131948912394298) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177957) (lf 1130511269750145062) (lf 16175177957) (lf 16175177957)) (lf 14630871130)) (node (node (lf 125905692565637) (lf 94565113954348) (lf 125905692565637) (lf 125905692565637)) (node (lf 16107962572) (lf 8265105231896812109908) (lf 16107962572) (lf 16107962572)) (node (lf 8121147447) (lf 1103512765085892696) (lf 8121147447) (lf 8121147447)) (lf 15301640216))))))
set_option maxRecDepth 524288 in
private def p33243 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34a40bb8161045204a4647422981aa013c7bd850f1f5602941378d8b04320b1408486790cf61904322868d0d0a06e40a3814509aa08a44904fc7813a3f0413f8fc69f7302747e0827f1f723f1e3b5833e9f73331404e8fc11f6a35440138fa71a5205847e18da30c5209840f08d8b04de014401580b90a1e018c31381a503420f3c7038d0d1bee3dec06a84a51f713f1639e86849f87331404e8fc11f6a354405c850f04fe018c11f8627049e08f46b98027005600ec7d38d2902c201dc33186410d063f0c19f81a503420f3c7038d0d1bee035425281469f8702743b58fc18c523efe12f826300de0a147dd4fbd813a18a405380a901560cfc15280c704be098c7ddc1e304793ee60a38fb7814a1b3e342864d8e7a19ba005c1470d0a1a24322864d0cde1b3c052800b077d3ed60cb827f06a20cfa04ec09d1b993eae06a804f1f553ece06081b7014a3e0c3464fb18c4e3e6603681569eff3dfc0b0806b198902767cc8f9d013a36dc1a6833f1f5f02a41564f9d832e0d3c19f409d8e42368c04e82411ae60914662804300d6099c7cc86271aa2143c6478fa902ba02240548f7502ae0b1416982d11a5234346c580d503ba3e727d4c04d0182143c13380671f5206940d0819d1c0e34346948f7b02523eb606a80a51f5719b433786710c821914324868d0d0a19f40dc814709a6042a7d4c26706860cfc16982d1068a34346c5812903ba3e827d3c19d1ed13e6604e87211b4602ac05780b104ca0a2413f8d8b1b6e077412082451ae63314021808902ba3e6419d8345069e35446478fa59f4204bc0948ce91a1a3e8e06b81189f4303042878051036e1a3434886410c921a6432e820d00ae153401b8f271bd93e6605580af0e42368c04e827f1b6e09046b98245198a010c04482891b16077413280b1058a0b4c7cc8d0c9f3f014410586990c82196405f850f1f3a04a400180569f33010c10080271ed234a40c380d51f3205c46a88c8f1f3b0144094810904163e6e33f87170d3d3e6669480d5030e01446748c8f024a00cc05f8f978212015c7c8c6791f031cec32c4f6187a20efa499cd510edf0d3c6e6476b869a3732390c06f1f2118f61ef83cc84571944350409d8c4e24cc04e81a5033a381c69484a51ef1027649d89290ede3e446d1822904561c847b085210ed61db431389331282027418d8f8106760cfc162828904fe362c6db820b0d3a1924338863d014a02fc647463d9ef60eec31e85750e8b1d14386c73f0e193e066e68345127624a43b78f911b4608a43b5876d0c4e24cc04e834f069a35446db80c11f123dec1dd8f811c0e37dc27c83f907993e5616981189f271a8405286510ce93e2e3138f8a9f230a1411c42079e4a381a04ec50f1aa2027469481871a1a3e3c6e64203840600741034f8f85a63e361a7833a813b143c6a8817d0132024c313806d02ae05ac0ae816d19d2331401c80770cca1914358850f1aa205f404f8093013a0cfc1a28351052e36da287c17d0c4e05fc0c08d291a1a04e60368f8a824f0774105409d82fa027c04e8627015e0a2413f82851f1a362c6db8da31c0e077427e84f9088604e419d82c504161a7c326867f1f1e34a40ad80cf01be03646868ce9030204346a881270a1e38027c7c187067b0cf4686413982fa027c04c80930c4e0d147c782971a521abc0bf86411aa21a940e4822d028204e445c4f8f8c4e055c0ad81c901be35440c08d0c9f1b189c0c7818b1a1a34a47c5c0df02b53e2614b8f87814a3e163578f838e7619b27c0c62701820a5c35786b50c8219343368693014a3dec70384f909fe06ec0ae8f7f02ae34a27bfc15d02be05846748cc51efb01040444f7b8c4e0fc47bccf411bed3dde7b98d729eeb02a405583429ee7078410c47218c5217942ee85d50a8a150c025820103c2157479346538ca61c827b8c35b067d3dbe2fc86391e1f3c3c30b4f6d803e3dae01582009ed3189c7b3c06d02b53c4e2fc8f128d7b0b446e6433d85a6373219dc33d01620cea32ac28d0b6507b632a86bc83d707ac0f685f09ecb3d6432bc6570e813d8e2fc863a8d731cfc35c46578cae1cb430d4f6194320c244fd46218be618827afc5f90c353d760f3802c9eb71b842134f598c0a18ea35dc7430d753d5e2818f558dbe1cfc37d4f538816109a394c10705911ba639485d08dc31ccc37046dd8dba1d0c3744f518dba1b963a186e49e9f0d647a6c2ab054602ca7a5c60708e6112e083844a846f0a0c11b46fd8a061cc439986fc881311a420484249e93006c01483909e8f118422d80e89e8b036c07c4f4386d20f227a0c07106d20f3a79fc0d701f13cf614c8f3b8d321cec3574f39873e183c1ce4f378e2e19fa0f3c1e503ce17c279ac071079d141e26a850683ab128c7928f2a839f075405481ce9e67162431946258be61892798c51108090f2603883c89e5f145c3194f2d8a1618ca795cc81094a3222794c4630c1e3c9a791c07106c63c8a793c361073d3c960cc851109f13c8e1ed83c89e43179c2ec8f1f899a18ca78ec28704713c6e1dc85789e33186429b8f178e5e1c1639f87049e2b13143194f098ab23c22789c6191e2318e4787c72d1e1b1d0c3a04f0b8826105401645938b22164c0524f0983d20a0c1104b9789a610342534b89971211c423a8b8a97132e242438b9697332e645d0846f171d) (ReplayFast.packedGroup 6 0x2fc6385013847e01a4028866f0ce2191432486850d9a1a74108820d058a004400a8f750686051c1df80af02ba0f4403a808f19514046033805103ba3ffc117900f8d36403639e86a69fd73fac34e500b83920d6a804c0511ffd3cf66c08c811ffe02fc79e500782fe05840528079200b19b439d866294b302ec12682989237163c48d4a5794b2163c52b50038ce20292800c1d704793ffe0ee820c8c7b01ac313863c9ffb17a42ee82e706b60cea7f9c6271fe53fee7b482851ff3009c11e4ff7850a08f27facfa51a693fce23084fc9fe3189c1f98f8b9e8236aa45cc06d1f151e3e033824501760022005c00b1f821c8404e88b90f1e36427eac67d0211369606780d51f4e34523c7c09d001622e414480671b4a1e3c1ad833b067e0b1416f817d034a06747ea4fef9e82348a3c7cda5013a002c45c8fc10512065c3c78cae9fcb278411389809f9f015c00181088d6f1adc052478f848a1e3c7e5c0cb01651e3e038878f0ae637027e4c6651f871cf43584da5813a002c45c8da4932b01c405948b99f821c84144862b0c4e0b447ce833b068608641a280ad02fa06940ce802b03ae07840bb83cf132a3f0c69a8d171956356c6c68db31b560584252824911713f0e0278fc91f863f2c120824519453f0e0278fc29f9318ac0bb86271952356468a8d331b3236741268161094a22e24cac1a1015a1c847e48cf480170a2400581e11f9e0a2404e8fe502fa06940d0819d032e0d6c19d82c513293fa67f680a49fcf3f9c0524fc78e5619f25d2cbab174e16745d2499580d63f1c7f48da49327264c4cb858f13293fb633e8feb8e5619c27f4cfdd1fab33ec63c804f04da02fc69c8d1b1faa04a406a8fe78ce63cdc0844fe585123dc47f1c06b01651ade33a829b0ca3194435b4fe19fc2349c0c78cea9fc3061c0c58d08801309b431382971f121abc004804f0c8233d43528f41045e3f7e2b98d009fbb01940338d149fb7010c100400b851201ac005834305a23dc40594fd98b3a27f27e9cd15030e33d27e6c06b02e23df2668c73b0cf1002e0058629051201ac7e3825d013a02a40be81a5034206740cb8fcd00ce09cc7e98d5b19e234446968d6d01820fd46688fad025231b2668c06b02ba057c044804119a13f4e04e828900d63f1c0058fcd04e6019c0cb81a1034a05f47e98d3519ee36cc1fa8fd718e93eb60278fac9faf013c01a80bd02523e0e02b80a51f0619627e9c09d051201ac7e3800b1f9a076c0cb819d034206940be862904ba09047e78fd29fab33ec6e4804f07ea02927e9c06b0c4e33ec0278fcb0c7a37027e8c2891f9f0b4410c4fcd851208641688d908d131c5c3444fcb84e6019c31383f30ae6293c11786a70c8a19bc05280c11a1e12946a54fc9804e3e9c0158627034a06841e78cf719e233ac6808d09048215cc2528a4e80170274005821512753dc605480c31ee124ee015839e8f17089c4c2859d12f9002e0138fa700560074314828900d63f1c12e862706763dd41a18345011a02240be81a50342065c1e8815d079e002c67b8cf519da34246788ceb1a0209b403380c107ea1294120878b1f11002e314825d009e002c49d8fc384e6019c6d58d671a8637c412080c107ea3e2249dc573045324ec09dc30b12fd002e6998d8d1a2a36746cc80c104da019406a83f5094a002a04ec629013a08a4035813b0a1e0a247e1825d1f8f07a411e4fc38a1e3e7c6e64fbd83b6019c1f383df1bda37dc01f835f002d3ea61a281b69f3f0d343b5c2d10675143e09d8d731b160764028809d047e18a43b58093013e05f42878d511f6a36dc12e828506860cfc3b7c2c5068a3f0a3b5cd8b045201ac7de876f1b6e09fc7cf80b3013a08a41288da304de019c02881a51c0e3dec05286710c921a7409382c50ed53e7e3b78db71f6a354405e8c8e8ed71dac19d476f827635cc6c581d9045201ac04e823f0c520a4412e8285047a009c7d38d2900ca1dbc35e80c11aa23e746e6476f850a08a40358fbd1ef602cc0d28e068d7b09a402880a51f1219c41a2864906761a74162820a827708a404e823f04a609546d18db700ce099c09d817d034a06840cb8e071a1a35447bd804f0182029433886490d3a1af46c58f89024e0cf61a282c5067504ee114809d04aa36dc1298da304ce019c11f876f02ba3ec4694813b05120d0c19f82d105be0d141ad8d0d009e061c64780bf040d04ee3b7815d1f7a373409d8d51069e072a09dc229013a09546db8c8f017e094c6d18d8b03ba01443b7815d1f6234a40218fbd00d6022c1338067047e0cf419d8345052e1abc32083e707be18fc3528ded1bee08b401b835f0276005a7c0cf810d31081e3138f891ef6081a35ec28903c21af410c4933830e04223b7c76f058a08a404e82551b6e323c05f804d1f3e35441298da304ce3ef4499833f03960a240b88d8b19d2049c01986990c82196402b8dcd024a0b4c68649339f3e24ca7d2c16d1f611dbe7cf8d510ede0cea7cfcc8f045202741298da31f520a246c581dd04aa36dc133833d06760d147d2433d8452027412a8db704a6368c0ee8267058a3e7c19e4fc3852e3cec1054fb98e761a627d4c1a90452027412a8db704a6368c19f835b1f52323a114c229015a3f1a114ccc5013a3f047da8d51017209fc031862b1f86368c7dc8fc7034a06840ce8e071a1a)) (q (ReplayFast.packedGroup 6 0x3f1c348415780da189c0ab862b1ed203640bd80731172414466490a3825e33b2427c845060e213a850c6ad213f1bdc335509d818a095415648eb861223aa84dc06b018a095480c50999f6a345a84bc1e9050608f284ac6ad002e1bdc32750939172067c2d78d090c6a3432848c27d0431423e38b86729a8f351c676813518c5351e096812b18d134166828d4702523212846c2812111422e68690898b8216ba843c27d1ee542161a6833aa10717e430c406180c235da375c73f0dd542067e386a88e631ccc398507f8cea029283ecd1d117233f283dcfb51f8141e645c8d1a8dbf1cfc36f507792fe41d61848956a0e70c244bf5071879e374a834c23d1b252ca61a28b2920d22e02837cb29167541b602881270416400468a506b869a346a594cb29063a0cac5d44b2996520c845895069864a2c02833c1c906b1419611986a90d4e1cac39e869d0d62049c7ff83250a9a418e14e85b50b5918ee30184d70c7541868158dd2a0bf374c1f98ddca0b701b482d505d833a0d0a82dc23b0472009c0588f68a0b30ea401b805aa0af064c7d248b9833622e2829c06d0c4e414a82ac06d0c4e00c40198cb319ba414e06c816f02b13f360618fcca0a304a40928ccd1f4a324a827c3e701191d063a187411ec5413668a85731a453cae7958c6489c705042718d26948f294426f8a46a097189c792504984ce09a46ba504587e240e2814c1a105a60d0a7cac0d91f4d3e3e494830912493df605480ad1ef9328e0d08f949013350c0c08d0090070c244ff474fa05233ac0bf8cec8d7b05f4699817f0302345445c8cf48c9b0a442d14649845e029432686a68c8b1cec35246419f1e328c65445a38c8a027403085a30c8219241f98ffa8c93027403085a30c8a1904060864918e2019c3c5464980de0a1411c823d047e009c0eb8fa70d7a01946324641818219040378285047208f47e0802700563e9c324903300ca1d3c0948cea8c93189c1f983f5079e37c406381a501651906324864107e640ac680812910121684401501d8c4e3d046cc464980ce1d3c0948cf48c830304028826d014a19b433886410c92196434e878b19ea04a402b8809100600142ce820c8f17014413680a50ce2192434e866d0c821abc0ee8fff024e1af42a682c50f160cec4f283450b2a0a72322c061013a189c3228ba5203a410e7a08d42a03b0144136806907e6029433686710c821924357869d203a34cc819c06f050a08e411e823f03ae1af280ec05104da15cc0938fff13ca0b142ca833b068a0a72322c5a304da189c0cb8f9d069e02ac05782850676072c162815d208619147e080871f4a0f348229033017e31c4632901d208f15cc4e25045990202fc81950438c4e0fcc1fa902b1e4a37c280ac03100f119163138f41069e0cec1628f9d050a014413686451902366405f8067014a3fac0934da58e561a72322c15d069e0cec1628f9d050a065c2d1805104da410c7d286450ae640cc31380bf18ca40744e2464599ea369480a8644a08701a40ae819700a209b481a80a50ce2192433e869d208a33d46d2864502d6410a822c05104da049a821ccf519aa31c4820c125021140d605f80bb18b940ce7ee8051014a19c4324869d024e33d46d286451b313e3e12682451ab1168e0d082d31f1e0cec1a18345015e0a145d288b91fba18ac2d18d151a66046406b8cd502ea31c40af812f0fbd409634889118e5619722d1c8b90b46343c45c8627023200a406b83cf19963194691812f0ae6200a2d1c8b90c56189c08c811f0052035c1e781750b46190432c868d206a24448198cde9223244481250358c4e350c819c57312fe271409f88ae9223189c0af812f02623204642857308a63cac48850258ed231a40af81b68b470144136866d0d3202947ff859f0b4627927fdc6271e8232023b4c0512049018604e826d001640cc030903503420b4c7c7833b06860d1405782851aea046445c8d131a5e05fc81d862b0c4e00a406b83cf19a605d46c0815f0ae61da448880a5094a19b46c2864109f21a3427f81ba80c3018403280671a2635d40ce8ffaa07b15cc6c05035801633cc04e903b04da40d46ba806f050a08f4811802703c634bc7d38d550302344c0328fd718dd40d60058cf3205a013c04e903b04da019c11190351a5e03040c080a50cda1904346903d058a0cec7ba83450f1e0024652823f048201ac6aa8043011231bc0ae903f825206da81ec04f00ce060481d80a50ce2192433e8109025231ba81dc62707e640e67a08d80a06b019c005902d013a09b43138197069e0cec1629033206a40ec81b83f5207140ee313818f20733c946c25037809e02947f68110a06b189c22184fd1b0a3d046c08573138a137c4f25033817e31ba816c0cf01aa40b2818c0cb205f14640e9502d9f4e344a815c6271e812e9606080bf18d12e8e5d18ba50b2a2ea2322c0690c4e3f4c68a80a50cde19c432286490d0a19f40a38111094a110c27e8d9ca02b1c8480a50298302061c68750278d4e3f0c14c4c23888a308a651c241194540960198056a04717a42ee81971f3a0b9c1a150218e7a19927c3cf870531407e1628126a03b0754634501b818e40660218088a02f01a480a805103423fcc6ce818b202e02947c48671068a192419d869d058a084280bc1a11fe63674252818b00d2014480980a5202b) (ReplayFast.packedGroup 6 0x89412480a50cda1cec3468fa9226f07848578200a26b02dc1919001033a05f402680770cce1994395873d0cfa19bc08780a5088609c41398ddd226715641d05131a1a20c8c8008193033e06740be80a9016202b402686271bb2352c6ce80bd0252019c1389131014a19b4338873b0e56198c346867d013604241a2834b019e000c0688db302b2338c156815d20a608fc03b8cbea263067c313912c8647400403c8193033e06740be8627058a0c8c6c28dd91a9643446ce806704e244546b68fd7225b44b4897cf411be144b605883f312ca381a853c5731be10c8e8008079032606740be80b1015a013431390a721ae35f46978129208a449c8958d7520b608f411f8027005605641e7815d1b0201a4191873d0cca01dc65290e11aee0d2c1358f88864719bc34780a5064606da895c079224e411480081931a5e04a40ce8d7d21ae05f4026806704e23e0a894c5c11aed449e0188033194a414c6695125809a00dc1d48058a08b189c82250a78162429c891c3f512ca3dea890c2791b45447e2b9910ca23b18a42ac85c4a2070d2c14e50a7858a02c488190a71ee6446e3138f411acd446686891151ab1429e88190d1058a40040c9819d02fa02c40568627043200ac1e78d431ba6366403390a6a2074344162900120ee064c0ce817d00d2440c2b98d931a6609e488a91179fae356288ac0b11ee5440e1629103222a15647bbc2c501623dda88ac0b1044216cc0f08d72a20701a48689001032606740be80b112ca37746a88da3214f09c47eb500180f241dc45c8cf321a233d48158d010ae63434664c0b112cb15642d9420982fa02a405886350b520cc42da8345056101e60c9819f033a22e40be80b1009a01e44b28ced19fa342405e827521fa082488180a50ce21cac34e87ad816202b4093820b200233d2104c8b9033a259467e8275032633b405e80790bd2177410482eb20ee01341ac8cf706961eb46644965832625948539107817a2e9469a50a780f2064c0cf88b902fa013488382751f2e428c0948ccd1a96414c64f806322261a8437b90a6a22702c40568127041644468008d329f2f01347e786f70d42082c00880051f2d259603c8193033e05f405880ad009a441c13a911112ca352c0948fcf0dee1a84093820b200236727e7c04d0cc21a047e75111a20e09d403c819302fa02c402680bd016e327c82990e1199a34cc09280d1024e3e6c0844965a20e09d403c817d016201344b287170ce61a7c1058211001e153405285b3221f0fd47bd4965a20e01e445c819d0bd2177410482eb12ca4424887896a9fd73fac108510f832602c431a910da11235424b2c079117206742f485dd04120bac3138964a20f01e445c819d0bd2177410482eb0326067c0be80ad009a189c82a8d3b1bb202f409480570cb2197432f873b0e561c5c33c8691221204240878b25019e135c883510b8c4e2c941908af8a2131a4c33f817d015a013431381290212043c06784d3220f05640ae81b8a20b029419890ff8ce6424e38b86c2813705f4056804d0c4e04a408481b7019e43fa03cc09b20ee064c0ce88b9009a33b467e80bd04ea01e41ac90f9069633243d9832b0f9d332645c819319da067467e834b033e342487e817d016202947c4866d047e1cec82d86af19ea0a7411385b521262d0203cc8b9033e342487e819d19fa09d40c98ced017a41dc0be80b1015a01343139103014a19b439d8663220a325c01891072146332406c815902ba01e403b83d1047e0f3482d8d0119ea15cc84551079172441464b8031033e342487e819d19fa09d40c98ced017a05f402680b122063e0a882c8b9033e342487e819d19fa09d40c98ced017a05f402680b122060294336873b0cb2414c6648033025e015a881c06700c633d4880d0e1192d43f631383f11e82340204dc193033a02c4056804d0c4e0b1c82a8d3b017a04a402b86590cb61cec39e866d0cca43f404d826904de369c6c9905b21c208f411f8cb3004e01dc87fc15d02b143f60ce81931a7602f40cf8dd902fa01343138f411ba601a41f880a4a1f70fc483050f99b4e0b1c67b4fa982fa02a4058862904c234b47d482aca1ef09bc0ee80670ce61a7c05282130a9a167c2d98f7b1c0d43d613f905ca1e73f1c34350f196522cea356c6f70d59356e6ad8d8d1f7701bc7dd50ef85a64212876d0ed1a5143360f190cca1db0c0c6d150df8312019486f50eb840a43a60f1825ea1cf09ec6ba50e581ae328a871c35905f1438603582510471437e19681450d8a1bdc34550dd8612237a802d0050149436e021825303c6080286cc66f01491b3e18180a50d9e051286bc0bd016e34bc82b8ca4a1ab034c0688d13117233ca869cd8d0606369a868c06f212d433e0ae8161213632ba866c06f049e08ea851c1252145432e81281b69fa307847e84d059a8e34125bcc30916f1432630a82f4a18f035c0d08118a187013405b90c2a18b02f405b8d351a5a426c64f50c380ee0164860c9110ccd42fe06a8108a17b0c0c11650bb955e0c245a94acf959e0c245b350b9833a09fc19f50b78816109285ac067045942ce13e80b2a1633da406c817aa15f01b431586270036011c021815902b6064c0bd50ad86122e02855c27b047942a6184830f1675429e33a80a507e240ac6a146bf8e7e1afa852c04d017a06040db810920a3))) (q (q (ReplayFast.packedGroup 6 0xd34107431f82fa400409480bd009a019406a90bf214a19e433f815d02c21cec38b820f0cb219cc34f8caf063e0d343344caf809a4152334ccaf2136357a112c09b025202f403c817d009a0894334900121ae34746d380d5217e429433c815d02c21cec80a8cb30cb2016484d80351ac1435e0be82250cd204a405e82751f2d19a611281a9020601e40d3809b025202f40be80b1009a344c6be80d5217e19a4852867d194a05740af872b19a61b047be90d71aea09c4194c303065908960d4810300f2069c04d82251a2635f40b18328a1af08fc02690e104a635dc6aa826b006a0a5c02b90a392221aca194c669194a01e4689809b025202f40be80b1015a01340db904f0d260ca418187171aea1ad411c90e1047e0a5c6bb466980f2344c032809b025202f40be80b1015a01340b081b7209e1a4c18187171aea19a411c823f006201da827c0d500ca428c0a24225835201e409480bd02fa013431582c71a3a41a403280d5044a05740ba817721ae06dc02083590d221cac323867d0216110c8279123802e447e1ae839ca09f02a40568035006e35846e88255209d0896163911e81370d1404d82c50676089416390d7223f41a480a80791a3a035403281a90206069c09480bd02fa02b402686272246016432c873b0c7e19e400b810b06ba110c1e784f71ba613fc88f5123815202b40178031006e32cc8848dd0a23f01e468e8065017a05f402680590cb2197439d872b0c7e1a4400b81b906be447c6e85069816202b40eb81dd20d140560d4810300f2069c31390151ba20e9c6eb845121ef143427b501580f2347406a8065025202f40be80a9009a43dc08586790e76198c346911f037213fc20083d107ce4054659511f815202b40af816119ba32cc020910987ce022a87bc443220d435e03c82c506760b1c68e80d50352040c0d38129017a05f4026862702ba43dc0dc86910e56197433e90d70216110c27b850d1bae0e9c6e8910786c20e7287bc62b035201e40bb82c506760b1c68e80d50206069c094817d009a189c27f84f70886042c33c873b0cb2435c87b84511bad43de27f80a9074e10041f38dd0a1af04a405e90d5809a017a851c6270d0e1a14395873d0cfa1a3c0858fa98372110c27f84f6844b0d1404d82c5067604a46be831d064a212a04dc345025202f4081807902fa013404d820f1a26019485f86790cfe1cec38b86590ce608940528fa91aaa415601a80569f5302f405480ad009a015c0178031194a426c0448d7704a64122191c0311f51089631385e90bba41146c281a505d635f48858b29077640e2107c129017a01e40be9001044a345c1078d11219a34541378f96841f04a405e807902fa02c402681d91f2e3f3c13b86f71a521a84107422582fa40041128129017a013485f86790e7619641918cab0062015a800c129017a09a47cb4323809a04a40be90bf0cfe1c5c34f86790e76196405e80b106463e5c02b8277000a00d4666820f841e3fa62a685b29f53058403b4ccd9b4643346b94323809a04a40be90bf0cfe1c5c355869f0ce6019405e80a90162077413780a50426153415685b3047e08bc11690f70b3e0c0c0d28ddc863f05f40588d5b03ba09bc05282131fe215342d98db68137026c31581a900f205dc112c04d025205f411290bf0cf21cec32c867f0e2e1a7c09480bd02fa02c40268f9700ae09a41378277000a00d46ad820f21c215342d98da2844b04a405e807902fa02c47cb826904de345c8708d14813718ac0d4807902ee057409480bd020605f40268d1300ca035485f867f0cfa1c5c39586730d0e05140a3809b0c7a360204dc06502fa17a42ee84a51b0a06941758d7d16520c7c1dd80a480f305f405880ad0c4e17a42ee88b9033a067c0c9807920020c8c04d82eb21ae35f46c28d2f224e44ac6ba905b047a08fc013802b02b20f3c0ae8d8100d208941a5910b1aee44248708717194a19a403b42258252449c86b81b7214a1a4c86a871719a619a482980771949026e05890d122620894891809a844b019c0318069195218f46cc409ba1a20c8c8008193033a05f402682251b2634cc05e8129199a0294338809b0e56000c7ea4ccda1a202c413c826b1b4642246c6409ba002064c8688d33025202f40ce8d9322620c8c0be80a9016202b402686270cda19c439d872b0cc61a3433e81090136033c1a2834b02b236340ae82ad227208fc03b4225a002064c0ce88b902fa02b402686271f52089485181291a76447c66682710062036405281590cda057439d866300ee08fc12491371a5908967d48323200206740be804d044a000c82a810904e23fa2112cfa9064640040ce817d016202b40268627044a056401380cf021219fc38b8673014a09c4139821b0ab237727d4c193017a2e9405b8fa91a6908960c98225220e0674112913d02ba44c4191900120ee064c0be804d014a19b4338867322721cec3958717226a1a3433e86c3048a089c0878d351b4e06e426b8332a27b09c41338da6844b0574898819d02fa02c402682251f5244e4052827104e644ee8448ddca2730c8c800819302fa0134313866d0ce219cc39d872b0e2e1a3433e8109021e034488f9109013606e426b830716d9447e64f905319993ea683b8193016202f464f863d223e350a112c15d21a241dc0c9817d009a01cc05b9135047e) (ReplayFast.packedGroup 6 0x15340eb81d90b6608f46ad8d591b4632a431a909b037e2c5a590c17d0c4e1a8434e86f70e561a0436081110662135c26f831f03862c823c7c2c7161e035403282750636040c03c817d009a35840d382070f1e076410586a10d3a1bdc39586750d021b04052811109ca0cc26b0c17d058e09d47cb8b0f01aa040c02686270332444c68286a10dee1a04088844321ed257e31383f32085081e18d8079034e37246d98353063e35ec578405380be026c345864f058e040c2f485dd06360bac5878275009a02fc6b080530d6a081c70346b5858e1ad4587420780ca09d41038d9d0606257a103c17d016202b4313823d047200ac11f83cf1f120fcc6f84053809a09d416380bf1ac22c3c032807902fa02c40568053041e081c31a83f5220935fe87f80a4840f081c876823f0471358605885b30b5e15342da8d5f9afe0842587c27500f205f405880ad0cba41b434c869d0e761cac35786c1066218d469485af0b6a235c68b80bf0539235e05890888f1f02c410783031ab61e3c1a9831f162e04fc26a88d703822c3a3c7cd91219a357a107c627041e2be2327c0790c9e347402f8d3b0136040c2f485dd05d602c481c8d890d163e846dd878f1ac140662b98d929ac3189c7a08dd3094a262a5d1c277009a02fc052866d0ce21cec39586af0d3a0a7410685b50b1a15345d1478f80f23474032906902fa02a405880ad009a06fc1a990f9017e09a484f8ddd07ea3e2411f82391b261e3c1208cb32032358284fc269016216cc2d7854d0b6a08346bfcf3b0539193e058810300be40e46c4868b013601e48118d0f0c9e35fc134826f04ee34d46998d510e420a9c2d74d7f80f2343c032817d016202b40268d39069a34d405f8d7f1aa216cc2d7854d0b6a0a74359872b0d3a08347ff9110a0ab08f46994d7f9a6a0fd4819878b1a651a2e02f810300f202c46bf90390d1634748118d0ea07306640d28d3a8d1702c4081805f1afe36241a2809b0bd2177432782eb1a763e84345826904ee44ec87c468ba0d203540269039041a1a8437b902b1ba612943455039816215342d98ddd0a9e376a345c06502fa1a2c816c313028d1c9e39f87270ba13e8683480d502fa01343138fa104161a8437b8681217e04440968dd71e82374c2528b2509ae14645904fa1816209a413b913b1b4d193e04d805f020602c4811833b058a014c1348277221a34d2029c04d01aa40ac6a184a507e201940be91130d421bdc33a864f0d021a2c05290bf0222051c5d280530886057486281d9224536266ec90231a9535fe04d81030bd2177418d82c705d625aa6bdc06504ea02c4056804d060604fc6ce823d047243840eb823f197e082c05b803100ee427c350496b92d62c36190895e8d6b0b1c13a810302fa01340cc8b0d1a0a1ad485f4b0d833203540be804d0c4e143427b844302221ad633f87170d3e444a32ecd270332343a31fc72b0d3a082a107c0d500ca05f458384e109be40dc41a805515e5026e02f810300f202c431385e90bba344c697902303320bac6be8d850136083c112c62722160c741928b6c8137017c69781991b0a41140588103204635f42f485dd05d601e4689806502fa02b402686270136362c2d785b5044a35d411e8239005608fc1e78d81094a0c7c1538d77017e09ac35b431f8c4e2c345cf832b1669089602f8d2f033236140588103204635f403c8d130c4e0c0c112820f16690896058810300be34bc8118d7d04e2026c6c585af0b6a06646c29045037e08946bb83531af5089603c8d1300ca05f405480ad009a02fc35b823f048a090465290191aa9026e02f8d2f033236140588103204635f403c8d130c4e18d404d8d7506062db4107c4a52071026e02f8d2f033236140588103204635f431a8279208a01e4689806502fa02b40268627047a08e4015823f079e36042528b9f1af60d4c6bb80bf1f11017e11281a50136083c6c2902d025202f40be804d1b120c7c02f8057224a0eac0178031006635fc6c18ca519a60f9c2cbc361086e0e4218fc6590cba1cec39586790d22042c18f81bc841f04a405e804d041e415431f86910d261cac38b865d0cfa1a7433986b500ae04a40be804d0006042c2218129016201342cb8d5b04de3ffc6d4c54d0741165e0188005000200bc05e817d0162013413490cf053a0294106815d0b6a165c2d78fa08c7f083c09480bd02fa01340db815d0c7e19e433f873b0e2e196435786730d3e015c0178001000a00c401b8da9219f05f405480b1015a09a414b829d014a083411f85b50b2e02242d78cc49b5302a40568cab221236a231fc17d017a04a40db815d037a415410781a500f202a4056804d219e03540b0863f02161acc18f872b197e35b432e80430116015c01b83e71bcd433e6888d27063e042c06780d11996011c07c5055841e04a405e807902fa02c4056804d195e196432e873b0e5619e434886b3037a06dc31f8d1704d20a5c11f82410472345231fc15d034a05f406a815f02c2042c18f8db3197e338c1348297047e3df218fc62709a6135c4e4420f841e0b140d28129017a01e40be804d210a346c6e4806501aa0c7c6af803503b232bc32c873b0c7e19e400b810b1f570d74334c44307390c7e03c8d1b00ca04a405e817d009a43348678d911f5609bc05283f120563702107c07902fa400418f8d171a36)) (q (ReplayFast.packedGroup 6 0x81c2e2420fa27a09ac6c942079992014a02fc6950149014e03c817d0162013402f82070342065410785af0b6a193c0298d131a5e35f46c2904500ca02f4052866d0e761abc3e791031aed1f3e0589089041d014e058820f040e065402f80ad009a014c3e78d4b017a235c6d9834b213e075c0ee823d1b391f3e32780b1041e16cc2a68207032a01e40be80ad009a189c3e78d0f017a35646bd823d0056075c1e7868b00d2348a6bdcfdd1a2a07743454d598c4e0fc47f747cf8c9e02c410785b30a9a16bc103819502fa013431380650f9e35646b0868b07e2410a6b0c0bf0b8234d26acc0b1015a075c0ee90548f9f0194029864f0162083c2d9854d0b5e05f4056804d0c4e02f47a087cf03ae004400281dd047a40741f884a5014a19b433786710ce61cec39e872b0e2e1964342869d0dea015c0a5814704220cac0d684e88f9f16d4345820d07e21a6439d85c10d5e440c6d546959f0a0a72029c64f0162083c2d9854d040e06540d0805f00a605f4026907d1a7641a46ec8065017a43ec345464f8162083c2d782070342193c13a82690b82369a327c0b1041e16bc10381a11afa09ac894420f840e06841078323864609dc13c8d7c8647362c13a8ddc841f193c10381950342017c03c817d016202b4026820f1b1634a46a88ddd1c0e3dec03280a50cda1cec32c86950646368c11e823903ae078c11f8d73006a1a2c02d81fb0ac6382a191c0791a5201940be804d1ef60294337873d0d4e1a1405480ad0c4e0c0c0ee822d047e3dfc0a28149000612946fb83cd07a2401c31e8cc4841f193c10381a100be01e4313820f1b0a376469383231b3a0c0c3e78ba387e644ba3e7c3231b3a077403c8d2700ca05f40268627014a19bc39e86a704661e3e2b9912e864701e4693806502fa02c4056804d0c4e08f401581d7079e37c41f98b0e841f193c10381950342189c1918359041e1f3c3c78ba31a5e35f46c08d770c6a35626adc34b173d2e8e5d181a1032a0d6405880ad0c4e075c0ec9069047a356c31a8d331b3235661a584a5173d2e8e1fa817d009a019405286730e2e1bd4338872b0d3a19b439d86af034206541ac868b04160b146b086351ab22e8c6a184a5044935862a683f502fa02c40568dd31b26369c252823d047200ac11f83a30532110c2ca84ec9ab318d45d1834b162e08925d1c06507ea189c5cf8ba3162f12946d547cf840e06840ca835907ea01e40be80b1015a344c68e8d0f1a2e345431a834b047a1f3c0eb8ba2841f081c0d0819506460d641fa807902fa019c1078d131a3a343c68b81dd06962e8a191c3f50c9e01e4313832320ee344c58b8f4120992c5e03c817d016202b4026823d21c200ac0eb8c9b00c62c3e335868a86470fd43278207032a06840be80b1015a013403280a50ce219cc39587170d3a1bd4107878f064634bc69d8d431a6618d4252823d09da009c8898443058a0472191c3f50c9e05f40268065014a083c3c786730e2e1bd4336873b0cc6081c0d080b1015a2c5c31a8b0f094a366411c90e1047e0c8c65c4b1780ca02c40568d930472438411f832319652c3e0be85e50bba13b43d6c4430aba0e823c7c0b1015a189c1d883cf005608f480e420f87ea193c0be804d00ca029433987170d86081c0ca81a10c4e3d040be86270b261e3c1078dd28f1f18d41818349065d164e31385931a751ad62b98b6a8c9f081c0ca81a100be01e40588627017a02fc05b8d0f1a76352c6a88d35193e438431e8d330b27350c1818573094a2daa103c05f00a601e40be80b1015a01346758cf31a12019410390fd0b2633d411e802b0c9e343413b866b0d1602fc05b910119ed19ae2a6839e8c9f014c03c8ceb00be34240588cf321fa081c032817d009a16cc2d7854d0cd61a2c134864e8d173e4c106459380a6017c68490fd19e6081c03c8ceb00ca05f4058804d04de164c68685b30b5e153410686a10dee19d4052866b817e193e2e08cf68b27014c02f8d0900f233ac313902b1a02083e252809b8ae60bfc5b5405f80a6068c67981a519fa066467685e90bba0bac02f8b29044a081c03c8ceb00ca09d405e817d009a026c35086f70cea02941dd902b1a01026e13a820b063a0c944c2405f80a6068c679820700f233ac03281a519fa09d40cc8ced017a17a42ee82eb02fa02c4026862700be08342a6820f0b6633dc6868f411a020fcc052866d0cde1cec39e86630d4e026c67a83030ae608ca107c20700f233ac0328ced017a33f40be804d05220d64837909f1a1a167c5d14207816202b40eb81dd047a33d202fc04d00a6068c0d28cfd00f233ac679819919da02f402f806504ea17a42ee82eb02fa02c435086990dee1cec33a86af040e43e41ac829d20de16d42c985af1a19081e0d18053033233b405e807919d6019467981a519fa09d40be804d0d421bdc33a80a50d3a1cac36086a90cd602c404d8cf503ba0c0c19782330b42422a04dc079034633ac032819919da02f405880ad0472438411f8323192d017e032827502fa02c405686270f5a1a8434c869d0dee1cec39586750d5e1b04052832d060633d411e8239005608fc1e782971a0233dc1f9908a80a717a42ee810300be026c345864f06360b1c1758b0f00a61e3c05b86b5058e0c6c0818079034e081c06a82c704ea02c4056804d041e0c0c59082110416) (q (ReplayFast.packedGroup 6 0x1294680433d9c0e12947bc416380a605f40588627067a06940d181631ada359c6bd8f4112ca417c1818f7b132619727bdcd0d07e634024c9c04d132535ee8688965040d35b66b6827104e625946ee4d6da1a2364c4b28ba89acf058c19e81a300f2014c8688fdd02fa02c40268627014a19bc39e86850d4e3d044b28bab1ace051400880d504663f7c6864d67867a058c5d586710e5619f4336873b0d1a0694268817d0c4e050c1818d7b1a752eae338872b0cfa19b439d868d034a014c8688d93175634ca0b1c33d0346058c46b8d670cbb19746a84d6780a6434410380a3027a04fc0ae800900f23f740be80a9009a057c0b08d6d07e640ac6808cdf1972426c7be8d67047e00d40ed822d0d521cac323867d002e3eac7c24d6d82c2028c09e813f1ef23dfc66283bb076608fc12a8b59046235cc7de86a90e56191a103d01d07e6368a0b1c33d034a014c868820702c62ea47d44163867a06940d18207027e057403c805321a23f740be80a9015a013431380a50cde1cf434286a70d9a1e3c7a081631aa240e46a182ff0ae60f0411883d100ea08fc0478c9e8f1f01e402990d11fba05f402680a50ce21cac33e866d0e761a340048d93203a34cc67a8da31ada426c88b433d801201e402990d11fba05f4026902d20c21e3c0d38207013a09cc052866d0ce21cec395868d0cfa3dec7d68d09067a352a7d6cf7b00a6434481680790f1e069c103809d04e600248308fdd02fa189c2528f411a8634040948fac9ef701e402990d11fba0024830817d009a40b43c781a7040e027413980a50cde1cf4353862702ba04fc82a813f02ba01e402990d11fba0024830817d009a40b43c781a7040e027413980a50cde1cf43538627094a3d046a1815f02c2337c65c909b1efa08fc7e6478f80a6002483090d1205a01e47ee817d009a189c0d09043060609c4052904f0cde1cf434286a711ae0514008822d046608fc7bd878f1c0d3dee03c805321a23f740be804d014a19cc38b86c3001202a405884a51ef218d47bd832ea0c302c43139089221e44b2827c15d00a6434481681a1208609c418180791fba05f40268627014a19bc339873d0e2e1a9c36188d7209e381c82acd4b1e82057c0b08df119c632fc2b98f7d047e08c2827d04304e20c0c31384a51ef218d4197904f1e82164a827c1ab10953de63138f78a087189c6ec8f41094a374a816d01d094a36727f2c5731ba53f5606a8cf49f53364c1398ddc9af735ec0948fa91f090cf609481b7067a42fa7e6c07900a643447ee822d0462076c6b9857322353e8621b84a09f0b0134094810a9ef70d141564e0b80a6434403c8dcda0ee413469443c58ae60f125d5c07900a6434468a817d009a2eaa6b6c05321a234cc03c8d1502fa01343158ca902ee058448a8d9d1757068c67a8129217e413c18e81b6922b189c31a84a512292ea61389120973b0b1410c49938252413a46bc8d7001116667cf8dc88013014c05880090b32369c4b2800a8b33014c00480b10b323fc44b28db68b33014c86880091b1a09c403c8d1706063f740be80b1009a189c052866f0e7a1a143538f411b5625946db83bd8ae608cc11880110632051217fc2710606004c00a814b077a08ca004c053016225942cc807900a643447ee817d009a002c1078009207234ec68e8ddd1b2637640ca865d19fa029406a866f20c21cf4252868505fe052a004c99300a64344005820f0b3201e46e6865d0012343c699835906062d0459d8573175119761f98b9c801306642cc80530016434410789931b9a01e47ee817d009a029433686730e761c5c35786c3001218d432e8d9d06060cb41629115175635b2004c07900a643447ee800b041e05f402680a50ce61c5c361819513260cbc0048cf5060633aa004c07900a643447ee800b041e05f402680a50ce61c5c361899306620b14197866d0e761abc32c81950b32373431480092232445401a825d052e015c32081251f9a3352004c07900a643447ee817d20ee089c0044dcd80f2014c8688fdd02fa01346a88da321da06647038f7b014a19b4339873b0e2e1abc361832d1eee2eae12082969327013403c80530b32002c868820f068e264a5d4c6270c6a2e9c0cc9042974f189c8974b9d8c4e257c1fa8199225d264e8688fdd02fa40e469d8d1d1bb2065487d8cfd014a0354337873d0d0a4184252902c8c9f15cc838459980a602c432785af00162e742cc834b1bba16dc6ed45998c9e014c05885af001606a41ac8b9d1326434410780790c522e9c2cc8d291b461a5412e81e100a6434403c90ed1a5205f4058804d0432373416282d7065a3434360812901aa1cac7ea459980f2014c8688fdd02fa01342cc4ba780f2014c8688fdd02fa01346ee85999f1216442cc8ba8932702c42d78293174e264c6ee4ba7852625b414980b10b5e01e402990d1132643b25cec1a900a602c432785af00160d6486880790c4e382c7c28bab173a2cf45d382271b4634546c98635028604fc1958d9d034633d47c9c12921493e16868834b1fca364a705c05321a202c432785af0016083c0d4835900f205f40268e0b1fba1adc5d58b3d174e16848768ddc9c170d2c6ee8e0b07e64182705c07900a643447ee817d009a3e1a6c4c129217d35ee6ec81a319f9332633680a48f9f18f46e9469586960c0c507464f8c52) (ReplayFast.packedGroup 6 0xdc1d4805b0cb21cec35282430459164e0ee85ad0a9a0834345869d09c21cac5c186a90d8208b4149832e80a7014c052433d894a0024026833d0b5e16cc2da85c10a9a01e40a18dd31b3236ac19f80bf04ce0d1414e86b30e561a747ff89651b010f367da8daa867b12940a080090b5e170403c83cd028600242d785c100f2058c0598dab0c520cf21e6c4a520390cf60358cb904be09143c441639b56366418d86290196031c6a183591972097c12286948287189c1e640798c5201bc11c823d0166078c03c4141827e050c2c98141067a0a340b18dd8867b342400481631bb20d0c19f82c5068a3e4c6a58f9d1b91050609f814100ca013419e88d704ca0a0414682870f9e364c87d8da7016e00c4122900500ed235e00486270b5e235c1e6c071076a0f3246bc33d094a164c0a1813f001219746e98343067e0b141a28f931a86259481146f384823e3a2c9c59302c6376414690291b91058e00486290606058c6ce45938012013431384a5067a410c1468343067e0b1416f83450b5e16cc7a085b50b8215346c08dab017e09a46af43b587f602ca19ec0090c520c0c816816380de0a1c11c823d03c616bc05985c100f3031c13140538ce2244402d4009816201e400480bf016e014c68b8c9b0c7a4224705405380a602c43138163032e0664815833d12ca0ed42c98dd91be2381c18186b48b270ed419e902b02c6065c313859316d62db437986351fc91bce19e86270b262db4058805312ca058c0ca8d0d0de62d9422284d71c0214645b446f382fa01e402990d11fba0cf40b18195032e0ed4058800912ca1e3c343872b0cfa343406a804d0c4e110c08580551691164e1da80b100a6259419e902b02c606640cb81950c4e17742f3830319fa37746e985730b26118c6118dd68b27058c0cb80b100a600244b283b50606377405b902b1ba615cc659833d0152189c28c8bd108020f9c6e883a91bb50ed6058805312ca0cf40b18199032e43443138d931b3a368c31a83b517a60e741b08d97075236821dac0b100a600244b290d11b46058c0cb8d930332367431a819519ea035419e809702fa0134313844309da1bcc5e9872b00aa19f4085433d801202dc81581630332065c0ca80bf00a6434405885dd0bce410c816859306060ed419e88d71be218d44c984631bde11145b3499382c606640588053001202fc05b83b5067a065c821902b11ae37c431a8cb921a240b418180a90a322d4c20083e71bc20ea46fa48d782c606640588053001202fc05b83b5067a4344816819720860c0c0ca8593094a15cc46b8dfb025a211246bc009033202dc65f80a90a322d3420083e71bce0ea470243b5876a16ba3e7cdd9196612943e745938cba18f464b43b58b8232ac6d9863d162d058e00480bf017a014c69a81631f3e34e20b1c009017a02dc64f863d1a86014c8688d3302c635442b986271a760ed4181835f16d634fc1db83e716b10ed600480bd016e327c31e8d4300a6434469981631aa215cc05f8d35012a01e47ee8d3b0b260c0c6a581a319da03541da8d2d03c209547ed43b5809a00d40ed90950465058e00480bd016235842d7400980a602c431380091e8225947054009801201e402990d11fba05f4058804d02c60ed40ca8197033235b483080a50cde1cf434286a70d9a259446b814716ae3f5246bc6271e82264c3c788d71f551e3e686878f1bb9264e67a88d781aa0c340a5478f81aa0c0c0a543b582c601e402990d11fba05f4058804d0c4e33ec0d281a31ada235c1da8f410f1e2d5c342873d0cde02947bd905f06062db45b589930b4235425abc147029203541818cfc8f1f02c402981a51ada01e48688fdd02fa01341038bab01490ed646b8cfb034606940b1807900a643447ee817d009a189c0ae878f1efe3d047bd905f01aa0c0c5b68b6b029616843438d511ef21cac0b08129076a191c33e8cc5217e2d5c7de8f769eff05743c788d70162014c67d81a51ada068c0b1807921a23f740be80a9009a189c052866d0cde1cec39e86590d0a1a9c3668f7f1e823eac06a814b060634ec6e9901502520f1400380589f5733f46808f7d85fe0f123c7c8d70162014c67d81a51ada068c86882070f1d33ee02990d119f6235c0588d6d013a09cc0048f9f1b2133ee46b8053001241840b1807921a23f740be804d014a3df47cf81a1013a01e402990d11fba05f402680a50cde1cf436681630c4e3eac7a08cfb002603541e28d0099f73eac69c86271e8201e402990d11fba05f402680a50ce21cac33e866f0e7a1b340b18cfb1f0a110c88f83c51b813eae02990d11b213df633987170dea19bc39e86cd0d4e1a147ee817d0152189c7be8149028e004c7d583031bba3d041e28dd29f5719cc38b86f50cde1cf43668d93203a36746d183bf0c6a0f4427484ff08013df60be80a9015a189c0ae8f7d1efe3eac69d8f4102be05846e98cdd196615cc02083c307a2022a7d5c62706062db45b58f411f5318d48534f7f9aa237747bf8303047e052c008822c9efb189c6c98d331b3a368c31a84e9035a222a33bc6770149058e004807900a643447ee817d016201343138163032a065c0cc90431ada40b48308303014a19bc339873d0e2e1a1435386c311ae3d0419e865d1efa03540a24f7d8606359c6f8863506260cba6b3c3030ae60c64118465d9a12))))) (q (q (q (ReplayFast.packedGroup 6 0x19e433f8f2507ee0fe439d87171aa234145bf80b30d1a1aac13e81bd04620a4c6db4b818516308a594c7c500120c6c2f485dd16521eac5c08d8b1fe60b1c1758b0096530c6c00486270bd217747f982eb16522cec65fcf2506b132ae1a58b3a98470fdc2d747ab85021f321decb6704e2062409e80650012013431380a50cde19c439e872b0d0a1a9c33e87ab077a3fcc68084fd01aa110c228810b025a37ba3d5cb6704e201940c4804d014a19c4395867d027a002431384fd0886326c6118bd10f5605047f98d0098470a2c2d785b31846447264dc627001213f4221804d1702114406a810b025a3802611c27d12c91eae313813d001213e427e844316ce09c40328189009a0294338872b0d3a19f4337873d0d4e0c0c18d8bd103ba08cc1dc814117021eac5d585ad1e4a0fdc1ac8b5d16620c940934bab809a153434547ab85021eaa5c0cff31a1905060c4806502811eae18d80090bd217748448ff30f9a0bac68682c70f552da618c822c877b0c0c138818900ca0ef25b3c6271e82062409e80090c4e16645b38b8107e6081c7f9806f212e3dec792903b058e350c8008b691b552e065b38279031204f40328009009a189c05286710e5619f45c090d11fe633d427e80d508861144085812d1b352e065b3813d16ca2e0409e818904f2019402680a50ce21cac33e8bab17a3002402686271fe633cc27e80d508861144085812d1b052eae0378279009a0294338872b0cfa19b439d86af0636002431384fd08863fcc2288b83175608ec11f8347052d2eae338872b0d3a013401581d70cd608325c1c04d21f236bc67b812d021d2e06037800916d309ec3e64b6584f201940c480090c4e35d47f98b6519e92d9e09e85990636002431385e90bba368c6fb806f212e362c5b383bb1fe60bac6868f25165203541638d51160204fc7c94b679b4601bc84b8d8b06360c8c0c480650012189c7f98d0d16cb13f406a82c716af110c81b4b178ce21cac34e8da300de425c6c5831b064600240268ccd04f6076411e820b004e0b1416381191a1916662cc8b0f851625922ccc627001213f40c4908d076e3fcc22881631aea366c67a8593825a138e1638f96876f09ac13a8d7682c70a1c03c414181aa0b1c81b413d8c4e3d040a081631c0e01940048df1027a02d405e80bf016e352c6d98cbf1f6a01ac6ec832f1b3a15cc18190b3017e36cc05b8cbf065e367404a8e071b0a077411986a90e561a741db854f1c090ede04a804d1ffd0cbe13d90e0827b05040b18e071be20fcc09e8dd9065e36742b983b71b0a166400543b78282058c703832f1b3a019409b83b71b6627943c584e312fd0ede004827f0b260cfa197c065001201340379097050a1c846c2823d06860cfc11f827703ae0b141a2820b0d421a6437b873b0cea1abc052829702fe36cc7da8d4a827b05040b18e0707e60194026818904f20294337873d0d0a1a9c09e90d11b3a15cc1818d67046600440a2413d8282058c70383f300ca06240268279014a19bc39e86a71b0a04f46ce857306060774119413d82c636140a08e0707e601940c4804d04f2029433987170d8604f46d983b70b6a2c3c055840307a20bf419783f3014a19bc39e86cd0b1e16541e080150d152c3e0048078876f09e4052866d0e761abc1a3829c827b01bc337873d0c8619b439d866302c60194026827b21c208e411e8cbf047e075c018833d00ee0edc09e8016932709f446bc0710f9b033405941638c4e3d040b143cf80e20f3a31fc09d1bb90f3e11e802b079d0cf6018807a82c712940a0910f031601946fb8163067a366431f8dd3051209fc1e68b0e8c7f129419e8d9902c609940a08df7221e062c032804d060618d431f827d1b5602fc05286730e2e1b0c197c347065d18fe0a084a51bee18d419e8d990606058c132818b001236040ee863f058a0b1c32e811f1096046422b80d71bde04cc66f463f809a0ccc31f86c0867b058c13280ab015e05042528df7221e062c0328009009a0a1484b827b1ba636046d58635017e029433786730e7a1c5c34286c3067a0ccc19782c5058e0d141a5865d1a86072c08c815d019e051219ec163094a0a1417e8dd282c705042528df7221e062c0328009009a235c6cc827302c6374c1a182c5079a029433786710ce61cf439587170d4e19f434e86c313260cf21e6c0bd017e0f346a141639b320c0c31a87cd016603340b149939326002a46bc141094a37dc887818b00ca235c05f80b71b56438465c4b0f9b021e2c6d5499385be3ed432e8d891a850cf613980091b02264c6e98343058a0cf24c9cd8103ba09cc0c58065060618d41168311065d235e026806f212e08f46c0802b03ae09dc587433d809a049a0a0c6271e8205020a1c1430b5d050619e814100ca01346f888d704ca0a04145828d050e36cc6c28dd91b3a02fc0ee818913260eec8328b8093270134052868b0cda153439d8f270cb2379c82c8e0491af0cf46f8814100ca00242d785c11b6601e46ce88d702fe352c065877b0165235e13380bf0b66153402689651b0a07747ff868b0d3a0eec39586a904651f3e2d685b504863e1a352c29d1e76049a2c9c34d1b910cf619e828d20860cf4252818b028201943138f410b251a5605f80b71955164e143828b050209940268d991b56360405f81dd0b2616ac6fa8f271bc2) (ReplayFast.packedGroup 6 0x16d414e91031b420d1469983ab019640bc6cd4ca580ca0134052866f0e7a1b3403085af0b5a02ac5d58403002a3d823ebc18902fe33345d14757994a406c6aa409b85fe018400486270eae1f5c6db8cfb1706026c6c64b83850a01e23ebc75706360bfc0328009009a162c1468079068616cc6c682c50a9a25946bb875104de36cc0c58b288eaf0bfc0308065009a369c0c487571b6e09e4052866f0ce219cc33a873d0e561c5c37b86850d4e1b3433e86f50e3233ec3eb90d11efa36323ebcda71b6e09e40c48061001235dc5c18db30fae08c431a8d8d088613a403c84ff015634fe20285b51b5216a23abcb0f05fe369c0c4806100ca002402683b71aee0294337873d0d0a1a9c0b18d8d21a61d5a69dc303058e2be267dc6271f1532e6221845702823432003c065009a0294337873d0d9a1a14030802f000e000c0028031077e051c65c8cc507a2057411f80909973019402680a50ce21cac34e80611f12082c16282249707002431384fd08c2110c2288b82993f00240b14b8180ca013405286710e561a74337873d0d0a19b439d86af0cb201846ba8d930b46016c2a68003000a16b40a5820b0b6a0c7414e47d79b4e351c6db450f86462e042874767a09209bc6bb42ff80c2002431382ff04fa1d9c6bd8965193e18fc06680b30fb216843eb4c9f80c2002467d476785fe09f400487670312327c7da904b17451d9e17f827d21a2018409b80090c56189c69d8fb5067e0d0c1a282c505be259404e8d3f019a235c059806b0fae05dc2b987671a86058465c4d3f801234cc67a80cd0252035405990a500d605846544d3b85fe09f4868806100ca002402689651ada0294338872b0cfa34fc69d8cfb1abd34fe31f80cd11ae34fc0594cfb8c4e33ea6afc6271b46364c31a80cd0fb202ca6a3c627060618d45b64d3f8f5a374a69dc27d21a2018400486270d6a13f464d8cfb86061ef43e64c9b88860134230845119ea366c06a812d02151ad63138d9d1c0e3d0418186b51be12e8e0c4818b1bb10bfe17f8b6980c2423404e827f00120cfc1a686271e8203346e080b300de1f5c2b98d9096533fac0524b2384de049a17fc2ff019a01840048627211a18fc7a08dd30f5a02cc13d809b1b251eb6313806f20321f5a17fc0610012189c2f485dd03120bfc3d684fd09f2423427f8f411fe611441758f7b044a2ca481d82c7164a16845914b298c4e326c7008f250cf2351c6a8873b1b051eb6313908d221e2e8c70342ff8312019402682ff211a0c8c05286710e5619f45e882ff03120194026800900c2423419180a50cda1cec346862709f213fc27e84430bd217740a08f250a1a3fcc1758ced1a0a08940de42ff80c20024313908d05fe36146c58635019a2db43ec80b30606439a17fc18900ca01348468323014a19cc38b86f500c2189c7a082ff0f5a0c0c5b58fa916d91eb600487ad162f36744c9c0cd0e991eb60c4908d00c217942ee87ad046124560b0891485ff0624032804d014a19bc39e86cd0d4e1a140308627162e3de4066830303ba0bfc1df87bd029208b41e8807502ba08fc0478cc48eaf07745b481488e9b01bc13d80b28b470134052866d0e76196402d80050d1513b615480b2846318d4276413d99660cbc6c94061801204f41188061016a02f405f80b7199a1f14594827f1fc5018609e800900c2168c3a68289067e0d0c168904b06b51d362d1806121a208c43138da71e822c3c107905f1a75168e0308627027a002427c81370c5609f482585a306860b7c28680cd1a0a42cc035875702ee04fc3a645a380c209f44b28009132608c482f8d5e80c3189c09e800909f213fc27e8443026e33ec2c58d3f1ace2e04792850d1e823fcc3a78ffd1a0a01842d1895f1fe23dec06a90011f0a0b1433c833b0e760d146c1c68d0379168e2c58065009a029433686710e761cac32c868d0cfa168c1428d830f16015c67a80030215360e3e28cf701aa3e122d1c009067e0d142d181bd0f89359e69f8627027a002427e85e90bba09fc19f8343069a11841734d3f99f6162c11886271a7e35867a0905e99f704f4118863f211a33ec3a8c63f051a16bc004833f0c4e13e4792850d07fa0d6c8148d050ea202ca67dc13d0462189c00484fd09f2423427f844300ca35f46d38cfb199a3d047f981631e4a41246a3817f1ba633f46c98d3b077603540ee8f850cf219fc39d87170d1a1aac0dc813f0465357e6b68d3a9a7f0c8c69dc13d0c4e002427e8443046201940268ff308a233f46eb80d5030e04b4696c0a51fda042a666c627199933ee2868dd6999b3c9469d4c9f826e05fc3a78d3b05be0d0a611c48f072127a63138f3493c3276c4f0859d13d12e0613682771aed08c609e80090c4e17a42ee831b046202d405e80bf016e1f141de8303165201ac859902b1e4a350c6978ff30f560bac6768d5116ff0b1c5b3c57316012ca63138f25193d1f163138f251a690ef63138f251a660cbc64f42939b460cbc66242318c4e3d045b38303031204f40328009009a189c27e84f9088613fc1188ff308a234046f780d5025a042c33c867d0e761cac3468687028a0a4c7928d43037a05841a58cb91b5601ac1d9c27d0f990a4e680827109c63602118c13d16ce0ef4313800909f213fc27e830304e2062403283f307660eec5ac87c516522e0464d8ff308a2)) (q (ReplayFast.packedGroup 6 0x3d04846832320ee002402686270bd217741e2806d1172056c03082eb0052033c06c827b027a13f422185990cea15cc6c08d0119be0774163812509ce043233ac8b91b3233d40c683cc8b3301346868da31b16063416381dd0526139e33f87170d3e19ac109413d84f6189c036800902b6036406788b9000e41dc026800b027a0f3480e8ba71b02340466f81dd0c6a0b1c0928b070212089c33f8a0d0e2e0a8434f8b2b0b1a084a1e6c62700da00240ad80d9019e22e483b804d00d20fcc2b98d7519aa33d409282c7021219fc38b8673014a02f405b8d331f4a32a209ec0070016189c036800902b6036406788b9009a368c703829300ce443c33f87170ce604f405243c58012264c1df413d817a02dc09e40618c56189c03043bf800e37321deccf51f2634ca17fc00720ee002469488d720990a4e0268d0d19d2050c6c54207831a343468081498ae633d20a1c2c7208104f66a88fa5198901e613a8d7480c301b47d8815b01b202cc06280c902f5004e00380090c4e34746c9806d1ff2056a005c18d0322342445c8d26800f00243138061000e02d405f800b00261a54035863d079a017c04e8b83208e363202fc28d0165004e5b4800b8026018400380b70016189c02f8cb30c7e18f48238dd280bf189c03084e70027018400380bf001602f4313805f0f8a369c6db80131b65017e00380b7027a001c05b80bd077a002c149800900c2189c58b80138c6a2722005d08d000e02fc004862700c2004c2738da6800f018400482ff000e028c03c805f013a002c04d8b830292081a02fc079000e0bfc03080090c4e162c146833f068616bc1a282c50b6a0efc0a1805f0636028c3a883c50b3241146c24599809a1a921e2cdab07e236ca1dfc28d0b160c6c0048163028636641f887511b3901e600382ff00c2189c03c83bf221e026c1e2830316d62db42d08e071e4a0d646a8850f86962cd21e2c007077e189c6b043bf961e01e400380a1014600240268627078a43ec6be8dd909fa3334792846108a2110c67e8d0501aa3e1433c867f0e761c5c32c869f00ae3ffc01b854d077d139e1818976878b01e418180610787189c4bb431f844a0c7a03cc00705fe018400486270bd2177403c910f013608b41f9820700de425c5d38f2506b2257c7a08ff305d6374c1a5831e845b189c31f8e071e4a0d646a8834b1315026e7f88db680f3001c17f800902c6364c80e83f10b323672009c1631b19001e17f80610136001c009809d0016143c03c8149809a189c4bb89c9138a167411385730b1e3d0479e407985fe001c009800b0a1e027404d806100ca04dc004804d0c4e2e0c6ba89c9138a16742c7901d202e3f4c05290131f0d004e00382ff00c20024313828d067e0d0c009805f85a20d6c3bf8fca8027001c14682ff0012026c009826700f216bc2da833f068a162c18d8065009a1d446c2818b00bd01e604d801304ce00240038015851a0d0c162833f068a013409386990e761abc14e85b50b5d004e003828d12ca026c00482ff000e0a345c185b30a9a050c6cc8343058a162c18d8065026e01346ba875120922ca480b8fe0800f026c17f806100ca002402686270fae001c868820f014a19bc39e86850d4e1b3403c84e7029218fc7a08dd30f5a15cc1e283c3002600541e88147045e057411f82451966031c0474149841e1f5c032862706061ef40a581490022034c06a815d045a08fc1228241205619d47d58d471fe61ad233acce9198a35cc0238c9e89cf01e43eb8065009a026c17f800721a2083c05286730e2e1bd4338872b0cfa018400486270c52368c6c984e709fa1ad431a85c51b4216dc61b44e79b4601842218c9b04621ad203ccb0f000f1f5c04d806100ca0134313875706460294336866f0ce21cec39e872b0d5e1a14366869d000e01e46be863f1e82374c7ff83c50a9a0d7c1dfcf271ba101e603083230c4e0c0c5b5902b00f240f46c540798fae019403083030296033c3138b6d001201340938fff058a32e408c878e800f1f5c032804d0eae0c8c05286730e2e1bd4337873d0d9a19b439d865901360bfc03080090c4e001c6be8d931e8201e46e980ab0cea3c9c6e8803706be016c1df83a707a20e846eb84010886114427f84e71bb119d603780a50cde1cf4366854d0d16075c00a823b077e08fc1e88f870b6a100a003c7d700ca01343ab8323014a19d437b87190ce61c5c37a86710e5619f417f80610012001c6c58d7517a2361403c82310c6a13a4055844309fe34fa003c7d700ca01343ab8323014a19b439d86af013601843138b6500de32942a68007139232e6313859d0b2a2dac190829c800f026c032804d014a19b439d86591ef2001c793805b1bda0e9c1d08cb91c012d963ab809b05fe01840048627051e368c5b286b50c6a1f6405980cb06b2356c6994ca580de0294336873b0d5e2ca434582c503ae089411d823f052d327e0638088970308ec11f8f868eaf1f5c17f8065009a2e0489e80a50cda1cec32c87571afa07745d58f271ba241646ed475780ca0134052866f0e7a1a9c342809b00c2189c1818b6d0f7a052c0a4801102ba08b411f824504821d5c02680a50ce21cac34e866d0e761abc0938bab064a418a5c0c2ff00122e040b18d9297031f5c04d82ff00ca0024026826b014a19b439d86af193e40746ba8b81194a) (ReplayFast.packedGroup 6 0x1c3138c6f18c631ec7958d3a802b004c8468dcd000e189c63d8c81191e0c0c2b98b6b1fe63caa009c00718e10026004827104de35f2004c0791b25001e003801300c2002400a806d05123ec419f834305a20ef2030c0150026001c0048060802b004c0ab80078c4e3d0400980090c4e001c036815b004e3fdc313800700da00240ad801b004e22e40a1801320ee005404e8593013e3e947e08f8f0402190204fc13d20ee1af42b98808802b004c00488b902860c6c2c5828d067e0d0c8118345058a1d44313806d0012056c0678fb102ba22e409e80151f26063c6a5401599da06146844007828604f4049809f0026001c004804d1a26345c00a806f0e420a1411e823f067e0d0c0eb876e802b001c09e8093013e004c00483bf002a345209ed02b002604f4004828906860b4419f829300da3ec417f83bd86b6071405942ff8012004c030c28900c10a4e009813d02af0024144834305a2001c68d413d802617a42ee813d02ae22e417f822da17243d41a682e682af02fc05e8013000e4264687413d8026002431385e90bba04f4132833f06860d14162815700da22e47d8815b20460b9c0ae8027019e0d3411e87670779055e009800904ca0cfc0038d1304d241ac68b413d80260024313822d00da056c0138ff7027a050c0099077009a055c04e859307e6167c2c885a1203a26141138f3c82af08b403680091f62004c7ca828d0ce904f6116801302ae0a1409e806700d2366209ed0770286004c1168157050a0a342c9809d009a0294336873b0cb204f42b9878b1b01055e313806d0012056c06780271f62057445c8013009a0cfc1a19023047a0d141628157077a019c052866d0ce21cec395868d0cfa06dc0848cec845b050c009831b000e345c6918d13045a0fc41f987511a4d08b60038d2300d2004c004804d014a40cc33883bf1a2a1cac146869d203e0d0a0a1c013000e00242f485dd04fe0cfc1a1834d20f20b9a009c0070012189c0a18d1d00da056c0149071028641dc0098d7d21a2364c2b98b0f0c7d081e02680a5009a19c4395867d173a0422009c007028641f4009818f030233346ec40138026050c6d3800720fa3474313806d0012056c06c8cdd024a0bfc3b486590e7619e4336826900d2033c02680a502160fc422184fd1bb1050e3138f4120ee0f140a190d1077e22e410383c5028643441df862700da00240ad80d9019e00a400982ff117241dc2c98ba9009a08b47bc8d0119be366409280670526029488785a11be23c941ac895f0696214a149c04d0ce21cac33e8292845b0f140a190d1077e189c036800902b60364067802900260bfc45c90770b262ea40268069029208b405283f107e60eec6748e07024a3c941ac8d5106962132116d07721a2052402686710e5619f4116857319aa0494149c669021508b6336873b0cb2013467480330cfd050e1e28013000e189c19184eb1172139c00983c5064613ac313806d0012056c06c82ff1172193c1e28323002613ac45c85e90bba0bac83b83cd0286026c1f883f3077608b20a1d05b00d2189c036800902b6036406782ff11720134052866d0ce21cec39586590cfa0a4c0a18599224e33cc669867f824a015a2ccc069009a0294338872b0d3a19b439d86af0cc608fc83b82991f121634112868b04220ee400281d9058e01ec6788253192d050e0268cf719ae050c6bb43cd8c4e01b4004815b01b2033c01488b9079a1662275c007001234a41df8d171a46344c03483f309d6002e0c6800b1fe633aa275c0bf00de001c83b804d014a19b433886730e761cac38b86590d5e1a7437a84eb19d60b1c594820b0b1a075c5c044eb817e01bc00380091fe6349c31a84eb004e035c11d823d199608fc0558769052e04bc09983451a1e40bc69244eb80de001c02684eb195e015c688802f006e078c01683611a4113ae00380091fe6349c026811902360b142218457041613ac69280050912016a0a4c1491a19164e6d58d8d0ae636da1e2cb0f0026001c313859311720f14273c18d0306002c7928cec878b004c2c9806d117200247d882ff0c4e056c06c8685050e033c1db804d09ce13f422183c51aea33cc6698d8100ce0494085867f0e2e19cc34a80a4878b189c00480130b2601b40ad8029073e189c00484e709fa110c009859300da22e47d882ff02b603643428287019e0edc026854d078a3ffc03381dd0d422eac37b86810d2a340416381108d2b17a42ee82eb002641dc31383bb197e0c7a273c0130b2601b445c80091f620bfc313815b01b21a1414383b7009a139c6ba912719e6334c6c28067024a41147c144e78026164c03688b900123ec417f862702b60364342828700520edc1e2839f09ce0774033804d0a9a2eac7ff83f10d42342467186f7058e04947e74685801219d6059862b0ce90f1666a83c519e9164e1db80070012189c68b8d231a2602fc34284fd08c211446758d25031a164a342c0070012058c68a81dd00d2345c05f804d0016349c6ac8bab0f9d19d606580c702f5193e6c084e79a02337c1e2c2c7024a3e5a17fc009017a02fc7fa8694827b189c036800902b6036445c8cd519ea04f46ba420fa27a083c6c6413d824a1da2009c00720ee0024313908d027a347431f806d02b600a4327813d002609ec6c9413da11a002409e90d104fa018417f413d8c4e))) (q (q (ReplayFast.packedGroup 6 0x3cc2048c06b01210236035808c8a8b17d42a243cb80e20f2a11ec06f047908e60378238847701bc11d443b8bee10ea25ac627096912de31384b68973189c25c44b38c4e12ca045c06b011502260358088811f01ac04745438bea150a2a5c5f50a95151e2fa85468a9317d42a444418bee110221ec5f7087910e62fb8438887f17dc21f459f8be6188a0aac06d02a9054e036815282b301b40ac409d876202722ccc06f2155164e0038ffa8b231824310450f86d20e72275c007191113a60038c8489cf001c63f44e1800e31ba26ec00718d90f360038c62878b001c63043c3800e31721dfc00719190ef68658056876f06547d1432f8b0a18ca194c26b01820d2c14b431f9f861a9a17ec18900a20b1c85f42fb80520e7a116c22d206e04442708681024e0cca116c4df09ba35fc19942258a321012107c4f909f6105c25c41b79f9e049e37b86c4814b09d40c48303024e0ccc34e872b0d81027600485e90bba027445c822c813b0bfc83b809d001209fc1a6833f034a3ed4877874f00d20294866832f0e4208fc0038c6518d23cac6368c5d01aa00ec0b080b900ee051c33181498e761a0a052c00704490276004827f069a0cfc0d290ef0c4e33ac32e80a5013a2e6c1838b6a814b0024877827f069a0cfc0d28ceb0cba3ed4676862b0c4e0cbc0bb8c9702c223e418388e6813b42340a4400985fe02740048007036e320463d806903263ec40b5815d1f4a22e4003862718ea318c81a8c5d18c209ac027818d0072083c03b86650e7a19bc05283f11e4a3222107c007047e091482d8c70836f001c63d80071902027417e90d1041e0d6400480691172001c63a8ba518c631a4027818d06960bec63080d1024606dc0cf8c8907e2029433686710e761cac346867d037a042408582c509a60c7a0dbc0071172318c02780690c4e3ec40ae81b70d221a4c39587170cfa19cc08580a508860fc427e8c8885f7001c6388c750c52414c62e825f048a0bec50742fd801222e42f485dd05d602741ac82ee813b41dc04e90d105f9056e036819f0f990276004806d0c4e02740c9815b004e42ac17e907685ff001c63c42fd800e3204112cc710ae64234647409d813e002445c85e90bba0bac04e41d5809e0144679409da0ee22e403680070c4e31bc6408c6918c6014413a806903060b1c8468c8f07e615cc638905b219a0cbc13d823d047e31b462e8027017200ec0058f690772067c59286351911002603c809f00120c0c04e862712ee001c0ea4009801206c68688012827b0654059409d800e31ec0038c81001202741ac813c82830784102413da1a2001c63a8b0f027902760038c7b000e3204004908d000e323c00390d118e20c0c2b9897e813701bc78e400980f2002404f4061850e16ca004c62700123c940308293000e3cac64486350c4e2722004c015028202c4056800906b201842f485dd0136068c175809d047206c46978ced058e25ac17f41b1847e17a42ee82eb063e0edc0c4806503620d2c060906f07760ca41128cf3009e1adc2c782fd16810ca66c5822580a23e220d8c5e90bba0bac6bb90f906920bfa04ec5e90bba0bac1ac83b7036208946978d331aa233b4163809c844b0c7c0c480650696030483783bb0292013c05286730e2e1b0c11285731aea0b1c17f42258312362c6d182c7065106c62c990d321e1026e004835900c208946bb8d35013636dc6d98051036105060038c81001201840ab822502820c8e0038c6885ff0bf45784141876e001c637829301820fcc003862709fa110c0a04293800e323a112c00906b201840038627191e31a47958c89069618d45cf41b1876e06240328627094a18d45cf888b036a06c427480a5211e1bd209ec007191e31c46348573060632aa030c293001201840378287047a04f40eb83b70bd217740ca85b305d615340cc8195000e31bc7958c8918c60144112820d01aa0b1c59042938c520024030806f050e08e411e81e304c604f406180b2827b0024030806f050e08f40eb816302ae001c6378c69174a01441a5909e80c30a4c09e819503320184009413d852600242f485dd06b204f40d182eb00260c0c0038c6f18ea31a4631834b058e2bc2149c00719020a4c00986271e4a001c795830307850a4e0038c6f00120d641db8627027a13f4221801306060a4c003862718d22e941a58b3b166a0eec0a0c1411fe6318a149c00902af001c63a41438ce6029209ec00906b2001c3138c7118ea31a479583030a1d00260048079800e3192004c00718f6002400ac007190100268468323001218ac2f485dd027a0bac03c8199002a4334197817700ca001c3138c6f18c6323c6348c6d18ba014416383f30076058405c88db200e0ee446c40158bd2177409e82eb211a005203cc5e90bba04f4175908d000e189c6378c63191e3cac64482c700f104f68468009032a068c003862b191e3cac6448c691a8e31c41978177122a317204fc00718f502761818b66802b001c6388303013900264c980088017401403d4009801200540058d1c802b06240c38ba31fe633f2004c007002a42346e6801318f617a42ee82eb0012189c181809f1b0234046fb805103ba03541638b07160218d42ce8df1042613f435084430dee1a04088409f860617a42ee82eb013b001c6378c6316fe323a03cc635164901862f485dd05d6) (ReplayFast.packedGroup 6 0x364626a84a691b716343edc5230ae91f662c4808704bd1e5e02280908ee71dec18487728f13236c02d47858f0a1e5c3c446098c12167a3eac7db0faa135c3ec47db89a6137c3ed478586161e126c6cf0d0c71362e0358021003201b407e81789b1315fc319478586121e126c2c06b00de097c12d85870e713566035806f054e35626bac06b00da35d23cbc3150f2d360e07581789b03130c2478c749aff0fcc2d4866d20fd35f61958f129af7148429b4d77815e02b40388343001135d626381c902ed35ce2c382049adb0ee42534d6788fe3d4a2bcc2270af11ca6038806d097a359a303c6070e511c060358021003201b438081729acf104425c4d618c6205da6afc03100ad356e59082609ab3160c12f4d5584c21ce600c8023040907b616481ed0e713546038806d1a97105c25c4d4780620164860833c9a8705947354d3f850607a410d4533875214cc4ce4d3ba24a34d67c881089a6709f46944d2f936a26a41bc899a83df07bc0f885f09a5b019c133907e9a53078410d4d2781920d4c1564d2581aa33c2691c3cb1e6a12fc65c4d2180d20fc434b4d1d84ea06448014d1b825a043a68bc0c9032e02ca3a0c7410e59345678b86188a73148429c4d138b76344632987349a1f39840968e4a9a130914684414581a604940a24d0d808e03f2684c077214242d2680c559044133f613f82ac99f7430403b45a78ae6169a67bc06f050a02ca67ac289043133ce06880d51c9933c60278d2c828b061c0a290f3021533b6025802c99d714ac674c6110be10c7e1338297063e42d2090c19b01be0482671c45107411d260ce828506711a1634287490dde19f42c785750b8e18da66fc0c5011933761958f6499af1334043817a99ab09fc1a14cd38f160d6a666ca79062a285a665c8e306262cca664c4c30c6533162618438997f18342cf4cb9882e12d2080c0d902a503ee080801b01f532ce2c78638995717cc3108ca98bba18ca652c41108711a761b4839e87331a74387438f871e007c1cc4c9f8bca18ca64dc0c70119325e02283e1191f0d8c1c84c8d8c42177c2a24c89897a104421d4c858dbe1c1429a85cb084932062fa863298ff104421f4c7b8c260b9263cc40f08790d962f585450a86012c1b2839098eb103c21d4c71870e1522637c58f0af131b60e4835698d319c436946fb8df6140a632c0a902a5318e294802c98c313542554c5d80ca01a45bf840b186f3d6c3764bd18e5e186a5d5c1b50a112ea607b843e974f14a4293802c89db104425941c7854213b20e0c1c7038202ca3e0c2a706b11e8e3d183090f812e8e33c86ee973f01a403183d6973701a40338b8297331cc43874b8987fa02ca5c1c5210af52e0615b832b06092dfe20584ac96d70a1482e4b6980d20fcc34b4b67803608025b2c04501152d0618183329657011c10241d181960742594c1991f952c960b38076964709ac1a5832c964317d41024b17806e02fc1d4805a960f131c0bd4a0d8336037c0a949c98b120fba347c0ab0b5d06e603b868f037127160cd811892d7105c25d84ef096525961b0895f88c20e7238cc24103b61c6228ac5150c650b6e22b811d05b60e722aac5130c6515462a885550be124ce29785f0922b132447cc5f70c65239e265863285b70b3c16d836b86da0dac2f846cf80ce09c436748db9f02083217ec2c705fa3e6c10548d986ce0e42426c40f08711cae0cb872a9013420411947d786c2115c1ce47cf834202ca3e2c0471e7d1ef61a683388f5b170c31941d18a2207423c7c58304c11e2e13f81a50f991dfe2c08f1e8edf069402f4769823600a41ce468fa0421a3a3b3c2690a9e16dc2d24757a04a06e23a8c1e704091d0e1b083908e7f00ac1c9473d8be618ca39dc501088a06e4828810a8e670d841d1472b82e2072a392c4430a9a0e8a391c2590c651c6e26486328e33099c813822e8e2f0fa43194715868a0ce2388c36107251c2e06383e701191c261b0839486cf0d9c1b285f08e0f015c7c886408e0303f426581768dff032c20042e985d2046a37bc40b06ee109237ac1290c810ba630982e285c30b842f182e88de31aac849832c845b0644116420987ea0822005c06300151a2e028868a8dd3014484f46e780a22ca236dc1811fad029602880a48db3019c85e46d584d6440a366c19700bd08c61fa82308d97018c86146c997122e62363c1811f091b160c09000867b018c19e46c384de404235ec0071e551ad602382008d4f02ac7b8405b809a016a02bc04d00ad0176026805c80b3013402c414580ca0512105c051041501ee031807a845f019c117414780ca051a0a5c065029501de0318076878301a41e0421380a2084a106c0510419084602882108223013c088410b809e042a086c04f0219043e027810e8213013c084423380ce08ca352c7330dd11a8639986e68d3b1ccc38346998e7e1b52323c72b0c8d1a5e39d8cc88d2b1cec38a46938e021bfa342c7010de11a0e38086da8cff1c04365467d8e461c4233cc7230db119d639186c88ce71c8c38445d18e861742338c7430e1519be363871a8cdb1bdc38c46658e2e1bd2331c7170d25190e39e86428c971cf434b45d18e4a174200bc64b002d191e32380168c87190c00b43bd817a01341de465d850a08f2327c0511645190606a804f126508de03782368c7f011c7a246238196)) (q (ReplayFast.packedGroup 6 0x28d2502ca0506222a7284cc3f71e85425e4f98319118d425626b863691970c644654c638a9615141c58c62a11f1a4c846c4d70a05422e24c8620a113182c3104a2d862a28b2840c311152d41a68348a9ca0fb15b46cd4fd99fb228121b8c02b003e0dc283cc5230b3a15d2838c0cd055941be18a88b691770c5445d4f9d862a28c21b8c37106c63e72836c3910a9141ae021808aa0d3167454a5065818e022a831c3710a5d418646283131511417e1b483ca8ebf1d7c18b83090ec11d7e3af830d0f291d8e18b8762a0bb03cc62e505986a60bfa82ac567139d36ae6d5831721b940d618688c2a06715a42b68aaa97ab40d4819488da0aa2f54246888ca0ab121c245885c9843135c6104fefa0aa3fba5d4c4c907122ea282ac30f06122cba59ec309167941460148f34a09f07246ad43cf81620f3a6c1cf671b05413637586faa0970c2459f50479a1a3d9c0bc4bdd88fa12045ee504585660b0a821c4190059410617c8d5ca07b18141928638a07700a400f80fc9fcb131439e46a58a46180435244ad9b4612b246dc37106c6150a0f8c1f103c61512387cabf0e1e2b0a3a3c5fb1fca236a398c7310e8d2f5e23e848117ad2f6623e848117b105560cd80df02a9173e2e78426a073032c2025035862e0c3c47d503391a20c4c54d4907862e241a813c72f0c311c3e8138ac88d0717e4341870ea05f1cbc30e502d8e1a1c7c2dc5027958a17245604c11982e16546084c138b1e1674609490b862e242a571c58f0b3a2b8a6c8c40b1b21409620d85f08dbb102c5bf86dd0849408e00f8204a03f064c1ac501d860e29ea80dc2a504c5406680c8309061e2cca80cca73060e2a2a80bc0b103a51a96352857c982b163460a47418e82186a2bec5230b3a15f2475c4b50bb218ca204c37b0811233647588cca02b163c7b7501383fe1522398c73121051a96352870e8397064c0e55011832602ca1ccc3990a6d402623d847d17c1401e2fc8f18a00b3eec13150018e5e185a53fcff314fd2e665cc8c6e9fff06d43f14ffd95020c344674ffb815602a411e802702a5119e23d847d08ce2f2a5b7c3090fc929e65b7859d16e923a653c8317061223a253cca79061a23227fcc309062e238a7fbc8c7061a29ca7fac31b06b123ae18b88ea9fe70c3c46ec317061223727f8c2870b5d29ae2fc85ff14d529fe7f888bf86260c1c45f48cd94fe0c344664ff191820c345364fef950e0c1c5374fed88fa11fc4184dab91860c345374757817a1d5a1e0c3f30781356e2638daa99bb181466e41b9817206e239dc1850e751b3e0c486ce9a3b18b46ad4d09817634225a0c0511a390bf61388b4080f709d417e403b807601ea7bfc0511efd17262c785c89b83062c6e04da18bee368268bc27f1a2d2c9601c8b248e57030c39546d984e21b6236ac0c10da93e6606586cc8463064411846cb80621b2a680c28b1a01271606f89c483a306640e8433d816e0cf2353c0c50d4d1e1e032862700d23fba3bec62702b200a47cc8f35033a00223b6c451220d1c4e18783090f650f5e3b883d706121f0a1ebc309062a0f5c2c387868d071cc430c43d786121db4034806300ce1df42bd87130d060f5a3bec5210f7d1db618a876d0b121df27f5c027003608127f2cb990c3538160948e049fc7031c047432984820ca2763c1a509f136ce0ee8db299970c24183881e91ef332c183830d11ed39a61bf85389a8739a46a18ec69fb715ac7ed4fdf934a15944cf4fdd933a3f6e2b789d493330dfc1bd899899f700c467d4fd79f36043a7eac1d904ea082a7e9c41109693f362f883671f8714b40164f0f8bf23c3c31b423783d208da67dc0b719f6015a7dec0df19453ec644e88ab03ee227a7d6c4c71d053eae236847308f2302a7d4c4cd02f53e9628c8fa38bee17cc2504f9f899210fa32bc6570c6d3e7610085489f170b143a44f8788861b1a734c16702be39a27c2c3211e393e0648880569eff019c0ee86429efb184c1754f7b8a863de62f5843e9eef128424f8f718992103c21f4e3784d238da7b2cd110b7138de1378e369ec30b1c362475782521d5c02b407b849a01ea7adc57f1e8b14942a14f3f8e6a1872761c1291d853cf617f863299e302fc134869719e2196400180569e7734448414f3183ba1a2a795c26f20113c763a090829d6b192c3584e838b0618ca379c6f3002539ae4f48e21813a00526eecddd0e5d382e30584930c41381e29285448cff19fc39b4e0584ea138a700c4c918e937ee2fc86369a4b061c6924df7897a18ca6fac57f0a8537c6153835a9bdf1834176859e9bdb048c7104de79bce04a40978e829bcf3a440928eb49bc3084c7cd81109bbb1b7c2154ddb87c618ca6ecc4c10c65375e2c3854a8e37160438d4b2383062c8a6e9c2690d153746260817a9b9b03f407c8dc9899610e2368c1eb04310f061e085a50cda1b426e0c4a5029534261338d089b6f061c06a81109b6709bc109410182de0402361c18d02210a56034857303ba1a2c10686c30d460a5433785a49b5f0c3c54043f987f202ca6d5c177160e03647b34da786e20f2a6d1c67d0ddd36862078d9d8c2617c22e6c5cd0585366e1bd8d998a4214d26cbc4170d3a12ca3a2c3790ada14d2342c19719ed172626a86850b9617242ba87450c6d1a1626a86851b21364e2fc8616991f15142a1804b191d) (q (ReplayFast.packedGroup 6 0x302e605870a9273159c49c4f859f0a195a89dc2b922751c2e022870aa2930b3c2f85147947a295423d8a449f0b28bc7c291459436167450e4a318612285a517ca2f1461450e05585b2a283105c897513f901e11fa89eca5509aa2942605cc0b21e6325a825c4f70822412a89dc2bb005925b6192832b12d941a6145821a981717d42bf8c0b04aa41a4867c07f010e1002834cc010b8a1954004485b90b6215c2458bb690b7121423e885a9e2317e4788504b89ee130425c814f09f50a5613b82948caf17e432b4cf180a233c281ecc011efb0be417f4c0b98163776265857f0bea2cfe17c8f3c962b2cfc1958b1498170114043857f17ff0e44293854488ff11fc5ff90cf181514160a681748693420c7878f1d0e6e0c843498a7906921412588cf0f1e3a2c441958b7096232c4c2ce8b1095372a6c61fcf0f152e0c245b8cb3b0b3a2ce254bd069152d18068418f1d0e5a0c841928f0d1602180457f4a7994f22dc21a4c3491e391896312860d05dd2e2e309841b057617c231bc639171618da60fc4cb1e1600b407a843a97cb2f94606c307061e2512601c30913092f96601894697bb412c4cb4b5196a20c2455649b78c3637744db4887910e2f746064b959d8e13e427b81a31ef92e1e5c3830f1f552e2e81e832115f6135457c4af788fa2bda5c3cb87171e2e5423d8ba0970f2e1c240847d1715221e5f28c1f08f630fa43dc31d109521e643c888709be21ea89cc88b09a6221289bc2bd06cd412e183898481fb012407e4a9ba0962a6a585cb3306562c2a582c32506422c1289ac4c70e79036e06d80dd0be1272626689c8a2630be4171512f898212ca896c0d902ed44ae1848b5a95232a445438a8f15122a2c26a910ca25301fc0bb4dfb838202cc03f8d5a93070c244c14c03861225b2398c7311bf530062638632947301fc152825e946f137c78b4469980611a4241846d1795203e51b8481090a203a51bca37091a2042438c8710902121442f487197721234438486b890212344354813980228e42468812980311d423c880e978f3004240846b178d30065dc84751801449e307855c9807300c43a8477177911a6431846911051d162908744985b17e42fe8c2c8af7088c1d8857a868302ac0548340a1cf0be41734d0983b63422576d0e715d9448e2908574a24315b42b489a28897137c225511f84fe0d0288ec6110ab9446e2c78d131b25112e206844a97670dfc5d9511985de167a49ec31512792ece1bd8bb2a1bf132c21d40d381a6437a877cf4d06b5368e2458820895715d46d184aaa1cf15ac5564fc38c1e17c4295c52b1f853f361b990e69f3b11e444a4f3f870210fa78bc5690e6243ba3a0c60f1f99090e2c782428e3f17e43a04247848e14da121c5690485091e3398f3e8487090c38f87050e1a35ec1238ae697a317fc5e84d8d8c2e3c5c6bd4a5394a60c5456d471d9b1a1c72568c49118e9292e5258ad09283250418a895c87331334865424b89964372121c5210b76090c125839915cd21e626a84d710f128be2ce8a2e95cf14842bb4ae395c616345734a9387720f52516ca2d152527fe7ce89fe944b289418a8a88a22f13e4231511582ea05dc889c04101f944462a1804b04013c46788861aa19f12245de4b9781c60472561d0cf172d106620c85f0957f163c870470f95622afc56183b90e1d19e623d8678a21f167c312860b093144361bb847b1eae42da7a5c40d09a63d2a7b5c04b1ed60e42885c0f11acd191e0ed86470d5242d2884c5250a8d36462bf8e068df715fc2a5467988160ddc33c90b707721b7c56a86fa8dc7102c1dc847b0cf30ddc21283d50cf21b8a37ec6fd0c352bbe55d8aef155a2b5c57483b906ee36445d1cba307a944162c785b8a2070074015839099d317d42928ce8936f26dc2b3899a94531354514447f88fe2ffa54ec47d0902121442d4a3394662a72794c04702f111fe23f848317b53036606848b10ed2e4e1db8f28970f2e1c5c94fed985e102c6054fab9f562ab456e847b158d3eae7d58fed090e2a827d5caa709022b025c3c487170d2ffe449886308f621d2233cbff08ce43f443a8fab18052ffe5ff910522052ffe5ff8c0b08ea2eda882c46b09022f0a881cbdb08d230a251ac3b914692bae243882095ab2bac26a8ad4959b2b2c56e8acd08e620c2565d103105611e45655103891611c4413510184f6031415750ff92b215bc4a450fd891611c424388588e03029c05681d30e0143ee87d8479091a2f0a87dc85b08ea21ea87cc52903e543de0ba81790186074a87acf3507dd36262fa8d88a1e70e1c878c363079543be2c78dfa8b930ee42e4504d89a641345cb4f659eca364a876c1c506b110b62f0842d0c41439e2038438a1c3344c84150dd881e124421c50d78b0a3c7a869c3630791433e35086ec9f3b0c3c7ce50cb8b021cf2862c58b0b89308626a8c20926b07dc49a50c384fa171254eca9d153542fe308852d0be142f62b68986a1733c5c30b46838ace1a0c83c50ab8c1e17c2853c6111f9942960258047087d0dc62bf8370a10307dc4da4d159a2a36624ffd08113fd42860fb892a91770c5c45d4a95952a0c444fe4a33861e28ca84fc04b072918062ce86010c6d2f46159872717a1426e1bf8c8494970c545254a33862a28ca54ec311140528d6547831113ed2816502830f062a) (ReplayFast.packedGroup 6 0x295477641c182e619e401e857f038228fc4db854b0a861d3c2948f671e5208024dbc3731e92360c4db4b858c4e2e12647cc8f1dd239d41248edc992f05cc5024c8f991e09041268e70991f39b41228ed894270c1c5094a17864a0c8450346398c72285a515c6351dc5289e515908f144d2e1689d8b84813f055c004809f09b9200e7888311228a200c1848fd898770c3c4f642ad814e02bc1564c2f8796149c6474c0b9dfe18d47804a2f861e0c1c18889ec9413302c33c8a2e92db25b45044c0b82e608e433c85f514f200243d649df8ace277a5fac4d10cae2a6c54bca97061228225c2c4171b392dce893839c96e318cc8588176841f083c25b4b6786e20f2a496c57f16cd19e626584c7099a24b42bf867916cf3d6c7b58e06925b131c266873a8cf310048a185c48383281449681c114660d2431a867896bf450c2004b4586363c4a586c19b02352bbe02585428de702c47d74239a29a33f20b9c03d0afe17d40b984c7039230040bb817b04723e543e04173807a15fc2fa8173099618cc31386f3054e3f0456ecf4100111bce2fa857f099618cc3138239037e0f0c379815714ee002453cc3711e6929de3908f8f048a004a358c09f02ad08e62fa86330bca28ec358854882e700f42bf85f5047205cc319862714ee0a9c7e0825f00120f3c828904694ef1ac40df84a10de613a40ab83c3227e09140098a5583c608ea379c2ab05463ed44ca80088d6305dc0bd8b3b0d6905ce37981728cf319e43584a3d8bda07948884173847200f42bf8173054e07f451e825e949302ac2004a43833a3d9a0b9c2390e9e343411c874f099a130401e81731ece28fe05484008e9f009c5b34239807a15fc2fa86a50e9e18cc25084e90786137489f824d0492055c00982a3047128ee0bb817b00da2cec06c8f950092002449cc36300591bce0e28a768d631bcc66646799e1e13543588679061627da37bc6f7169612045af46f788fa2d12379cd930e5e1b7c1858a43147e28ec37b8a48856b0f2429383630a91070615a86f3187a2dcc52a81c115b91bce3988f6e856b1bcc6c98f6f0e5a3c347b184d512720c5452641c19fda2fd461d8c2f044e0ad40e04a31862a28c23a7ca790e9d1bce379831515de2b1a53cc57f1c0e450c53bc4cd080129ce00e802b20d91d3e266857f0b8a1cee066840085370a6c74b8e1702523a2237dc0d102151a96153826285370a6c711812f1d710a6e09181251c6107061dc86a483770bd46f8403d8afe17d401e84cb0c6617942a281c10bea15fc01e84cb0c661bec0e4829b0e7607042fa857f099618cc0e4832309fe436c00985e7068a05741a68fd102ae13848248ba503ba29cc0b790e505ea1d3c16283350c9a06ec3488da51fd2084a539c43f1b020e141ce473b808637c41ad820103c218f471046fb838217d42bf803d099618cc313815d05fe0a6c1a6834f02ae0c8c5d28a7300f205d437d90e509d20f346828ec701aa1cec2754a738086179c265816f167610fc100838716191bee19184cb00f205d40bf84370c9a3d6c32a429b8bea15fc26586330c7a002201ec57f007a0a6c26686fb14a301145ff4a41854e097451ec65d06b128567d58315227d1cc653c8309061627e2379ca4114a2291489e8a3c8cf329cc53b8a6f0cf229c2358c309062a18e68a28a1509aa1cc214dc57f01a7381c2fa86330bca3c9c2a4409f8e421bca01ec1c10afe17d4021809f098e072460080d306460bfc7ad803d02de01e40bf82f51a1a009c10082a702ae0d6432683350b65027e021809f01a613341c8802b161a0802069c6390e15027e7ad809f05f6343204fc1c1007a13345868b36807b436c02183450afe16d42fa86330c4e139c17f8013078a00f404f8201047e021c1538f4302ae002400a82671fa20d3c1af84e102ea2e947d3829b019e3dfc358409f878a0d140ae81e109c209bc59d817500f20d3c17a809f058a034a59dc02b004e3e9c59cc9e900112cde0218c9a966b0d0c1ac4b33881e127a527c5e70c6528f68868a3c949b293c2ce8a4c965b0fdc64d4b138512086a069c30301a528be3138d88945317d456a4a13942e135c5094a099672159c597414d829a05d40ca80e8931714a42a14803900645123edcb85063a2cb2300ca29145515e630084d1225e0ec42bc8a2f06162dc22bcd0830e5e1c342bc8b390fb62cea2bcd0830e5e1c346be8b130af22822174c3030fe50b8617482e0838307047ad898b073d2b4e2608ad2962b106c0744ad58c4e3762569c41f02a22a461e584b8931715fc0e085270a85053e0a784b492732b5426a859d15a524b6548830916662cbc59b8b3516761b8c5984505927224b20f6c5f903da3d7a0e0c04500d615fc6058e07162a131c385807f03fa095431c85c5070a16ac01680b3038203d42824639992e01ac2bf85f5010e09543918f490b8a00247d38f99222918de2fc8f5f0e5a3c3431c831b05d618dc4c54b15a19e1c2a588c611227617c2582cb0516292c3603f840096170c84579498b8bf2186c32b872f0e5a134436f8f0d228218e458590b7131518de2fc861b0cae1cb42688f0d228218da4b6c309128d25864b68b0d12c118063008b10a1f743f487d514f882244ba5a2c4871689453605580a9067d2ba6541822715d130fe1a48c3e927324e449f514b899a3622812c6132049)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9c5b24f859f0a02ca61cc5f30bee3eac2fa914703ee303c8048c388e1317d42fb87089f0b174c2ec8199032a118a7bfc5f305e636f2484c5f30bee2b1c43a80ed12113c6e48480f111a121e643c8f1b090212143fb4f1b90f217cc4ad80f1100d26ee2d58fca912b16ac2e248798bea17cc2fb89b5137615b44cd45cb90f244e444a44ad8c220baa255c4ab07723c6c2e584ac89570ee425548db91b60f2a7bec58d0b713dbe03f82629ec70a4433948e78bee239a7acc4510a1d12be1b784af1e69321664290008e7f007439f4f558b0e3db279ec5870a893ca626483870871289e513802c9d6b18a412e809e95c327f453e822715c138760c3817f1c3907e605f826703b600d412082971d6a07e2368c44f0da13a267448cae9bef17dc3138df68603132c1804f0f96720d8c0044f078bf23452780d07d090242e277fcd810986123c77ec049087135b62068d6c9acf163c2bb45079ace3d542834eef8b0a152a776c4cb087d3ba631781749dcf09d41084ee5816e016a74bc28704793a362648440992f032c28d4565892a18820b0ce611d1a058474b455f8aca27544f3855f13b924fe4ea895b03ee24fa4e7cc970b79159677289d30aca273a772c5610ad2276a771c28d0b5d3b863a780f89dbb009c07c4ed983ce2caa47cc4c311f13ae6488805a9d1704a4745475783021d5a744d0a3052d3a063be80789cff03342014e758152100a708c075102d344600d8e748ebb34443ae8e10863f076c120831e9ceb00a41c94e71805600a489b4e6d84ce0a72718c5870a85388e415882709ae20ca70fc1e905060862709d0f71bdb06540ba4b0d81be2c326f3c369074537761fa85029bb3160c12e4da781ae04726cec28b043d182e30584910c41360e6c88f6d073935fe2f58da7097130ee31384c10e791bc62f785e308c50c06785843883bf0c040ef86f1216919ce29086730cfa30ec29b4b458b1e2d141ac829121c115d681685748853012c31b42c18e0a1b7c29d82c1085135f60c98152802f0d7c01f801680a701340294d2580de0a0c0594d11825e04a47404ccd897a3f4a652c0bf00b5325e688861898e304940918e32987f17b42ef82e698772b9c0fa822304b9302e2c182a70b89301e2c38f790a912ffe1438bf583de08f2592c55920d10bf60c482fc9393021c4e448bf8b0a31c205dc30f117d00ee05d803a817302e4592472b869e1caa4fbc58713ed2f5e25e8ca4845b013c116420984f208225e3c0691afd2eb60278fe696e71a7c32f8057000a0832566c0651a492a6e1fb83ca952f0a9414f80b2952b1c1429d44a9881a04fc2544a799b8618ca53bc049072129ce5e384ef17ae2ee42438c0694ab098c130829f0479293626a8f58946b01fc80d4a33816216ba517c06b00e20fba515c11505cd289e89d9024944b0b542f84a1785161712509c527070a150a3e8cbff0a951d7609781231c3d1d663ae848709161d623aec75d091a1f42504cfb5001120d60e48b0686430c8441a4a05834a0cfa20acee114563b9a0b9c411082a3d9a01ec1731bba00f24ffc3c9001127e637f817a93ef14a40fe854483e307c411e49b78b5608f201ec17305f200f417f914a807b05cc17c857f0bea00f479e492b8156405a3a0c1931ecd07060bd817701b2343201ec1c1007a131c49581fd0afe1d041548400925715fc49547db8fb62eb24c5c309154924e67a1800892571414401c52912711d0612f8731949208f231cc6c91f55106630984188a0b098413182a10479070631c8f5b0e6215fc703804b038205cc2fa874f040228f4011903d14663df428290fa8e6318e47ad857f1c0e07040b98f6b0def0fdc5c346c986121bda31cc63902e615fc2fa903c8d070c1c4f646799292121c4a9463982e6070423286790c722e1c21c840f0d920c3c566463982e607045c38601870a0e7a2bccde71c5a37b47094505881e1d021e1c15714ee0f0a0e0c5f50afe07040b9903c86e325344a48377129507060e08c9686930e14209843e838307040b9857f0bea0d247ad8e0706e60e1c1c6874f147a080401190f306e2189c208914f0e82412a1b8ca3312560c447af872d1e1a30ec19083091ec627e426a89f68693070433c803d0afe0d241c383ef00e20dc487a8411087e2ea407a857f131600b21a4c17314660d2418881c102e618045b38bf5229d0d2633c8349038205cc3008411087210fc24f80f701ea1ca42fa85051f0a13448a78371005a14a45c28579142e200a300c60106223fbc4ff8315152a282434146018a0a18e43008f84869305cc51981c106e605cc5028731229e13444db8349062214124dbc657152e30fa398c92b062218e62828f850c720c847888a4d09aa1cc2495cf5f0e5e24ac4db8a0993fe289418a8a34940b05cc7af8373076228bc39789b78d3226dc34c830907aa2a224dbc3d5166125b60cb914d03a507060e08173146524e62bf8a72925b302c77e463780e224e20e0c173140a05cc2bf85f503823d6c7038525125a0e0c1c5874f147a080401181e112da2dcc2c5839d1e220c6c00483730c1e1d0422e863692db24b41ed8f5a838307042828173062225b20e0c173038213441a48a9a838307040b98f5f0e6e282401e869d2282125c78389b71426289a0e0c5f90cf200f42bf8a7903823c9c1f749b79dde39fc12682451dca) (ReplayFast.packedGroup 6 0x1b2c0ae816702ca34dc0e58d1880b3051c0a6824f0b06018c0058147029a093c68e85f50e72016431785d905420d7c1e98cb71e6a1f340c9819909690f4e2e08cc3049e329c2fa8739054215cc3e68cc30c5e17640c981970332326425a8cb1197a18d42528c3486bf0a9c00b8059029a0f4c11f80b706be351a1e9c5f30bee0be468681fb026604946e1880719f10d7e0a382a706be0f062f982f919590d7e1e88147029a093c68e85f3054e0f2c1af83d305f236f21afc5f305f236fa07fc04101fd016615082a700b202f405b8d2b213a32720a6c2a70171051e1538255017317cc820405985420a9c2e0800b028e01646958d3d1a9e42741278c9d1a3a34c40a68d450be617dc4c680b8829b17046a78c9d1a7a002c2f985f7054e1bdc05cc3cb1a820f4c2b98bb080b3051c00585c10bae174c15082a70b0616d4333854d0aba05342fa8059073a00ac00f82051ac608f41af405982fa08fc22183c1213a07848438b21058a045c01780470c96016432c865b19a2408405c810f177233fa05cccc101723392325c1350c952ee689286590cb63344810810f198e02e464a43c1888605f46b78d6306be387c162811719de04a40878f9122490d7e6b885f50bee09846ab8273205a35941af857317be2ee41bf83c08ccf0a84333893b9276086a333c00b0b820a841538667213a093c68e839e8ccf35bc6b88d530a9e267a0a3c5f50bee051c1c7433d84ee168a0a6c5f50552160c0e3874d00d635520a3c00b0b0608fc1e883e700c6093c6508031067a3ae433340178be60a9c17c8021038e40f42fa8feb1aba00d40a680d719f2008401385d30bb617dc150823f002e04a407d8d3702ba345c0b882e51b7232b410c80b700ee35e433382c71b4a3f5200bc14d01ae33e406c8d19030e17d47f58d5d207a0134067802900360084013862f0bee17641508c7b034a345c6e384b501f63464032862f0bea17dc0ae817704a2021c6c783970792076c6de8dbf002e1294344814698f733e42e985db05ca36e410c8d7903b201ea3efcd191a6e3ba40af87de829b40f415385f305f207ec0a68dc311470a9c2f982f900161fdc092812f19f234dc403c195206107ee2f982f919b1053681e80210c5e176c2f985f70bb20aa415082a70166053417c8cd902661fc43fc80f30fbd018e2fa85f704c2347484f400ba096175c2e985f305420a9c2e0800b05e236f43848f27003a3fb2005d06d0ee6412c2fa85f3054217043e6800b04a222a47bf8d951bd6143c6ef857313a215b44f1400b854e201c15087730f9a0b1482581fb220e143c65a8ddf00c6002a0fdd06d075605f4162904b054e110c08b864b203607ec0874063a0da0eac15087730f9a412c15482a7047e1f3c0ce864b203607ec7c086411a3d002e83683ab0542170482585f50be617dc15482a7047e002c6f58c371bfd002e01880b700c601343b987cd02fa0b142fa85f707e631ec00581430cee0f44849866f071e10046f18dcf0a1a37941048635114531ee2ed85f304f2373c6ea910708ae0be463d506da0960a842c18de90e1222a400e804b047a0982825c5f3054e0be481e83a91b95411e1fa86daa07b0a9c403c5f3100d40b61ef905e9eff05f422188a9054e31f46f483ab1bc6115c325901b03f6043c1628f7e9a3b00ac00f8d1c9f0300c405b85f50bee0e3c1e8833d1f02199a80dc5f50be617dc6818c3719fd192e2f9903d05f233e20fdc3ab0be617dc816901b115233fc6f1849d047e19ec810864b075617cc153903d03f640b4162901b05e222a46de503d8be617dc09482f91a6e370c28c84a08c9717d42fb8de9071e22a41e8833d198107ee79b865f0d0219b4093867b0c9608fc1d5902d2036094412a88a91b2a358c6f1803503b61704228805703f637ac6f280bd0ac6082469e81971b9d40b679b865f1abf02dc6af501b8bea17cc2fb8cb5197630de1c7898d87ee1282454c0450e11169e13985a686430c8441b48a393ae158c4d347f591461fd2253c40b186e129a451c8a9036a06b445148a9931a06ac45447f58ffa1fd40d787de841f13e410780b296170c945855017928e42844c7501386260c1c46f50098032008c80447d5881e42aa3e9c7d50fa5350e2c29012884f102c077842682c3350c0b0501389920e1c517478f80d601bc3c7500984023642800c6150079083e31380ad00e201b41074f1f8b123c7a7f6c2190ab93a9e0928ea69fd310dc1ca4c638b0a318a7e5c02b00520af27bcc5850a853c062c1873c9ab313241c38f79117d320685c8d9898cf15b47804bb78b0e320249ac587071a404a062c261018a022a498c52903fa22fa484c37f1b3123f6860833c90f335643c2486f894a2b5a420d0b30ab9108e49a89ca85830b042fb8930858317d42fb908082630b044208485091a122c09981310be617dc63b82f910de108c5db486f85822104242848d0bee21bc0768aa090df17dc47e4841826604c42f985f710de210423f486f9f962422420c5f30846201e17c8c768847072463342c1858217cc40342c18bee0b04210c82509022082160c5f705820c2442042c189021084211886f10f20b04432486f8bea17dc437848110b90b062fc82c1204d3f9e1ef80c708053f6618788509fa7072428d4fcb8be6121407880ef11a13ed60ec826904193ebe32c80569f57)) (q (ReplayFast.packedGroup 6 0x28fc54d84028147025c1038e63014619641f88e5f06d2435402d81b7005e00dc72e850f07b6308c51f4207802e394c0be81a3034a0664725821f1cb5028e7dc80a3002e394c103854d1e56083472a81d7016208f2103ccd1012e005c729817d0422396c1038e6303460664725821f9c0a393a108c197034206740d28e4f1c9633cc73186c707e2110c6f38e5e840f0fc40f4c69d1cbd06a605f8e0c824f09b414e411d817e32ba089c85300b902560ca81931c96190472640179c1a005c0588c931922025402a81b71cce396416b821f023a155c3684095812a005c0ca8e4f017a01340d18e63033639340d08e5b02fa02a405880570cb2198448886450ca2044c10c8e1f03ae078472a8e5106521e2436c8e5707ea08fc15785c11ccd044e2718016812b005c05880ad1926324401a80371ca239740f0821b0432184416e81130ccd005e7258b0f1cce383400b805503520252031c49b1cb5005e5878e671c9605f47068055012a02f400b8e6100c6346c081cf370cbe43541d58e64812b393c0cb8e5b0332398c0c98e4d0162025410d8219164a15341628e670c820fd413c8681040e049c33680bf0205025672781971cb6064c72681e905d2395200bce0d017a04a41088e67164a0784728803500ae1964668809502fa067400b8cf3021508467068129017a05f410481a9042200040018035175a3944136827305fb395c8668e54842304a40d480bd02fa084402b800d1a69084602a804d02fa02f40d487071f06393413c819d1cb5018e7068e61036e11147318e65034606940cc8e4b00c6393a0dbce611a1e04d40ca8e4e80ab39940db8e4f032a343c02a8e58836f04d472c8e6100ab082405881b71ca6015472582d708ae0472104c3f507e6398c7ac8e5e836f153c13b817d036e392c0ca8e4f017a0cf41d487d71cb906de13b817d0252393c0c98199032e39347318e5b00ca0b1c10886e70d3e1a8c05f90930cde040e1048e5680ab04a472781971cb6066473186350206343c02781b700aa269a0dbc1971cb609e40cc8e630c6a0fd40c98e4d00ca05f405881430cee424c33781b70b52153410f8d3f058a0bf472a41b7815216d411241a9858a02c410c8e1f03c23954728806704e6025443d8e0c812b3994031c0951cce018c16285591b39018e04a8e671c1a02f40be81a91ca200d402b865919a2018c2219132835302542578e66812b383405e8e5b02fa02c404a81a91c9a067c73186350662395c2db81b70daa0b143598f73122232bc72843319c1a02f40d48e4d033e025473183f506620b148438e510db618de70f80671ca90cc672d8e630c6a0fd405e817d1f9e049c33682090a9a34cc3c186db1ca106de05e834b036e0cc2257c0b10ab234a20d4c1a9020604dc0d38065012a38346498c910c6e00ac0f0815b1ca20e8c2ad86db03d60fcc2578e5e8c6f035404a80b11c1a081c1f98e5f0c6e1d9a14ec5b7053918de1b4817d01621dcc7068c9319223dcc1628d3b1cba012c79386372276154c812839c840f0354032817d0162081a04ac0a90162383404a827304f209b472a8e5b1cae07a434281a1033a393c7258e4d025243343b3ce51006a2e743834455809a09dc2a7868b0d2e00147d7405f8ee602cc67b8265051209fc72a8e531cae077402f820d0d4619bc3b3857308aa397a43dc197034a393c8238e62802f1564221801690db033472b411d8432009c08e48538752084e1cf83611cb9017e3b9854f00be399a007c18d009e0b1c0079003206e36940088212801f00340078de09023019c0ee8dd2900f084c7cd8db688f7399c1fa83f31cc6397c2288e6108a2417c7a08e0109de164444385a114e62f8c61e847b18310a561f9829485bf06040c18e4b05be396a3efc1290232392a38ac26704821c5474447db802208320a9c15d02a51e26033827120051bde134826f1cae264c72a46cb86d60e72333c36719d9192e6498c91195e015c728802f03c200dc01683671cb9188e72c82d71c95138e16b8e5889633dcc728449b85a2396223fc0671e61117e1ed90f088b712c47a0433d8a9e113419e44558a9e33dc72a8f2b1f72196482f83db1cba2c5c706444d8002003c3c443d38ee62ca42d586228783392c68784e286bf01fc0bd432188fe216c150ca9d091a121c43641fb816e0c2c1888a6c8397115422685f082b7116c22f81ea829f053c43d8852829f0c8441d4145960a1f6a0a0c0bd207d04f608b81338c26118a087c10f026622dc07888b2826703b407789f2821f20443f080f3101503fe260814e816f0c3c18a8309141d01de665883d061e2072031c129021d01662fa8140802f00ac1d1400ba07a17cc15382f90016094402c80170be617dc15482a1054e018c05b81fb1b1e03fc67c8077039e074c098815d02da065c6e18d191b72126c1818443028903fe035813c816f05c407f40778bea17dc1fb8dcb071e14cc6de406380c6002c00b862f0bee0a8415391131a6e07ec09787df00ee056c28d40778bee005c0059113054e228c0fd40638016005c2f985f7054e444c0fd81310942370a005c00b00b200d42f985f7054e08fc03182f9078202dc772865b204201dc0ae80fb03f6228c0998dc280c7002c2f985f705520a9c11f82f907821b2c0ae806301f607ea0b2c98f029b0c3c4aa4147931e0c4c4554063995a) (ReplayFast.packedGroup 6 0x399204bc0531c96025402d8e531cb20b1c72d809705f6153416280630022028406f87bd1cad037e0298e4b012a39641638e5b1c1a0bec2a68063019e00a40d480e5069e393c0948b731e6e037a072c2fb00c6025c2a680531c9602541638e5b01420b140088338814309fc1428e571caa06a423f405b812e0bec04a82c500a6392c02780270ab2424470f82191cce399472b8e55051216dc0d48e5b031a016c696831d0ca239b204bce0d012a0b140298e4b004e004404b8d0f0252082472c8e4f1cce340472982c71cb60a341a78338812f039404b80a105f615340298e4b00c6033c01490d5073a110c0858f3716e6394c2ac8e671cca08240db40e58052033c05080531c96196466880df8cd2042a04ace0d012a395c014839d0836110c1cf80531c96033c0088c931922037c2288e63031e044479b80e50252393c0658519080a10043bf81cc81cb06a42a680531c96018c6498c9116e6394c089855901ca399c72683f51599037e04a8e57035200a41ce841b1e72014c73084631a1e040c06f40e3994a001410540df80a6392c067844308a2343c08640a3889a1b9a04ac0531c96033c014809504fa09fc13d8e531cb639541ce839f088615343618f9b1b65025601080110f99016e03380531c96018c0678021004e00440c680951cae037c729827d216603247068e4f0252038c5d6805b0146399a071c27d004e2e7206fc0531c960b1c0ee80951cae0634033804f00c6033c01480210022037c35486c1200608cc19985a11cce0a040598e0d0192393c0948f96812b014c725818d00ce013c03180cf0052025472680e31cbe039c72982c701be1b04801832d16460fc41a28e4f1cc607440a88f2481cf324464980951c9a0394073811305f5038e04a8e4d01ce03940148c931922038c7298113073d038e04a8e4d00a6392c0c68067009e018c0678029058e037c36090030666116c3278e630d3e139479b86c281bf3f1c6d281110e4a36ca04ac0531c96063406780950296128c0a480cf00a6392c0c680950296018c03384a301be394c163822d1cc6077401480e30746110c81b8db707762022071c54d052a36cc733869f07a6424c5918e4e81bf019c03180531c960634027813701c6050c79b8d2d0cda00a401380df1cce06242a68f411cca397c2db85730b4906260298e4b031a018c0678029004e0e8c2219037058a087206fc28b0ab2037a071c0530052009c0718d010ab20aec58a83a281c7399c1f98148812b014c725818d00ce013c03180290d0e1a247e38143012a394c071839f051600a423d839c81c7014c72580cf0052008400880b30196393c1ce8f871c19037e11083a3058a110c6db40958d0e36940ee82c70415014e03180cf0052037c7268065012a06240298e6705020a34143828b1cae396c72a8e5303520c0c02880e304ea398c13c8e5f1b820fc47db40e380a6399c07180e1192632442a84053812a014c72b827b04fa3954729818b0d360bec2a68f2a8317037c726809500a6395c13f8e5b04f63954181827d1ca607740c48063019e00a48068fc50466052c2b9829c80a7038c0708029004e324c64880531ca6044c1d181150439014e0d4818b1cc60fd4706818901be393403280630022014c3b48e6508ae06de1d58e6080a7168c029854d006e084a0c5c02912bd062604a80ab01be393401080a1031606247318e5b0ede399c008805f1cc902560108011016608ac0db8e67040e037c726817f05b6008400880b3016a02547298063004e087a16dc0290cd5087e23f821e836f06dc72d80e301c2324c64885510ca908ae0658e4e836f06dc07180e1192632442a8822a853b128c79a8e5e845700a411580df1c9a01940318189012a394c028829d20fe1ab40678027047a39540ee86cf06321b6214ec2751cc60fc472f82799a460e8a13ac461074508ae0108011045506de0108011036e08ae05a80b2843f08f472a41b79cce037c7268189012a394c028806500c6033c0148027047a39540ee8303036e08cc2b98e5f040e050c344814b0423128c79a420781c2037c01483f51cc63d1c1ce41b780ca018c06786ab201a1a2486c814b07e6128c0a4cf411cbd025627180948227154c2ad85f0812b009c10c4063812a09940138219012a044c733827900c5044e04a8265004e028e2ac821a812b394c00886f680f7004408d405b87e6235c72f405582520604067800319e6054c1de4017858e3f5c77340119c1a399400b8e53002202f472781950326065c7258e4d1cb60b1c02a809500f61a0479b80050456197c089854d1dcd015600880bd1c9e02fc72b80a900aa06dc73385190b821012008c0171ca6081c73180a302fa324c648805b1cbe01a40a481b70422396c5a08da50022392c22b839d00520b6c72c401184ea0b1c373820b0a9a00445ab83a08423065c0d08e4f0252392a0a4c05b1cbe01a400b8e53040e398c051817d08aa399c0a49125195e015c72e8e51000a3c9c2a6868b1ba609bc17e414980d2005c729805102fa02a432c865f122205246908663168209a472d8e57032e06840ce85c11c9e392c726840519e6129427f814b060e06f202dc369002e394c0588c9319221a742878f390a9a117c72e80370752016c32c8fb91e5639547a0841717e9028e0548097040e398c1f88e5f06d2028c1d48e5d07b6))) (q (q (ReplayFast.packedGroup 6 0x110c2a687db0d8d001600b8e4b07e60fc400240039c9e004472980171c963834094800f001a02d402b80370006397479391070a9a110c5b98f370d8d0046006800f015612c400b8e4b1c1a04a40298e57001a003c05a80ab002232bc330865100aa395419487151cb50156330865100a6395c006800f016a3c247338e650b6e0a6411f8236801b0b140068e53002e392c0078e0d0196033472786c51cad00360078e0d0196033472790d100a9001673380971cc500060008e53001a005c7258e0d000a04a472c8e4f05a23e32002c0990002394c03180171c96003c05a8e0d009a3e0c0018035175a3944162805a8003005c725800f1c1a017c00680171c96003c05a8e0d00a6395c04983450002197c33080950cc61944727829703020c640a04001801e02d47068057013200040024095869e3962049c00d002e392c0078093012a001204cc00f002e392c04ac181045500160298e57002e392c00780b51c1a01348018f8319e2369400284431b520832049c0171c96003c05a8e0d00ce019404c8e551c9a3e2c7cb4053819a003a006c00f016a383402680171c96396c0c6809520063f1c34b868d001a394c1638092801b00347068053006a394402dc1e1001e02ac10c4053801a005c7258e5b031a3834026800f016a0254029801100b63e0a01bce0d006e003c05a8e0d00a6004402b805b8196016a04ac00d002e392c72d80951ca60b1c3ba40958c6e003672d800f10da02540328e4d001a0b1400b8e4b001e383402980110196393c1a581531f25025616280171c96063400780b51c1a013434b90030d1a3f1c049c0171c9606340078e0d00a6004406580cd1c9e395c37a834b01cd01ee0f0866680bf04a41154017801e033403d84571cc2395c00b8e5304d2383400780b50126032c02f8e4f01be198c09a854d16e5024e03d84571c1a395c00b8e5301c61a4402fc07b08c2398c22b8e611cae383400780b50196393c09a81850a0206f472c83450696396c1698340802f014c00884e30231003e04a80170126394c1348e0d03520134008800f1cca1dcc05982871caa019c02f900308fe24442a68b170425017e00780110ee602cc14680a0801f39940078e5f00d2399c04a80170126394c1348e0d0352013400885b70a9e017c72d80a1178e2da437383250d5e049a050ce5b002206340c881831c96398c72784610a2213ea007c69d0a9a024c00b8e670142396c04a8e5304d238340d4850f0886003c725845708c2398473181911cca0eac19e40a186d2025470680170126394c0d4801119ee39541ce869d0a9a117c79588111cba3ee401b8659194a0e9c73084571eb2392c0c78e62812b02540508e6707e607a2050c0951cce0fcc72f847b0a1d02560518e63002e024c729826903523834050809501ca396c3b9876e8147005c0498e5304d206a470680a1012a039472d801107ea0fc47338e5f051a265204ac0a11c96005c70680110412399c0518e6307e2397c4ca869d012a16ac1128e4e8147082473380a11c96114404b83d30741028670680170126394c02980111926324408c811b058a117422b84611cc2398c1fa83f11cce397c732877306d226541d582871caa193c7dc8659194a2c5c0178e5d2276429c793409381460a0c72a828b1cce005c0d48e0d1cca16dc0508e510e32024c2b986b31cbe244422f8b171cb9028600b80a30516399c73285b71c1a0a0c72a82650352014c0f080a1085239741d48b170cc2040c3288299044e25ba081ce0d08be39741d489a08143078400b8e0d0146099405780531cbe028458b8e5d00960d8401640a380221dcc059409384ce041200bce57002e399202ec40301263cca02dc7df1c9d005e3b98103002e1dcc008854f1cce0a04059401780b6399c3b98e0d0022042472982770e9a02cc72a801704fe019c7958e5b0d3e36947dc86650cb2042c86a805d1c96343c0c682c70412028a085ce0d07520eac72e8e610eda08245a08e6282131dcc00890b28207040c729405b8ee6016a082c241053101ee029807a820700441d940e78282054c726405581ce0b7c1628e570352014c008849b1cb60d2c0818e5905ae0b641668e4b0c96015469a41039cb639540368e4d06061dea073c1290c45038e13481a900a600444888da521aa038c68782c502310396725818d0781037e1d38212814b046c08c844f08b24522049c403098a101200bce0d0352395c13e8e530502399c2a7827b1caa3cac34f866504fe396c00b805d80a6004408d8119088611841628e630c6a08c405284a301bd005e05e8e4f0352395c0088e4b1cb20d4c00b90311a1d005e0d48e5704fa394c13f8e5b058e0a04733854f04f639547958fb90cb21a7c79b8093002e0424221800300ba0ea48838e5c81bf3d9c72640a18022349472a86610ca2196434a804d0ee602cc859828b0512395c7338e5b035216dc1f98b69024e0c9c2d340978ee600443d58e4f1c1a395c04a8011012e394c0508b890ab216c2050ce4f1c1a02540088c93192213ec2ac815b0435025e04a80110d8a3d8416283431cb50256145828d1ca63d8472d406380ce434472a405b80221eaa029ce0d05f6153404a82c500a6392c031802900b6394c1638e5b1cb2025c049818f0302061c0828e631c9e39341a787491caa07741068fb90cb243541ce8451036e) (ReplayFast.packedGroup 6 0x29344c58cdd09a20adc39786bf029232e409b830b06120c144f882230b060a9c3ec8a39080105263208327096100de7f781490d0242ec159803708ca0b2617a822a85670cac4b740379ebe1cb435d85ff0e3e1344110848f05660adc16483d5006e217c42c88210a42111c5e84037806e12c21eac85d006e2f12159c83f168e181c1598a6e82933fbc1a588790d0242ec4b781c902921194141822109e60ff47a7876f18160c2c407414999ba134411083f7093a16a47af872f0dbe1a641848149153e42dc55283d5076225aa135c26b09aa137c5e145b7810e13340bb434b96a236ac3408fef12de0c245578aa915560cac1a585b708ca0c746d18aa68b6f0cac80a89568b3b163c2db422b839235d41158220863b167478e4127863a049c58443e1806a1d5a093c31d024e2cba18ec3e1063a2c2c58e468783de08ea340ca6106122bca2f0c5e111bd19de381867115cd19be07480b5005919b6184896e8cd720fc334c3091041169e2d381788ccf290c1ac4665887e2ccc272466385ea402a330cbe110ba11e45e2465f88f22eba328ce71072518de31b896e8c972c347094197833a065c73a83eb1ac119263248317063227c2324c8c3062a22d2322d01311e60c5c543464186122a9a31dc5890e79188e39782bf0e4d16c624285b08bc7188c2f1463786122522311c30b061227c22f1ca11062a29ba2f0c3092069173646f831714dd16fe2c4808704c116de3298f630b7515862b0899e8b63426c81745a986122a82227cbbd17662f82109c213089d169e3a0817a8b4b0e040f445a3842a44722d0c4bb1b11167626882208b2f0a444e74577897a31fa2b1c58711cd13be2778d968ab717d42c38f2e8aaf021c0514553886e03f22a7c1c52251141645d88cb13f514064d289d50ac62772276c585070e13247bd44e58996110206dc5f701b610cc13341e18a5207842a244238846254a271c06d2021135e73d81671d9d134e26991211fba274a269c9e71fb62692258c309154512be491891309be243a24dcf0b087d106620c8a2688ff16344f2447da1a60022113c6190e5e1c3411382410aed11ee0218204867b4184187833c88d70c3418488d088d3123423a888084df10dc07d422f83ba09bc117445b9c3a389c0c08e1a88b33a9c71d4455830a063c75d41a1882e118a05ed13b1449015e0d0819506ae1bca019c033017a04bc02b4213888643ec5ed847310c50836109820c889f43ec4418bcb091230a2226c5e30bda1572225cf290bd622fa224c2fb02b110a601d8fc914b10f865858b5287a70a6413143c789e604f219fc28d067d0f0e2f685eb0783045407443bba17a263a1d9c40f198903ce0798f1b01de03b456340f390ea1fb4079883087470ac412d434ba0662bb21a0ce9918e23aea19ec31711e90ce62298a0d19710cce2f185db0bd217bc5fa43319ffa0c2418b88ec865b17b42f185e90bde07bc8688e970ab90ca620684df08910c9e195863a860717dc38d405f89a6017a17ec60321290ba62fb87d481cf175c073425184a244020fdc23f03f50b7e2648f3e85bb3f041e142db854e376216cc5830d490b3625e84ec820b05c408242c7881e3bfa14ec6271e823b8c0044299818e3eaa14bc58314810a560f187308517160c28242878c06112a141c20708d109e615c90be84eb15b482a426b97822f4c26b8bce8187030c5b24267808e3d72073c5df0bda1794073424981ee03d4295424586fe11f4642418b8922062a11bc58311cd08b618e822c8467086c69985290a89054e2c182a702a61a92118c0a9080908b615b86068457334c63642279a261862112c0a1072508862638fd2837b06f4662421f992e100a10ec0f30855084e1098c510b3a3152109c58f0b2a3132106cc5318b2163462b420b897e16141e3838307dd03fe27a80fe84131c742dc420783da11d443541ed83da11e42428bb483db215c235885883d3132421c41d380ce19220e8c0491fd106f65c9851a836f149485540c98192074a0d4cfcb06d5066e0248596831b15fc2a2418b881e31d421c80490e21056e1848a2082a7080c102858321d1054614681a502a605dc0368ee31712054c0bb817b02a2056c77183fb0bea17cc2fb80d901fa128419081391bc5056e0a8815302ee05ec7ca815b0c650626184898083070c244bd415b8b7e1a3a0a9c4c1098e3b1a0a8c1a5051a1dbc036833f02ee35d426084f8827304e40a089ac8297012481d839482932aa454f837f15410506697813906ee267209cc9991a5d049e18e832b17210466023804302f1044602682691f05043606e90428217160c6fb410980824192082c0c30207010404540e786d60e8a072cba70a8d038e38286b90b9a14da06fc4c9219502d61c48f9e8147162413140a18052007c07c409987be3d0a002c0051cee39bc1208e72812f17842f782e4812b066c09c4093854e0d52044ce451c9218d471f40638b061624201405f87722e8c6b6405b819a101202ac40f1e51014e2c38548806f0cac15b810708f207b200bc5d3195100460638088801f17b42ef82e2801b0f848694005800a3bac1248ede800b09341228eda80070f7c64d801f079500060298e57000209ac72d82671caa09b473382691ca6126c7844001801e032c00080051cbe393c00b8e4b1c1a004472980030cb233447dc850f0d3a)) (q (ReplayFast.packedGroup 6 0x128419084e90a4a18442fa877319d22e2c03d845d21cd025e2bf8097034206fe509839c834306840d3cf5b1b22068e025874283433d6c1c3849708ce13a40cfc3e31b11025e7ad8d91009614942bf85f50ee6025c0ca8a13081e2c4478783371e9a08ec06382dc832b0e6c1c840979eb60e1c250832109d21dcc7ad8d9100960e0c89d85f50a4a2e143088b8b083201ec2d18b950b56025c1da4159897618ca07fc3131321015e02b8088817b19a44e1409b882e03fa044c2750ac209d44ce4057817a13fc04484b10bc218440ac83f707fa026c1c781ed066e070c07d906702ba131c81d82030b82170c59c86330272175c6b18c7d1a7a15741f0805719fd056625885e1017a17dc26183f707fa07b404d83370a0a419c3d6905f0011026e1fe81ed0ee602cc7a68203066a026c1ac40bd811212c42f08615017a16041fd823b02b21a2c25084e9032a03ec101814b099a18cc6f18c830a6635a20cac3370f8206fc07d41598bc212c405e858107f608ec19b81591bee2b744734159817a12c42f0858107f608ec19b808901422ce418140bd947e12c42f080890ee610542188195017a03ec81d868b08460f2c20b84c1096613442008f4d02b21c7a05ec1950962178421880890ee617dc207819f049203dc64d8f4d0dfe0d641ad82cb05ba33ac05e419f896217842188504832b12c42f084310112185424f90fb032a066681d839c832b12c42f0841501121dcc282824901ee06542d18711060106562c585ab1e223d340598159863643b2044c4b10bc2067c2c083fb047610541fb82cd0c2a12843458089022e025c0cc84f505361fec33487fc812f045c19b85810c2204f40d086f108363c8404b82eb02b215640d383530b89022625885e1033e16041fd823b07ee0b343458615094202240cc81a305361902044c5e10962067c2c083fb04760cdc0ca820307ee0b3434584150c2a128427480890b16170432b826b06b212fc0c988ea8113441c044423b8ee63d3444a80b2832b12c40cf83f7059a1a2c2f0841507f616043b982a71816162c2d58f1101660c6c3e081bf065a06520cfc2cd0bc212c43b984b707fa10540cf81ed0406026c27c84f317123d3419a835881370ff40f68773038602cc7a689bb066a085c147844d013608ea27cc4f90442141227cc203071e13fc289850502ba20d40ba8b2d0006006c4b58a43012a0d6400485c10f5a13e409c8dcf0c6a37aa27ccd07190e35ac1f08d4883db1dcc60585ab01660cdc27c419f8c2a1dcc24e81ed0d52141426381c9044205d4268819f0d2a1c7a354c7731816162c2d58f1101660c6c27cc1c30f8112de25885e1059a1dcc20a868b147e12dc268871f0dfe1a5225bc5e10962105421884230d1612dc28244238d16108c2f1856d09f112de37f8dd1000612da196c5db05720cb423d44238bf23d7c37e872f1462108c382895715822b6c7348ab68d2b0c6c7a7466f871217be1848539862a24a227cca4b09aa294a25bcf5f0e5e1b7c2f185050d2a101c8974389928a0c2c492405785ae015a166c4b10c2a0b341c48e8d07ee3dda1c4c2cd0bee18441c484c31b0210fc2f385ef0d950e262f084b1071210c625b801d02a6031c2004389859a0e24272850487130b3430a849f081e3bb428242cd8bc212c430a8773059a160426483f707120e041ed83e72276054c101809b04763c2c29c843b093e10c427c453991ce3ea45048eb4813714b404d44f9a27600b408a866e88631df418142cd8bc212c420a873f059a10c42688773147e13e437f8f4d191211947fa871e859b1cfc25885e1059a10c625b870b106a1412166c73f06e6178425886110ee628fc16686a9096e1aac26584310a7243ec88b8f4d0dfe43bc16983588d5731d488346a98962344439f83730bc2119421a84b70e16169c29cc539082912de1538c0b136e12da166c45f059914162f1856d0a0914e67af8505119a1cbc38285391f62085618683191251026e10a85a3013607ca0cac7c10d5207340ca821509591aa61538c0b136e11ea352c5f70be218ac21d46a38bee189c20885f08d3f388416e469b8d1a00b234bc5f71e162c4225bc58308f5107e8548956883b107420f83cb1afa12da344c4fb033e12e2340c0ed03563a422f0c5e10775190634083090c8109ae20a826b0ada30844e5447b84ba11ec12f41ed8d1207b22f0c3070bc1105620a89a68bc30c3c2f046958ada04e421289b48d23002c37944158ada275a044c92d011214cc20a43b3858e0eca346cefd08751a2e42d86898ada12044da4681904215b441646698bf20522320c83f0ada210a31cc2c7091e0ece1c983b28c0f099c21f45e194de15b453d45cd891a2f322d4c5a91856122c44245a988e23e722cbc597184e11e44484597891611c444044b18c2a134a223c5fd0dca0ca21eac30916f50d2e19b80b2864f2c241878a60860b17e418e831b0b2e419a15bc08307250ace0148d7c826f103c2618136837b123c1d941379b02123c0de4037806e178418685cd006f0d2c01b813705660adc245883f091619a215bc64116950ace85d8f5f0e5a3c34159896f06561904526898b0216178a159caf30566042c1858a0a85672c6c2fc8b190293135437e4137806e18e41a58fef006e1a0485d8f5f0e5a3c344b7832b0c8229344c584c11ebe1cb4786832b0c82) (q (ReplayFast.packedGroup 6 0x11f459e8a9888fb0c1c6d742fd8b1e0bf2233c25519bd0f8618b906e852b031c07f42158b1e31120fdcebd025a38ea02ac58300aa0b6a0c4c215113a0c5444f40bd817a227a0a6c14d06160c244f5414d940e0c5452e40b7816e07ec34189ee817b0c6418689ec812f0e1c05e4037806e0f8404b40db8b0e036a07fc05504b9036e2ab826301061f4201bc0db1fde053433780db001e185401b80ff0b0e119a07fc14d08fa132c33780db001e18543b980370a4a06242c389f701fe3cf45098295005a43fc569830916962d345a78b4316a617245a4447d81b636aa233c5f70c2a130c22ec633089b0bd417f4295854e0a54167c2cf080110961dc8aa4882b162448a43d3927a05221b2ca6906122c0a0c4c5250585036e06d814f8ade062487f414994020c2c54040db829a003c30a84250b06036c070c2f50341036e21281490c2a003c1b282f113ee053429289350ee6160c509802d1e1600f406d87f5093e073c87d8ecc81b70cec5098d911eb614942fb87730c1e3c3c06d85f101c21fd40e78ecb0af225840a7436586ca1092135c0c720d50526212814d021615b41e989cb082a27042ff8487029105360a6852507c219bc87f844d1336053429283e10cde43fc2268f3d03ea003c4b185ff04d61fda226c56f13723cf40fa800f12d217fc1358804888f28cc1a1443d864a32ca218c045106910961f0856f127a43fa211c615170d0f861f0814d0c2a00f453f43fb91ba251a1f0c3650cdd0eee30a803686cb09d400790c8829b0d9430a839109a6003c30a82f504ea05341dd43d3801e259a1c8c615001e15b401b438b86120c5450c43658bc615b419fc937062a2552196c95506030c5c45542e5870a307a170c3831ef10b76021804702f50b3e063825e80af103c2fa87730a4a09e45c5805681cb0c5c48c406181ea03dc072405780c20e1402b40618a4a44242a18f5500c10b0e1c38f78817b132c2c284ed1dde03d405e426b81e2121413542af93fa0c2c53e429b862a0c2450d428f97b23024245887284d7186c39786df0d72173c161423b86ae1e2c28d4217861225ca007c00f21fe068c2b7866c83c302c40d3c0a9055d068e0c4895882c302ac5b24097812e18547ef89a2812f15bc2b389da80c317d43b985430c5218c430340578a4a0e3434b400f80ae003c030809707ee15fc26180ff0c2a00f41fe808b0bea284c0b082f903430bfc47c4161854e18cc7e08b3881ff006c1c680bd03c1025e007861500ae00f40308097047502f650985f50ee6150c2f585e50bbe181a04bc3fd0afe284c3b98525012e02cc1ce840f091e0f1a030c00f0cde185402b803d07ee03fc2bf83fd017a171409e906b00c2097a09ec3d30a9502f6007866f00ae0fdc07f857f13ee02f41b285f50ee6071c6178e211e5a155409e83a081ff069c02b40e78d3e002205ec21b20d2430a052ca8d060e29d204bc6110b56085c2ae405f833a0cfa007c097001e185407f805680ab41ac12f400f812e0684007861500ae00f42bf8055017a029437f80e705a61f040d185eb141a017c3e2853f0879017e2fc80570a9607841b98797022a035c87d8c890c36058402f872d11fe111c48040e780ae039c0f680570afe34143b98a131bea15141c6913b1b4243ec166829b0f823b820d1c57f1bea15141c68a3d0e9e03e40ca8a3f02350656309840f0d4902f602a80570afe025c07381a1001e185401e87730642029416680fb0dfe0a6c3e080bd147e046c00d874f0fa102f608b8f4e814b015c30a803d012e09aa02ac0570afe025c0d0800f0c2a00f42fa84650942127c509861304d60a3c16680550f8a045c08a80bd086a14fc19c847d014902f602b857f0ee6150c2bb8ba703fe178c2b380bd034501563b980551bea012c89d819505d501562bf85ed00a90b3618d834d218a3c42147c57f0bea152c2a28435193d09ae13a823b8476178a02fc567034627644df89c300be26ba11dc56712fa0c3445641e18ee6152c2a2838d174d070e2f682cc80f71dcc03d40e78fee159c400400f812e015c2bf828f001e43ec2fa81c30afe039c2a141c389d2376a0cac57f03c241a4605820080ab14a417590691a661712007c28f0c2a015c01e800f00a901ee0168ba7070637d202ac61500ae015419082f9039e1fd4766400f8c2a0a3c02b80550642184c04b803d0afe17d43b981a101f6003c7af872f0dbe01ec0ca8117022a0b3c16e84e903860dcc1c1838b0a7e2e142f88155080e109445283e707f607340b041c38afe07b42a141958c2615fc2fa877303da37d41c1838b227608ec0e1407b8ee60cd419b83b4801f015c02a857f0c2a0c8430985f50ee609d40ca8117022a0b7451e84e9001e01ec17282e0801f15fc16e87730a8614a4135800f05cb0cd41da42dd8ee6152c1c18c62832b184c0f68195059b28f42a2428f8c2a015c2bf84a1070e150c2f2857f122909d66f8877318163e64049419585ce0654172426b962634cc1aa423b83c20baa0f6c527073d070e89d802d0832106c3be80e881ff00f4322856701fe22b20d1c567139906864ef89a6832b0784589409780ae15fc04b81bf00ae3d6c6c881a3012e015c7ad83830739025e30a8057012e3d6c6c8804b0a4a15fc2fa877303420654509840f16223c3c8a684008343025c7ad8d9100961dcc1c383832276) (ReplayFast.packedGroup 6 0x1274647810f1d46385c74d8e9f017e07e4184831e855f0bcc246865e836b1aa430a81b5055e19e2189cf3b22090abe2c384cb0bea11720dac2af0d5200dc35786ad0cf210841b286c306260c240da8afe8d87161c7034679829a0abe35486150d8600f4157464592ae0f641848b58855f068c01b85ff0c321cd432982ae851f0a3c1ec8644855f0abc184895712ba19e409342af92fe44144c2429b855e0c2418a829b1efa2872157c9571efa0aba172c93505c91b0e35484c70bea19bc2c386330bca3cf2154c4cb00a60aa460346c1943a441451146bb946a100a322c64517dd1ace2fa8c008d5f1ab405286a90c2a39fc33141a785ea069a356d0010d511aae4838ac48d531a54345c3170d151a9640e830d0fc51a5e18b830911a91a5644f830d12890c4e5348a6314ce255c1898a648d170c2445046498d161922341c683090a0f861f090968d171234341c683062e0c543f0468390160c643f1466d956e121c54f446988d22f2423c88608cc323f46af44b785a60022081c0c5020602ac11e416194aa058411e433d867a12dc2428bba89f313e45df848510c9193e24090b68aeb12ec25a41f383e617c21d1c06f00d6029c05783a283e707cc78540918122023c00d8c64845f193c807822e8a4722241dc88688957079c49944678086119a20fc583083d06d657c8af5036a198458043138a460c4a122c97312f209144b8413f827e12aa189c58d077215d2116c313091608b2330c3b90e8d08b623c890c802308b40084657839a0d62308cc2508f2223a227c611089d191e39f83670a5d0436016810d01ae118a322d0b717d119063ae8e8f1c5604947594635804a0e54517461b8c2a117c33041b595ee2bea0d5c1ab0c3606d448b461b90a206ac47d45a3898633143468710835f06bc3f643418682168c70c421388ca213410946178c2e304c6084617983a305460d40c5818a0972308c611181e0ddc1bd8bf68c230de41bd8bea83f707ec77841ab835a06ac5d041af912606bc42841598c4e056210ac58d0429181e71e8ecf02523b02301cbf504b5173e26985ce88b3116475e45e3980a0ddc5f945e186f20dec5f343b3891e06f41b083b28b9f12841908ef8888f02a41a1418183920c8c0bf906702ae111c326417f82fe060403c88b90799170e26983be86830d040978e8a8907203c5228483102d17067688ec31c81168e6388e248b4328fc3e6457797da2ff426f8bf088df291c52d4213842643ec23744b985b63a5c60544899daa391c0948ec488ef01241ca41cd815602c40e64447851a111a104c58f041111be23b848908de220a23bc89308ee30a224dc9b10772271a1abc58d1235069e1ad835719aa09fc0d34349974e44ec6d040119ab2350c1c384c90b0a0d2487a8043093624c4008445f891a11d443e4363837a117c4b540bb882202ec1b184b88acf33ac2958b108a6b155c2df827b17e914062dc85090a0616f46ee826d030a3eca222c06f00d6098221ec5211a2a14046bd442786122cc2210c5871451107e3c781c71ede02ca139cb9b22462e0c13986468657148429a8fcd0ba10c9e1b98eee845b0e1c2bb41278656405205dc41115210296052822d109d02960528127017502960528127091a0c9a1fdc37301d61392093c127016d0cf625b886086271fac23887e885e7219c23a8854824f0bcc093856685e702942468645024f029430a82f3024e08b41898421061e049a189c5ff006e18643968f0d0c2a0c4c187833d105a00f4417843d10650cf601b86190e5e1c3437584650a42345478c837303ea13940de8cc517ae15ec6d38827082620a41e488231ada0ee42228ebe86270c3c575882a845b02942468fee824f01dc052848d0c2a17fc01b822d007a18642ff872d1e1a2e340938cb3172108b6052848d0775068619d8dba814b029420f40bb906e0c3c40d40a5814a02ec187830714b902ee0528a5f06122bc2052cc0d014a11f401b85ff0c2e1cd43299105132d029611680a5006e0c4c30a82f7017617fc30b872f0dbe3fcc460881f034203ec54580ef084e336c2d08a8e834315fc0d043138bfe185c39b869307f60c3c18987e306262eac46442a981ee03d45d3422d8c2a00f405241658b0602ac154833304b902960528165203a0c3c0b240a582ca00dc30a82f7014a08b419e85ff0c2e1cbc382830f062623dc83e88c2867b00dc2ff86170e5e1c146cc8373037a0c3c0e785a31a720c0c19e422d806e17fc30b872f0e0a0594386830f016e170c4a58745129102960b280370bfe185c39686bb061e02942e0822d128905961fd803702c9172617f823682cb05942ff86170e5e1c142e4870d0a4235ec6cc81f506e615ec4c48745130d172651690171af50cf638290130e8a0cf22e1cd8d0a423204280c1f506e615ea090c11f0242369c6f641ed8a4a07b2044c0890a010ca630183288a4f18ac51d42e18a4e0b8216fc41305bd1666131859904c1044605f8110846709f4119414187a20502138c0cb1f09077e13881de8b830c1c40e457b8b7e15ec4e445a386263ffc46445678ace0c4c18387e48acf1f9c186883c8ac3123423a887e8a67007c042804921e91416841859d0e6910ce2f88367086629da27cc481091a21da274c37b06f22d5225bc481091a21ca258c6271aa2105c7e144978392131c896883488fb))))) (q (q (q (ReplayFast.packedGroup 6 0xffc212853103e606ec0e484c705ba08140fa83a30c3a1cbc07180eb106a05d412c8b3b11ce18540dd81f30a620e8c0e484c705ea070412a900a884b07cc0fa8a6b1b1a255a211c7230381107e8728fbd02e907160dd86150a620e8c15381c50cc610021d1c20303e506ee53f81bb052f15b429883ba83770a5c0dd8220852f0b2c0ddc8cd0312420c39a82970b12167419883a321061cbc38288cd1af607d40c482970e1a185429882db05b2088c0408b8307620eec6cd841f0606002434281ba883f0c5c7fb43a3919a06248418735052e16242ce86150746104c467830911d9104e22683028747420c466872f0e0a14c41dd8d9b1ff2231a113d0830e6a194c8828a1e8293420c3978705062a255c2908d7b029217e42c78226852f14c414b438d9e32091c2ff848b10750d261bd864e852f0a5c1c68348852f0a5c1c6c037071a0c5c1c6830d06ca07d41d183c39e3214844ab43a38bfe29721c6c03706ca07d41d186970bfe0e321d1c037117a17fc1b281f5071b186439787050a760de41dd40c3818616621b2c1f314fd0cf619e86a4844b10ec3468225087102ee25e80ba86ab104c2d2423b8c4e3d0450480091d8e18ac0d284fd08a209fc502834d0ee608ea09ec58702790156153805480af183c02b42b582ee05ec06c8a42838b071415a42458e0a35ec466422d861a227a0f9c03703e6300c1164221862e07e618488f083e708b403081f9048a08840f98337a1061cd4329910520ed07ce0f98301861225e2110cb7921061cd43298309044107ce89590830e6a19d40f98309169d09160fc8301045a0724184897f168a26020fcc3010cde160c15381f9046e042c7a180090636431478941f9866e0c04337822d03f217e41224337845a01840c14301866e08b4030830121061cd433a8317061223a447081f311bd09161848244866f08b419b90830e6a194c18b88b1220a22ba1a4c309062e238219bc22d066e0c244b84337866e19bc1168583069223e40858f43119a005418b83b9114d0d267fc85b1067b0c5c5b74337845a0184180431f8bfe2c7a116c22d12b90b2e469830d15090aa63088471091621fa152c0ab088e0d62116c037045a420c39a8653054a255c16590830e5e1c1439a865305510b2e8828ab8854b19bc116869521061cbc38285f903f2255c15282cb1562319c54f42cb8e8a242455042b585ea0d6a0fcc2db054e07e48338285066e107a154c745220a2aaa152d0830e5e1c3438282db0216088c5c182a5156e2ad43368668854b1d142124297918a0c34538422d80c22552110d10516ed07e60e48615037507ce2438379075907c630a8a14836b0bd41aa40fd85ea173a06dc5e10bc5018603085251e7a03f2030c00100c2036c0fc80b681a7161c06940db8002185406d8061007a00dc05b84210846187439787350dbe194c23e8bdd036a16e430b85950b1e42dc61841b586e6375a06dc061036a036c00080fd0746180415440fd800202da06dc061000202dc2c3854b0b0e10842638f4901fa036c2d341b5a00201820b0c3071511040e56583170459030e02081028123024423c847510c902462e6888480c3000453f40538b2a2482000c00100a6185401e8e7e80a7000402981f0805f0e341c2834880031854061802f007a0584265800108ca06d430a80610eb243ec109861318ea0e341c280f522762e9c1a486a30c520242017c02f03e3192400040c3800200dc30a81f303e2161c131825d000200dc30a832110e213e4110833d168a030c2a542218b0e17d40ac82b510060a5c32e80090ab507c600080370c2a07c40f9c32108ca419c110831b09a23c7427c41f18d060002006c4cb003603dc2d34001800207c400684cb0bea07cc2c3863308420ad414fc009069a0bfa147c309062a2032006c61503e200f40008291006e17d40f985870a960dcc8818f49001a29540398ad5051e0a7c152830916c62db45ba8b5d0dc62d4a152c70f157a2b7c56c86e3155d0a7e8568956851f364c39786990dbe0a3c88d8644801b161c2fa84c7039230040ac8527001a00247d3911483e718540f8803d00020a4401b83d31282446c11441f180020624029c587054a0a7c2a58b6503e20982000c0011b22014c33781618b0e1aea029c1b50002364429281890b0e097413180531b0a2d9402280c302c20e14879913b1ff602ac347839d05d2001c0ab80090d4e40a422d864c82c3440c0b04091856a027a000c001012207cc0fcc5870996034a0f9c0910c2a00f401b81f90c390186265900b1aea419c16582d505a21c8406981f30a8e17ac0308eec83e718a42fa838d0a7a07ca14dc29b18e90bce15a8008853702841cf41f98e6a194c14d83d2800300040488615021f00f41ff40db94a2152a048c189005f161c12e854b13ee0582002c1cd0479000600080db0cdd000630a82f3063e03ec2c38629006e17d42a385eb0bbe1a1c000849d1d623f8c647810e800306d4179831f01f602442a385df0bea18a42c385eb0d0e0d943c28ba7005e3f8c07d8037000a043c75080011d3a3a9405e8309062e3422048c2f30a8e177c2fa831f01f618a42c385eb0d0e18c46bf809103f212ec277436588920f0a18fc54b05e706d42fa8f4905e6131c80581c920ce445416582d501fa3e9c21888d885e7440c0c4858702c209720fcc3450c2a) (ReplayFast.packedGroup 6 0xf41fb857f0bea142c07f400187ee3d0c2bf85f500de01ac000826107063cb2000c3f7015a382c000857f055a40241ef85c4800300f4053806f00aa0064011820100021e02056c0ad09f902be2bf8f2c804b0df42c583f71e8615fc2e2806b0bea009427783ca804b02bc01280230afe17d410d8e6b1e590df61be85f50afe3cb41fb8f430f1600221e5c50b0f590df62c5857f0b890db61b683759eda0e7a07fc44719ee03fa159c3f706fa0dd42bf85f505662d9c28842b386fa0acc28a437d883a0dd401e826a856742641e5842105660df228ac5f506ea15fc288c3831e5d141e2248bb6883b15fc28c851719550dd62bf8375191a17d40c685e50a290db61cf8f2706da15221bec5170a220fdc20e857486eb0df41ba834f0bea15fc0ac83f70a2e111a1bac57f0bea0dd21efc0af0b650df62bf85f505f20dd617f8f2e86ab21a470887ec836f17d40db41f79286249c0fb8966863324fc6ae41c5838a1ffa186c3550d35018e063806284e700dc68a42138b1e3d92067c37d06ea0dcc2648833105614843a983df1ee243740208831042600dc84184250e5e1c342838529076202dc3f180f906320c3406782728a53352c33488288a0f010406c816f01f10f7e2648e2307be141c2f384df09d5141e26490cb093e0d541ce430b90160c2c40e44ef87063642140c28113c1067e224819e89cb051476542818b2a163c4ec40ab81560a04420406387d6018c64d44df8d1213da254c48f01f5122e1268660843f145c28881bd081e0f9410f8d890b4511f625084cb0cc9037607d80f901ba10e20a4c739029111d606b855288e7339c672863288e317d486b446b8c1a422a22ec8a5129a03b43fc445b824a1982226c2b1089317942c38f3d0a860f9c1ed838380121a7c7e882fe86df05fc191420b8b0e17d4043820b1e3e179429385428417021c2668449089a00a400f83830416272428c836f1b9a169a226c449010e161c2fa8f2f20f62ce2224d039010e13342c3803d1e0230ec83d82e11e6a00221e7c3cf1ed1111e49c863287e70fcc5be4423835a141a16ec1c9098e0b6416e815287e70c2457242fd939626f41f989d3139626f421186f91e1a0bf44e84423939642344de43f388e61ffa1c6c5f50a9218a42f8429d9fd60b7414e838d04090a7621182028527007476e41518ede01ac0a84277894613da10cc2dd040107860f0901e83a700dc7894051805200940158627000e074c2da821909c201448158009002a388419d8f750cba290c0348157068a38dc75a8f6d047e09dc146876f0d9a1f3c2758fe1174a0fc435b42778c5217120e9c2ff053a111c0e9809d0b25074e22384e1052609dc028802b02ae40ac0048015067619741a783f300263ad41918ba503ba15cc7b6817f047e074a223c02b19ea40ac00442198c52424450b8218887707d40f9443185c20e72212c037200d10665518309168d0f6601b8abe872300f40c441ff83fe07f401642db8fe60aa618487f083c7260c4ad40b78a620e4405b412d809601142cc40b7816e160c0f1812d099617dc154861d0e5e1c1416d8373149e10fa16dc53b1b3207d44ab81f321510aa62c184cb0bee119486f84e518ea179c1b98c010b523c1c15440b7825a14c410181f3016d078e298812d17ca03dc0f9820304b208140f1858314720e7431c8400825b0efc2c088e6825704ac0968e3280e70dfc73481f518160b6c16c858b044601cc5738c6907b10ac62fa8418816300dc30c40a9816202a4158419382f6064c0bc44198b0a3c52209cb8f1206218c3408aac87f70e1c7774071815a189c27e807100da13ac35e87d2834f44ec01684190efa069a1e1c5870a5207f42a443c189aa3d5c7a941938326032214bc613052d069e15d81a6827f2b5c4688a0315762a0c4ab8ae9027d0eee7a88f52871b2cec88a431f8d621372182c59518910c0e07a817a838b07143f74297857628aa133c0a105bd08a61bd8ab0844f11ac541831711dd056e0ad8a0306162a0a0adc31502b507c60f780c4838b07dc3f841c189be12a20d3c41b078105c6037806b04bd0466036806f00d6358413040fd803218d2049c0a5001b0a5c0dd86150a62070404985f701fa1624006811902e1003604382a705b2042c3ec81e3001a08120b8c1bb038203f402d84050fb2155c0558fba81fb024c0dd81c101fa069c2c083031bee3c840b882ff069e3c3a0b8c581099a3e7c0b88f4107dd069e0dd80fd039240e2093c3e507ce149c60041198b86300207ec0930382185420981c50451024e0dd81c1099a049c04380fd01260d4483d87d90aae3c7c5b581e302322c82049c127034e185429882f50126173a0a4c25904cd03f60dd81c1024e18540d380fd010e13340bb82a70f822dac3ec4127834e08a40f8830512820f4c0a48227024e0532182c1a703e207042c081bb034e133430a82f50942371453c41c592822d141e941a7838a06ec0e086150a62069c2e18f1f05930bd46e541a7838a06ec30a81c9034d07161fb81c183e607d40dd81c108ca0f0c0e282c9060a171c30c872f01c60fec54a43059e3217e42ff838d164d0b2630a82c8838b0f0c0e086c9038207cc0fa81c50a621194182848107750c160dd831f1e32148460d8305182d0c7e2fc831e878707cc0fa8a6b07850966015902281fb14c407e41c1838a)) (q (ReplayFast.packedGroup 6 0x2ae2fb85e9086a01f42488055086e05ec15c80ab025a18ca09bc2bb0bd21dcc017412d857235ca055c5990b1204da03ec05505720214024804b008a04b40d38631092205ec09b405583220ae40cf8085034e124416385ed126a160c09680550516011c05582a703550156020807d010602ac0e6833300a9064615c819f032202162078589010a02d40238598832306440cf41a7881e1a3431884cb025a31e431f80c2833f17a42fb819f091e130c10f8632833f17a420a82b9034e067c47381cd06660814062419f8b0617a40cf41ab857217a4309840f0bee239c23d81cd17e9069e2c3877305760ae4509802c826f0d94113412b854e0ffa011c2a90045008606f80290036008401385f50a7e069a086c1ab035d037e13780df08360aec014801b0042009c309810d05f61c2409b823b025504de06f82fb00361c2409b8feb0e9e150414c8fbe826f106c15d80290c262ce4095c1b71db1037e014801b0042009c309820108ee34440e8810d01be18a411d8b3913d2197423d809e81bf006c2fb81150c26132414d820700520084013810d08360aec08982eb034a04dc10d833505f2037c16d81d30255086e08a8021076a0b6c095908909a504de1a782f9026e073a0e9c1a30c6e15ac0a3412b891204ac0e9420788360aec14b82ff022508062fa801b057600a401080270c2603ec1378387021a07b482f84331e7a08ec04f40818b12098c23d808119ed077e7ec87f083a7389409a8eba838f071c2c884430741071e844894f061225d20cfc41507fd028e1c78395008a028a0c8c2c707fd040e6c083fe81770f941ff409185fa275a02bc0511671006687d821b003200dc0488313038d006610d8103047e081c87d84c30176148404982c500ae119401b80190bf2420c2c78abf1e2e1cbc39681d30e0a1c341958191068e077c6b34019959e11e42fe80191116186478c840d0c45040e05d810304860242081c0570176040c4fa8479102a28dc40c4103862a204a05dc2070176165c05b8103017714841038465006e130c05d8c2d0c323c64397872d0e0a0cac15f8958817702ec13985f9012102ee1fb820106f20aba02bc20704360874232872919122f5c1b980bb01b2080424680910bf209cc22f819f070a07fc02b8812843b086c01b820708ca10445eb8f2906e608040488f0708bd086e2b082018cd611e420c41c788d2000430d40dd9d6e38bc0928e9280ef255c01b8d7a80630e1c008844b008e0372011c8451092212c0e3870d0e0a17e401b80231af607d4018833d087a07cc03b402384020cf430a803d004508063f883091085008e3f880230612211a0e3c5f9006e409a06ec0dd088106fe17682fe8373189c3b58adc833f112c03040ef88ba03bc078889e819f131c5db40759bde0fec27680cf00e9060631383ce82bf03bc21141558baa1df4314862b1676086412a8b71033a189c85782050a0e24e209fc181201504de306856481ff189c02889fe81e7003c84140ed8602254a057c9f70b0e02bc067cc0b04ea0a9c2c385f50892067c17a873d1bea0fa42f585df17fe097a057c6ff014219743e040ad8ce6162c60540ab88fa073a053c9e1050211fa050c2a7059d023e57185ba80df2b0c7a54057862a1fc2018c28f0fe1006603b89570a4200dc00c882f106617e418584251a2a160c15381f504c607cc1fb882118ce033c4124023806e0c4a00cc82100461cd43298018804715bc8418832803315bc4ab9105106500062fa857f02b2000400c8e0b220d0066000857f0bea150c2f285df0aaa1882000c03d006200041fb849b13c500062bf83f711b600c400082b30046006403780fb01e6385200cc57f07ee236c018801901e60a0c05040198afe0fdc46d80150031008e2bf83f711b600c400082b30046015c50980a680af03ec0798e9480470fdc0008031004615fc46d801500ae0acc0978129026a023c0df80a181f61274756408f80de03ec75684571d0d01be261848f0a35015e431889710d222243f6883111360ea41d58a930dae1b4c37086a10ce20874194907910ea220c1f98057026d008e05082b30afe0fdc46d80ab1da6390c03780011e0a0ff4018802313ee1f0432e80548047023c0118e7c81430be4050402386aa008c09781351d5e12a478140ab877e15fc2fa8c01015e0acc1fb803101560efc2bf85f5015a03b470c8cc901f503b671980eb02be0d040aa8e28815f0fdc01880ab00020acc05780eb025e0d0476b806f02aa02b476480ed10dd02be03782b3015e3a6400080fb0986146c137848f1eb60e82057c3f7006202ac1df813500de3624261851301f63ac2056c91f12260ee4482406f877e01ba050c57f07ee236c0188001056638f47678ef7015604bc755803d014102ae29188968143028407d80a78986146c247839c806300041fb82b30afe17d427f8061006e0efc053823f1f5a02ac17c8e3d1d9e3bec0c2826b00623aac47c80fa806339ec0188ecf09ae04bc0dc40ab8f820a9c1358fbe814f17d42bf8037077e30040c44075808e3b82037c57f0d6500965778544804712bc23780750aed000600084fd0bea0fdc7a181a5001202ba00cc5f519910006000801907ee0094011837500c100967058001007a0fdc00c802509a2260c09f402389e615fc292860f171216ac05585c480330ff470584f3038e) (ReplayFast.packedGroup 6 0xfa022c0ef05b500be017875e80830c243d3403f8f4a0c243e4402f8be60f5c56a402d866a0d2a014c60b000a0bd4265802d005205e40438d8105fe04b2016c045005a182c002803f05ee029419d81451c763bc4017866b112e226444d883907560102017c33b028a3bc471d81fb026a0edc017403f808a132c014803f0bee153c02e4045807e08da020c605041100b6247803f046e00b4473803f8c1600a42658005081e00fc247843700820bdc0528145034101062a786271e822724200403f9aee189c2ee8f4100123dd4863833b08c60f3403c823b0ede3b1c0c381570c9a08aa014c4cb005205bc0b5803f0496149c022403f805205bc07a80f700da001420785f70082013c307852b05fe0ba415e81e503de14d413085870ca200fa027cf27007f06f401f802901ea08c41ff8f690829010600282f4807f00a407a8005007e0bbc2e440298082013c0148055007f042c153803e80ab360402782df07fd013e2078eed09962b446c0804f00aa043c1c94055800a01040278055081e132c5688083214a096c5b581b480ab3604095404f8082132c56885f70b12082c02782a700f9013e2078ba9010e082c2c490eb0aad010600289c5009e001405284cb15a20bdc6c0833b028a36ec2b180410b12021c66b8193125640143ec4041800a0cec2658ad105ee103c0ae823f008239e422c8cfb1c75013e2658ad1014a0bdc6c089c505be27e40b6857903bd011620a8bb70315010e8748262807f1d04333402f8676139200ec24f0cba195c11e4007952e0d6a002c5f7081e184c017808b003a001402a804f04b212aa002c01d03ea022c02a802f0c26103c2fb80071b42079c01f82c70096011c852804318f202d47768631008a0ffc1538fbf08f600143e0404588ca14745ea800f048e051a01fc40f0bee001c04586130ea20072003c0070c56189c00e82c5081e110c1cd8f41167200fc0de843f08723b1c7ca84570f0e3f841e6859305fe13ac03c82d107e2035407384e11c42094c3958e3702ae2e9481b403f881e007431590a501160e4c59c86271e820bfc16883e701cd007620785f7003a360401f806b008a3dc421f862b04f212e41ff4045807e01ac0458055003a360420785f70736011426480b50b120f9c0a9807d8b8618ca022c393008a0b641ff406b803a3604207806b0c62160c05d843e80d7015400e840f00d63bb47b880d080d700746c0805500d613242658435039e0d9408682f91d9a104c76783ab1c5901ae02a85f7167d010615b8eec807f00fc20a808b00aa013a01fc02f003a36040458613081e17dc01f858300823bb421f862b1b4201f400f8a4917ea0312020c08b00aa00bc020804f81120efa020c6130bee191c6d0403f82060076045801d0b120ecc2c1802d8b120ffa00ec01d011600bc309840f0bee00fc6d0804f005a07ac089852e805b013c017803f1b4200b4020808b00aa184c20785f7187e0bac035852f0aa2020460582f88103022c0de83ff0462016c040406b805e00fc6d0804f0a5a0e7a027c02f007e184c2fb836a807f00b402082c50886137427383cd007e013c035802b06ba1664829878700f236dc06a867b0c8607640ed81b109c101ae1cf83cd05fe189c16284430a9a3d0400482d11f2a1384710807903b2055c134880680831114045802f081e10dc0998361073e0e4c020862704762ce412e82851d8e06941fc4041881e17dc6d085670492037a016c445011600bc309840f0bee0454020804900d60d9c1c9802d03de16fc042406b8c4e3c8c0644041881e010431584570871010602081150c26103c2fb806b099207a419c80ab01f101ae03580c2808304542078dc908a6010404a88e701930bfc6518008812b06f404c84cb022e184c20785f704c2098c13d809517ea05dc17f83530191010607b84cb022e0454045802f0c26103c2fb86270d4612c42598ccd20c604040f78260803b007402040d186ca2f52055c4c90a6501060208598811700bc04581ed1b41022e17f80d10116123c02a802f0886042400482d1089202ac0738e21020a055c1b786550c99042622486271e850346045848f0892189c02a802f088615347a182ff058a002400a82d305a202741e684e102ae09a40558fa11f2a0f0c03c865d100e077400940ab85fe002416884e1002a02740ab826905a60f340348627058a0f1406882f9069e0dbc5d2903707e22e54275408b8c56179422486270b0e00bc20781950872434c00482ff05a60b44099823b1d8e06940b88fc1021237ec172823503fa43e2042c0df01f101f629784ab00d700740f840558922184c310402f80aa00bc2f68e3080ab0154035802f0bd206f40964055805e0aec15c805480d7103c03e82b9040a429439c802f037a01aa03ec02f037a0ae4207807d087e030c2c183fe80fb00bc0de8631088a01ae0358a490b4101ae318802f037a0ae42f48613081e17dc23d8a4917e901562648589145e02147b8802d01f20da44e4402f80fa0ae415d805500d600b42f4802f04b202ac1c083ff02ca08dc045412d846e0ffa055c07d05720aec02a806b005a0e042f4802f081e17dc24784c3044a3eb403f840280ab01f402a82bb081e02ac24783c71b020d8c6ad80f8815702ac15c82bb026e04b41ff4137826e0ae4145807d040904b620784c90b120c346a187390b31))) (q (q (ReplayFast.packedGroup 6 0xd4c16b809d1a9a342c011812919150276047809b05ae01ec1a985f50be6003c01180950016080c49f8d2b19de04a4635409b811e17d42f98dcb001e026c00584d2813717d42f982030631023e04785f50be6134c16440958bea17cc269408f8bea002c10185f3011e372c6ae8037127d023e2f982f480f7023c04a800b00f5025604a85f305e217d41018d5d202e07dc88f8941064a36e204ac6910151023e2e985db0be6023c13f827d2261023e03d800b20e101ee2f985f509a60252029c07b0bea17cc2af805300f6023a04ac2f91b95023e2f985ad041a3822029c07b006e16b47048053014e00dc2d68e090bea023c04a8c40811f00dc11185f70b5a382430b82910c5e18b404980190e5e1c1438689d91b3224245c1837301360ec412883ee80a701ec2fb80370b5a382430b87730522367c029808f189e312c2fc89ce811f17d40478095842a310a047c5f70c2e00dc04980190e5e1cd438286531212026c04e8095011e256204ec0370ae2024c00c872f0e0a14dc0fa8d9906e61c342bd8a57062a2b8204dcbfb07b22fe204ac0e5062e0d5a029c0530b1a068a029c5f50142014c3e68093006e255c18a82c51b3e09f41178d8680a7255c18b805301360252029c053123902562fa80a1012a102c04e40a1860a311a04ec9570bf600dc049851f00321cb42e882bf1e31025661a8595186501ee03d80950be6002c2fa820301720be449f80cd0ba6176c67e82e3014902562f985f50016080c151807b0c5e174c2ed85f7012a0274011893f18d63574693834d1a560bac0978135022e333c6b480fb08ea362c6b183b5089d027600580950bea080c0078d6f001602542fb809d0582253204ec00f001617d40e28485074617cc2fb898d1bf902562f985f504060bd46ae893f001a0cfa03dc27d127501d60e385f30aa901b62268421019e419c233806c80e30254187842680df09540f94055a13e028a012c00d0659007e0378a96802f0c5c0b4809c8027004c00b8025000201541558400802f005c2bf80130386007c0e38025000217d48878499069a01c42928b39039501c600b857f06d9004e00b857f00e2183465f8621038601d400f839f088617d42928013039501d601280170afe01d46c1823280eb01c430680170afe070c01286f300ea1d3c08d823905d501d60388025000211ac1fd873a80e315fc057807101560632038c025000214fc177910f05861cea012c1c70afe005c012836d002e15fc0e185f508623d146c885250e160f6c1c181ca804b005c2bf80251b063d146c884911ed5015604b8074804b15fc2e2800116bd007e00f8f6d14260b843e8401783da005a010c29504bd005e2fa80170042189c02a80a08043005c05a8e31000200841f184ce8043161c00e80210e7a0cec22480fe8043005c000846b016a005c2c385451c6200944fb802100f6028200bc0b50b0e1514718801d0002284c30582c3085a37dc05d80170e7a18842cf85e900e21df41e4843705de07fc25b80e8817738c421a8621003a189205ac5871876082c0128e3113ee00740008701016a284c3058c1f0ac6132c0cd84f709d60f1432583c90b960f34004812312da0c8a05ac20b0143161c71880250e8501ae01e8a7f003b01ac4fb8def054e000401e80a1003a04f2050c587054e097c00085f50142112438b40b18932071a057c5430157177c88c409d8a12254a04ac16114e1022e31382b08033022c00780188117022c002800f21062502045c00f210613e430e4089839230040ba8b3b043100be0178500810b00bc0884081805e050a03ec02f0dcd01e601786b680bf00bc7c440138a9a0b144f4859303722ce404e80e709c20b4c0ab83cd04d2017c03c8187100e19340eb81dd051a16bc4db801280bf415c02f836f0c9901be39c811880db161c22482f280d30de41144065892a071a01cc12f030a059c67d803906220ef202ac4bf065d013e73a904e8083021c41a403f87da35840bd80d90aa500be03e8055005d006600c861c805f00fc017804f01e60102027c02f009e17fc2fc87b0809f00fc058802e807f00fc032872f00da013a033c30912b101962fa872f0dd60194034806706121dc2035c001015d019e3e387cb0afe00044bc8c610f762b543af403f807e01ac397802f001a1afc03787af0fba1efc0328067170101be040872f0d7e01bc03280670f261e9c5c0879480df01bc39740818e5e0204386806700d231bc3c883150f4d020609d878c80db1c345cd806c80d701f4035895680fb0c243bc406f86121a6403783170ec101be1058b9f0f6901ae020802f00d2019c5cc80f2805f00bc035406da0ea1f0a035c7130f3201561838794809f1efc18487a0808301043e5403f8f660c243cc402f805e00fc02a806900ce013c313878700260054828818080ab00bc01f80550ee2071c23285f307ae0564035874b20ba1d6a035c0f118ba0c5c3b24055805e00fc0e384950ec61e6a027c3d7226900be076802f007e013c035806d00aa01ac03683d7062e0c240e3806f0f7212443db406f838e01a4221806f09321ea43b081bf11cd01b60e3846500d21e6c248904d0f3901ae1eb81c708ca0194034806716fe1b7437783730cfa01ac4ab8b9b0f4e1e842be8f450f4501ae034806516fe1bb4370910b00ab0c243aa404f8f3e0c243dd402f805e) (ReplayFast.packedGroup 6 0x10c8288b2b0b4d008e315835304aa05540bb40158c56189c11f8345069e0ad41a68fd1083e0dbc03f808704a6055c0ea90490c9a2e940a884eb1dc616d47a1807907e2005200ec01d04160ffc003c4c70392001c00e8bb704161084027806d064605fc01182552016055c09f864d066a16ba011c4c701a6001a00fc6271e860a7a003c01f00ca01041c780070272139a003c4c7000e01fc02e8036803f001c00f807f1aea0bd4011802d20cd008e00382a704ae170c018401f898e402c17f825700a9001e02081c9092e0b7473a801f0052046c003806509a60bd43038022800f0724263849702ee3da441a8d7502e6001c54b906705aa0cd402c804c803f007c0e38493033220d200fc041098e072402f81f3071e0b7473a802309a6113c2e08ef5083e007c83340639c6a090471c40338a0616e42de83f504da00ca005c00b0111018600581a880bf002c14e405d80163a0a02cc00b029101360058602806f002c02e403580163c7a018c00b1801005e00587ac802300dc0c486150022013401a8024802300dc00b80250c2a1324133801100620a4c31f842f05ea1ad417f844d093e06dc1cf4055801618ca01bc055009a009430a8037006b00d41ff40378c6e00dc02c805f12ae1fc4246821312b9017e02c8037029a17fc1848619062a1cd432986c080b301341e94055812e009200bc02500c20fec0128061002e00dc31b8055064e0a8430e87350cea0eb202ac00b014a01842c28c010392179c2ee85e50bd2049c1c64017804a01841fd802500c218dc02a8481009a16142a58373006e233430e872f0dbe42dc02487370d2601642158331002e187439a86530b72163c11088d280b3022c03040558c6e00940308055054211341f04055809a1aac466805512162b2202ac0370425014e25f8048809b0094026861507210136012861500d50096052800d004a0e2c026403f801630040e4803e804b009400689d700aa003430a805905ea223417f8053005208dc04840538c2a18dc1c784a11de6036c02983fe80b3002c30a82f505fe3c7a019c5030a1200cc0c2805e80ab009401b80550082131c0e4805901d62c1c1af806f0106402c833831b063a119403182cd08050166012803700aa420c39786b900820134006830915fa10ec82240418016131c0e4858900823c7c04385b702b214cc59d82050b310156026800d07a9014e00585830cd22b54024404d801a2552025c01307fd01264a8830912ed011e060805e80770dec31b40398ade18da01ac58701c100ce0d985088017002c31b803307560122019c00b08ca18dc0198c7d006a322a019c00b0bea17dc098814b18bd002e00580391905002e019800b0bea17dc01d80391b5a378c1c788a906c225941e88cbb08ee427c6818ce1009635a201dc637075200cc6fe862f0bb23d64228850d09bd00e62fb80330be614342504033809a00ec019803907ee18dc2fa85f7071e011a01cc04d0c6e00ec01c80478136016201cc07b009a011c01d80330b6a002c31785f50bee18b41c783e706c2441c1e880fd08ee427c02a807d00a632ec6708429007209941388d4480fb35a40988cce80f7013431b803b001636b41d58db4809b17dc2fa804d0be630dc019404d807600cc0268fa30bee17d41fb8138809b3e9469e808119fe04a404e40478076011c683804d010237e2026c63700760eac70140479c06002c6d886370bea17dc1d583a91bf237947d288a906c20e3c6a48cbd213e0f4409480468097093422d4047891635aa01dc5d30bb2011c0258c8308c600ea025c465006617d42f985f70c6e3e8c1fb838f18fa31dc22782f5001e006433f83ae808f17cc2fb804700fa320a023c00b18e617cc2fb862d0262317c06b91131a1a316c1318c6b049a120c31b403b8be617dc1414035874a0ea46414033812a012c0478047001618bc2fa85f70c5a11947d28c8b009a36d46b78d4d017e00d403d8de90272050404280fd00760474019812908e6372c8728d0a807715340058db50cb2196c7dc90211f6a00ec6c38cc1051215640638fe71c1202cc6f9826d02fa2da2042cd4d001636d41d08ce3073e1a7422b8e03005637cc685845516260fc409480851b0d01ee0058db50bea17dc1c783e700f60f442458cc0811f012c6e5800b0be63e9487140818be617dc03ec4570939014e31b85f7054230e2025cc8b1bfa0126317862d0c6e026c3848049026211ca023c04b00a618dc00585f50c5a02546458db5009a026c05f80590406096411f839f073a1534221845108ae380c685818f008e15646c3807d07e237cc7f38ff104bd01f6134807d00be0b141a282ee808f063c0058db5017e013431785d70ba618b4704855d04da0fd4023808108e63cdc09286fa8097012c00585f50bee18b4101825916420e5c1f3804280a702546e5400b80a617d42f98c8b09a600dc0058203127e31aa029c053220e023a04dc3ab074e37a2047c63700a617cc2fb8283093a01666f183a91bf9011e023805880f718bc3168c8b1a9a37f4097812908e611d4685405380f6023c2ed809b0ba60284171835300a6045c31785f30bee115c230851b06421dcc6fe8f4d0129028603d834d18ee01ec1a8834d00a6115c69b85f31b8604d401140538136023c03d80530ba6176c173834d095902762f980228137023c03d85f30136)) (q (ReplayFast.packedGroup 6 0x3e2f7800080171a2c000c005001a003c008838f038e007400482ed002e002c24c80010fe2253c4a6895d1286006c0178bb701790046002801d05da003400b80fb0016071c24c80010fe2253c4a6895d003e250c00d81071d0a2c3408f8b9700210076002800d002e03ec00581c70932000400e8ea9003f003c0068370803b001400586090e65005e002800b001a071c24c80070711003e002800b001a071c00784cd002e1fc424c81c9003e0bb4004812108e200fc012801d0b81007e00282ff003e3f9200bc009000a003c1cc81a2802b005401a400f8312005c262800e802f0014005800d0161003e002800d01f6003c31d400b800a071c22b800b0012005c00580051bde008c06682a4804700140e3849300460d6420280051bde00240e38493073228fc52483428047001400481c70926016c1cc8400803b00344a6803b003a2554238894a802f00140e384930dfe0e6481c400b913e00143f881c70926005c006894d039a254c06586ff09c625740af800a802f00143f881c70926254c00680fb0682005c44f81ad008a383c02480dc802f00140e38493001a008c1f283e3002d00960238954802f001439e80098012003407d800f801a01141e24009800a17943148def0bba167c004854300a20054101859307622ce4842809e80130014013862b038e1db42c984eb0762129435e80091d022cec842834f002a086404f400d800a37bc00684c900490036002800f001a01946f78017000a019401290cb080a40e402d82a4804b00140328a49147e1bfc39d8b34802f009c3be805104ee084435e400d800a01942658def004a00341188a3f00260134865820300ae421418f400d800a37bc007800d00a20e72006c00511ce00a46f784cb00ca00341ff8a49002e2cd2006c005001e019427d802909960f741f5800d02ee0c0c0214029800a003c012834f038e187c6f7850f001201841ce4025800a182400783a080470014025838e801b0034011400b80a6002a00dc46d07760a1a00cc37f07722a4c6349122802300bc01e8040801f182c007860b00520042005c02b008200e410740038b060092000c00100660112000c0eb098e20d40e48d75000e05d400080c70032000c314905b0c7a3da4004801b011a0fe413f800b1d69000e0758001106a031c01883eb0805000626380eb039205d40038835165a000c00d8001002e3e9c00440018392131c0758835000e0fdc3858b3707fa00040ba8d750066419c0168b6b138a04e416d86411f1e037409780628067019400240238066008a024c3a90c6d011e2b586368087128c7b34041896a012201ec4f1009100e627a8048806f13040244033897a0122017c4bb009100ae20b8048804f189c024402580ea001200cc19d03c1001600281e2802300140ad400f800a089a006c41100910016002802503060094345800f001a13fc30a8637007a0a840d1814f001a009430e87350e6e194c34983090eee261418a85b90b7a142428184d909b6166c1878046801f0574012800d0c2a18dc0088487001e006439a87370ca61a4c1848777007a068c18a830f006600ba012c0250c2a1a5401e81a300720cdc4ae4025800a2552006cbe5001a254c3378945000e08b2006cbe5061219bc345800712f10016298802517ca009c0f98005001e0064397870503ea14ec1bc8636800b010c00680190e5e1c140028569004e07cc0fa8d7b006d00160158005016e0102026c015046d01060138040800b009c002804180ce2d6a002c1bb001e009c1b281f500321cbc3828d7b005619bc0858b59009206ec00c872f0dd600ac3378005004e0c2455e8ab303822312015c093001e010401585b105b500ae0158043804e01c2020c02b203100de83a8b58805718dc00c872f001e009c0f981f5152a01a418484e8804f00dc8398037062e024c00c872f0e1a1484337800f0e0a35ec0fa8d9906e615ec31b907d004e00ac471800511c900ae1848036804f00dc04980190e5e1c34382800f0cde00ac01380410a4236646bd837303ea15ec0fc4041a0e600da013c02b0126006439786df0c6e10242fe8027006e1cd4329870d0e0a003c337830912fe10f488288ed02163fe2015c317006d009e01b8309012619bc020800512ea25fc01380eb012600dc00780190e5e148407180490e5a17f4206802a804f024c00780190e5e1c14021802700823e7c4bf8521012619bc0028975080e00dc04980190e5a17f4015c2bf0ba1009e3378093001e00643978037008209142648589010e00ac16f85a721ea009c1b9859903ea2a52015c08709921c142c480eb01c607d42cc802b21ea010e1b98d9912fd010604980190e5e1b7c31b8049069200dc3868705001e19bc5b08b630bf210f47fc40378126006439a800f0cde16244ab803700820a9c05640418126255c337800f0b122564282801912ae19bc007872f0e0a36641b9807703ea1c34290857b059500de04980190e5e1c1403b81f50e1a255c3378521001e36641b9857b14fd008e2598048803f16046ba8c6d2016065c13f83f8803b0ddc31b4015802a18a400e825d21a2155c1a2815705fe137427081d9003e0dbc1ac8ba50c9a1ba40b1401f8c4e0d3c49c401d802a007c82c801c803f021c00f401d8c5618a42cc8b3b02ed005617f8627003a005400480990046002431586270c52) (q (ReplayFast.packedGroup 2 0x6246058583054e00842c58223002619dc0394013800a005400381a300260cb200ac005000641dc00082db001e03c400381a30026071c00484650cde302c02e858b006e0ee400c84a7139613544eb40038002001c0d183090a7200240014011878200da007c00d042e0002003c00f001616d4003801507fd) (ReplayFast.packedGroup 1 0x17ca001400381c700120004232800d05b6068c007800b073226a44d980f1000626ac18a892f00220172007c00703460f440079077002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33243 : (runProg 6 (evenMask 217) (s33243,get4 s33243 0) p33243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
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
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h68 h76 h84 h90 h93 h99 h100 h103 h104 h116 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s33243 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5205 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z5757 u117 117),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u57 Z3029 57),Z6700,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z289,(R Z4873 u76 76),Z289,Z289⟩,⟨(R u71 Z1165 71),(R (R Z5337 u90 90) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2256,(R Z6008 u68 68),Z2256,Z2256⟩,⟨Z3428,Z7042,Z3428,Z3428⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4994 u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1458,(R (R Z5427 u93 93) u117 117),Z1458,Z1458⟩,⟨Z2461,Z6212,Z2461,Z2461⟩,⟨Z3763,Z7814,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5112 u20 20) u84 84) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1743,Z1743⟩,⟨(R u126 Z2812 126),Z6428,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u67 67),(R Z5233 u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2140,Z5790,Z2140,Z2140⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z6754 u28 28) u68 68),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1212,(R (R Z5353 u90 90) u100 100),Z1212,Z1212⟩,⟨(R (R Z2294 u76 76) u100 100),Z6046,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3505,(R Z7116 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z5053 u117 117) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1557,Z5481,Z1557,Z1557⟩,⟨(R u57 Z2512 57),Z6264,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3829⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u103 103),Z5636,(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u103 103),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u103 103)⟩,⟨Z2839,(R Z6488 u116 116),Z2839,Z2839⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4816 u76 76) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5266,Z1077,Z1077⟩,⟨Z2188,(R Z5853 u117 117),Z2188,Z2188⟩,⟨Z3318,(R (R Z6861 u68 68) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z342 7),(R Z4939 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1305 30),(R Z5375 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2384 126),(R Z6094 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3609,(R (R Z7255 u28 28) u116 116),Z3609,Z3609⟩⟩,⟨⟨Z615,(R (R (R Z5072 u20 20) u84 84) u127 127),Z615,Z615⟩,⟨(R Z1604 u127 127),(R (R Z5520 u93 93) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2605,Z6326,Z2605,Z2605⟩,Z3880⟩,⟨⟨Z788,(R (R Z5166 u20 20) u84 84),Z788,Z788⟩,⟨Z1894,(R Z5672 u100 100),Z1894,Z1894⟩,⟨(R u104 Z2914 104),(R Z6548 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨Z194,(R (R Z4846 u76 76) u100 100),Z194,Z194⟩,⟨(R Z1127 u94 94),(R (R Z5315 u90 90) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u99 Z2233 99),(R Z5960 u68 68),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3357,Z6897,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z427 65),(R Z4968 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R (R Z5408 u90 90) u117 117),Z1388,Z1388⟩,⟨Z2415,Z6154,Z2415,Z2415⟩,⟨Z3710,Z7535,Z3710,Z3710⟩⟩,⟨⟨Z654,(R (R Z5089 u20 20) u84 84),Z654,Z654⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5547 u93 93) u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2668,Z6368,Z2668,Z2668⟩,(R Z4067 u93 93)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,(R Z5696 u100 100),Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z6608,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z917,Z5209,Z917,Z917⟩,⟨(R u57 Z2086 57),Z5771,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),(R Z6710 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z294,(R Z4881 u76 76),Z294,Z294⟩,⟨(R u71 Z1172 71),(R Z5341 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2260,(R Z6020 u68 68),Z2260,Z2260⟩,⟨Z3446,Z7049,Z3446,Z3446⟩⟩,⟨⟨Z514,Z5019,Z514,Z514⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5431 u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6224,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3780⟩,⟨⟨(R u7 Z719 7),(R (R Z5116 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R Z5589 u100 100),Z1756,Z1756⟩,⟨(R u126 Z2818 126),(R Z6444 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4791 u76 76) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,Z5239,Z1038,Z1038⟩,⟨(R (R Z2161 u46 46) u58 58),Z5800,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),(R (R Z6777 u68 68) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4914 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1224,(R (R Z5357 u90 90) u100 100),Z1224,Z1224⟩,⟨(R (R Z2318 u46 46) u61 61),Z6056,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3521,(R Z7129 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z551,(R (R (R Z5059 u20 20) u84 84) u93 93),Z551,Z551⟩,⟨Z1564,(R (R Z5505 u117 117) u127 127),Z1564,Z1564⟩,⟨(R u121 Z2542 121),Z6292,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3837⟩,⟨⟨Z758,(R (R Z5138 u20 20) u84 84),Z758,Z758⟩,⟨Z1834,(R (R Z5649 u117 117) u127 127),Z1834,Z1834⟩,⟨Z2850,Z6504,Z2850,Z2850⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4824 u76 76) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5285,Z1082,Z1082⟩,⟨(R Z2210 u35 35),(R (R Z5859 u117 117) u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3322,(R Z6880 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z368 71),(R Z4945 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),(R (R Z5381 u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2391 126),Z6104,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3656,(R Z7305 u116 116),Z3656,Z3656⟩⟩,⟨⟨Z623,(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),Z623,Z623⟩,⟨(R u30 Z1609 30),(R (R Z5524 u93 93) u100 100),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2611,Z6338,Z2611,Z2611⟩,Z3885⟩,⟨⟨Z800,(R (R (R Z5171 u20 20) u84 84) u127 127),Z800,Z800⟩,⟨(R Z1919 u103 103),(R Z5677 u100 100),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z2940 57),(R Z6560 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4857 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5324 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2244,(R Z5972 u68 68),Z2244,Z2244⟩,⟨Z3376,Z6928,Z3376,Z3376⟩⟩,⟨⟨Z436,(R Z4972 u93 93),Z436,Z436⟩,⟨Z1392,(R (R Z5413 u90 90) u117 117),Z1392,Z1392⟩,⟨Z2425,Z6168,Z2425,Z2425⟩,⟨Z3733,Z7639,Z3733,Z3733⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z5099 u20 20) u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5559 u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2677,Z6386,Z2677,Z2677⟩,(R Z4105 u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1965 104),Z5714,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2960 121),(R Z6622 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4742 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4774 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u20 20),(R (R Z5223 u93 93) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2115 121),(R Z5779 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R Z6737 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z298,(R Z4886 u76 76),Z298,Z298⟩,⟨Z1182,(R Z5345 u90 90),Z1182,Z1182⟩,⟨Z2271,Z6030,Z2271,Z2271⟩,⟨Z3471,(R Z7072 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z519,(R Z5032 u117 117),Z519,Z519⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5438,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u104 Z2489 104),Z6240,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3806⟩,⟨⟨(R u7 Z725 7),(R (R Z5122 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u100 100),(R (R Z5597 u100 100) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2828,(R Z6456 u28 28),Z2828,Z2828⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4797 u76 76) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1047,(R Z5243 u117 117),Z1047,Z1047⟩,⟨Z2167,(R Z5828 u117 117),Z2167,Z2167⟩,⟨(R u126 Z3207 126),(R Z6789 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4918 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1233 u84 84),(R Z5363 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2336,Z6066,Z2336,Z2336⟩,⟨Z3546,(R Z7168 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z559,(R (R Z5063 u20 20) u84 84),Z559,Z559⟩,⟨Z1578,(R Z5510 u93 93),Z1578,Z1578⟩,⟨Z2560,Z6302,Z2560,Z2560⟩,Z3860⟩,⟨⟨Z775,(R (R Z5146 u20 20) u84 84),Z775,Z775⟩,⟨Z1871,(R (R Z5659 u100 100) u117 117),Z1871,Z1871⟩,⟨(R (R Z2876 u103 103) u127 127),Z6522,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4836 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5290,Z1105,Z1105⟩,⟨(R u99 Z2220 99),Z5866,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3326,Z6887,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z389 1),(R Z4950 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R Z5391 u90 90),Z1372,Z1372⟩,⟨Z2401,Z6116,Z2401,Z2401⟩,⟨Z3668,(R Z7466 u116 116),Z3668,Z3668⟩⟩,⟨⟨Z632,(R (R (R Z5080 u20 20) u84 84) u90 90),Z632,Z632⟩,⟨Z1640,(R (R Z5530 u93 93) u100 100),Z1640,Z1640⟩,⟨(R u99 Z2651 99),Z6348,(R u99 Z2651 99),(R u99 Z2651 99)⟩,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨Z808,(R (R (R Z5179 u20 20) u84 84) u117 117),Z808,Z808⟩,⟨Z1924,(R (R Z5683 u100 100) u117 117),Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6572,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4488 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4864 u76 76) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5329 u90 90) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2248,(R Z5984 u68 68),Z2248,Z2248⟩,⟨Z3385,Z6978,Z3385,Z3385⟩⟩,⟨⟨Z456,(R (R Z4978 u93 93) u127 127),Z456,Z456⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5418 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2431,Z6180,Z2431,Z2431⟩,⟨Z3739,(R Z7737 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z689,(R (R (R Z5104 u20 20) u84 84) u93 93),Z689,Z689⟩,⟨(R u65 Z1704 65),(R (R Z5568 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2732,Z6398,Z2732,Z2732⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R Z5196 u90 90) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),Z5730,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),Z6664,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4783 u76 76) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5229 u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u121 Z2123 121),(R Z5784 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6746 u68 68) u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4901 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1205 u20 20),(R Z5349 u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6038,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3498,(R Z7080 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5048,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5446 u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u104 Z2498 104),(R Z6254 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3824⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1764 u100 100),Z5623,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2833,Z6472,Z2833,Z2833⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4811 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5249 u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2183,Z5841,Z2183,Z2183⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6821 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4929,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R Z5370 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2346,Z6080,Z2346,Z2346⟩,⟨Z3564,Z7198,Z3564,Z3564⟩⟩,⟨⟨Z602,(R (R Z5068 u20 20) u84 84),Z602,Z602⟩,⟨(R Z1600 u93 93),(R Z5516 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6312 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3864⟩,⟨⟨Z780,(R (R Z5154 u20 20) u84 84),Z780,Z780⟩,⟨Z1879,(R (R Z5668 u100 100) u117 117),Z1879,Z1879⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z6534 u28 28),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨Z163,(R (R Z4840 u76 76) u100 100),Z163,Z163⟩,⟨Z1121,(R Z5306 u127 127),Z1121,Z1121⟩,⟨Z2225,(R Z5872 u127 127),Z2225,Z2225⟩,⟨Z3351,(R Z6891 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),Z4958,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R (R Z5396 u90 90) u127 127),Z1376,Z1376⟩,⟨Z2409,(R Z6130 u28 28),Z2409,Z2409⟩,⟨Z3675,Z7508,Z3675,Z3675⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5085 u20 20) u84 84) u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5538 u93 93) u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u99 Z2658 99),Z6356,(R u99 Z2658 99),(R u99 Z2658 99)⟩,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5690 u100 100),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6592,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4648 u127 127)⟩⟩,⟨⟨⟨Z269,(R Z4868 u76 76),Z269,Z269⟩,⟨(R u7 Z1149 7),(R (R Z5333 u90 90) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2252,(R (R Z5992 u28 28) u68 68),Z2252,Z2252⟩,⟨Z3422,(R Z6992 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4983,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5423 u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6194 u28 28),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3758,(R (R Z7764 u28 28) u116 116),Z3758,Z3758⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5108 u20 20) u84 84) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1724,(R Z5574 u93 93),Z1724,Z1724⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6410 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z885 u20 20),(R Z5201 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z2071 104),Z5744,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3019 57),Z6690,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5206 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z5759,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u57 Z3030 57),(R Z6702 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z290,(R Z4874 u76 76),Z290,Z290⟩,⟨(R u71 Z1167 71),(R (R Z5338 u90 90) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2257,(R Z6014 u68 68),Z2257,Z2257⟩,⟨Z3441,(R Z7043 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z493,(R Z5000 u100 100),Z493,Z493⟩,⟨Z1461,(R Z5428 u93 93),Z1461,Z1461⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6218,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3775,(R Z7838 u116 116),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,(R (R Z5585 u93 93) u127 127),Z1744,Z1744⟩,⟨(R u126 Z2813 126),Z6436,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4788 u76 76) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z5234 u93 93) u127 127),Z1023,Z1023⟩,⟨Z2151,(R Z5792 u117 117),Z2151,Z2151⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6760 u68 68),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4908 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1217,(R (R Z5354 u90 90) u100 100),Z1217,Z1217⟩,⟨Z2295,Z6048,Z2295,Z2295⟩,⟨Z3506,Z7124,Z3506,Z3506⟩⟩,⟨⟨Z547,(R Z5056 u127 127),Z547,Z547⟩,⟨Z1558,(R Z5484 u117 117),Z1558,Z1558⟩,⟨(R u57 Z2518 57),Z6272,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3830⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5135 u20 20) u84 84) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),(R Z5643 u117 117),(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨Z2842,Z6492,Z2842,Z2842⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4820 u76 76) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1078 30),Z5270,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2189,Z5854,Z2189,Z2189⟩,⟨Z3319,(R (R Z6872 u68 68) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4940 u90 90) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5378 u90 90) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2386 126),Z6098,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3610,(R Z7270 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z618,(R (R (R Z5073 u20 20) u84 84) u90 90),Z618,Z618⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5521 u93 93) u100 100),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2607 u116 116),Z6328,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3881⟩,⟨⟨Z794,(R (R Z5167 u20 20) u84 84),Z794,Z794⟩,⟨Z1895,(R Z5673 u100 100),Z1895,Z1895⟩,⟨(R u104 Z2920 104),(R Z6554 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4847 u76 76) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5316 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2238,(R Z5964 u68 68),Z2238,Z2238⟩,⟨Z3372,Z6898,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),(R Z4969 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R Z5409 u90 90),Z1389,Z1389⟩,⟨Z2417,Z6160,Z2417,Z2417⟩,⟨Z3712,Z7561,Z3712,Z3712⟩⟩,⟨⟨(R u30 Z655 30),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1692 65),(R (R Z5550 u93 93) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z6370,Z2669,Z2669⟩,Z4083⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1961 104),(R (R Z5703 u100 100) u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2957 121),Z6614,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4735 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4768 u76 76) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z938 u20 20),(R Z5210 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2089 57),Z5772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),(R Z6712 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z295,(R (R Z4882 u76 76) u127 127),Z295,Z295⟩,⟨(R u71 Z1174 71),(R Z5342 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2261,(R (R Z6022 u68 68) u116 116),Z2261,Z2261⟩,⟨Z3447,(R Z7051 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z515,(R Z5020 u127 127),Z515,Z515⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5433,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u104 Z2482 104),(R Z6226 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3801⟩,⟨⟨(R u7 Z720 7),(R (R Z5119 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,(R Z5591 u100 100),Z1757,Z1757⟩,⟨Z2825,Z6448,Z2825,Z2825⟩,Z4221⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4792 u76 76) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,Z5240,Z1041,Z1041⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5801 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),(R Z6782 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4915 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1228,(R (R Z5360 u90 90) u100 100),Z1228,Z1228⟩,⟨(R (R Z2319 u46 46) u61 61),Z6060,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3522,(R (R Z7135 u28 28) u116 116),Z3522,Z3522⟩⟩,⟨⟨Z553,(R (R Z5060 u20 20) u84 84),Z553,Z553⟩,⟨Z1566,(R Z5507 u127 127),Z1566,Z1566⟩,⟨(R u121 Z2547 121),Z6294,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3854⟩,⟨⟨Z770,(R (R Z5141 u20 20) u84 84),Z770,Z770⟩,⟨Z1838,(R Z5651 u127 127),Z1838,Z1838⟩,⟨Z2858,Z6512,Z2858,Z2858⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1087 30),Z5286,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2212,(R Z5863 u117 117),Z2212,Z2212⟩,⟨Z3323,Z6884,Z3323,Z3323⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4946 u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1368,(R Z5383 u90 90),Z1368,Z1368⟩,⟨(R u126 Z2393 126),Z6108,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3658,(R Z7444 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z625,(R (R (R Z5077 u20 20) u84 84) u90 90),Z625,Z625⟩,⟨Z1614,(R (R Z5525 u93 93) u100 100),Z1614,Z1614⟩,⟨(R Z2612 u116 116),Z6340,(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z3975 u76 76)⟩,⟨⟨(R Z805 u76 76),(R (R Z5172 u20 20) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5678 u100 100),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u57 Z2945 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4859 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5326 u90 90) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2245,(R Z5974 u68 68),Z2245,Z2245⟩,⟨Z3378,Z6942,Z3378,Z3378⟩⟩,⟨⟨Z440,(R (R Z4975 u93 93) u117 117),Z440,Z440⟩,⟨Z1393,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1393,Z1393⟩,⟨Z2426,Z6172,Z2426,Z2426⟩,⟨Z3735,(R Z7641 u116 116),Z3735,Z3735⟩⟩,⟨⟨Z679,(R (R (R Z5101 u20 20) u84 84) u127 127),Z679,Z679⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5562 u93 93) u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2678,Z6390,Z2678,Z2678⟩,(R (R Z4121 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5193 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1966 104),Z5715,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2961 121),Z6626,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4744 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4775 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,(R Z5226 u93 93),Z943,Z943⟩,⟨(R u121 Z2117 121),Z5780,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),(R (R Z6738 u28 28) u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4887 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1197,(R Z5346 u90 90),Z1197,Z1197⟩,⟨Z2274,Z6032,Z2274,Z2274⟩,⟨Z3472,Z7074,Z3472,Z3472⟩⟩,⟨⟨Z531,Z5034,Z531,Z531⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5439 u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u104 Z2491 104),Z6244,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3808⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1761 u100 100),Z5610,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2829,Z6460,Z2829,Z2829⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,Z5245,Z1049,Z1049⟩,⟨Z2171,(R Z5832 u117 117),Z2171,Z2171⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z6791 u68 68) u116 116),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),(R Z4921 u90 90),(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,⟨(R u57 Z1239 57),(R Z5364 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2342,Z6068,Z2342,Z2342⟩,⟨Z3547,Z7191,Z3547,Z3547⟩⟩,⟨⟨Z561,(R (R Z5065 u20 20) u84 84),Z561,Z561⟩,⟨Z1579,(R Z5511 u93 93),Z1579,Z1579⟩,⟨Z2576,Z6304,Z2576,Z2576⟩,Z3861⟩,⟨⟨Z776,(R (R (R Z5147 u20 20) u84 84) u127 127),Z776,Z776⟩,⟨Z1873,(R Z5661 u100 100),Z1873,Z1873⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6524,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨Z152,(R (R Z4837 u76 76) u127 127),Z152,Z152⟩,⟨Z1108,Z5292,Z1108,Z1108⟩,⟨Z2222,(R Z5868 u127 127),Z2222,Z2222⟩,⟨Z3335,Z6888,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4951 u90 90) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z5392 u90 90),Z1373,Z1373⟩,⟨Z2402,Z6120,Z2402,Z2402⟩,⟨Z3671,(R Z7477 u116 116),Z3671,Z3671⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1649,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1649,Z1649⟩,⟨(R u99 Z2655 99),Z6350,(R u99 Z2655 99),(R u99 Z2655 99)⟩,(R (R Z3985 u76 76) u90 90)⟩,⟨⟨(R Z809 u76 76),(R (R Z5180 u20 20) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1931,(R (R Z5686 u100 100) u127 127),Z1931,Z1931⟩,⟨(R u121 Z2949 121),Z6580,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4592⟩⟩,⟨⟨⟨Z247,(R Z4865 u76 76),Z247,Z247⟩,⟨(R u7 Z1145 7),(R (R Z5330 u90 90) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2249,(R Z5986 u68 68),Z2249,Z2249⟩,⟨Z3386,(R Z6980 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z459,(R Z4979 u100 100),Z459,Z459⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5419 u93 93) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2434,Z6184,Z2434,Z2434⟩,⟨Z3753,(R Z7744 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5105 u20 20) u84 84) u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1712,(R Z5570 u93 93),Z1712,Z1712⟩,⟨Z2735,Z6400,Z2735,Z2735⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨Z859,(R Z5198 u90 90),Z859,Z859⟩,⟨(R u7 Z1993 7),Z5732,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6666 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4784 u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5230 u93 93),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u121 Z2125 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6748 u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4903 u76 76) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1206,(R Z5350 u90 90),Z1206,Z1206⟩,⟨(R Z2291 u76 76),Z6040,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3500,Z7091,Z3500,Z3500⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5050 u127 127),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1553,(R Z5447 u100 100),Z1553,Z1553⟩,⟨(R Z2503 u128 128),(R Z6256 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3825⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 Z1805 99),(R Z5628 u117 117),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2834,Z6480,Z2834,Z2834⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4812 u76 76) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5251 u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2185,Z5845,Z2185,Z2185⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6839 u28 28) u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4931,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z5371 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2377 126),Z6086,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3572,(R Z7200 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z605,(R (R (R Z5069 u20 20) u84 84) u117 117),Z605,Z605⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5517 u93 93) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6316,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3866⟩,⟨⟨Z782,(R (R Z5155 u20 20) u84 84),Z782,Z782⟩,⟨Z1885,(R Z5669 u100 100),Z1885,Z1885⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6536 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4842 u76 76) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1123 u94 94),(R Z5312 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u99 Z2226 99),(R Z5954 u68 68),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3352,Z6892,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z421 65),(R Z4962 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,(R Z5397 u90 90),Z1377,Z1377⟩,⟨Z2411,(R Z6132 u28 28),Z2411,Z2411⟩,⟨Z3677,(R Z7510 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5539 u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u99 Z2659 99),Z6360,(R u99 Z2659 99),(R u99 Z2659 99)⟩,(R Z4019 u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R Z5184 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1951 104),(R Z5691 u100 100),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2953 121),(R Z6596 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4672 u127 127)⟩⟩,⟨⟨⟨Z270,(R Z4869 u76 76),Z270,Z270⟩,⟨(R u71 Z1158 71),(R (R Z5334 u90 90) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,(R Z5996 u68 68),Z2253,Z2253⟩,⟨Z3424,(R (R Z6999 u28 28) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4989,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u30 Z1449 30),(R Z5424 u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z6196 u28 28),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3759,(R (R Z7766 u28 28) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5109 u20 20) u84 84) u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1726,(R (R Z5576 u93 93) u127 127),Z1726,Z1726⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6412 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z887 u20 20),(R Z5202 u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z2072 104),(R Z5746 u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z3020 57),Z6692,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4760 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4765 u20 20) u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5207 u90 90) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z5768,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u57 Z3031 57),(R Z6704 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z292,(R (R Z4875 u76 76) u127 127),Z292,Z292⟩,⟨(R u71 Z1169 71),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2258,(R Z6016 u68 68),Z2258,Z2258⟩,⟨Z3443,Z7045,Z3443,Z3443⟩⟩,⟨⟨Z499,Z5010,Z499,Z499⟩,⟨(R Z1473 u61 61),(R Z5429 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6220,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3776,(R Z7840 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,(R (R Z5586 u93 93) u127 127),Z1746,Z1746⟩,⟨(R u126 Z2815 126),Z6440,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4789 u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,Z5236,Z1027,Z1027⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5798 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z6762 u68 68) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4911 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R (R Z5355 u90 90) u100 100),Z1222,Z1222⟩,⟨Z2310,Z6052,Z2310,Z2310⟩,⟨Z3517,(R Z7126 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z548,(R (R (R Z5057 u20 20) u84 84) u90 90),Z548,Z548⟩,⟨Z1560,(R Z5487 u127 127),Z1560,Z1560⟩,⟨(R u121 Z2535 121),Z6280,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3833⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1832,Z5644,Z1832,Z1832⟩,⟨Z2848,(R Z6496 u28 28),Z2848,Z2848⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z5275,Z1079,Z1079⟩,⟨Z2196,(R Z5856 u127 127),Z2196,Z2196⟩,⟨Z3320,(R Z6878 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z363 71),(R Z4941 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R Z5379 u90 90),Z1341,Z1341⟩,⟨(R u126 Z2388 126),Z6100,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3611,(R Z7288 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z620,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z620,Z620⟩,⟨Z1606,(R (R Z5522 u93 93) u100 100),Z1606,Z1606⟩,⟨(R Z2608 u116 116),Z6334,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3882⟩,⟨⟨Z798,(R (R (R Z5168 u20 20) u84 84) u117 117),Z798,Z798⟩,⟨Z1897,(R Z5674 u100 100),Z1897,Z1897⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6556 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4848 u76 76) u100 100) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5319 u90 90),Z1129,Z1129⟩,⟨Z2242,(R Z5968 u68 68),Z2242,Z2242⟩,⟨Z3373,(R Z6899 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),(R Z4970 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,(R Z5410 u90 90),Z1390,Z1390⟩,⟨Z2418,(R Z6162 u116 116),Z2418,Z2418⟩,⟨Z3716,(R Z7562 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z657,(R (R Z5094 u20 20) u84 84),Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z5551 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2671,Z6378,Z2671,Z2671⟩,Z4091⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1962 104),(R (R Z5707 u100 100) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2958 121),Z6618,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4737 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4770 u76 76) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z940 u20 20),(R Z5221 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2095 57),(R Z5773 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),(R Z6713 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z296,(R Z4883 u76 76),Z296,Z296⟩,⟨(R u71 Z1175 71),(R Z5343 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2262,(R (R Z6024 u68 68) u116 116),Z2262,Z2262⟩,⟨Z3469,Z7064,Z3469,Z3469⟩⟩,⟨⟨Z517,Z5022,Z517,Z517⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5435,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u104 Z2485 104),Z6232,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3803⟩,⟨⟨(R u7 Z722 7),(R (R Z5120 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R Z5595 u100 100),Z1758,Z1758⟩,⟨Z2826,Z6452,Z2826,Z2826⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4793 u76 76) u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1044,Z5241,Z1044,Z1044⟩,⟨Z2164,(R Z5815 u127 127),Z2164,Z2164⟩,⟨(R u126 Z3204 126),(R (R Z6783 u28 28) u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4916 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),(R (R Z5361 u90 90) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6062 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3524,Z7159,Z3524,Z3524⟩⟩,⟨⟨Z555,(R (R (R Z5061 u20 20) u84 84) u100 100),Z555,Z555⟩,⟨Z1574,(R Z5508 u127 127),Z1574,Z1574⟩,⟨(R u121 Z2548 121),Z6296,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3858⟩,⟨⟨Z771,(R (R Z5142 u20 20) u84 84),Z771,Z771⟩,⟨(R (R Z1839 u35 35) u40 40),(R Z5652 u127 127),(R (R Z1839 u35 35) u40 40),(R (R Z1839 u35 35) u40 40)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6518,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4319⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4830 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z5287,Z1088,Z1088⟩,⟨(R u99 Z2217 99),(R Z5864 u117 117),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3324,Z6885,Z3324,Z3324⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4948 u90 90) u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1369,(R Z5388 u90 90),Z1369,Z1369⟩,⟨(R u126 Z2394 126),Z6112,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3663,(R Z7449 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z626,(R (R (R Z5078 u20 20) u84 84) u90 90),Z626,Z626⟩,⟨Z1637,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1637,Z1637⟩,⟨Z2613,(R Z6342 u116 116),Z2613,Z2613⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z806 u76 76),(R (R Z5173 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1921 u103 103) u117 117),(R (R Z5679 u100 100) u127 127),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u57 Z2946 57),(R Z6568 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4861 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5327 u90 90) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2246,(R Z5976 u68 68),Z2246,Z2246⟩,⟨Z3382,Z6955,Z3382,Z3382⟩⟩,⟨⟨Z452,(R Z4976 u93 93),Z452,Z452⟩,⟨Z1427,(R Z5415 u90 90),Z1427,Z1427⟩,⟨Z2427,Z6176,Z2427,Z2427⟩,⟨Z3737,(R Z7683 u116 116),Z3737,Z3737⟩⟩,⟨⟨Z680,(R (R (R Z5102 u20 20) u84 84) u93 93),Z680,Z680⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5565 u93 93) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2680,Z6392,Z2680,Z2680⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R (R Z5194 u90 90) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1969,Z5723,Z1969,Z1969⟩,⟨(R u121 Z2962 121),Z6628,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4776 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R Z5227 u93 93),Z958,Z958⟩,⟨(R u121 Z2119 121),(R Z5782 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z6742 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4888 u76 76) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1198,(R Z5347 u90 90),Z1198,Z1198⟩,⟨Z2280,Z6034,Z2280,Z2280⟩,⟨Z3488,Z7076,Z3488,Z3488⟩⟩,⟨⟨Z535,(R Z5035 u127 127),Z535,Z535⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5441,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2493,Z6248,Z2493,Z2493⟩,Z3818⟩,⟨⟨(R u71 Z736 71),(R (R Z5124 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1762 u100 100),Z5615,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2830,Z6462,Z2830,Z2830⟩,(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4799 u76 76) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1050,(R Z5246 u127 127),Z1050,Z1050⟩,⟨Z2173,(R (R Z5834 u117 117) u127 127),Z2173,Z2173⟩,⟨Z3231,(R Z6798 u68 68),Z3231,Z3231⟩⟩,⟨⟨Z334,(R Z4925 u100 100),Z334,Z334⟩,⟨(R u57 Z1242 57),(R Z5365 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2344,Z6070,Z2344,Z2344⟩,⟨Z3548,(R Z7192 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z564,(R (R Z5066 u20 20) u84 84),Z564,Z564⟩,⟨Z1584,(R Z5513 u93 93),Z1584,Z1584⟩,⟨(R (R Z2581 u54 54) u58 58),Z6308,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3862⟩,⟨⟨Z777,(R (R Z5151 u20 20) u84 84),Z777,Z777⟩,⟨Z1874,(R Z5663 u100 100),Z1874,Z1874⟩,⟨Z2878,(R Z6526 u116 116),Z2878,Z2878⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨Z159,(R (R Z4838 u76 76) u100 100),Z159,Z159⟩,⟨Z1114,Z5296,Z1114,Z1114⟩,⟨(R u99 Z2223 99),(R Z5869 u117 117),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3339,Z6889,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z398 1),(R Z4952 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1374,(R (R Z5393 u90 90) u117 117),Z1374,Z1374⟩,⟨Z2404,Z6124,Z2404,Z2404⟩,⟨Z3672,(R Z7484 u116 116),Z3672,Z3672⟩⟩,⟨⟨Z647,(R (R (R Z5082 u20 20) u84 84) u90 90),Z647,Z647⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5532 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u99 Z2656 99),Z6352,(R u99 Z2656 99),(R u99 Z2656 99)⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R Z810 u76 76),(R (R Z5181 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5687 u100 100),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2950 121),Z6586,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4624⟩⟩,⟨⟨⟨Z267,(R Z4866 u76 76),Z267,Z267⟩,⟨(R u7 Z1146 7),(R (R Z5331 u90 90) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2250,(R Z5988 u68 68),Z2250,Z2250⟩,⟨Z3388,Z6988,Z3388,Z3388⟩⟩,⟨⟨Z473,Z4980,Z473,Z473⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5420 u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2440,Z6188,Z2440,Z2440⟩,⟨Z3754,(R (R Z7746 u28 28) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5106 u20 20) u84 84) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1715,(R (R Z5571 u93 93) u127 127),Z1715,Z1715⟩,⟨(R (R Z2740 u54 54) u61 61),Z6404,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨Z864,(R Z5199 u90 90),Z864,Z864⟩,⟨(R u7 Z1997 7),Z5736,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6668 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4785 u76 76) u90 90) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5231 u93 93) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 Z2126 121),(R Z5787 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6749 u68 68),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4904 u20 20) u84 84),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1207 u20 20),(R (R Z5351 u90 90) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6042,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3501,(R Z7093 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5051 u117 117),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1554,(R (R Z5453 u100 100) u127 127),Z1554,Z1554⟩,⟨Z2507,Z6260,Z2507,Z2507⟩,Z3826⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u103 103),Z5629,(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u103 103),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u103 103)⟩,⟨Z2836,Z6484,Z2836,Z2836⟩,(R Z4279 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4813 u76 76) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5256 u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2186,(R Z5848 u117 117),Z2186,Z2186⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z6846 u28 28) u68 68) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4937 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5372 u90 90) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2380 126),Z6090,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3579,(R Z7248 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z606,(R (R Z5070 u20 20) u84 84),Z606,Z606⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5518 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2592,Z6318,Z2592,Z2592⟩,Z3868⟩,⟨⟨Z783,(R (R Z5159 u20 20) u84 84),Z783,Z783⟩,⟨Z1888,(R Z5670 u100 100),Z1888,Z1888⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z6538 u28 28),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4843 u76 76) u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1124 u94 94),(R (R Z5313 u90 90) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u99 Z2230 99),(R Z5956 u68 68),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3353,Z6893,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z422 65),(R Z4966 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,(R Z5401 u90 90),Z1381,Z1381⟩,⟨Z2412,Z6136,Z2412,Z2412⟩,⟨Z3707,Z7518,Z3707,Z3707⟩⟩,⟨⟨Z652,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z652,Z652⟩,⟨Z1659,(R (R Z5541 u93 93) u127 127),Z1659,Z1659⟩,⟨(R Z2661 u116 116),(R Z6362 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4024 u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R Z5185 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1953 104),(R (R Z5692 u100 100) u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2954 121),Z6600,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4691 u127 127)⟩⟩,⟨⟨⟨Z285,(R Z4870 u76 76),Z285,Z285⟩,⟨(R u71 Z1161 71),(R (R Z5335 u90 90) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,(R Z5998 u68 68),Z2254,Z2254⟩,⟨Z3425,(R Z7025 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4992 u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u30 Z1450 30),(R Z5425 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2453 u103 103) u127 127),Z6200,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3760,Z7772,Z3760,Z3760⟩⟩,⟨⟨Z705,(R (R (R Z5110 u20 20) u84 84) u93 93),Z705,Z705⟩,⟨Z1728,(R Z5579 u93 93),Z1728,Z1728⟩,⟨(R Z2745 u61 61),Z6416,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4147 u20 20) u84 84)⟩,⟨⟨Z897,(R Z5203 u90 90),Z897,Z897⟩,⟨(R u104 Z2076 104),(R Z5752 u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z3021 57),(R Z6694 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4761 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5208 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2083,(R Z5770 u117 117),Z2083,Z2083⟩,⟨(R u57 Z3034 57),Z6708,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z293,(R Z4876 u76 76),Z293,Z293⟩,⟨(R u71 Z1171 71),(R (R Z5340 u90 90) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2259,(R Z6018 u68 68),Z2259,Z2259⟩,⟨Z3445,Z7047,Z3445,Z3445⟩⟩,⟨⟨Z503,Z5018,Z503,Z503⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5430 u93 93) u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6222,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3778,(R Z7849 u116 116),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R Z5588 u100 100),Z1755,Z1755⟩,⟨(R u126 Z2816 126),(R Z6442 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4790 u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,Z5238,Z1032,Z1032⟩,⟨(R (R Z2159 u46 46) u58 58),Z5799,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6764 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4913 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,(R (R Z5356 u90 90) u100 100),Z1223,Z1223⟩,⟨(R (R Z2316 u46 46) u61 61),Z6054,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3519,(R Z7128 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z550,(R (R Z5058 u20 20) u84 84),Z550,Z550⟩,⟨Z1563,(R Z5493 u127 127),Z1563,Z1563⟩,⟨(R u121 Z2541 121),Z6284,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3835⟩,⟨⟨Z754,(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),Z754,Z754⟩,⟨Z1833,(R Z5647 u117 117),Z1833,Z1833⟩,⟨Z2849,Z6500,Z2849,Z2849⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4823 u76 76) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1081 30),Z5283,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2202,(R Z5857 u117 117),Z2202,Z2202⟩,⟨Z3321,(R (R Z6879 u68 68) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4942 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1358,(R Z5380 u90 90),Z1358,Z1358⟩,⟨(R u126 Z2390 126),Z6102,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3613,Z7303,Z3613,Z3613⟩⟩,⟨⟨Z621,(R (R (R Z5075 u20 20) u84 84) u90 90),Z621,Z621⟩,⟨(R u30 Z1608 30),(R (R Z5523 u93 93) u100 100),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2610 u116 116),Z6336,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3883⟩,⟨⟨Z799,(R (R Z5170 u20 20) u84 84),Z799,Z799⟩,⟨Z1902,(R (R Z5676 u100 100) u117 117),Z1902,Z1902⟩,⟨(R u57 Z2939 57),(R Z6558 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4850 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5322 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2243,(R Z5970 u68 68),Z2243,Z2243⟩,⟨Z3375,Z6900,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),(R Z4971 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R (R Z5411 u90 90) u127 127),Z1391,Z1391⟩,⟨Z2423,(R Z6164 u116 116),Z2423,Z2423⟩,⟨Z3719,Z7563,Z3719,Z3719⟩⟩,⟨⟨Z663,(R (R Z5096 u20 20) u84 84),Z663,Z663⟩,⟨(R u65 Z1695 65),(R (R Z5558 u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,Z6380,Z2674,Z2674⟩,Z4092⟩,⟨⟨(R u65 Z847 65),(R (R Z5190 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1963 104),Z5710,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2959 121),Z6620,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4738 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4772 u76 76) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z941 u20 20),(R Z5222 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u121 Z2112 121),Z5777,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),(R Z6733 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z297,(R (R Z4885 u76 76) u117 117),Z297,Z297⟩,⟨Z1177,(R Z5344 u90 90),Z1177,Z1177⟩,⟨Z2269,(R Z6028 u68 68),Z2269,Z2269⟩,⟨Z3470,Z7071,Z3470,Z3470⟩⟩,⟨⟨Z518,Z5027,Z518,Z518⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5436,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2487,Z6236,Z2487,Z2487⟩,Z3805⟩,⟨⟨(R u7 Z723 7),(R (R Z5121 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1759 u100 100),(R Z5596 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2827,(R Z6454 u28 28),Z2827,Z2827⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z4796 u76 76) u90 90),Z35,Z35⟩,⟨Z1046,Z5242,Z1046,Z1046⟩,⟨Z2166,Z5821,Z2166,Z2166⟩,⟨(R u126 Z3205 126),(R Z6785 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1231 u84 84),(R (R (R Z5362 u90 90) u100 100) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2332,(R Z6064 u28 28),Z2332,Z2332⟩,⟨Z3545,(R Z7161 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z557,(R (R Z5062 u20 20) u84 84),Z557,Z557⟩,⟨Z1577,(R (R Z5509 u93 93) u100 100),Z1577,Z1577⟩,⟨(R Z2556 u117 117),Z6300,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3859⟩,⟨⟨Z774,(R (R Z5143 u20 20) u84 84),Z774,Z774⟩,⟨(R (R Z1843 u35 35) u40 40),(R Z5654 u100 100),(R (R Z1843 u35 35) u40 40),(R (R Z1843 u35 35) u40 40)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6520,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4834 u76 76) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5288 u117 117),Z1103,Z1103⟩,⟨Z2219,(R (R Z5865 u117 117) u127 127),Z2219,Z2219⟩,⟨Z3325,Z6886,Z3325,Z3325⟩⟩,⟨⟨Z387,(R Z4949 u90 90),Z387,Z387⟩,⟨Z1370,(R (R Z5389 u90 90) u127 127),Z1370,Z1370⟩,⟨Z2396,Z6114,Z2396,Z2396⟩,⟨Z3666,(R (R Z7451 u28 28) u116 116),Z3666,Z3666⟩⟩,⟨⟨Z629,(R (R (R Z5079 u20 20) u84 84) u90 90),Z629,Z629⟩,⟨Z1638,(R (R Z5529 u93 93) u100 100),Z1638,Z1638⟩,⟨Z2620,Z6346,Z2620,Z2620⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z807 u76 76),(R (R Z5178 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5680 u100 100),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u57 Z2947 57),Z6570,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4862 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2247,(R Z5980 u68 68),Z2247,Z2247⟩,⟨Z3384,(R Z6957 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z453,(R Z4977 u93 93),Z453,Z453⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5417 u90 90) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2428,Z6178,Z2428,Z2428⟩,⟨Z3738,(R Z7728 u116 116),Z3738,Z3738⟩⟩,⟨⟨Z683,(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),Z683,Z683⟩,⟨(R u65 Z1703 65),(R Z5567 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2683,(R Z6394 u116 116),Z2683,Z2683⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5195 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1975,Z5729,Z1975,Z1975⟩,⟨(R u121 Z2963 121),Z6660,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4782 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R Z5228 u93 93),Z961,Z961⟩,⟨(R u121 Z2121 121),(R Z5783 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6744 u68 68),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4899 u76 76) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1203 u20 20),(R (R Z5348 u90 90) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2289 u100 100),Z6036,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3489,Z7078,Z3489,Z3489⟩⟩,⟨⟨Z538,Z5040,Z538,Z538⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5442 u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u104 Z2495 104),Z6252,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3823⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1763,Z5618,Z1763,Z1763⟩,⟨Z2831,Z6464,Z2831,Z2831⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4800 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R Z5248 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2177,(R Z5836 u127 127),Z2177,Z2177⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6818 u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4927,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R Z5366 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2345,Z6078,Z2345,Z2345⟩,⟨Z3550,Z7194,Z3550,Z3550⟩⟩,⟨⟨Z599,(R (R Z5067 u20 20) u84 84),Z599,Z599⟩,⟨Z1585,(R Z5514 u93 93),Z1585,Z1585⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6310 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3863⟩,⟨⟨Z779,(R (R Z5152 u20 20) u84 84),Z779,Z779⟩,⟨Z1876,(R Z5665 u100 100),Z1876,Z1876⟩,⟨Z2885,Z6532,Z2885,Z2885⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4839 u76 76) u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1118,Z5304,Z1118,Z1118⟩,⟨(R u99 Z2224 99),(R (R Z5871 u117 117) u127 127),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3341,Z6890,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z415 65),Z4953,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R Z5395 u90 90),Z1375,Z1375⟩,⟨Z2407,Z6128,Z2407,Z2407⟩,⟨Z3674,(R Z7486 u116 116),Z3674,Z3674⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5534 u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2657,Z6354,Z2657,Z2657⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨Z811,(R (R (R Z5182 u20 20) u84 84) u127 127),Z811,Z811⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5689 u100 100) u117 117),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6588,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨Z268,(R (R Z4867 u76 76) u127 127),Z268,Z268⟩,⟨(R u7 Z1148 7),(R (R Z5332 u90 90) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2251,(R (R Z5990 u28 28) u68 68),Z2251,Z2251⟩,⟨Z3390,(R Z6990 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z484,Z4981,Z484,Z484⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5421 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6192,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3756,(R (R Z7757 u28 28) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5107 u20 20) u84 84) u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1723,(R (R Z5573 u93 93) u117 117),Z1723,Z1723⟩,⟨(R (R Z2741 u54 54) u61 61),Z6408,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R (R Z4133 u20 20) u84 84) u93 93)⟩,⟨⟨Z882,(R Z5200 u90 90),Z882,Z882⟩,⟨(R u104 Z2070 104),Z5741,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6672,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4786 u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5232 u93 93),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u121 Z2128 121),(R Z5788 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3107,(R Z6753 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1210,(R (R Z5352 u90 90) u100 100),Z1210,Z1210⟩,⟨(R (R Z2293 u76 76) u100 100),Z6044,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3503,Z7114,Z3503,Z3503⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z5052 u117 117),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1555,(R Z5472 u127 127),Z1555,Z1555⟩,⟨(R u57 Z2509 57),Z6262,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3827⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103),(R Z5631 u127 127),(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103),(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103)⟩,⟨Z2837,(R Z6486 u116 116),Z2837,Z2837⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4814 u76 76) u93 93) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,Z5261,Z1076,Z1076⟩,⟨Z2187,(R Z5852 u127 127),Z2187,Z2187⟩,⟨Z3317,(R Z6852 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4938 u90 90) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1293 30),(R Z5374 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u126 Z2382 126),Z6092,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3591,(R Z7251 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z609,(R (R Z5071 u20 20) u84 84),Z609,Z609⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5519 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2596,Z6320,Z2596,Z2596⟩,Z3875⟩,⟨⟨Z787,(R (R Z5160 u20 20) u84 84),Z787,Z787⟩,⟨Z1893,(R (R Z5671 u100 100) u127 127),Z1893,Z1893⟩,⟨(R u104 Z2907 104),(R Z6546 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4845 u76 76) u100 100) u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1126 u94 94),(R Z5314 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u99 Z2232 99),(R Z5958 u68 68),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3355,Z6895,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4967 u93 93) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R (R Z5402 u90 90) u127 127),Z1384,Z1384⟩,⟨Z2413,Z6148,Z2413,Z2413⟩,⟨Z3708,(R Z7520 u116 116),Z3708,Z3708⟩⟩,⟨⟨Z653,(R (R (R Z5088 u20 20) u84 84) u93 93),Z653,Z653⟩,⟨(R u1 Z1666 1),(R Z5544 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2667,(R Z6364 u28 28),Z2667,Z2667⟩,(R Z4059 u90 90)⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1954 104),(R (R Z5694 u100 100) u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2955 121),Z6606,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4733 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z287,(R (R Z4872 u76 76) u117 117),Z287,Z287⟩,⟨(R u71 Z1163 71),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2255,(R Z6000 u68 68),Z2255,Z2255⟩,⟨Z3427,(R Z7032 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R Z491 u90 90),(R Z4993 u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u30 Z1455 30),(R Z5426 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2454,Z6202,Z2454,Z2454⟩,⟨Z3762,Z7812,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R (R Z5581 u93 93) u117 117),Z1729,Z1729⟩,⟨(R u126 Z2809 126),Z6420,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨Z909,(R (R Z5204 u90 90) u117 117),Z909,Z909⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z5754,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u57 Z3022 57),Z6698,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33243 ok33243)
