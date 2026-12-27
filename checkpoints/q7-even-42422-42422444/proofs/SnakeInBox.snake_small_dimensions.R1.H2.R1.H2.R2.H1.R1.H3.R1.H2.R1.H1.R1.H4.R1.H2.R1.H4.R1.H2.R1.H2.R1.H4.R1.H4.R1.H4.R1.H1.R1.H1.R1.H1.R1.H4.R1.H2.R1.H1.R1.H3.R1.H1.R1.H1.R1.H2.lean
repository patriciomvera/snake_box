import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28250 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112155286896651) (lf 90117) (lf 90117)) (node (lf 30239724199971) (lf 1026943867054456884) (lf 30239724199971) (lf 30239724199971)) (node (lf 1745107) (lf 828752500785184780) (lf 1745107) (lf 1745107)) (lf 3547567)) (node (node (lf 1187979) (lf 119856968712216) (lf 1187979) (lf 1187979)) (node (lf 91882494582086001678942224) (lf 123159530176596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101321377) (lf 1044957169273520148) (lf 15101321377) (lf 15101321377)) (lf 3522871)) (node (node (lf 10256632915856673923078) (lf 116553870114856) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1564735) (lf 9372062998708729348180) (lf 1564735) (lf 1564735)) (node (lf 136355549880548) (lf 1044926383752790048) (lf 136355549880548) (lf 136355549880548)) (lf 3457387)) (node (node (lf 2080595991) (lf 1008900880974020652) (lf 2080595991) (lf 2080595991)) (node (lf 1053962173196812426) (lf 999887084514967560) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023635) (lf 130854232637482) (lf 2023635) (lf 2023635)) (lf 3489988615))) (node (node (node (lf 1335443) (lf 1080980467862077524) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 126456051843126) (lf 26940786663433) (lf 26940786663433)) (node (lf 1843353) (lf 1044943974596919308) (lf 1843353) (lf 1843353)) (lf 3244303)) (node (node (lf 3288473609) (lf 8855392002071987912728) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 128657893703776) (lf 12550824083) (lf 12550824083)) (node (lf 15772475619) (lf 1044926383081701398) (lf 15772475619) (lf 15772475619)) (lf 3162443)) (node (node (lf 1261025489527668744) (lf 15301640232) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1144019320927797406) (lf 792710503452475400) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 62129856929871) (lf 7674755349754201849888) (lf 62129856929871) (lf 62129856929871)) (lf 3375481)) (node (node (lf 8191210140627843104918) (lf 9150593961442522431532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302214727) (lf 101166881308680) (lf 5302214727) (lf 5302214727)) (node (lf 17114783975) (lf 909831590682116158) (lf 17114783975) (lf 17114783975)) (lf 11543085067))) (node (node (node (lf 1368199) (lf 1035953267681312868) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 123157785346106) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610245001371) (lf 6493992585651732906004) (lf 122610245001371) (lf 122610245001371)) (lf 3162395)) (node (node (lf 3422740499) (lf 1026906483658752028) (lf 3422740499) (lf 3422740499)) (node (lf 105015642841239) (lf 139654083887216) (lf 105015642841239) (lf 105015642841239)) (node (lf 1892455) (lf 1044943975268007958) (lf 1892455) (lf 1892455)) (lf 3424597)) (node (node (lf 120407194837147) (lf 954857684640104492) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369674947) (lf 909808493555515400) (lf 15369674947) (lf 15369674947)) (node (lf 140203773485287) (lf 7674737337554715590692) (lf 140203773485287) (lf 140203773485287)) (lf 83571943604235)) (node (node (lf 8264866511433774596240) (lf 1053944574500094004) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 101553310987325458780586000) (lf 127556636950536) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2089087) (lf 127558248497246) (lf 2089087) (lf 2089087)) (lf 1008906381149601846))) (node (node (node (lf 1663115) (lf 954846689523728408) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 15033172040) (lf 7449600047) (lf 7449600047)) (node (lf 12913288357932668928030) (lf 1044931880505704468) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3326247)) (node (node (lf 46732801187861) (lf 131951865233436) (lf 46732801187861) (lf 46732801187861)) (node (lf 16644513944) (lf 1144040757645852744) (lf 16644513944) (lf 16644513944)) (node (lf 135805726941383) (lf 127555698114586) (lf 135805726941383) (lf 135805726941383)) (lf 3408225)) (node (node (lf 2214830101) (lf 8412553061706957799468) (lf 2214830101) (lf 2214830101)) (node (lf 180325276262470) (lf 1071939182068416520) (lf 180325276262470) (lf 180325276262470)) (node (lf 132507192074417) (lf 1071957877524906022) (lf 132507192074417) (lf 132507192074417)) (lf 954846693215076376)) (node (node (lf 29139809902627) (lf 981896874993221684) (lf 29139809902627) (lf 29139809902627)) (node (lf 6107586579) (lf 7674512144379207122956) (lf 6107586579) (lf 6107586579)) (lf 2089201) (lf 14630469639)))) (node (node (node (node (lf 155659) (lf 136348502523976) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1117019159478976564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728663) (lf 7305658327697637818380) (lf 1728663) (lf 1728663)) (lf 3227913)) (node (node (lf 1302667) (lf 131951596797976) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 131955623329876) (lf 97318457409680) (lf 97318457409680)) (node (lf 1843409) (lf 7305604289999667413014) (lf 1843409) (lf 1843409)) (lf 3309887)) (node (node (lf 10671562903) (lf 131948911951912) (lf 10671562903) (lf 10671562903)) (node (lf 11732412989545260630046) (lf 9150639022727563657306) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1630363545429098570) (lf 7305703374689027883040) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3342703)) (node (node (lf 6375596055) (lf 8265060173910305767468) (lf 6375596055) (lf 6375596055)) (node (lf 1495239061920104460) (lf 91262283989000) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1728691) (lf 127556636950570) (lf 1728691) (lf 1728691)) (lf 9060286504))) (node (node (node (lf 872488965) (lf 1053962166686400523) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 139650191573046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16711950489) (lf 7674521155976508391444) (lf 16711950489) (lf 16711950489)) (lf 3178773)) (node (node (lf 5436219409) (lf 9150638986443679940632) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 128658162139236) (lf 1499191) (lf 1499191)) (node (lf 15772442787) (lf 7674638250666331865110) (lf 15772442787) (lf 15772442787)) (lf 3375437)) (node (node (lf 101715631349911) (lf 17046683688) (lf 101715631349911) (lf 101715631349911)) (node (lf 6644359235) (lf 936825693675814920) (lf 6644359235) (lf 6644359235)) (node (lf 69826572574799) (lf 7674593222366639472676) (lf 69826572574799) (lf 69826572574799)) (lf 3473785)) (node (node (lf 53328528744465) (lf 9371981911925203976236) (lf 53328528744465) (lf 53328528744465)) (node (lf 7449731143) (lf 1071953475719790600) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 1071961177267748926) (lf 16577781943) (lf 16577781943)) (lf 425991))) (node (node (node (lf 40134926082057) (lf 1144046255808168048) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611177100) (lf 131953878499386) (lf 11611177100) (lf 11611177100)) (node (lf 122060489179290) (lf 6494001592850987663380) (lf 122060489179290) (lf 122060489179290)) (lf 3178785)) (node (node (lf 12013707411) (lf 1144000075715215388) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 1008918473160097864) (lf 135802505322647) (lf 135802505322647)) (node (lf 13208400242012121219142) (lf 1071984264730230806) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359067)) (node (node (lf 120409073901723) (lf 1053936877918650412) (lf 120409073901723) (lf 120409073901723)) (node (lf 15302557890) (lf 1071938082556772360) (lf 15302557890) (lf 15302557890)) (node (lf 1080995317913796782) (lf 1044949473765752868) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 123154362793995)) (node (node (lf 1008894837687255184) (lf 14630469684) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 132506252353741) (lf 127556905418760) (lf 132506252353741) (lf 132506252353741)) (node (lf 1720444884563509310) (lf 8191264204709729747014) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 12482723851))) (node (node (node (lf 81000834017446539126980612) (lf 8412490000317058220056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 16107044936) (lf 12819226791) (lf 12819226791)) (node (lf 17114587355) (lf 999900282278887444) (lf 17114587355) (lf 17114587355)) (lf 3244331)) (node (node (lf 117108257235091) (lf 8412670146501176623132) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276699) (lf 1144046255204073544) (lf 105015911276699) (lf 105015911276699)) (node (lf 8781695141208057757862) (lf 7674737332057157451802) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375461)) (node (node (lf 86322065875085) (lf 112161729380396) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829040083011) (lf 999883785980035080) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175145169) (lf 1044943976341749798) (lf 16175145169) (lf 16175145169)) (lf 1035911486239457304)) (node (node (lf 55528894308389) (lf 1008922871206674484) (lf 55528894308389) (lf 55528894308389)) (node (lf 14295916691) (lf 7674521151578461880332) (lf 14295916691) (lf 14295916691)) (lf 1974497) (lf 15033171979)))) (node (node (node (node (lf 548899) (lf 981896874993221643) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 1144050653250650164) (lf 127005875298467) (lf 127005875298467)) (node (lf 2023623) (lf 101164465340428) (lf 2023623) (lf 2023623)) (lf 3178765)) (node (node (lf 1433759) (lf 1008889885857742872) (lf 1433759) (lf 1433759)) (node (lf 131953275011216) (lf 125358956118106) (lf 131953275011216) (lf 131953275011216)) (node (lf 1859683) (lf 7674566193072293806102) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 12282224791) (lf 918836583665713192) (lf 12282224791) (lf 12282224791)) (node (lf 140200551866551) (lf 9150666047623862812768) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407411962059) (lf 891813892027105312) (lf 131407411962059) (lf 131407411962059)) (lf 3457393)) (node (node (lf 12819112095) (lf 8265096202707324796972) (lf 12819112095) (lf 12819112095)) (node (lf 114912724082829) (lf 909818389160312840) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147495) (lf 936849889374634032) (lf 8121147495) (lf 8121147495)) (lf 123154362794024))) (node (node (node (lf 2483134469) (lf 1026943869403299936) (lf 2483134469) (lf 2483134469)) (node (lf 3288703019) (lf 9371954895824997842998) (lf 3288703019) (lf 3288703019)) (node (lf 52232909905947) (lf 7305604288900155785236) (lf 52232909905947) (lf 52232909905947)) (lf 3162391)) (node (node (lf 11879587985) (lf 918820090991149084) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578662) (lf 128658296356966) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 195719848542244) (lf 999900282413105174) (lf 195719848542244) (lf 195719848542244)) (lf 3490125)) (node (node (lf 12416393365) (lf 1053954470104891432) (lf 12416393365) (lf 12416393365)) (node (lf 1859779) (lf 693635708220506120) (lf 1859779) (lf 1859779)) (node (lf 69826438291503) (lf 7674638258362913259556) (lf 69826438291503) (lf 69826438291503)) (lf 3219847)) (node (node (lf 10625756950164884619280) (lf 12214255668) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 62127843434569) (lf 114361557975048) (lf 62127843434569) (lf 62127843434569)) (node (lf 25233924214) (lf 127556637884486) (lf 25233924214) (lf 25233924214)) (lf 116557561364532))) (node (node (node (lf 79791760605869320014209030) (lf 8043483061248158040088) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288719399) (lf 8043699252721969889338) (lf 3288719399) (lf 3288719399)) (node (lf 69825498701915) (lf 1044926382947483668) (lf 69825498701915) (lf 69825498701915)) (lf 3326241)) (node (node (lf 14161207443) (lf 10469572636) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 1080980466318344264) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 128108608643271) (lf 7305658335394219212826) (lf 128108608643271) (lf 128108608643271)) (lf 3490139)) (node (node (lf 8043618172539944263818) (lf 819749695013699628) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 56630151028807) (lf 747680004065902600) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974385) (lf 7305703377987562766374) (lf 1974385) (lf 1974385)) (lf 83571943735320)) (node (node (lf 2886000675) (lf 15704342580) (lf 2886000675) (lf 2886000675)) (node (lf 123159329734800) (lf 1071978764487606280) (lf 123159329734800) (lf 123159329734800)) (node (lf 17114718431) (lf 1044957172628963398) (lf 17114718431) (lf 17114718431)) (lf 1053944576715079738))) (node (node (node (lf 112711552966797) (lf 1035911484024455192) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 119860458373196) (lf 1450033) (lf 1450033)) (node (lf 1843297) (lf 8191246162823429537812) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 954848893111279762) (lf 11543085096) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12550815898) (lf 9150593979034708475980) (lf 12550815898) (lf 12550815898)) (node (lf 132506789404901) (lf 6493992592248802672672) (lf 132506789404901) (lf 132506789404901)) (lf 3506533)) (node (node (lf 87971467575436) (lf 125355869110316) (lf 87971467575436) (lf 87971467575436)) (node (lf 99740291233317385788735498) (lf 747685501624123400) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1085498367650955440) (lf 1044957170481479718) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 85764591550471)) (node (node (lf 11544076450) (lf 1080980466318344244) (lf 11544076450) (lf 11544076450)) (node (lf 14698569923) (lf 6125039685380314759180) (lf 14698569923) (lf 14698569923)) (lf 3195139) (lf 15436144742)))) (node (node (node (node (lf 1597575) (lf 1117004867103031372) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 116560447045686) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1108007568218308758) (lf 891813890684928012) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293453)) (node (node (lf 2214731789) (lf 8855355973274968883224) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 136354072559706) (lf 12550856883) (lf 12550856883)) (node (lf 15504023779) (lf 7674584207470803320854) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 13745439023113) (lf 13690830888) (lf 13745439023113) (lf 13745439023113)) (node (lf 860289795624386718) (lf 675616911396012040) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772434634) (lf 1071957877122252832) (lf 15772434634) (lf 15772434634)) (lf 3391859)) (node (node (lf 14966579355) (lf 8634058105779951190060) (lf 14966579355) (lf 14966579355)) (node (lf 5436465227) (lf 1071947978161569800) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 7674737344151785357360) (lf 7986798647) (lf 7986798647)) (lf 136348502523944))) (node (node (node (lf 188423) (lf 1080987063388209163) (lf 188423) (lf 188423)) (node (lf 3020251149) (lf 12482838586) (lf 3020251149) (lf 3020251149)) (node (lf 1558297154224209946) (lf 828750302298767380) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293463)) (node (node (lf 1204243) (lf 1144000075715117084) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 131957099724906) (lf 101717107957911) (lf 101717107957911)) (node (lf 15638241507) (lf 7674701301061115166742) (lf 15638241507) (lf 15638241507)) (lf 3260753)) (node (node (lf 85231410240267290920763402) (lf 1026943867054456872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 792714901499052040) (lf 14161633475) (lf 14161633475)) (node (lf 132507192090855) (lf 127555698196516) (lf 132507192090855) (lf 132507192090855)) (lf 3408255)) (node (node (lf 88521223381137) (lf 1080963973643681844) (lf 88521223381137) (lf 88521223381137)) (node (lf 62128917192777) (lf 999903577189629960) (lf 62128917192777) (lf 62128917192777)) (node (lf 2040041) (lf 1071967774337515594) (lf 2040041) (lf 2040041)) (lf 139646432870411))) (node (node (node (lf 352267) (lf 9371648634557661675544) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 8855419042361449857082) (lf 4228243499) (lf 4228243499)) (node (lf 69825364451407) (lf 828759098391920660) (lf 69825364451407) (lf 69825364451407)) (lf 3162407)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (node (lf 16644513974) (lf 1117015860944044104) (lf 16644513974) (lf 16644513974)) (node (lf 135805324288199) (lf 7305703371390492999706) (lf 135805324288199) (lf 135805324288199)) (lf 3277151)) (node (node (lf 18143888236565) (lf 8855256905078282829868) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027736546106338197510) (lf 909809593067159560) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1657386792661942320) (lf 909828290939273254) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 10200743947)) (node (node (lf 12013854883) (lf 112155286896692) (lf 12013854883) (lf 12013854883)) (node (lf 1728595) (lf 6493920523659648335884) (lf 1728595) (lf 1728595)) (node (lf 140204310257855) (lf 1071984268622544976) (lf 140204310257855) (lf 140204310257855)) (lf 13690830859))) (node (node (node (lf 253969) (lf 102264782405656) (lf 253969) (lf 253969)) (node (lf 62125695672361) (lf 131955086458956) (lf 62125695672361) (lf 62125695672361)) (node (lf 1585320401457250336) (lf 1044946174157078548) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473717)) (node (node (lf 30238247673875) (lf 1008900880973791272) (lf 30238247673875) (lf 30238247673875)) (node (lf 434221) (lf 8486484175180238897236) (lf 434221) (lf 434221)) (node (lf 1117024664621465828) (lf 6494001599448057430048) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457383)) (node (node (lf 2214846491) (lf 136350985551916) (lf 2214846491) (lf 2214846491)) (node (lf 129207314768067) (lf 855771894291628040) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 108863999754282) (lf 811059) (lf 811059)) (lf 10469212171)) (node (node (lf 15302230181) (lf 1026940568519524404) (lf 15302230181) (lf 15302230181)) (node (lf 186922681647124) (lf 7674566187574735667212) (lf 186922681647124) (lf 186922681647124)) (lf 3350935) (lf 16107044875))))) (node (node (node (node (node (lf 155653) (lf 123151745351687) (lf 155653) (lf 155653)) (node (lf 56628540137507) (lf 1117015860944044084) (lf 56628540137507) (lf 56628540137507)) (node (lf 1745045) (lf 7305649320498383061004) (lf 1745045) (lf 1745045)) (lf 3383707)) (node (node (lf 1187975) (lf 123155503644696) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795126800) (lf 125358553464916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101321425) (lf 1071984264596013076) (lf 15101321425) (lf 15101321425)) (lf 3178813)) (node (node (lf 10256632915856606773254) (lf 119852807651368) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576148527) (lf 8412724223781565628506) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925227) (lf 891800691847544864) (lf 1925227) (lf 1925227)) (lf 3506539)) (node (node (lf 4228112411) (lf 1116987273641525292) (lf 4228112411) (lf 4228112411)) (node (lf 1679437) (lf 127554086502408) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 127556100014122) (lf 2023603) (lf 2023603)) (lf 9328558120))) (node (node (node (lf 1597587) (lf 1080980466318344203) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 128655075131446) (lf 26940786647049) (lf 26940786647049)) (node (lf 2039961) (lf 1044949472155140108) (lf 2039961) (lf 2039961)) (lf 3260687)) (node (node (lf 5435957257) (lf 9371900836136794882072) (lf 5435957257) (lf 5435957257)) (node (lf 837769598262853778) (lf 131956428636256) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15504007363) (lf 936831191234199574) (lf 15504007363) (lf 15504007363)) (lf 3195211)) (node (node (lf 88520954929301) (lf 15704342568) (lf 88520954929301) (lf 88520954929301)) (node (lf 9371806279240076607646) (lf 101164465094664) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 62129856929839) (lf 1044949473497317408) (lf 62129856929839) (lf 62129856929839)) (lf 3408249)) (node (node (lf 1318945) (lf 9371972904725949218860) (lf 1318945) (lf 1318945)) (node (lf 6375989323) (lf 891809487940616200) (lf 6375989323) (lf 6375989323)) (node (lf 2089207) (lf 936853188446388286) (lf 2089207) (lf 2089207)) (lf 11543863340))) (node (node (node (lf 1630343) (lf 1117019160485757030) (lf 1630343) (lf 1630343)) (node (lf 96768634421388) (lf 125356808634426) (lf 96768634421388) (lf 96768634421388)) (node (lf 120410684874907) (lf 828752501322055700) (lf 120410684874907) (lf 120410684874907)) (lf 3195163)) (node (node (lf 5570224147) (lf 1035913683047710748) (lf 5570224147) (lf 5570224147)) (node (lf 100617327796375) (lf 139654620758136) (lf 100617327796375) (lf 100617327796375)) (node (lf 56631493189671) (lf 7674755344256643710998) (lf 56631493189671) (lf 56631493189671)) (lf 3473749)) (node (node (lf 102814874558611) (lf 981879282806980652) (lf 102814874558611) (lf 102814874558611)) (node (lf 15369674957) (lf 936830091722391560) (lf 15369674957) (lf 15369674957)) (node (lf 131407411994799) (lf 8191246171619522560036) (lf 131407411994799) (lf 131407411994799)) (lf 9060024331)) (node (node (lf 1008894837821505688) (lf 589876) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 101553901283135817486237712) (lf 1071965570347876360) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826438225983) (lf 130857454469230) (lf 69826438225983) (lf 69826438225983)) (lf 1035927978913873974))) (node (node (node (lf 1155085) (lf 1026904284635398168) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 15301640264) (lf 11879702695) (lf 11879702695)) (node (lf 15101321435) (lf 891813891221798932) (lf 15101321435) (lf 15101321435)) (lf 3457321)) (node (node (lf 83417800140907063963435012) (lf 136349911810076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 1080992560946430024) (lf 1531963) (lf 1531963)) (node (lf 131407143297191) (lf 1071957876719599642) (lf 131407143297191) (lf 131407143297191)) (lf 3440993)) (node (node (lf 2214830093) (lf 9150422824656682041388) (lf 2214830093) (lf 2214830093)) (node (lf 1477224663142154248) (lf 720660604922314760) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16175194321) (lf 1044939578295173158) (lf 16175194321) (lf 16175194321)) (lf 981868290710913048)) (node (node (lf 29140078370853) (lf 1117004865827602484) (lf 29140078370853) (lf 29140078370853)) (node (lf 1745107) (lf 1044916486805815308) (lf 1745107) (lf 1745107)) (lf 2089185) (lf 14630469643)))) (node (node (node (node (lf 548875) (lf 139646433034247) (lf 548875) (lf 548875)) (node (lf 88859811120685952419553286) (lf 1144040757645852724) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1827015) (lf 7453232280287582666764) (lf 1827015) (lf 1827015)) (lf 3260681)) (node (node (lf 1433739) (lf 136349643374616) (lf 1433739) (lf 1433739)) (node (lf 131953275027628) (lf 136353669906516) (lf 131953275027628) (lf 131953275027628)) (node (lf 15101206689) (lf 8191048005539336503318) (lf 15101206689) (lf 15101206689)) (lf 3350935)) (node (node (lf 12282175639) (lf 139646432870440) (lf 12282175639) (lf 12282175639)) (node (lf 11732696719070832476190) (lf 9372063002007264231514) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1630363545429098538) (lf 7674638256163890004000) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3375473)) (node (node (lf 6375858207) (lf 9150503889449974857772) (lf 6375858207) (lf 6375858207)) (node (lf 182524098199564) (lf 792724797103849480) (lf 182524098199564) (lf 182524098199564)) (node (lf 135255098540210) (lf 999910174259494954) (lf 135255098540210) (lf 135255098540210)) (lf 112155286634503))) (node (node (node (lf 1409359877) (lf 1080983766396960858) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 9371864823832450269238) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 136354475966616) (lf 8191029990041315360788) (lf 136354475966616) (lf 136354475966616)) (lf 3195157)) (node (node (lf 10805715085) (lf 774704900767809564) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 131956697071716) (lf 30239992635415) (lf 30239992635415)) (node (lf 8634112179769926238370) (lf 891813891356016662) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391821)) (node (node (lf 10805780631) (lf 136347495497768) (lf 10805780631) (lf 10805780631)) (node (lf 1630403) (lf 127552744161288) (lf 1630403) (lf 1630403)) (node (lf 69826572574767) (lf 101166075953188) (lf 69826572574767) (lf 69826572574767)) (lf 3506553)) (node (node (lf 10625473221738958618640) (lf 9150638997438796218412) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7449862223) (lf 104465953177608) (lf 7449862223) (lf 7449862223)) (node (lf 2023607) (lf 909835988728627270) (lf 2023607) (lf 2023607)) (lf 1105972))) (node (node (node (lf 79790579942186610048679940) (lf 1144046255204073483) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96768634421388) (lf 136351925076026) (lf 96768634421388) (lf 96768634421388)) (node (lf 120410617757850) (lf 828753600833699860) (lf 120410617757850) (lf 120410617757850)) (lf 3211553)) (node (node (lf 14161191059) (lf 100066027552796) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1117004865827602504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13208400242012121219110) (lf 720660605593452570) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391835)) (node (node (lf 120409073868947) (lf 1116987273641361452) (lf 120409073868947) (lf 120409073868947)) (node (lf 15302557900) (lf 693636807732150280) (lf 15302557900) (lf 15302557900)) (node (lf 1144046262788374702) (lf 101166210170918) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 131950455947275)) (node (node (lf 1335331) (lf 15033172020) (lf 1335331) (lf 1335331)) (node (lf 123709085556881) (lf 1071967769371164680) (lf 123709085556881) (lf 123709085556881)) (node (lf 1720444884026638398) (lf 1044946177512521798) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 102263641669690))) (node (node (node (lf 95118293082253) (lf 10200973336) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 16643981384) (lf 16040452263) (lf 16040452263)) (node (lf 14967070879) (lf 127555698065428) (lf 14967070879) (lf 14967070879)) (lf 3309867)) (node (node (lf 117108525670547) (lf 8486457122796149047324) (lf 117108525670547) (lf 117108525670547)) (node (lf 12752216242) (lf 8412670172889455689804) (lf 12752216242) (lf 12752216242)) (node (lf 9076843046387410583718) (lf 1044943975536443418) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391845)) (node (node (lf 88521223348365) (lf 116559775957036) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979623499) (lf 127553683800072) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175145137) (lf 1044946175365038118) (lf 16175145137) (lf 16175145137)) (lf 1080947482513244184)) (node (node (lf 55528894341157) (lf 1026937269984591924) (lf 55528894341157) (lf 55528894341157)) (node (lf 1794259) (lf 1044917586317459468) (lf 1794259) (lf 1794259)) (lf 139654621692128) (lf 15301640199)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008918473160097803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 102266795671606) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630359) (lf 828759097855049740) (lf 1630359) (lf 1630359)) (lf 3195149)) (node (node (lf 783713206245867654) (lf 1080947480969412632) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1466419) (lf 126458467762266) (lf 1466419) (lf 1466419)) (node (lf 6913040483) (lf 1044923084546768918) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 6715326495144419672198) (lf 1008908577555300392) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200551866543) (lf 9150639029324633423974) (lf 140200551866543) (lf 140200551866543)) (node (lf 130857656139978) (lf 936849888300892192) (lf 130857656139978) (lf 130857656139978)) (lf 3482023)) (node (node (lf 14966595743) (lf 9150539918246993887276) (lf 14966595743) (lf 14966595743)) (node (lf 13758980237) (lf 936839987327189000) (lf 13758980237) (lf 13758980237)) (node (lf 8121147447) (lf 999900284157935664) (lf 8121147447) (lf 8121147447)) (lf 126452897726504))) (node (node (node (lf 2483200005) (lf 1035951068658057312) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 9371972910223507357750) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232909840411) (lf 6051252713483388846100) (lf 52232909840411) (lf 52232909840411)) (lf 3211543)) (node (node (lf 14027071633) (lf 954848888546983964) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578646) (lf 131956831289446) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 195719848542244) (lf 127555698081814) (lf 195719848542244) (lf 195719848542244)) (lf 3178833)) (node (node (lf 12416458905) (lf 1144026463994478632) (lf 12416458905) (lf 12416458905)) (node (lf 13624729795) (lf 720657306387382280) (lf 13624729795) (lf 13624729795)) (node (lf 110620845065368920025317422) (lf 855785095276511268) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3416479)) (node (node (lf 10625756950164750401552) (lf 1008906378532012084) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 53331750395977) (lf 122058139484168) (lf 53331750395977) (lf 53331750395977)) (node (lf 25233924214) (lf 1071965575314260038) (lf 25233924214) (lf 25233924214)) (lf 123154362794036))) (node (node (node (lf 1138699) (lf 8412417942723020161048) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 8265096210403906191418) (lf 4228259887) (lf 4228259887)) (node (lf 53332690034719) (lf 8781397857995132813332) (lf 53332690034719) (lf 53332690034719)) (lf 3195173)) (node (node (lf 12013756563) (lf 112160655638556) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1008926169741606984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135805726957799) (lf 936833390257455130) (lf 135805726957799) (lf 135805726957799)) (lf 3162463)) (node (node (lf 8043618171440365453450) (lf 8043600165833586163756) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027628456416746422278) (lf 792716001010696200) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 62129856716849) (lf 7674638259462424887334) (lf 62129856716849) (lf 62129856716849)) (lf 83572212269080)) (node (node (lf 11208532131) (lf 16107044916) (lf 11208532131) (lf 11208532131)) (node (lf 131955422757008) (lf 130857453862920) (lf 131955422757008) (lf 131955422757008)) (node (lf 17114718399) (lf 1071984267951456326) (lf 17114718399) (lf 17114718399)) (lf 589831))) (node (node (node (lf 774704907479523466) (lf 1080947480969248792) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941189365801) (lf 125358016593996) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332689952801) (lf 1044943975133790228) (lf 53332689952801) (lf 53332689952801)) (lf 3309873)) (node (node (lf 116558434312338) (lf 94562832187432) (lf 116558434312338) (lf 116558434312338)) (node (lf 483381) (lf 9371954907919625748556) (lf 483381) (lf 483381)) (node (lf 136904835916005) (lf 828752502127362080) (lf 136904835916005) (lf 136904835916005)) (lf 3359079)) (node (node (lf 86321998758028) (lf 126455380754476) (lf 86321998758028) (lf 86321998758028)) (node (lf 120410282221763) (lf 87963749056520) (lf 120410282221763) (lf 120410282221763)) (node (lf 974947) (lf 101166881308714) (lf 974947) (lf 974947)) (lf 85771235524636)) (node (node (lf 125355869642914) (lf 1117009263874179124) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698569875) (lf 6493974566855176880140) (lf 14698569875) (lf 14698569875)) (lf 3227907) (lf 15435874315)))) (node (node (node (node (lf 1204363) (lf 1144026463994478603) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 119858981978166) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1843413) (lf 936849886958714892) (lf 1843413) (lf 1843413)) (lf 3326221)) (node (node (lf 3288473613) (lf 9150503878454858579992) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 139652607492186) (lf 12282388643) (lf 12282388643)) (node (lf 15772459235) (lf 828753600967917590) (lf 15772459235) (lf 15772459235)) (lf 3408201)) (node (node (lf 18143619768329) (lf 14227767336) (lf 18143619768329) (lf 18143619768329)) (node (lf 1144019321196298414) (lf 720652908340805640) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1957999) (lf 7305766425083811184672) (lf 1957999) (lf 1957999)) (lf 3424627)) (node (node (lf 12819095703) (lf 9150566939844758159404) (lf 12819095703) (lf 12819095703)) (node (lf 5436465223) (lf 12348375048) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 1044943977012838448) (lf 16712130791) (lf 16712130791)) (lf 139646432772103))) (node (node (node (lf 319495) (lf 1117015861950873696) (lf 319495) (lf 319495)) (node (lf 3288703013) (lf 112162668904506) (lf 3288703013) (lf 3288703013)) (node (lf 1558295504352788506) (lf 7305631310497920057364) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326231)) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 136355146301546) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789605) (lf 8191210135125922136086) (lf 15369789605) (lf 15369789605)) (lf 3342673)) (node (node (lf 85232590831888008332066826) (lf 1144039658134208552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 101165002031112) (lf 15235375299) (lf 15235375299)) (node (lf 132507192090799) (lf 1071957877390688292) (lf 132507192090799) (lf 132507192090799)) (lf 3441023)) (node (node (lf 123705863938201) (lf 1144014369366392884) (lf 123705863938201) (lf 123705863938201)) (node (lf 53331750363153) (lf 909835981346619400) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712016057) (lf 999913478834339920) (lf 16712016057) (lf 16712016057)) (lf 12214255623))) (node (node (node (lf 614411) (lf 774702701744554008) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 13690830920) (lf 7449468971) (lf 7449468971)) (node (lf 69825364451359) (lf 7305703368091958116372) (lf 69825364451359) (lf 69825364451359)) (lf 3211559)) (node (node (lf 29139004497941) (lf 125354795368476) (lf 29139004497941) (lf 29139004497941)) (node (lf 136351858475160) (lf 1144037459110920264) (lf 136351858475160) (lf 136351858475160)) (node (lf 131407143526599) (lf 891813891624452122) (lf 131407143526599) (lf 131407143526599)) (lf 3318163)) (node (node (lf 18143888236557) (lf 9371765739143089799212) (lf 18143888236557) (lf 18143888236557)) (node (lf 15503777987) (lf 936831191234035720) (lf 15503777987) (lf 15503777987)) (node (lf 202317723467824) (lf 936849888703545382) (lf 202317723467824) (lf 202317723467824)) (lf 83571943997464)) (node (node (lf 15235080355) (lf 116553870278708) (lf 15235080355) (lf 15235080355)) (node (lf 6107603027) (lf 828743704692031500) (lf 6107603027) (lf 6107603027)) (node (lf 140203773386943) (lf 1071984269562069086) (lf 140203773386943) (lf 140203773386943)) (lf 14227767303))) (node (node (node (lf 385041) (lf 10201137176) (lf 385041) (lf 385041)) (node (lf 62125695672337) (lf 136353133035596) (lf 62125695672337) (lf 62125695672337)) (node (lf 193520556703776) (lf 8191291198819703324692) (lf 193520556703776) (lf 193520556703776)) (lf 3506485)) (node (node (lf 30238650343447) (lf 1144008871808172072) (lf 30238650343447) (lf 30238650343447)) (node (lf 434205) (lf 8634058127770183745620) (lf 434205) (lf 434205)) (node (lf 131957033582820) (lf 828753601639006240) (lf 131957033582820) (lf 131957033582820)) (lf 3359083)) (node (node (lf 2214846487) (lf 139649520484396) (lf 2214846487) (lf 2214846487)) (node (lf 981896882577490058) (lf 891800691847462920) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 679987) (lf 114361557975082) (lf 679987) (lf 679987)) (lf 954848892238331932)) (node (node (lf 30239321546787) (lf 1053962166686400564) (lf 30239321546787) (lf 30239321546787)) (node (lf 186922681647124) (lf 8191075021639542636556) (lf 186922681647124) (lf 186922681647124)) (lf 3449251) (lf 16643981323))))) (node (node (node (node (node (lf 286725) (lf 123151745351691) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 1144039658134208564) (lf 56628540203047) (lf 56628540203047)) (node (lf 1827027) (lf 7674584201973245181964) (lf 1827027) (lf 1827027)) (lf 3178761)) (node (node (lf 1302673) (lf 125354526933016) (lf 1302673) (lf 1302673)) (node (lf 132503030849709) (lf 126458065109076) (lf 132503030849709) (lf 132503030849709)) (node (lf 123710025113761) (lf 828747003898052630) (lf 123710025113761) (lf 123710025113761)) (lf 3162431)) (node (node (lf 10268893331) (lf 123151745187880) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705591) (lf 9371954915616207143002) (lf 69823216705591) (lf 69823216705591)) (node (lf 61030076801099) (lf 127554086584352) (lf 61030076801099) (lf 61030076801099)) (lf 3285391)) (node (node (lf 6375596059) (lf 1144008871808401452) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921869) (lf 1071944679626637320) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 909835981346619434) (lf 1859795) (lf 1859795)) (lf 327687))) (node (node (node (lf 1597603) (lf 1144030862041055243) (lf 1597603) (lf 1597603)) (node (lf 1333091880732508168) (lf 131953610063926) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 15101239449) (lf 828744804740546580) (lf 15101239449) (lf 15101239449)) (lf 3293455)) (node (node (lf 3288604689) (lf 9150566928849641881624) (lf 3288604689) (lf 3288604689)) (node (lf 3557072917) (lf 136354475212896) (lf 3557072917) (lf 3557072917)) (node (lf 15504007331) (lf 828759098526138390) (lf 15504007331) (lf 15504007331)) (lf 3293515)) (node (node (lf 101715094462613) (lf 16107044904) (lf 101715094462613) (lf 101715094462613)) (node (lf 5033746499) (lf 891789696731021320) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574823) (lf 828753601907441700) (lf 69826572574823) (lf 69826572574823)) (lf 3424633)) (node (node (lf 53328528793625) (lf 8634112148975479734316) (lf 53328528793625) (lf 53328528793625)) (node (lf 7449731147) (lf 936845484885409800) (lf 7449731147) (lf 7449731147)) (node (lf 17114783927) (lf 999903583229689918) (lf 17114783927) (lf 17114783927)) (lf 94567060275244))) (node (node (node (lf 40133852209157) (lf 1080992560946429963) (lf 40133852209157) (lf 40133852209157)) (node (lf 11812577444) (lf 126456320278586) (lf 11812577444) (lf 11812577444)) (node (lf 122060489244874) (lf 7305649324896429572116) (lf 122060489244874) (lf 122060489244874)) (lf 3244315)) (node (node (lf 10134659219) (lf 1053928081825628188) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 954875276826345544) (lf 105015642742935) (lf 105015642742935)) (node (lf 61029808136231) (lf 8191291199919214952470) (lf 61029808136231) (lf 61029808136231)) (lf 3490133)) (node (node (lf 120407060603027) (lf 1008900880973856812) (lf 120407060603027) (lf 120407060603027)) (node (lf 14228750530) (lf 999880487445102600) (lf 14228750530) (lf 14228750530)) (node (lf 140203773485231) (lf 1044943976207532068) (lf 140203773485231) (lf 140203773485231)) (lf 1105931)) (node (node (lf 1008894837821505680) (lf 13690830900) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 101553901350691461298487312) (lf 936859778536783880) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1720444884563640414) (lf 7674737351848366751806) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 12482723847))) (node (node (node (lf 80999653353768227677749252) (lf 774702702281457688) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 15435874376) (lf 12819243183) (lf 12819243183)) (node (lf 123710025195679) (lf 909828289731313684) (lf 123710025195679) (lf 123710025195679)) (lf 3162411)) (node (node (lf 83418980732527781374738436) (lf 139648446742556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228341803) (lf 1144042956669141064) (lf 4228341803) (lf 4228341803)) (node (lf 9076870068535266394310) (lf 8191210137324945391642) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490145)) (node (node (lf 88521223397525) (lf 9371783753541599313964) (lf 88521223397525) (lf 88521223397525)) (node (lf 180325276262408) (lf 747682203089190920) (lf 180325276262408) (lf 180325276262408)) (node (lf 16175194289) (lf 7453376409769309945894) (lf 16175194289) (lf 16175194289)) (lf 1008889888475185176)) (node (node (lf 55528357437477) (lf 1144026463994478644) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698586323) (lf 828744804203675660) (lf 14698586323) (lf 14698586323)) (lf 2040049) (lf 14630871130)))) (node (node (node (node (lf 286739) (lf 139647037456456) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 1117021358502264884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 2023647) (lf 7674593209172499939340) (lf 2023647) (lf 2023647)) (lf 3293449)) (node (node (lf 1302663) (lf 139648178307096) (lf 1302663) (lf 1302663)) (node (lf 1080961229026328720) (lf 139652204838996) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1843361) (lf 828750302432985110) (lf 1843361) (lf 1843361)) (lf 3547567)) (node (node (lf 10671546515) (lf 12214255656) (lf 10671546515) (lf 10671546515)) (node (lf 105015911309487) (lf 9150639026026098540640) (lf 105015911309487) (lf 105015911309487)) (node (lf 1630363545428901930) (lf 1044931881311010848) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408241)) (node (node (lf 10805829787) (lf 9371864818334892130348) (lf 10805829787) (lf 10805829787)) (node (lf 182524299550732) (lf 101166210138120) (lf 182524299550732) (lf 182524299550732)) (node (lf 2023543) (lf 855785096081817648) (lf 2023543) (lf 2023543)) (lf 116553870016519))) (node (node (node (lf 2483101701) (lf 1080983764853276683) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 8855392018564662329398) (lf 1417261) (lf 1417261)) (node (lf 1794139) (lf 1044917586854330388) (lf 1794139) (lf 1794139)) (lf 3227925)) (node (node (lf 11879456909) (lf 85765396955164) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 136354743648356) (lf 34638307581975) (lf 34638307581975)) (node (lf 1876069) (lf 909828289865531414) (lf 1876069) (lf 1876069)) (lf 3440973)) (node (node (lf 12416393367) (lf 139646433034280) (lf 12416393367) (lf 12416393367)) (node (lf 1663171) (lf 1071933684510195720) (lf 1663171) (lf 1663171)) (node (lf 69826438324327) (lf 828759099465662500) (lf 69826438324327) (lf 69826438324327)) (lf 3539321)) (node (node (lf 87046200935750735069642768) (lf 9371999926323713490988) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1712209) (lf 108863999754248) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 936857586492899398) (lf 2039929) (lf 2039929)) (lf 425995))) (node (node (node (lf 79791760533807327459983364) (lf 85772107743256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 139650460008506) (lf 1433647) (lf 1433647)) (node (lf 999919527894007962) (lf 7305658332095684329492) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244321)) (node (node (lf 10403111059) (lf 102265050841116) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 1144026463994478664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13208400238163494748198) (lf 7305631313796454940698) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440987)) (node (node (lf 6862900449933387776138) (lf 1144008871808237612) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1630279) (lf 720658405899026440) (lf 1630279) (lf 1630279)) (node (lf 1144046262788341934) (lf 891803990382428198) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 702645113813434392)) (node (node (lf 2617548835) (lf 15301640244) (lf 2617548835) (lf 2617548835)) (node (lf 132505178579089) (lf 127557308121096) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114783983) (lf 8781560015069509140550) (lf 17114783983) (lf 17114783983)) (lf 918836587893719098))) (node (node (node (lf 112710479126669) (lf 83567715975192) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 17046683720) (lf 16040583343) (lf 16040583343)) (node (lf 140202699612319) (lf 7453376399873705295892) (lf 140202699612319) (lf 140202699612319)) (lf 3326251)) (node (node (lf 117108525703317) (lf 8855392004271011168284) (lf 117108525703317) (lf 117108525703317)) (node (lf 104466155454618) (lf 8265123241897275113548) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076870068535266164902) (lf 6125057710773940551712) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424613)) (node (node (lf 720662262378037388) (lf 119858310889516) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99739700883462732043010058) (lf 1071941381091704840) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789224625) (lf 8191291208715307974694) (lf 132506789224625) (lf 132506789224625)) (lf 1116976279532273688)) (node (node (lf 88255274378863047984037892) (lf 1035944469373550644) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 7305604284502109274124) (lf 1728707) (lf 1728707)) (lf 3162371) (lf 15301640203)))) (node (node (node (node (lf 1204359) (lf 1053954470104891403) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 12214403126) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 2023575) (lf 7305703363693911605260) (lf 2023575) (lf 2023575)) (lf 3244301)) (node (node (lf 1187857) (lf 1143997876692123672) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 128657491050586) (lf 3691421747) (lf 3691421747)) (node (lf 7181475939) (lf 828752501456273430) (lf 7181475939) (lf 7181475939)) (lf 3260743)) (node (node (lf 1253401) (lf 1080966172666970152) (lf 1253401) (lf 1253401)) (node (lf 140200551866527) (lf 9372063010803357253738) (lf 140200551866527) (lf 140200551866527)) (node (lf 15973834978) (lf 999900283084193824) (lf 15973834978) (lf 15973834978)) (lf 3506545)) (node (node (lf 10671579287) (lf 9371900847131911159852) (lf 10671579287) (lf 10671579287)) (node (lf 14027432077) (lf 999890383049900040) (lf 14027432077) (lf 14027432077)) (node (lf 8523800679) (lf 127555698294832) (lf 8523800679) (lf 8523800679)) (lf 128649974317063))) (node (node (node (lf 1105927) (lf 1053965465221333003) (lf 1105927) (lf 1105927)) (node (lf 3020251173) (lf 9371981917422762115126) (lf 3020251173) (lf 3020251173)) (node (lf 1558297154224275530) (lf 6125039689778361270292) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227927)) (node (node (lf 14027202705) (lf 1008892084880736284) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091763) (lf 136354877866086) (lf 105015777091763) (lf 105015777091763)) (node (lf 195719848542244) (lf 1071957876451164182) (lf 195719848542244) (lf 195719848542244)) (lf 3211601)) (node (node (lf 828750302635278484) (lf 981901273039798312) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 14161600707) (lf 738671705165299720) (lf 14161600707) (lf 14161600707)) (node (lf 110621361578709332299202606) (lf 891813892295540772) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3359103)) (node (node (lf 88521357631641) (lf 1026920777309929524) (lf 88521357631641) (lf 88521357631641)) (node (lf 62127843418185) (lf 15570763784) (lf 62127843418185) (lf 62127843418185)) (node (lf 3080313) (lf 936859785516154954) (lf 3080313) (lf 3080313)) (lf 123154631229492))) (node (node (node (lf 106507) (lf 8486204919017992585240) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 8855392020763685584954) (lf 7449485359) (lf 7449485359)) (node (lf 69825498701903) (lf 891794094777778196) (lf 69825498701903) (lf 69825498701903)) (lf 3227941)) (node (node (lf 14161240211) (lf 116558702215196) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1080983764853276744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131407277777095) (lf 999883785980166170) (lf 131407277777095) (lf 131407277777095)) (lf 3211615)) (node (node (lf 8043618172539877081226) (lf 8264961094718503436332) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 98531217785703672605851654) (lf 101165136265224) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 202317723713616) (lf 855785095410728998) (lf 202317723713616) (lf 202317723713616)) (lf 10200743943)) (node (node (lf 12013838499) (lf 16643981364) (lf 12013838499) (lf 12013838499)) (node (lf 1080987069898653840) (lf 5903624713299868942348) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 17114587327) (lf 8191291228506517274698) (lf 17114587327) (lf 17114587327)) (lf 1105992))) (node (node (node (lf 918820095555379338) (lf 1143997876691959832) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 62125695688745) (lf 126457528238156) (lf 62125695688745) (lf 62125695688745)) (node (lf 193520556818512) (lf 8781541973183208931348) (lf 193520556818512) (lf 193520556818512)) (lf 3391797)) (node (node (lf 116558702747794) (lf 954857684640038952) (lf 116558702747794) (lf 116558702747794)) (node (lf 483373) (lf 9150666036628746534988) (lf 483373) (lf 483373)) (node (lf 136905372803301) (lf 7305649331493499338784) (lf 136905372803301) (lf 136905372803301)) (lf 3408231)) (node (node (lf 87971467526284) (lf 128654404042796) (lf 87971467526284) (lf 87971467526284)) (node (lf 129206375243971) (lf 792721498568917000) (lf 129206375243971) (lf 129206375243971)) (node (lf 974931) (lf 891809487940616234) (lf 974931) (lf 974931)) (lf 10469212167)) (node (node (lf 15302172834) (lf 1144030862041055284) (lf 15302172834) (lf 15302172834)) (node (lf 1744981) (lf 7305631306099873546252) (lf 1744981) (lf 1744981)) (lf 3318163) (lf 15704342535)))) (node (node (node (node (lf 1335435) (lf 1008922873824018516) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 123157516910646) (lf 26940786663461) (lf 26940786663461)) (node (lf 2040021) (lf 127555697999884) (lf 2040021) (lf 2040021)) (lf 3162383)) (node (node (lf 5435957261) (lf 8412670144302153367576) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 125359358771296) (lf 12282388627) (lf 12282388627)) (node (lf 15369789635) (lf 7305658333195195957270) (lf 15369789635) (lf 15369789635)) (lf 3424585)) (node (node (lf 18143619751945) (lf 14630469672) (lf 18143619751945) (lf 18143619751945)) (node (lf 1144019321196298398) (lf 738667307118723080) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 62129856929895) (lf 8191246169420499304480) (lf 62129856929895) (lf 62129856929895)) (lf 3506547)) (node (node (lf 14966579351) (lf 9371927868729675431980) (lf 14966579351) (lf 14966579351)) (node (lf 6376005711) (lf 108856349114376) (lf 6376005711) (lf 6376005711)) (node (lf 2040055) (lf 1044949474571059248) (lf 2040055) (lf 2040055)) (lf 11543085063))) (node (node (node (lf 581639) (lf 1144037459715145824) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 116560715481146) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610245066955) (lf 1044923084412551188) (lf 122610245066955) (lf 122610245066955)) (lf 3424537)) (node (node (lf 1812111379) (lf 10469408796) (lf 1812111379) (lf 1812111379)) (node (lf 135802505339063) (lf 139653681234026) (lf 135802505339063) (lf 135802505339063)) (node (lf 15638241445) (lf 7674737329858134196246) (lf 15638241445) (lf 15638241445)) (lf 3375445)) (node (node (lf 87421711769747) (lf 819749693805723692) (lf 87421711769747) (lf 87421711769747)) (node (lf 14295867587) (lf 855765297221763080) (lf 14295867587) (lf 14295867587)) (node (lf 140203907735783) (lf 7305766427282834440228) (lf 140203907735783) (lf 140203907735783)) (lf 3473791)) (node (node (lf 123705863938193) (lf 12482723892) (lf 123705863938193) (lf 123705863938193)) (node (lf 62127843385361) (lf 936857579513495560) (lf 62127843385361) (lf 62127843385361)) (node (lf 2039993) (lf 127557308973136) (lf 2039993) (lf 2039993)) (lf 12214255627))) (node (node (node (lf 1155211) (lf 83566373699608) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 14227767368) (lf 4228243495) (lf 4228243495)) (node (lf 12913153249393756454942) (lf 7453277320681902964756) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227943)) (node (node (lf 46731190542357) (lf 126454307012636) (lf 46731190542357) (lf 46731190542357)) (node (lf 136351858475160) (lf 1053968763756265544) (lf 136351858475160) (lf 136351858475160)) (node (lf 131407143526567) (lf 936849887898239002) (lf 131407143526567) (lf 131407143526567)) (lf 3342687)) (node (node (lf 15944730714125) (lf 102266124582956) (lf 15944730714125) (lf 15944730714125)) (node (lf 126457193447558) (lf 999881586956746760) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175194345) (lf 999900283486847014) (lf 16175194345) (lf 16175194345)) (lf 918817895927611416)) (node (node (lf 1017911383462019235) (lf 136347495497780) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 5704933443) (lf 7305577262904345001996) (lf 5704933443) (lf 5704933443)) (lf 1148553160883421374) (lf 14227767307))) (node (node (node (lf 385055) (lf 112160387203096) (lf 385055) (lf 385055)) (node (lf 62125695639569) (lf 139651667968076) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101321425) (lf 1044949472692011028) (lf 15101321425) (lf 15101321425)) (lf 3522869)) (node (node (lf 84022336846697872777953286) (lf 426024) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 368669) (lf 8634103163766457532500) (lf 368669) (lf 368669)) (node (lf 136355080093924) (lf 7305658338692754096160) (lf 136355080093924) (lf 136355080093924)) (lf 3391851)) (node (node (lf 4228128799) (lf 918828887084433452) (lf 4228128799) (lf 4228128799)) (node (lf 1053954476615417994) (lf 909815090625380360) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1666396739890462770) (lf 122058139484202) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008892087498440732)) (node (node (lf 30239724216359) (lf 1080983764853276724) (lf 30239724216359) (lf 30239724216359)) (node (lf 186922681647124) (lf 1044923083875680268) (lf 186922681647124) (lf 186922681647124)) (lf 3482023) (lf 16644137080))))) (node (node (node (node (node (lf 548869) (lf 128649974579211) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 1053968763756265524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728711) (lf 828753600296828940) (lf 1728711) (lf 1728711)) (lf 3211529)) (node (node (lf 1433745) (lf 128653061865496) (lf 1433745) (lf 1433745)) (node (lf 132503030833297) (lf 128657088397396) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101321377) (lf 7010456384819777716246) (lf 15101321377) (lf 15101321377)) (lf 3277119)) (node (node (lf 100615985504407) (lf 128649974415400) (lf 100615985504407) (lf 100615985504407)) (node (lf 69823216672815) (lf 8855491117547673960538) (lf 69823216672815) (lf 69823216672815)) (node (lf 61030076604459) (lf 828759099197227040) (lf 61030076604459) (lf 61030076604459)) (lf 3309935)) (node (node (lf 4228112407) (lf 8043699245025388494892) (lf 4228112407) (lf 4228112407)) (node (lf 182524299550794) (lf 101166075904008) (lf 182524299550794) (lf 182524299550794)) (node (lf 1859763) (lf 936857579513495594) (lf 1859763) (lf 1859763)) (lf 327691))) (node (node (node (lf 873787397950750854) (lf 1008926169741606923) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 90067113590792198824411146) (lf 136351656640566) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16711852185) (lf 7305586274501646270484) (lf 16711852185) (lf 16711852185)) (lf 3326223)) (node (node (lf 5436088337) (lf 8855446045267516456984) (lf 5436088337) (lf 5436088337)) (node (lf 1387137825643986964) (lf 139653010145376) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15772442819) (lf 7305703369191469744150) (lf 15772442819) (lf 15772442819)) (lf 3342667)) (node (node (lf 10268893333) (lf 16643981352) (lf 10268893333) (lf 10268893333)) (node (lf 5570617411) (lf 909804095508938760) (lf 5570617411) (lf 5570617411)) (node (lf 62129856897071) (lf 7305658340891777351716) (lf 62129856897071) (lf 62129856897071)) (lf 3449251)) (node (node (lf 53328528777241) (lf 9150620983040286703660) (lf 53328528777241) (lf 53328528777241)) (node (lf 6375989319) (lf 999895880608120840) (lf 6375989319) (lf 6375989319)) (node (lf 2023655) (lf 127556101013566) (lf 2023655) (lf 2023655)) (lf 1008900883591462956))) (node (node (node (lf 40134926016521) (lf 1117024658043895920) (lf 40134926016521) (lf 40134926016521)) (node (lf 11812577420) (lf 128655343566906) (lf 11812577420) (lf 11812577420)) (node (lf 122060489244826) (lf 7674584206371291693076) (lf 122060489244826) (lf 122060489244826)) (lf 3277083)) (node (node (lf 10403094675) (lf 1080949679992504348) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 981896874993221704) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427854647335) (lf 1044949472826228758) (lf 65427854647335) (lf 65427854647335)) (lf 3539285)) (node (node (lf 120409073885339) (lf 1026915279751774252) (lf 120409073885339) (lf 120409073885339)) (node (lf 15302492354) (lf 127553281097736) (lf 15302492354) (lf 15302492354)) (node (lf 1144046262788374758) (lf 8191291207615796346916) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 112159246352395)) (node (node (lf 1008894837821472912) (lf 14227767348) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 101553901350691461298454544) (lf 999910174259494920) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1720444884563640382) (lf 1044946176975650878) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 12483354682))) (node (node (node (lf 81000833945388945089052676) (lf 94568200896536) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 15704342600) (lf 16040468655) (lf 16040468655)) (node (lf 15101321375) (lf 936849887495585812) (lf 15101321375) (lf 15101321375)) (lf 3195179)) (node (node (lf 86321931657363) (lf 954848888547246108) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638576050203) (lf 1117024657037197384) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076870068535266394278) (lf 7453376403172240179226) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3514795)) (node (node (lf 88521223397517) (lf 11543314476) (lf 88521223397517) (lf 88521223397517)) (node (lf 1663051) (lf 891797393312530440) (lf 1663051) (lf 1663051)) (node (lf 132507191877809) (lf 7674737338654227218470) (lf 132507191877809) (lf 132507191877809)) (lf 1026904286984699928)) (node (node (lf 29139809902597) (lf 981901273039798324) (lf 29139809902597) (lf 29139809902597)) (node (lf 14295916739) (lf 7305586270103599759372) (lf 14295916739) (lf 14295916739)) (lf 2040033) (lf 15033491552)))) (node (node (node (node (lf 548883) (lf 139646433034251) (lf 548883) (lf 548883)) (node (lf 100617059360931) (lf 1144042956669141044) (lf 100617059360931) (lf 100617059360931)) (node (lf 1826967) (lf 1044926382410612748) (lf 1826967) (lf 1826967)) (lf 3326217)) (node (node (lf 1433735) (lf 918817891968155672) (lf 1433735) (lf 1433735)) (node (lf 131953275027600) (lf 123159932829786) (lf 131953275027600) (lf 131953275027600)) (node (lf 15101206689) (lf 7305631311597431685142) (lf 15101206689) (lf 15101206689)) (lf 3162439)) (node (node (lf 12282159251) (lf 12482723880) (lf 12282159251) (lf 12282159251)) (node (lf 105015911309471) (lf 9371999954911015813216) (lf 105015911309471) (lf 105015911309471)) (node (lf 1630361895557480490) (lf 855785095008075808) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3441009)) (node (node (lf 10805829783) (lf 8043735273822407524396) (lf 10805829783) (lf 10805829783)) (node (lf 14027432139) (lf 891803990382395400) (lf 14027432139) (lf 14027432139)) (node (lf 8523817079) (lf 891813893100847152) (lf 8523817079) (lf 8523817079)) (lf 116557292929064))) (node (node (node (lf 1409392645) (lf 1144034160575987723) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 8855419040162426601526) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232909905995) (lf 828747003763834900) (lf 52232909905995) (lf 52232909905995)) (lf 3293461)) (node (node (lf 14026940557) (lf 10469310492) (lf 14026940557) (lf 14026940557)) (node (lf 65424633159703) (lf 139653278580836) (lf 65424633159703) (lf 65424633159703)) (node (lf 23891583074) (lf 936849887629803542) (lf 23891583074) (lf 23891583074)) (lf 3457357)) (node (node (lf 10805780629) (lf 981896874993221672) (lf 10805780629) (lf 10805780629)) (node (lf 1728707) (lf 675621309442588680) (lf 1728707) (lf 1728707)) (node (lf 61030076833839) (lf 7305703376888051138596) (lf 61030076833839) (lf 61030076833839)) (lf 3187075)) (node (node (lf 10625756950164884652048) (lf 9372062976718496792620) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 53331750412361) (lf 111063023042568) (lf 53331750412361) (lf 53331750412361)) (node (lf 25233924214) (lf 999907981276201030) (lf 25233924214) (lf 25233924214)) (lf 9060286516))) (node (node (node (lf 79791760605864921497911300) (lf 702645109585575960) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 7822338323837052616762) (lf 3288719403) (lf 3288719403)) (node (lf 1826911) (lf 7674593213570546450452) (lf 1826911) (lf 1826911)) (lf 3277089)) (node (node (lf 12013723795) (lf 8633913981795782049820) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1008922871206674504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 131407277777123) (lf 828753601236353050) (lf 131407277777123) (lf 131407277777123)) (lf 3473755)) (node (node (lf 8043492070650799079562) (lf 100067101294636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 56629748359235) (lf 738672804676943880) (lf 56629748359235) (lf 56629748359235)) (node (lf 1144045712696983726) (lf 828759099599880230) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 702645114081869848)) (node (node (lf 2885984291) (lf 15435874356) (lf 2885984291) (lf 2885984291)) (node (lf 131956429430988) (lf 127558247759880) (lf 131956429430988) (lf 131956429430988)) (node (lf 17114783935) (lf 1044949476047454278) (lf 17114783935) (lf 17114783935)) (lf 981886982677020730))) (node (node (node (lf 112711552868493) (lf 1026904284635496472) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176731410598) (lf 116561923440716) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1144037465621479582) (lf 7674737328758622568468) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3178801)) (node (node (lf 85772108734610) (lf 9371900838335818137628) (lf 85772108734610) (lf 85772108734610)) (node (lf 12752216218) (lf 8855419052257054507084) (lf 12752216218) (lf 12752216218)) (node (lf 9076870067985174806694) (lf 738678302637850656) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381)) (node (node (lf 87971467575444) (lf 123156845821996) (lf 87971467575444) (lf 87971467575444)) (node (lf 99740291179273090748661770) (lf 738678302235164680) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16174948529) (lf 1044949473899970598) (lf 16174948529) (lf 16174948529)) (lf 1143997877296545816)) (node (node (lf 125905692565667) (lf 1053958868151468084) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728659) (lf 6051252709085342334988) (lf 1728659) (lf 1728659)) (lf 3187075) (lf 15301959780)))) (node (node (node (node (lf 1335431) (lf 1080976069815566412) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 112162400469046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14161600663) (lf 1044931879968833548) (lf 14161600663) (lf 14161600663)) (lf 3260685)) (node (node (lf 1140957193) (lf 8265060162915189489688) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 131956025983066) (lf 3959857203) (lf 3959857203)) (node (lf 7181492323) (lf 7305649325995941199894) (lf 7181492323) (lf 7181492323)) (lf 3293511)) (node (node (lf 18143619768341) (lf 589864) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551833775) (lf 666609712007053320) (lf 140200551833775) (lf 140200551833775)) (node (lf 15973834954) (lf 127555698163744) (lf 15973834954) (lf 15973834954)) (lf 3359091)) (node (node (lf 12819095707) (lf 8265123224305089069100) (lf 12819095707) (lf 12819095707)) (node (lf 114362968260748) (lf 127554489204744) (lf 114362968260748) (lf 114362968260748)) (node (lf 8523800631) (lf 1071957878195994672) (lf 8523800631) (lf 8523800631)) (lf 131950455947304))) (node (node (node (lf 73735) (lf 1080987064931844192) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 9372062982216054931510) (lf 24741897609229) (lf 24741897609229)) (node (lf 1558297154224275482) (lf 6493974571253223391252) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277079)) (node (node (lf 936845490254913676) (lf 1053928081825529884) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 101717107957927) (lf 139653412798566) (lf 101717107957927) (lf 101717107957927)) (node (lf 23891583012) (lf 7305766419586253045782) (lf 23891583012) (lf 23891583012)) (lf 3244369)) (node (node (lf 1269787) (lf 1053958868151468072) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 747678904554258440) (lf 15235342531) (lf 15235342531)) (node (lf 110621361574202983892762670) (lf 936849888569327652) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3383707)) (node (node (lf 123705863954589) (lf 1053942375476805684) (lf 123705863954589) (lf 123705863954589)) (node (lf 62128917192781) (lf 130854232637448) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040055) (lf 127556906319946) (lf 2040055) (lf 2040055)) (lf 136348502523956))) (node (node (node (lf 221195) (lf 8855139800492854706200) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 8265123232001670463546) (lf 3154468903) (lf 3154468903)) (node (lf 69825498701855) (lf 127553281277972) (lf 69825498701855) (lf 69825498701855)) (lf 3309861)) (node (node (lf 7748434236364146507923) (lf 119857237147676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416630936) (lf 1035951066443415624) (lf 12416630936) (lf 12416630936)) (node (lf 131407277777063) (lf 828759098794573850) (lf 131407277777063) (lf 131407277777063)) (lf 3244383)) (node (node (lf 1286173) (lf 8633895976193365557292) (lf 1286173) (lf 1286173)) (node (lf 12027736546106405347334) (lf 891795194289242120) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 202317723713584) (lf 891813892429758502) (lf 202317723713584) (lf 202317723713584)) (lf 10201653272)) (node (node (lf 15235063971) (lf 17046683700) (lf 15235063971) (lf 15235063971)) (node (lf 131956429430928) (lf 6124985642184786214924) (lf 131956429430928) (lf 131956429430928)) (node (lf 140204310388927) (lf 1044957173300052048) (lf 140204310388927) (lf 140204310388927)) (lf 589835))) (node (node (node (lf 918828891648401546) (lf 100065759117336) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055115281) (lf 128656551526476) (lf 26941055115281) (lf 26941055115281)) (node (lf 193520556818464) (lf 7674755343157132083220) (lf 193520556818464) (lf 193520556818464)) (lf 3424565)) (node (node (lf 116558702772373) (lf 981879282806915112) (lf 116558702772373) (lf 116558702772373)) (node (lf 483357) (lf 9372062994310682837068) (lf 483357) (lf 483357)) (node (lf 1117024664621465828) (lf 7674584212968361459744) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424615)) (node (node (lf 1302559) (lf 131952938975276) (lf 1302559) (lf 1302559)) (node (lf 129207314784459) (lf 101165807435784) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 104465953177642) (lf 811091) (lf 811091)) (lf 10470088732)) (node (node (lf 125355869642914) (lf 1008926169741606964) (lf 125355869642914) (lf 125355869642914)) (node (lf 22817710162) (lf 7453205258689818394636) (lf 22817710162) (lf 22817710162)) (lf 3326211) (lf 15704342539)))) (node (node (node (node (lf 1597579) (lf 1035944471588290644) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 125356540198966) (lf 22542605918217) (lf 22542605918217)) (node (lf 1745049) (lf 7674737324360576057356) (lf 1745049) (lf 1745049)) (lf 3211535)) (node (node (lf 2214731785) (lf 8486457120597125791768) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 126458870415456) (lf 12550824099) (lf 12550824099)) (node (lf 15369789603) (lf 7674593214670058078230) (lf 15369789603) (lf 15369789603)) (lf 3457353)) (node (node (lf 1261021641035644936) (lf 15033172008) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1144019321196232862) (lf 747674506507681800) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69826572574827) (lf 1044943975939096608) (lf 69826572574827) (lf 69826572574827)) (lf 3252619)) (node (node (lf 14966841503) (lf 8412724198492798189612) (lf 14966841503) (lf 14966841503)) (node (lf 7449747535) (lf 122052099260424) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 891817192172601406) (lf 16712130743) (lf 16712130743)) (lf 11543830572))) (node (node (node (lf 1237127) (lf 1144037459110920203) (lf 1237127) (lf 1237127)) (node (lf 3288702989) (lf 119859250413626) (lf 3288702989) (lf 3288702989)) (node (lf 122610245066907) (lf 6125057704176870785044) (lf 122610245066907) (lf 122610245066907)) (lf 3490073)) (node (node (lf 1812127763) (lf 85766739230748) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 136355548954736) (lf 105015642841255) (lf 105015642841255)) (node (lf 127558718603428) (lf 8191246163922941165590) (lf 127558718603428) (lf 127558718603428)) (lf 3391829)) (node (node (lf 102815008792731) (lf 11543150636) (lf 102815008792731) (lf 102815008792731)) (node (lf 15369609411) (lf 891794094777597960) (lf 15369609411) (lf 15369609411)) (node (lf 132507192058031) (lf 7453376408669798318116) (lf 132507192058031) (lf 132507192058031)) (lf 3506559)) (node (node (lf 725166411895472272) (lf 1026922976333217844) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 62128917192721) (lf 999907975236206600) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712016057) (lf 1071971072872398928) (lf 16712016057) (lf 16712016057)) (lf 100064618414134))) (node (node (node (lf 1269899) (lf 10200875032) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 14630469704) (lf 7449468967) (lf 7449468967)) (node (lf 105785658228184424664121374) (lf 7674638249566820237332) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309863)) (node (node (lf 46732801155093) (lf 128653330300956) (lf 46732801155093) (lf 46732801155093)) (node (lf 136351858475160) (lf 1080990361923141704) (lf 136351858475160) (lf 136351858475160)) (node (lf 127008828350631) (lf 999900282681540634) (lf 127008828350631) (lf 127008828350631)) (lf 3375457)) (node (node (lf 18143888187405) (lf 7822257251347178405932) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453641) (lf 127553415331848) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192074449) (lf 127555698212902) (lf 132507192074449) (lf 132507192074449)) (lf 954846692946640920)) (node (node (lf 1351717) (lf 954875276826345524) (lf 1351717) (lf 1351717)) (node (lf 5704933395) (lf 7453151215494289850380) (lf 5704933395) (lf 5704933395)) (lf 2089209) (lf 14228217940))) (node (node (node (lf 81605370723245044590002182) (lf 116558433779736) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 119860995244116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1843423) (lf 8781587009179482718228) (lf 1843423) (lf 1843423)) (lf 3359031)) (node (node (lf 10256524826167014998022) (lf 112155286732840) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1423169371576303644) (lf 9150666041026793046100) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 136355549880550) (lf 7674593220167616217120) (lf 136355549880550) (lf 136355549880550)) (lf 3441003)) (node (node (lf 6375612447) (lf 981879282807144492) (lf 6375612447) (lf 6375612447)) (node (lf 1053962173263995018) (lf 936836688792256520) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 2023651) (lf 15570763818) (lf 2023651) (lf 2023651)) (lf 1035913685262712860)) (node (node (lf 56628540153895) (lf 1117012562409111604) (lf 56628540153895) (lf 56628540153895)) (node (lf 22817710100) (lf 6493992581253686394892) (lf 22817710100) (lf 22817710100)) (lf 3514795) (lf 17046683659))))))
set_option maxRecDepth 524288 in
private def p28250 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xedc1c3422b80b208aa1b8c05b06e11bde393871a8ddb1c9c37b469d8e4e1a7231ec7270c791b9e39386ec8d571ccc35545f38e3e17ca32ac71f0ca918b638f862c8d431cbc75045ed8e5e17b2346c72f0d4119f6346867c8dcb1b9c37246d18dce1b42362c6e70d891ac637386b08df71c4c38046f98e261be2357c7130d5d1a7e389869e8ddf1c4c37745f78e6e17da379c7370df51b7639b86f28d171a2c38446db8d161b7235dc68b0d751b6636d87068caf1b6c32b46838e0a1b62327c7050c9d17c639885f08ca71cc4329457d8e3a15f22fbc7170af90bfe34182fe802717dc00945f38be6004a2f8c5f1002517b62f680129cb702fc01c8e5a9d9b05e47664e7f808239fa6fbc0b31bed01de02e8076842b010410a437d80c20df210cc0410431085e02082168437010410d435d80860d72089c03f022501d602e807480e701740394ddd80be37720a7c05f029d053602f814c82a7017c0a94ecf845a07c2766c057017a056409c4ecb894e009a764c39507a539d60508e749c9712f41a3407f80fe11cc7254ec78abe3b1624583d69d8711bc760c3eb08951a2636d8688995b35641568cac8d4f1a2c35346418e5e190275fc055013608f401880649d7b02ec08b80fc9d7707a46f446678cce08aa03fc0a9073a01fa311c62300fd3a3e01d8e8e8d2f1a5c0344eb98aa60f0a75bc68f0c093ad601b805b0bf23aaa37ac7190de9187e03f86a30c3d3a1e74381b09d470c947514e658d221a8e39886a286ff01841bf4693850e024a310c07f1cca03fa30ec07f0c3a1884397871f0c0a1a4c026800706a53ace020826301253ac60c180571d6118e615686389d6302fc15681029d5f00a40344ead8c1219a2755c399006e0c941af83549d5301fc3108609009d189e313807e9d4f100c093842a9d4b00dc08d80fe9d47141c1b84df588e637d2750c61d00fd38fe71f82088e331ccc38c857c9d3f15b41474e9d806e087c016804a8ce318243384e69872a0f42723c11b013e088412886388cbf11cc1e34639806e18e436d865f040e00340028e468c7300dc30686391cd11a1e38286869c97392c0d84e8f817e060402c82e7055a04e47478e9b8c6a1912729c01300fe394c2f8466b8db619aa34cc68b0d313a662b0828e8d2f1a5c03f4e978c3e01fa72ac2e700fe395409c4df580fe0f1c6fa861c9d2b39e40d54e93806e025c032804d1d23182430a4e8f817e03f271cc0411c713a36132831e9d170f6c1fb422780b2089a73ece7d148d3a261798a469d0f18d43264e858d761a2c30d46198cd61b6c30c48cf85e6233a741c58f08a21a02740c05d015a090403945f58bea1aea73fc2630429198e38986629c670f6c71945ff8bfe1b1271cc2631c71384e70984769cfb0bcc4e84e7b8e721b2e39986ca8e4b1c9c39246258c4a01fa35fc7330d7d1cd639b87351c55199e03f8e530ccd199639786648cbb1c7c32e4e798c9a182638f86089ceb00ec1108e74820700e403f8e65020539de059848b038d39d6015804a8c271cc4309466f8cde0a02736c0590076074473682290cb6398639886668d2f187439786108cb3026c11e82808bf31a642fac07f0bf2189a2f7c6590cbe17bc2fa86050d2e3982739c62100fd3986730804e9ce31c7c3494e6f8cbe1b6c34b4e6d83a20822735c32506b139a6025800301f90a0e141807e9ccf399403f4e639cc601fa31ac71f0c69399631a871f0c41398e311863701f90a0e31282830ce717d43394e61800e0d52318c72f0c61397e01c802d013e046c72ec04b1c7701fc71d86048c8f1c143234e459c8a196272dc18101f9396639786588c871cc4321468f8e5e1a3a72bc13b00fe39563218e538e62187a728c6490359393e0528e4d835601fc725ce3b0c91054602f81509c9302141444e4781fa012c3188e458e5e1812315c7310c550e0603083809c8717d432f4e418e721bf639986fc9c7f197c03f85f50c4938f613f866f80fe19bc71dc72f0c3938e60e982149c6f100c07947118e7a155c2fec5fd0e2117ee2fd87250b69378601281f082ab017c0aa431d8b1e378218dc31d01220c6a340c3b91c2d180630086809c6b07640ed858a9c670fe4718c6c50b6617fe2ff872a8c07180c39a4e2f82160b42716c5910b5d38ae2c785c88ceb1ccc33a46038c061c842d94e298536009a713c58f0b6538966ff80269c47165c2e4467f8e6e19fa710c4750d7e1ccc3704e1f87b60fe238dc71b0af91b0639386c08c7f17fc31f4e1d8d7a1b2639b86c88cef1c9c33b4e1b8b8a155470cc7350e6e1c2a70bc5af1c2b11d4709c7250e4e1b8a708c0230689383e0ea82f09c1b0ccc1bd4e0b80c20ccc1c04123824603140774e098bce17a42804e0785021964397866e8d0b094c141830b0cde1cbc3424e058086169c1ae4e038d2a18de38286369c03010c1ae84d109b2162a6ffc1d503ae162a6fec5bf026610aa6fdc12f08551b4e39786d29bf3048c06280f08393020c04681c48387072404281c29bef12141eb4df58e5e1aca6f9c2670a990dee030837a9be3064c0df4ded80c20cb46f64def80860cac1ae4ded871e0dea6f5c36b0a1937a62d884b11bcf1c8c375c7330dd537961b5843a9bc7163c277851b1bc316c42e387211bbf1cdc39a4ddd81aa053a1f4c5930b650f9e1f383e9004d2bc61da83b915e1) (q (ReplayFast.packedGroup 6 0x408624a84aea03f042c2d5901d87d611147c284188cf7114433d85770aea142472085c48cf711447c990148cf307a415386790cf61bbc36284b10aee0fe280dc57709694066386855a8de31ac43785017893614527c1c51f092a3e0c284501588a210d2809c51d092e1422808c071048d403e0308efca01b09c42ab500b9a9635642838d60a013077c25850078dce1c3a802c1ff1abd400e6bf8c1d04663652800c36b1b693ffe1da85549ffb018402f84489ff7157c1eb4ff99bbe171a2bec57d0d8a0fda7fbc05d0036017c07981729feb146c2e34ff380ba00740fa82489fe3017412347b180ba017c0b9477b81b205ca29ac5350ee71b643124761860a0c723a9c06100be3fc23a7c74f0ee61d4c07087608ee7037406d87b08e9f1d3c3b980df0ef53fc61f2844a9fdf01741244fed803a07c27f5c0290095133e267858a8c0300740fa444d80c2017c1f5846908990ace30082b29fd316cc300c6010e593f9e39583e89fcb0f5c1cb4fe388a210da7f0c06100be3b027efc05d00be06ec0b84fdd80ba017c0b84fdb84c63f5a7ecc059049e18927ebc1d3042d0dc61d0832506b239941b84fd5816a0f527e9c03b039a17b27e8c3a5064a13141ac4fcf817e18827e6cf8b07013f2e02d83a30d413f262ca85c69f8f02c47e2c19101253f0e0588fc18326024a39ac7350e413efe24a8de89f7b0f6c21b4fbb9bce16c27dcc3eb1eb93ede24a84b49f6b024c7d9c05f05e13ec62ab8faf8bfa1ca2798cf3106a5314e128825518a53eb6014838500cd18660e880650c32089a786c181017e04e2242c09700523c1c24283d102ae3c327d5c0a3073218827d4c26904293e9e06981549f4b17c430346218072188274dc18102723a6c07f4ead9d5a089a7d1c2331f4307441134f9f897a07d27cec4a31f3716a42c54f9980de091a0e7c24f039e08bc1144c2b9856102c6134e6782f6399c0804f9788ea1b8437186bf0e4a0fe42ba85ae9f2b0c041754f938da21cfc36786fb0a3e14242b985c49f23106c1a24291815a01da145c291010e0a2a7c7c07102e93e3624984b09f170fac2234f898a3e171a7c3c0af07a93e16199835c9f0712bc7c0c6e70dfd3dfe05780769efb0e4c7bdc32d06893de6357838a9eef114423b4f7586ee3c9a7b9c6bf0dd612bc2bb83f69ee301c40a381729edf1aac3704f6d82163dae2d584189ed316ac16746f38de614327b3c32f06893d962278e2a8a1b147c2864f638936144a7b0c37708891bce37986a89ebf1b8423a4f5d828e111a7adc49f004d3d6622884389eaf1c8c2d94f55893e12740134f5387ca1112349c2850d2506de0de81b701253d46098816e9e9f126c25f4f4d8d5e1b3a7a5c05b00aa3d1a7a4c05b00b2143a7a3c3b707113d162ec82ec9e871b347a0c7250b65143e24a850e9e7f0f6c21d4ce58b46177265dc05b074a1a82645c05d0156024a37ac6f50995192e0d5864b00c9321e64381811975321e6458c8703123392645c1870306062c6454f0781663c1a65dc185030632ea79ec6130d213cee1aa8eb7009d3ce60c980b301253cde31886109e6b057c0324f338942144a798ceb700993cbe13385670a913cb61f584449e57019432581ac9e53162c6ff8027093a07da07ec187055a03f2793c3eb08c61112736c25703a239b2765c16b1e4d3956014815b00cd0cde2548eca866b0cdc19a858a8ccf016412c86670c4e004434c83529b43016412c8e548ccf016412c82e70ccd32b66568da09e4f123c0e14f259cd60d12791c3db08693c8670781f49c9302447244f1f831e06fa722c1cd1d3a39141034e9f816a3a7a78ec56b051d3c6e26a835c9e330e743504f17807e066c0494f1584ca0a22789ce9100cd3c462b7828e9ca318c47284f0f84ce0a22786c38300cd3c2e2f4828e9e13096c7394f07890a0712782c56d07ad3c0e18f83211e030a641784ef5833e3bd232ac1cf045219540f64eff8a9a152c77ec4a10a313bee0d680670c97184c3254ef99cd60d2277bc2c90582162a77ac26d01253bce24d85189de318b430a4e799cf206b2777c5db1db53bb601480971cd93bae01281f49dd304c41704ee79bfe07d2762c56901563b12772c6051ce93b8e19583449dc307dc76fc025068d3b763508e509db709b42a64ed99c1e07c276bc15701e93b5607f8e9b02753b4e11680769da318240274ebd818a044a75ac1f103ae1462758c26d0ba60c7a757c6b307813a9625e83489d4702fc0bc86150c2218d432080fd02720aa417183189d4302bc1ca80769d270cac1a44e6d80ca18641144e6b8662397e197858a9c8f06143504e3f84da174c19046558caa19a239bc0b307a1038e17980e285a716ac16642cb8596160c169407f815201fa34bc0550d2d1cce01d8e3e8e630e8475a45ef807a17ba397c17b1cbd197e1ce865e8e4f016c751471f84ba3ac238ec3a31cd51c6e02a8e928e2f05ec75e471382f63a92384c17b1c8d1c1e02a8eae8e0b095c736404f806e013a025c0370095013601b804c80a300dc028413980ae04e2103c03b040d01a602a806884530164114413b80ae04ea1aac03d06a9019602a806486df016c1b74353807a0d4a1acc03d06b10d5e01e8356841b00ec106420980760822105c03b041503fe01c80fe820300e408040fd807203f21b6c05b06d9019e02a80668e03) (ReplayFast.packedGroup 6 0x9de1dc820d00862efc1ee83af077609dc08a813102662cfc5bd8043007e2d5c0bd80bb00822e3c310825717390f76021808d00b6015c3a58bbb16ce110438f427780860834046808304ee071c5bd4277808608345e0820d008600fc5ab817b002210ac0208b8f075e0eec13b8403167e02ec08b8f3b04be09445e18561174509de0088043041a10ac01f8b570f2e045c2018b3e841b0ebc1dd83b900220d7c10688470b6a1c8c390872b0d7e377c37282770cb620841ff83f708ee15d41ef83dd07b620ac3ab81170e8a1daa3abc74b008200fc01a8b5d16a211a442485c90b8a05f412e84c50bf20d623a2c11502f603fc31d869906b2130427f465b84ee0ee410683b3102e00441a1850084ef00441dc820d108e16d439586e50e461afc1af8bb520e2187c5a38277083e41aa13bc3af07660ee4008842b104204541fb827707b620aa106c35f075e0ecc008808d041a2f3c5da865b0856045413b871f8bc211ba32dc35f0022187c5a38bcf20e20234041841f0bc2071c2378b83022e09de1af80110c3e2d1c8388bcf011a020c13b85331705187e098827b880610aa13bc17b085a02ec13d80ff16d618cc22086a320e62f22115c5a120ad08361dd83b3075e0d7c2ae856b07721784106822b04ee10b40468083008200fc01a8b8d172a2d445cc8b8b088209545c8805b064a0db4353862702f62dc4299c133038d09de1f5842d007e187c220827716c214cc5ac461f811e0234021803f17a2106426285ab0b4e0c845dc87c284ef10b4008801904ee107c1a484f10cb605ec30f84c50fe1187e01a8ba91796094402d83250c3e0db232dc65b098a2edc0998b848cb7210c70985b484ef10b4008808d010610ac0e3840304ee2e145be8533864a3f44141ce6506d909de3ab817b006a069c08b87450eee2d2459c814704be0a0c17a87c684570ee41dd83af06be17842ae856b041a00440468f8b1d8610b40468083007e00d41158403083e071c13b853304be196c5a68b2f169602f40ac805702f2395a32dc2770cb62d8c598817b0176045c79d465b811e023401a8057017e060438f8fcf1d2e040c32182a902760c840d38b788a6700fc5b08b6d169209ec5c24277808200fc5a88b65166e09ec5b8422b808200fc00c834908563df427884bd022a1fc41158b5116ca2e645c58057030209547e7422b8f2613145d48b2d16da094402a906e841b0234020803f006a00642378b9516ba2f445d3825f098a08345b480570302189c34585330a060e04115420d811a11bc106422b978e09dc5cf420d80822e545e884c5008600fc1068bb9045610642d585a70f8508ae0218041007e16042c2858909de0b543e1420d802a02340208b9517a2131412f808f008600fc00c8321173e0aa42d581d1041a106432d8585045614541c08bc6a0e70c941b6506f83023f3a071c3db07ee1af4364843702b2038c766506b8f2e045c23b5049811a020c08a81c701f53bc60338ef101c91d1e02a805b0e8e2c8c1c98bae9e77188420f87408f13097c1288bb70ac22e82008d05f002216fc3ea87e7083a023c04180430082006479d8d57069213d43c4828f20753cee0478083008200641af8b8d069213d43c484bd051e4122008d05f20d610740468083022a071c00a80f30faa41bc5c19071022e2d1a002c011000a3cea838c03f16bd41be021803f06be330408d8d1ea0d7417c3ea85e508461e5a729c493095d03ee01f906a81f303ec07c8e529e7b3cf40334bcf808637441af8bce9aa70d7c6d747978eca0ee43b5478989ea1e241dc8796840b3a7430282050d41349e0218041171e349c1118d509a5301045c98d290446354a338c6710501418604190608f27010c01f8b57169e2d845a984c5043a1e4a830c4f507ad417e830905ea0d741a48358b3b007e41b608b8b54a0d700fc5bb9069a0d2046c08e8c24a0d330e408c8c8ca0cf005407950618b7a4182832c11b1a29418e041856907ad418608a808d010617940e383d720852ee601f8b5d055a2ee26edc4c51bb5417e2118756a0bb051c0b7505b807e046c08e8c2ca0b3046c08e8c28a0af010c020853d09d9415635f83fea0a70bcc3e35051808200fc188829905a9413e0208bcd1ade087c6a4504d80922dda825c043007e32ac5d6811b1a2141265c3821d1741411e0208b8d1a9e088c69250458442087c6965043807e32bc5d8811b1a2541060218041207f1264275503d80862eb410f8d34a077010c5d682211b1d3fee00b81f48e4f020c7fd422b8d4639842838727045610b41718154a073182c34a835f06a6001c026503784a21cca2f7c5ef041140d62c2858903b940ce06980c902dd40c614c82ec9da30f0476886b6a05f176c2a7502d872640ae196837aa05302c424081c49dab02f40ae813a93d7095404d8e72887f10fc0aa48e99c6a0852352c36f0a661b64352477380720624312466d8676162a330c32d004d083612b820c84f7060405f8159022e3b5213bc05b0a0e074413b873304121c14330827b0d1614ca13bc277045219b4730868b1d2e09f4299427784f209dc3b98532918305c40ba80c702a92276288833b06f91bee37d86ce90a7230444e885301be23a244ec0db01c22272460c86f118203744f550278e461bac257502587c6408e2d5858a8d8f0ffc36186c70dde19f425a8579054d))) (q (q (ReplayFast.packedGroup 6 0xc8c1af832718fa3144640847d07ae0f441c1838f18f208ac41984c50ac6320a193c32302420c9c831835f0d49205e3b280490f211a96352875d188d1a960208c4f0c7b087c3c8432786460d7c19344c7811a020c00a814f02ea15a4764432788fe122463d43238646179c0084323968e04845a28327084220ec3a4811500822cdc01f8b2f1676023c046803500321fc42638b430736107c6fe8349080a103459984b90b1605ec05383dd1cce3f3c1558b3d05522cc45a485db05d20c8a263c1150c7a1a92193c405081a11fc0208b37007e2cbc59d80350e9220ec2638b43168e0e6c40f881705562d2419384c110422ce40208b370f2213f410e84bd166920862b084fe864f1d241938832902f023404180a7102d207e01f8b2f011a020c0bd8817838e2cca193c7f100822cdc01f8b2f006a0aac1938b490526133a3f8c041166e023c041825f04a22d2474c8b3886530aa416f43279ce639c41ac800f06520c9c08182af0ed90aae262825f1ce639c41ac800f06520c9c08182af05561db62d785f70e411a960998b3284f7124425c84af10610486238827704f604845a184c7167518f601f8b2f02f6020c1eb8041166e010c59f80350ada1c9c59c8b4918a602941d484c50bf20d64005800f0c4117e634a8e710c6e39cc00480fe898f020c1e883d700822cdc01f8b2f00862cfc01a87c316660e3c1ca817b16822c5c02d83a101322d1c2b6872716722d2462985f91fa10486238801104f6010c0908ee917590486263812100220b82263c27704f6020c5d8847987ae15a45da4121802209dc13d8121010601040988bb1171a2e1c1eb8bb50e4e2edc26286a509e23fea090c27b04ee004426384790dc61c9431e81210ed204c40978b768ed316d43b644c784f6020c26383d70ac61da23e3c499097d1e5e020861f17191da6263808307ae15bc3b384ed808200fc5c68b55176e2e840e6817b0752131410e80a50e8640da263c2770ece2ec2261c251006a3a5c31290370be2390c26384c30182030c10385f701f21c842d7876c84f713b40088ee904f518e612e86388ecf004430f46a58ece210a276c2770022020c020876909da31f46288c8107ae0f441c78551070631e41d083250456158c641825f098a1a9442185051f2e16d440f872306861bac2578840850700d482d817b1cb908ae19283a1011a1304115846f085a0a0c1ac44ed8ed2010c63944e989da15fc274476984ee418c3cb87691ff6311a3b4c041189e087c00887688f87023404185328f2f01046278011097a311c10f87698f321d9e70a85b484f709dc041827b18ce0f5c2b48c6a84f71d9c097801104f51d9e0088767022a09ea3b3c01104f609dc020803f0032005400b841f0ece36ec6ad8caf1a2636f42068405013e05ec1a48793097234dc2c58e9d0c0a18c43898101017e0aa41568cdd05460ba46d1476781060f5c3b387690ada1dac3c9c0191d491dae82290468ed301046af82210ade36523b3c27700221e647cb878e8ebf010c0208d57207615b46d844b38ad236c213bc0110086010401f8019002a005c1dd820d04ee2eb46ab8cab1b5e36c42598c63080610ac6fd8349022a10342028d11097212f40bd858b1a6a3a7430286310e26040405f82a9055a336c15182e91b3d12ce13b8043041a2eb46d7803f19560ebc1d983bb0772004404680d9023202ec3af86050c0e183431886130c5619cc3b38c190ed212cc09a902902ce336c0c080fe896708340218277175a00fc655811909651da601f8043195602ec5d6802b023203640208d57010600d46c7903b04a20a04116807700e60e4c0ab8dab01ca016c1fa86a10856060409a816719b51d9e0218bad00560234033870702ae057c68890291af208cc6c7475f80862eb401f8cab023236c40208d571d3a34d43aec4bd1ff51d5e25e824103e51c7e0af8ef0856b0ad4666815d17e90ad60af815917d909de008861f056a045413b820d011a020c01f871f038e0f7a38fc11d023630aa1efc043007e323c08c8c3a856b09dc10683af07660eec00c83df0966107c1a48043008200fc00b82b51ad2330463981330176347c38986330c6e184c3058e9d1cea35146cd81f1045a09043838c20856b004404780830086010401f84bd02660ad464e8cfd189a00ac05d87130c6e182c0258f1d1a4d0ad609984bd0972010c01f8015002e1c7c6158c8f197e325c2068405043e3a742c586050c821d5c65b82b505460b8c1748ecd19111d5e01a817d04ba1d2e3a186a08e3f04cc2568043006a1c7c3a5822d0eae3a746a18cf5188a103420280bb0b161c4c31986130e0e1d746018d3d1efa0f7402d8d3e8ebb0ad416c4757808600d430286070c62194c07f81010012000c00680bb0d4231140fe81ec8e97023c04180430e96181474e8c451cea0a24697474b808600d431880ff001202ec350825718a91c7e0998043002a005c03e8187030205ec68d8cf5199a347410f840d080a39142c582a905d20a8a259c20d07660ee4008876d0eba16d439187290e421bac37c8ddf09661d9c1a1842a8a7b13c42d3904089671dac25987690e3e146c29e876f099b163c2e244b38b22124c26684b30e8b087c3a8471f808601042d384ef0cb71244257457586ee144a1efc01102621db42da87230d7e03641ff84030ebd0f76156825d1ccd) (ReplayFast.packedGroup 6 0x6241e28be1072631dc19284c718be016c006c2510442028401a8b3d1ce604540228e7109860d6400682030205131e2b58830878b418c1c18029012e07cc62f8041189e023c041803510620a242b0822d18fe097c34b41f3812e00a40208c4f006a005c11082510c7a1a5c623822d097a07ca141c329074e020c020803f18fa3144616838f072a0f5c0c48c7917c6016c0148097078a3f44641856718c2088412882830f8630f21e2c09700b6010462880351ce239cc12b8c5686530e9c01f8b43165e0c8c1c7839503122d0458b8b4701060f5c0208b37006a1c9c2b68b4916723f4473889ea840b048403f83a700120d7c5a3820506860ca423884731bfa2cca194c323097a2cd41a187f1007e2cbc0c48383006a0ca41de80a7166612346fe43bd8bea0f12194c3bd040d0c8e02a805b162e0e4c5a042078aa2010459b81cd0fe200fc5978189006a189c36d8461040e1ccc10e88311671081e2e08551011e1304292854d1691081603f835f00122d1c2df812107060e9c00c8349040a0c8c5a387f1007e2cbc0c48035040e2ccc05383c50d661b4c7e586a108ba2d0402a842d205a2c5a103c41b0f850816004807f06be0484046808308e211cc2998b3280ff0024090808d0106010c10284c718de01fc23884730a6630ea03fc043167e31cc2ff85bf007e309c0c4839d014601046268035003201fc2768e730c4e182432e86bb040e0d1c1c183c5064715442804207897a311410f81cd1d3a081c08a832880ff010c59f8c730bfe0e7401f8c270082313400c87631876046c03f8347064612f43a48c45043e1cba03fc043007e309c59f811b0bfe06240518041189a113c01a838300fe2f741c98c6d088a3f2c1f286050f263a74622407f808600fc6138b3f023617fc0c4839d014600d402a86270d7601fc1e28c5b0aa220c23b1c42d00862cfc63985ff007e309c0c4839d014600d43b1878f8c4e1b6c22e476f839a081a3b1c0830086015402d805717ba31b461881670e8b0e4c03a45ff8082010c626825104be316c63a8561106113b6021805500b62f748168c6c898f1e5c00444b38bfe16d2193c043007e16142bf8418840b122402180090242113c041803f07a20e3c3cb8c2718da06241d182050802111420f8043007e309c59f844f0f8630ec20c811b0b461d8c3b284510edd0816021808307a21e5c1ca8bdd00aa010c01f8c270082313459f808307ae00d42de856f0856316c08a8b3c8013020c0218009040a122425983d6840b002410283271676122404183d7176a1e4c40f87270ada2e1c2768b76864f04841d38009003208141a28395071e020c020803f006a131c1938db71966357c60e805b0312025c24483d70f1e36543a28b3c8f1f01046af803f196600641a2838f1b6e00d42b38dc320ce097c7e881150bf10c9e0048019040a0d243c9848901060f5c830856d0ed61e3c1938798898f002400c8205068a0e541c783830242020c020803f006a30946258c6517b631ac0c48029012e1e4c621821f0c7a31642b683d7091604d407d8f27098e1d8c1eec433185d08160048121008600fc2018c63184a0e9c0c48c6b040a30e4155c48b20c508160208c4b007e309459d8083006a068c08d81350e822cf420d8f0518b10026021800908062cec631835f18cd00260908041007e00d441083a70556319c5d88caf1ab606246de8793103e34dc8218d13005a087c04f804b0c0a1a3c31881010e260024007820506b10aae0908821002a0d7c5da8b3b103e2ddc05384730556108407942ab903e2ddc01f8b55031200641a283830e8e0e9c01f8b5500822e3401a85b9085620ec08a82ab07ba2edc18e8bab0ba620f2410c1210086318c6d6881f1a2211cc410481f825e207a410c043175a412c4108d1096b316245a5c58308312d162ff83f6967b028411082510d421884302800300952cc604780831e21212611e87071d22012a421c2710442349a39ac7351c4d210611e866e8c7b09440e6823d0d2e01a41a886150cba0822115c04104a2093c5c44121824208ac31e8797176520c60478083051d18f623f863c9057051c81847678b4a4142090c63d0456048423f87669043027c0218041007e00541af8cab1b62355c0bd87931a6a3a74305864f1dae06b240ecd1306be34423b3c767103a207e2019066903b04c40978d148f2f100c3cb4767808600543b38daf102f100c09880f28ecf1d141af84890ecd1e5e09890668ecf027c020803f002a36ec6628d6d1bae100c098817b0f2603c46a381571cf23a723a2c0150d4b045471b463d8242004441d863d106616442d787230d7e08ac20183ff103918f631e8121002220ec3a4822b0106010c020803f006a006435287450c3e100c3cb8bb316aa37ec21583490b4e2ddc08a84f109720f5c41b84ef17620ef428d839b07ba2eac18e85db10791d1635280110c3e2ed2352c08300320d7c35287671b7a100c1eb853d06911a961af80110106010400c861f08060d243c984f107ae1e446ad821f1a6d0c9e19385b48c7b048411584030022010c020861f1aae36c43c9903d0f2108ae352822b00862cfc0908817024208ac352841f00862cfc6398041189a1e4c31e8c448d4b08ac021847f18e10c9e82a87228647010c59f8c730082313400c8345068e109425e8745188908ae09080830082)) (q (ReplayFast.packedGroup 6 0x6241ce84c71b1e1c241288e750e96181213bc3df00860c8c004802b00e600fc6558119090a36b422782770fcd121601f804319560234041803509163b141e883d70e4e30641c7875f0ada36cc02a80971b56012c6c78255074a181430386a10c2606242428dae8987020c00c8075068a055c3a644838ad237da1efc4c300e50ad611e806483f7122c3e141b38ade0f5a039c043036601cc0fd8d0884ff12241e841fb898e347a039c009008606cc0208cfd01b20c8c1ef808d002a39d412886050cca07ec0ab807317ea0ad40a68d0305c63e8a039c009064606cc02181fb02ae03641ef804119fa39d4306867304a20884050808300e608b413f41fb808600fc64780bb01b20f7c0208cfd1cea181c329862b005603941fa8041008633f411080191a3e1e4c1a48cf5095a07340f6822f1a0506ce00483230086010401f809f023a120c0fd86190c7605ec64e8cbd194e197473a860b0c9e06ca31dc323001204740218041007e18ec6b38cbd1b321d463978e748c770c8c004811d013e00ac0218041007e19740d6864d0c1218b4025863b0ec639d464e87511ad11d8e021803f1b36329c3a8c79301761d361fa80e48e13010c020903b1aad1866384865d064618640fd8009023a027c01580d9011e020c00c874d017605ec0d6864d051218b47c780e507ea0d1232ec4710cb91d36021803f098e3302384c4830086131c6e7461983f6120c1918009008618643848ce9007e010c65e811d00561cbc01f8043197a01046b3809f011e02340418e9d1a820a24120822d183e361c0328e8f1d4637123a2c6410c9206aa384c323001204743844733968a16ba30cc3230012047430c87098e1218f230cc015011a053417180430082359c30c82571b0d186601f8043197a01046b3811d013e00ac00b872f1d3a35040f8822d0482307c30c8d868e5f02ec1d741fb89060c8c004811d013e02340418043008200540ab815f02b207ec6b38c1f19d201cc0a6822d05c61cbc7408d411b0e3a740e682571d591cbe00a808d029a0b8c02180411ace36643a68e750c0a19947d08d8683f700240af81570646047404f80430106010401f81fb193a2f9c6608073045a131c653874d1cea0884306867304fd07ee0ab80090646057c08e80430106010405d817b03f630246b480750726010c0208d6500b6131c6a88d4d049e3eaa0fdc0090176055c191873302be047402181fb1842131c60a8e75075f1814318871283f70c8c004808300ea07ec74080430e8a0e4c26383af1a8a362402d821f0e5d1d161cc8393075f010c2638dca83f70054046814d05c6010c3a687450ea20ebc0fd83991b951d160418744875f1d340468015029a0b8c021875103f60e741d7839f07320ec46e48dcd08fe157441b475180b2016c6c2474d8086094412b8d7483f7020c039822d02f602ec08e809f0056010c01a86a11d2e398c3028e61009639d40fd82271ae91cce0ac8157023a027c0218083008200fc01a82b519a23224675807502f60e4c67384c700b60e6466c8e7504a238ea397c2570e5d1c26210874c8c7b19743be44838c7a05ec01f804302fe32fc241803f0086020c1eb8569198118f61918009010612241e883d70c7a1c2439945f38c6a02ec38b81fb0be51cce1c180430ad215bc08e802b1842366c276871d9d2239d2384c08307ae0f441c880430ad215bc2b18dd304be047404f8043006a372c6cd8cbb1dc918f604183d7008601042b48d688c77210c0218d27043e34ba2ffc08f01060a22191c04300122eb42618b7b0bfe0c8c2388043007e2d5c0bd80bb022e03fc31a864d0c761b6c0468015014e06b40ab815916ce053c216847f177e0e7422e45ff808600fc5ab8009175a130c5bd817b0176045c07f86350c9a18cc2ff8bbd014e19740d6815702be18f4592465d88e609da31ec043010601cc1168b9d014e010c01f8b5702f602ec08b80ff0c6a19343198e6100822e3c046801500b2095c0e88621044e0ebc17181ad029a05645b345ff80862dec04183d10c7a00bc2ff463d8706184c02185ff09db057c27645ff872a2c922fac05903a217c2299c02f09db026403344c3891a1f0a1e2c5ab05a90ca60af8efa864712245de4283808601042d384ea840f3ebc2aa4205855a1c22101c11b1cf2012a090c23d00d101fe39485b4801b117436d863a8013020c00c807f001a0d14201800902420d7c63e81f39f220f42090c019068a100c5a34009803200341a2841f0032003400485bf068a1004090844f008600fc20c85ab05b900360048015102e0032081c03f02fe06245a6404580822e4c0538b70801b0814022800d091231f2006c12100fe0024102804508e20e9c2df800d16860c8c1b283950792122c34f8b1716661ca404c85b5108e081c20d87931669003600485bf024201fc1028045020606241d38041098e07cc10183950726313c62f8c7700b60c940064203808200d45f08bd717b20e3c2458bdf17aa016c08d8b3c83e70e9c1c18103031216fc26381f3071e0f242458097005201540c483a7008200d428084ff097a130410182830092046c61a863d18650a0e0208035167a30fc11184210ea1080e0208035189230dc62e8c4102361c7475b8e9c83e707cc62f4103807e12246144045840a048403f83a70012010401f8329050616fc8318c29189e) (ReplayFast.packedGroup 6 0xaba194c009005e07cc07d8133022a02742638b8302f61974194447983e603ec0998073008200d45948b1b163e0e6c053865d02f62cac41885510ac20ef412f8b2c87bf01542638b2a869f0e4c13d81f301f604cc020834f00aa2ca458d8b1f164219745958749084a1e4c58e821d0e850d3e1c9838304f607cc07d813300e6002406c808d002a0d3c5bf8b7516360e6c5c180a907be06240c08b8116c611040ba814e87bf00bc0208b7104a200d434b823d0eba2dba1a7c393070609ec0f98115001202ec0398041069e2ca458f8b2107360ebe1288276869f05ec08a800901760abe0af85f30a6509ee1c782ac84ef05ec0528620844f18cc07f420d844e19ac7ec4209817618820fec0990c9507ce1048323041a0824004802b01f604cc08a804103e634045f8875d055a025c676838303fa33e4111884883e70824598820d041203ec0998073001207cc04b80a117e507ce156838f070604cc08a80bb010607cc73a86050c62121413b827b17f6154423e83d6855b020c00c83d1084a0d1213bce750c0e184c015827700d107ce01580bb17e634340f9875d19e109ee01580bb1cea088412886050c1a19cc140827717fa2fdc3ae805b064a3f4c5f74277817600ac0f9823319de1d74682420d8412002408a820d09120c8c04183d107060f5c3a8809f005609dc31986370c26182c2768e9d0ade305c3ae8bfe841b08240398009022a122404f802b0176020c02083d1070608341c79063181e35ac071c4ed0e3e0e8419286150c2218b431a86410d1a1214071836c84af015402d8c0a841b020c734420980e60d7c004802b01f604cc08a80410412027c10682571ade1cbc02584c70eba34a212bc09f06be1d44156827b0e5e3a7412b427b813e0d7c01580bb209e09ea156c75106be1d746ce82410bfd08361af820d055a1d7461142ad82be027c015801704ee18cc3098ecf00c909de05d8712841b0d7c01580bb008209dc1068d6f03e6352213bc09f06be01046068c05075e3a72106c09f06be00ac05d820d04ee09ee1d7804a84ef131c694420d86be00ac05d81f3041a39d412bc4c71a6108360af817b013e3a52104c35f005602ec0208cff1a4608245fc875d03e633da104c2090eba33da104c04119fe00ac01a821f039a09dc1c984c71a42342c02d83251f4a39d20f9c1cd043e015404b8e9d0c0a18c472c8fd301fe0d3c03e8208839316d40d9c3db168903f6372847a81f703f400480d901f6123482440fd80e6002401f801703662d5405d81f317620e6c5da820d031209ec5d080fd005e00cc5918757170d03f60e48383055a06cc004803f16aa02ec0f98bb100e60e6c106818904f62e8407e86330c56184c12b8bb500822e340478083006a0abc3c98b87039a17c41928baf07262c8c04e80690c4208b43c4828c855f00fc5aa80bb011a020c1fa80e502ae106c0e241c98366002401f8b55017603f4319862b04ae2ed4046808300320d141a383f5097a2e1c01980e502ae072421281be855b03f4319862b0366002401f8b5501760154000874716460e0c261427b807e2d540208b8d0032094405486211e761d1c1c18344841b095c0d9807303e62ec45da8041171a010c01f8bb309020834008883b04f61f0416583010e6a20f42ed85d9176e0b44262858709de20ca13dc01110762ecc01f8b5500822e3402182ad055e2eac39a85af107a1c8c2ed85d90dd62edc262883304f613ba07ec257036601cc0f98bb1176a002401f8b55017601045c6804301fa2eac2428bb309020834008883b0e6a20f42ed85d9176e131441984ef0b0e09ec16886ef0f821ca415785ae84af06cc0f98bb100e60e6c004803f16aa02ec06c813516ee1d040bd80a707be00fc5aa817b00822e3401a8e7304ae2e6a0f9c1b3010611e40f98383001206cc1918b23005e00fc5aa80bb09162ddc317c17b09da17ce30a83df8c6a03fa0f9c083003207ca191c08305570e5413f41b380e6020c1af81b3012e027c1558dbd183a345c1ca848b07a10aae0d9809f0142025c039835f098e36446098ec51a0d09de0418019068e01dc26184ad045a18bc32b81ec836701cc1af804104ee06cc6ad8dbd1d3a1d7469b41b3801200ac13b804b036607f43ae876a83fb023c74f41b3810600640d98db7071e07ca0d9c07304ee00240208d5f1cea365401f8cb3017600ac025803500b60e8419282ab0c6606cc68b871702f617cc0fe8e728367020c24581b2855701046af8035055509de039835f001200ac0418041007e00d430382771abe32cc6de83df091602ec1e8838f1b6e0c94155c5f51afd09de30286310c0e01cc1af8009007e0f7c1558caf01761c2413b8481090a36ea13bc00900e60d7c01f8caf017618ac309802b00320c8c1a283f504ee0392191c38307260c8c60d4709801201cc1af803f195e02ec0208d5b0c0e00ac01a8db5064a17d46bd42ab85560f7e1ef8009007e1814318807306be344c657863b82f6186605d80fe87bf002406c803f026a181c309807306be00ac041848907a21d941c183950c320f7c227905f1c2a1da230ccc8d09da2f921efc0090c0a18c405d83df1a2a12160c480fe87bf1cbc004407380860f7c0398db08647019c13bc157039101ce039848d06460f7c0218009005601cc01f8cab023212146d680a30082355c01a82771b5e)))) (q (q (ReplayFast.packedGroup 6 0x7a448b47478e8e236a5a6c9c305e628e25a4c4031f1d202600488088fab00243ea4b438b5a17aa5a0c2f314912cfe0118380967b065c18f4b39804603ca59bc2f314812cd61798a4a96670bcc5264b3185e628fa597c13702e12cb614a82a6965700641c04b2981be38ca593cb450b691dfe1ed877e964b06d40494b238ae616ba3bfc77f07ed2c864238451163f1b4439f85c4963b125c2c8876c963716842774ae395c627523bbc7770e752c660ca80cd029d0fe62bd83f8962f02cc1eb4ae385f6238a466c8cd13a52b8646289d695bf0c0409b82ec95bb0a4c1764a078dfa27ae386855493830ee42aa49bb8b2a14942e24907892a130a46fcf8d0aae087426548d7816a0a3a38bc71713a1233e17d88d6919b0bec47048c585f6239242cc51f0a5a2b7a424c0e101be2162423c3db2029210e4e489c7139627544eb881787b6205c80a483d804e0a8441dc3ef0b1520de20c8105085520ce1ed8f3f1c3a0fda418c9c9139627544eb89cf08a214b4071482187de043c7b5481f81c2037c42648178b1e3d0a3e1c7c316191fc617d88da8fcf0cb41c047c388a22c223e0c2fb11951ebe22887348e87236c07087428f4f125475d4799920e281c80289b68dbf1b2436f47978d923cfa3c9ce3107fd1e464e3878985e628f238fc091038d1c2638f87088eff1b143958e26844f089c571477d8a3e0c723bbc7251c4d1dae2928fc88ed30634049476593961d8e17d88d88ebf1c8c713475d80121eba3abcf8109611d467b987230b691d362c78de88e9716dc2c547498ad612fa383c71b0e0d1d1e0d388848e87319c61c847318d11d064e3873185f62352397cf730772406238ec71d0f551c9e06380f48e3f0bec467471d85f61dda38dc2fb05e6233238bc2fb11bd1c562c7859313751c264e082f711891c1e45e82f713791ac60c681c48407027c10146a781463b4233dc0991e55197e0c18da08cbb028c81c465780aa27aa329c0a30e61048601881208c97147c33d463d84ca3f1a317c0bf1d3518b60178f348c57029c32f462980521c6a081c199020513b601784ec8c3b064c7834603812e1c1a100c199040117fe196837c8beb051c22445f3888e17c62c482f08bdf0edc23a45ed85e61f222ecc2f90f4114ce0a381fa898f074c10a44c383d212c223cc6b10e2910fe131821a87bf00840fa43af8c3a00040058f3086db074c10c434f8b0e13aa194c55b1f5e16d215ac58905a1001600285ee855f067c2ed846e855b11a47c5427b9b6e370c2838d7e8457089c570851d15c9089e292851f15b908262d4849909c9080606a843e83f70f9422341f38b1639ac0f6c4a5004d038e2c780e2839b12f42dc85008207110423740fb894e0dd4289407381623c2c0e3403583360c82009c5910926409c2d84009807e004c07d807303e6002401a87c3169900d601f8083006a0d7c01f87c3192100d61eb81fb0ad2324a004c1f3007e004c039800901b201040d1810300560d7c08e81cd070600d40ba81ed193e331c5f484c709da1c7465441ed807e020c021804107ae15a42b18beb19423324274815f098a1dfa01ac1cd06460e0c08e809f06be00fc0468041006a327c6638393098e330c654805b07420c941288e750c0a1a34350836d02fa05fc2168cb9198a175423741cd823a027c1af802b007e020c020801907a2327c6638347095a12f42638c991952087c0e68e9d0c0e184c329820103da3b4c5f441038012004c01f81031632057c0d181f301b2020c0ba863d16b60f5c01f82088207004c01f81f30012089c5ad90710cba131c5a9822b020605843be422ba0e200fc0208b5100320d1c25e8b4f043a1e42081c013007e01045a880fb00e607cc1138b5b20e216fc2638b5304a2197441d839b070601c43d38103106e09e43c841038e92029c0d180350aa217841de883d020605f439a4227807e020c1eb82098ad22d7a100c15f056907ce244801303e603ec83885bf08420b820f9c073002600fc07d800901b2010400c802b06be331c64f85bf091a324482c809f03e610941a48793095a326410f81cd1d3a181c32981ed098e32a41178ca283e70b8407d40fd82ce01d2072c0fd0e55038e30185c4802703ec00980458b7a0b82009c073001203ec0f9827b01c60e6c1d681330082004c0228b91172e016c07284c717150396020813316e205ec08a80bb04561882009c073001203ec0f9827b01c604cc08a80bb083e004c0bd80a70cba3a1c07f40338c9a06c2009c019068a0e0c1cd80bb011e00d45be8b8300b60c943c984c716de2dd401981cd0152094400986210d321a9c0c481871fa20d641b78b8116f22e142608503205d038e09981150176010401a8019055e015401780e3178a2e4c5bf83a1064a05ec0af809906520e0c1a283f501ca082431486310bda080438b40e3855e04cc08a82ad070600bc05d8041044e2dc45c8809901c5089e01780bb06522df4192822703122e0423e834f0d223f445c2872717050d3e01a834e844f00d4194802f0176089c1a7c5f516e50ca601780bb0c5d0abe0998115017601041578323164e2c6c58f805b07422cc41d78b20855f04cc5bf82af174a131c5e642af978a0e8402d80411726045405d83ae84f7006413d841f068909ee13d81f301f604cc08a800901760e0c1c9834f07be11e41948b7f02f6) (q (ReplayFast.packedGroup 6 0xc9a2bdc58705e114f61f5844b1efa0c9e0b98dfb02e10aee2c58381072e01745fc808d011e3c0a072c33f00be050c3db8147027e11bc19380e507120b642d582bb0a790c9e5ba8327097d14f625d81f11bfe0f6420384eb0a7a27544e387330b1e1644505453d97522dec399858f0b222ada072c5eb067e017c3db813f028e0e243308a350a7a2dc42c1857f0b1a16ac17584bf064238fc0ef826904ca15c41d6839510621e642bd80d902ea068c5d485b301ca2f9a2bdc57b054e19f439685b3175128d62f583890cc228d25f3ca1d123e401454f4a358bd61edc2c48585097e16041ec8147071210ac2038409146a0e5c2b18b6103e2074c16888308f3309ec3cc483197ce20c43cc4be797521d9c2d98b4516f528d60b4816702691ede3db813f028e11ba3dbc4bd0972017c19f87b705b22f9c15dc2bb14692f9e14c805f03ba2df63ea8bfc8f6f17ac1c48661097a12e419f84f10f6e2df45b8858305d52dc602f8bed06ba2dc45fe4b7d827e017c174858b0b560c84047826903ba2ff23dbc58905d604fc02f8b7d008209a43db4b7d8b12160409f805f206a2ff401f808f16f92f8602e806101023f9251ac04114132fe417547b78ad20e5c3dac06d01251ece2b483968ecf163c2c9859114690e2620e8bf306820d0c5f38a090bc20f8c2d1841f17da1ecc5ff8bfd0ece0e243db47b38f6a1ecc5fe4a0f86d62722504ca090bd527661db83b913b128265f3834106860f8c20f8bff0a7a272c50489c28a7b2da429e85a71bfe2ff2504c9c50766283c5068a1113fe28242288be0941f283c23a86e30e4a38b44e74a0f93ae11444e449fb941e11444fd438993a626c42c989c90b5e1c8c39489d10d5617f44e283b706d6156c1c4823f127d1b7e23a86df0871081e1da820698172fd41768c09832205ba5f3c34117ce107c1f185a317da1f545ff8bfc980b017c1774c0387c62d5a5ffc0810112071c7ee4bfd97f2009c5fdc14305e12fe614f82a1004d2fde24f81dc97eb05bc0b980ab038d2f9e5f38bf387ca051c2258bf1868617fa5f7c51f09992fb614f849f0b152fae1b5864a97cf2f9c5cf4ad5876e0ecc56a4be786862e9c5bc8be717492fa62968f951f912f9e22882f912d2259c1b583b3070e3dbc23a4be58a3e15525e8c58f0a3e2f425f1c58f08a2385a5f0c36b16fd2f7e23c855497bb3d043874bdb9f62389a5ecc5250aa92f5e0cf82ee97a3081c2d94b539bfe07c2595c29906220bb2589c29906220baa586c027053e07ca55ec5e9157a2f641bf4b098226106255ec71d13a217845eb871d157a2f6c038866117b21c742f28b2b1c162f445848b0d08a2092412385650ad62d4c0e984e91ae237446ed8b1297a32f6c038866117b21c7459583670b1e2d4c14f82f105d604dc1808aa1152a11445e84bdb8e3a2de25ecc6610a662f5e38b871d8bca1c725eac1eb03d223e25e8c5c91cf63d625e7c4a50b151c7638e87e697970ecc23a4bc985f2259a5e3cbb91bd12f1617c897296e70a6481248bb8b0e0baa3f8c1e512151c763f886610bfe2f14299806106e622ec1f28533088e2d9c3d58b7302921c725e2c66107ca111c1b9814916ce01843ea871c9273169c2c548c583c624e23f8c7f10cc214cc45d87f10cc214cc5b947f18fe219842998ae28fe319842f083e5088e052429987f111892eb614c830d05d523162f080610f56275c4e68693092a163c5d682448fe323142c787f1092a0bec75d88ae97871144366873b1eb22b7e56f8e2a97830a642cf858a977f160c2754bbd9f7640825d6c1df1bd12dfe5bf8e4117592eee45d8b72977307ac0f488f096e72dcc45e48bb85f622ea4ccc99905f227ea5d7ca0f05f226b2330c6610fcd2eb629685950b891db614a876c97530be44bc4ba785f225ba5d2c2f912d92e8e4eb8b9f85f225ea5cec6cd0dce3eda43ac0dd10e92e660f488fa972b124c2c88de896eb3d6c25f4661972a19847dc8b7511752e567dc8b7511792e4e14c8b918b520b425c7c4430b152e2e04881be971325e417c89d4909f037c4274b8585f225c25c0c0ad0ae12db65b689d68de30e2c37884b491770be445d466d867219b2104c4f116d213a42b882091c712dfe24b852d0a112df6168832096f70be44b54b7985f225d25bac66105f62dce17e893e96e300fc20c4b6f80ea091a5b6c52d139d2dae24a84af1bce389a3afcf730ebd2da624c84f1097d19863308f7a96cf0fcc0a5844696cb07a47c64b6387660e1a5b0c5a709c92d7e14c8f9c8d630ccc1be46619f721ac4705866107020ce45af46618d622cac0308b6105e20a7c150866096c31ac459f814e96bf2d7c0cb819b16960bc25afc2eb05de160c0ca841896bb07d4122474385e20bac0cb814e8d631ac403083730be6052c0a4871d0bd2023c2f085e50e860bac21583210a7a407a38ec693004e07bc12246b18e821c7435847438be6010c01f844316951ac603085f3029217a45af814b088617941b9869316ba009c1228247010e07540ef80f507221ac4175830d05b237fc2c687170ec60bec3a18fbf11c52d7e03083730be6178438b81490296110c2f2871d13ae1a4c013824503aa0bac1808dff13aa0c7429685a7139d2d763498f9901251ee659987b896b7170c3ff4b578b46162a5a9c061065a100c013814302e52d460308660969f) (ReplayFast.packedGroup 6 0x1dda072c777174e039424a858f178d08d617c88f081cb2e8c11a841f07c61ddc3f88ba717f600445ab8b1305e20b6c09f82f90226253c17c8495002203942c9876d0b661c8c37e8b6b0bc2254a5b5c5a307c61254216844f085e10642848e0b0a36178413d84d109ed2b7e1ed87230e421b2c6ef8adf086d1dde4e8899d0fe22e9c5fd8fb316d611445d787771c56303e1808adc975f1eac1f189b107d21c846ef8be9139e2e962d381f296d72e9c5b58b13174512c64d8859309612dae4d889b78b262ef24cecba716d608d2258c5e113a61a044e1407f80fe12c24adc253015238f23f8c7f10eae2e923f8c9c90eaf051c1784235974e08d45d787f10eae2e623f8c2f90fe22e624a4c99d07b625343b6895a9287265417c89f48def0a542cb86f6927b051c11a858905320a847ae844b1fc211ac4d9808f010e26dc5f98a3500ee04bc0b8473387da128c49c4235846a03944b880e5046a0be44e646bd9d0a0f0211ac3fb0a7a2e9c11a86bd127a2c4c399493d928625241ed8c0f162624f2607c4950b260fa4391871905260baa35ec3110d7a1cce4ba896d129e12541ed876c8d7b250c399893c846b14f45d38c2305f22c4c4e883fb182e0f6c2d189b10b2612542d78fbf0e4608d438c86bd181d308e17c8ba7062226c42c989d118433efc0f288fc80ff1bbc03f4b99973216d2607c6cb0dfa10dc6078c19889e146c2ee420d849e0832609c0a90aa60954337476d8b261db25d3c01117112e666f38fb6851b0a3405680b102e11c2e7fc870a95bb0a6417549d9974e272a4dbc1c70e5900460088ba70022272a419c75705f21fc23abcb9912991af609b8adc8023039450885e5002225da27acb79129100462118c1300221d5c433896d12ea24fc24a841d12d6037c4198e1f129e1af414c86c909ea0bc23abcc1f0022304c60b84511832125428f883305f226c414c89d90ead20ce1ed84510b2e26dc39c86cb0e3219841498832983f0be44e84c19883a14f23abc4950aae08c411d8757181d25de4bb89d2982f0be44e44c1586020bba609c5df174525ce2968972981f12542854011828e004417882a1146a1074606c42301e500460a38fe107d6112c008837317fb2fe41784bf386e62fe242ec1e510b925de17c89769753401c2ad4b9f892e166428e81ff09952e16092812902dd2dc601080f2964f3cfc37d8508961b03945084ad186d60e1a508cb85139928365e489c2940703641ff49ff974a27224fdcb7913a1266e4b482f9138923a61da8386908f3de4367472d81e605ba1c4c26b11d103961c4814701ca179442380110b721cb2423c389028e266a194c3b906510e26423838893e70fb45ab457b84f224721c4c3890af5260e28f8bda89eb04dc33043898b7213d44e584f50712271c4c184f51392179427a83db07ee1af436489d70cc2004409b872c9307260c27a89c4930713d41c489cb1392271c4c189c293df0ecc7108e8a908f177c07247a3876e0ecc534479f876e0ecc56844f581ca177c072838909ea1e7c0a385e500221cb4423479f974e039417c8b9f16f225b43cf896906d6192c2f289768f3f25b4228879f0f4617944bb851f067e2fe44b389d91381279e6f0834489eb2e9c07284f509e60be45cf8b7912ee259c4b9851f0772165470d844f08a23ee44b6499b93360bc24f1c1471e0127760998f508dbb1b74385472d97c21cb24ecc70b1bbe3e542e549b78a3e165c2e249b386420bba4cdc5890bfe112a072c3890af603944a8495392ce1a044bb4951828e211e7bd8f67089517ee13582148af703942bd83890bf6211c4a889e313ba27cc4ff8955141925462bd80e5071217ec4238951139227144e183db12a63a2c1b586c51fce26da4c1c3db0766254c745836b0d7e27ec7af49518af60e244e348479366280c4f4873313ed15ee2fd80e502ae15ec42382f912a2266c4d5898b130625561ed89d892a70ecc4aa495185f225444c3895312fe164c1d985b30e461cac35586bf0dca0e341ff847508f600bc06f817f03f9254617c89690e6625424abc6bf1d1525461ed895112ae27661d9836b12ab0fdc1c386af0d85211e17c89a112aa265c399c5931c623a2a2fdcb130bf51b7e4ec89d28bf71ccc14c80e50dbe272c2fd89e3142227744ff8a0d06d60ecc4238f4d070d17ee4e485fb0d9a275c4e889c506d6211a36fc38913be27d44ed89e713de27a41b58451076620cc36f47338e662ea251ac16f02e602ac03b4a0b82160f12419c13705e120c61ed8de48f6f0edc5f24799804a0d12399c0e50e662cac09b857b05f22de44b4896d06d620ca3adc4991f351cce072857b173e0be45d38b7912d225b433ec36b102d19861ed8fe2807f00fc8248009026a1d6a2bdc38916f50fee2348fb881cb0fec07289d487f72ea4072c66101ca0fec2bd85e117c20cfc76c84bf164e0f645ab82a10cf91cb62bd84bf067e383c5fe43fb81ca0cfc1fd85a30b0a161c24c8b710baa0baa1fdcb8901ca2c4c33085a30e5a12fc0f883fb03a637fc2e983d909ce0fdc362872b0b66164c2c88a208e5b03942f08be1067e050c33ec5e109fe168c2da87230d7e0fdc1ec87d5161919861c4853d96f6271a259c27917b50fee0f88327853e0baa15dc4b307f50ac614a8593056103961c480e505de15ec17885890b0614f419f82bb072a))) (q (q (ReplayFast.packedGroup 6 0x12f40f7806b00e201742c683410f560f9c04783230a9e15c23d5c5e90f5524ae5da8db11b2a37046de8d5f0cde0d7c110830112560c7449647ab883e0b84201803f07a20b8402e85510ae20d7458287ab1b8130ae182890e8f571eac337802710420c6a582c26b042d19be5da8db71afe36546d38d5f006e028402d83a3049e062c337403f80ba10340b6858b02ce40cc01f80268b1b096c25e82410bd207bc03580711ece0f442c6473f99c636046b08da91d1e32d22c6c58d0ae1024676180910a9d163628d834506563844524873f088a2e841518e6b0b1a2c142d983c4960b1c8c39086bf1bbe171c0db8b3305e63a2c51f473f8a36113c39f47498b8a165455a473f81c62cd232ac73f0dca2c1212dcc2b04b62fc47be425b848a0a1461b8749184612b420182e10ad612fc24f82171afe357c5da827b1b8631ac69c825b043e00ac32a416d82da2fd261fc3d10ae130f65258305144d2bce5188af3195930ee1d9847a986f1d2461ac5e908551d2620f8748961f009c04981b5027a05ba3a4c24500e20d1424e8748953f2a842968a9e960b11d41d98b4c95e72c3c579836b160930ce2228c2f889e30c2510c0e30e6a28841828c2e9443288c2968a2098632cd45b6c0e316da0bcc617ca470a5a29125b6cb6d13a130b66df85c31b4530ae6119016800b170c6cf8da31b1a35545d58d0f014e0954262821d000908166588d5d1b262ecc6d282051a2930a60b380cd026918e66b08d3b176e32d46cb8da9043a028431c4c27844608745c64c2587660d92611c565048919be110866e98432ed46ca8c178442357a5efc5ab07de0a742c547059a2e2ed46598da71b2a08146af44638e0a23f21e2c46315490676157846f033a0f120d0c1b503412f1e2d58e2e975f10ac08481a117420c6a5d3c071072d2e867b6842a88c729f42314b25964a389c39186bf1d16286c3b08a3e956f2b0c55b8a8d153606cc7164b9d9a9e41145d04b79854639aa59acb3513a92dae0dd85ea966728f41828a18964b28643b08a3c956704447b54a7d953211445524a499666275a4f7c0c90196162a4d9c0d30e9523060998174901b0a7416647cb83722c920b6c19302dd04a60b8812f02e504963ea8026820f0b5416682e1020e04a4092815502d91efe6d88bb51b7a30741af8628837b071c0b640098be6126c28c80610f9612fc19681ef001214ec0de837b0aca091c3d5806b004e024c0a283f308d6111a3d5d0530f5506f62b290108013126c3e584bf03de1464196800900c20d9c28d85f3101a0ddc3df85eb13de15346f98edb1182023c1358247004e018c2ce858b053a2cdc53e8a49037a285c48c8a75136628ea524ca251566249452489b3860a26ca53ecac1037a29f24f7c49b0b36150c820858b004e032481980d302e6111c0c98c8a9183002424d85190f9612fc0f7880d06ee0d9c28d8df3048e018c46089ca936707fc6b148c193a606f44e2480d865a01841bd902d2022099c14780830162009c7c780c702e11f2e25e82450ac21f2a233c9ef14f9118e53d8a99151627bc53541bd876e2f7c7a341b79396270c4e489c5138e11444f7401985e6290451f8a3d102e2932004c49b0a3201842f985e90f9607bc0de800900320cb41bd84630b52150c82081b688c717a4196837b0f7e118a00cc49b0a3217a43e585f3037a00240f7880d0a9a1354030801906f21f540dbc1b7004e26cc0a2806b02e100662d4806106f6006419c8467036e024c03588c09367024c0a08465004e26561f9844688cf119c0888418901b17a42f38994837b01c4808837704ce0a3c04281bd11811f2e124824500d60056133828e801317cc18d85e90bce126c28c81570a0607bc16c8009065a0dec3df8b6b002a150c10a822d1abe35fc6d38d9503a209741208c1d1dda2ed23dfc0610b020fcc013808f2082153200ac49b0a3208b42f985e703de0024196837b05b2140c5b584c10a86085400a470585e6243a00acd5f1afe2ed41108704801317a4030849b13660de400a858107e6009c0208043011e00242a68809101a1efc3e583051bc500561bc806109362dac2a184d30b160a8c8198015036d2dae2f4846380c215340478027028a118c22349b38bd2126c1bd802306720a8c2c584d309fd17ce24d85151366051c2f982ef04da176c0cf8f02936726cc586c49b158f40ac28c49eb87722b5456349b389361464030851500e240441ba824904ce15940f7828f010602c4013814302e1267617882eb027e38fa4cac54309fd175e2eb858a92a7147c70d49499f2a3e223aec2f90eb924f62d384e68f4b00243d2476d828e112a002c35f00091bee5ce8de4875f0d7c1d746c7810e0214190450f892a1422258cb87192a34946968d33040a33ca218c265064110be2318fb88797037c363428d8dd627aa118c3cb0125039637d8de480232c344ec801116f22744008cba701ca0a64008876d133a107c16d823105f2253c24a85931d7623c2118c231127e275c2c78c20846324fc4e482991362125414c82930b260fa439186fd0e3212c424a844f086210bc284850f0a3608c4672831305d217841468cd68edb1db449e47f1929226523bbc51f0772386a3b6c41f17fe0a64150829f0b1214cc0a3844b07f611ac4d9808f010e009c0e3837300ee05c20f6c4a303d903964ec80e516f2) (ReplayFast.packedGroup 6 0xb1e03b808303e200840ea8ba4807f0804200840306820d0c002849916d201ac1208009021a2fc401f42838b5208142c5410d89e230fa01fcb69093200240f7806b09e2017429f82831012009c587809305c2043409e803f0b4e106422580d702de138c14e8191058e30f46d342c7946e2c5457b8b0b06d632b2141c4f116d20904035853f0a36126400481ef0aa2017414185a7083e009c049858b05c2043409e829d2066112c18d821503460b1c33780e2858f0c6c5798b4d0b6a293439586e505e630ec4f24201800a169c24c84f105062da402e820103e200840ea81d31e52101c2754201800a2da42d3849909e20a0c02e807100d607bc1a28f6706561394275851b0a7e085404987ab089e11ac10083c5158508060718a8d153629b42338aa6800b17a400241a182122a7c51085c308a2371c6c185071529023e047854e8213038c22782c6800b0684002822d1d4208041a1834100ee02b42b888fb09363bcc25f902d03e20f940e98dff045a40b42018a35088208b403b8655045a01dc1ae80ad0156020c02e8109082a0b64382432380560132100c1a1000a08b47be8ef3065e02b403b8289067e023c1318265040207c40ea83af06460672197c1a1000a08b475085711efa3bcc47d8077067e1d740ce832f045a07c40e981d51efa0e2c21bc31b06470b641918da6871710ac1d78bc704da2cf44ee432f86ba017419741a18ad617a40d0422f817a197a0d0c4bd09720014116806303420d9c7be832d072601dc043838b05b2086c12d819d045a2e2471387230d560bd4117438b845a01dc041805d040a4092117c38b1221068625e8005045a068418d82d9086e0d0c03b80870436096c0ce822f0e9330ac486443783420b6418d84bd000a3bcc0ce822f06470c8c202c2f514950c8e510844f0b860b1e7968b24845f35dc699822f1b19096e1918b87208a34920d0c1a100ba0d04002822d068601dc0418205097240920d0c4b9000a08b402e825b00823bcc3a4820503420c0416382690b162cf418f83d90322067c224816f01b208b40ce8b8905771cd415d880d0fe2114441b41a1800a096c779805d008208b43a48205068a12e421585ab0122042c2c5802707b210141f5820f033a2e24116805d0b6a1c8c35f86cb101a1ed40d08137086e1cd44ec845107ee1fc657d852d15f110de2e184370fe120362da87230d7e038c406883711ef3a2c547483793d20bcc529480d88a21fc61fb8a7e8e93009419f8217010e01da39fc2d101a2162a12dc25b000a08b432a8077067e12f425c805d0eba08140ee8091004d19560438085063d096e002805d075e096c31cc33f0b1b1f54102425b8b1208b43d5844f1de606745b68b88833b08b45d1400584b60014056807705120e4c1a1833f011e099c1318265033a17a4779835d040207c40ea83af05b216322bec4050af9163613d8db11abe370c26289a4875f282c215420180ba12fc5ba85850b0e15fc10082d90856039c614816f0256035a100c80d05aa0b840668b84833b15ac00240918b5620ea002c25b1d4200142b880911efa0e4c44e84bf00ee021c042831f015607c401081d503a6409416c841f02261c12048c25b0f4a001475085e90ae2146c02e85511de623ec03b8343067e06741ae83af03e20db404882d91255024604882010afb10346ff43af8ae20d742f4832f897e2dd42c2857f106e02440cc814508dd06763d2851b033a12fc0f88eb503aa0cbc79685ab0b160f642be8638865f024410085ab1bfd067602e85850b0e127424f849b06ba009c5828ba1012205140ce4005897200147be8bf10573157428a429785e624fa137c74901c5081614d858c800b17a40024109904238a481240058aba096c49684b9000a0d0c19f810883b30ae42c541098f4a017421582051e5a07640b3816904de0f6408482d90b56162c0698e288213253409a810902a909be31c87490af907661ae842b13ba3cb408a83950f4a01740ab82970f6a0cbc01381d9063609a414d8bc683b30934137820f03b21fc41d7862f882a10242c543af990e18bc616839d075e170c6c08cb51b722edc6718059017e3eaa1d7cd8d1756367c0548037075d18be66f8d7d19623694173862e865f039c08283ef1696035a14bc42b036a05bc5d780d907b218e414b82bb12be0bcc4a0420580ba1034202840f0b1608140b3816901a604d4013829b05b1081622589dd1d8604540ab81b5033e40cc0138e3505361cfc3a487f0800b157412d892d097a12e46f780050682001403b8087010a0c7c0558403080228d4197844502aa0084066821717460814258c41f05c1081610284b1064623e422888f6865f1e9402e846f081a107c20781450b160b8401381d909620c8c478400580ee021c042831f01563dfc1a28e11004a0cbc10b894b088a055451a8e110e5a045430f80050ca9252e2278655974619543a4c97312e91956071898b0e9219544d0457d852e163c07185af0e461afc4b7845107ee263a14bc9ab134e258c4a58993092e165414b857c8fe326bc4d689a9092e1fc24a6c105026923ee043854e8c7325944d789ad129a26a414b8b1c800b05bc7538c87096218e419183ab000a23ea496c55d1ec50c8e6138b9c84b7096c25d83231efa2fc4004c0090a291eae1a2832b1741163614e80268647096c77984bb0482)) (q (ReplayFast.packedGroup 6 0x3c21d7c6eb096d0e2e1338fc28573114471142b3810e152a048c205012106f602f805d010202240de410580be02240458f031809010e0cf831e802f2fe408240058bd2005c02180050566100c0b98175031a071c14382468567107c0214209850a091a076c7b101da2ffa082c3e70566009a046c49f03de12fa021c017000a091c15c838b067e2da400b8005106e2034021808d0575010e5b4828503de01841048043020a382a1c5c2b9002e0d141958005048e08262b78565041102360f7828500e615bc004808d03262e9c5a8833f0ec20e02197c0870e3d0af60c6815485730ae461a42bb82ea05c406380f28573005c0028247000a005c15c856b0bd204541168157057615bc5d38f850f7d09be3ea826e857317a40028017057204541168157068a0cac123856f0f7e0aee30f88c08573005c00284bd049104161f580270f96051407381052066035a14bc4bf093a0d12137c02702860bba0a0c5ab1cbd02de4f48e8b13ed023e8348b7720da2cea00bc5e9002d0066745896c802f2e8c00c80b716d212641a1866f0f4a07c400b801d103a023c1f28ba4811f023c5c440b780320d0c5c48019016e05040478f53089e00445b6408f9c4e1ca434f8723002209bc04789fb13360be45074141816e00447138367011e1c8a05bcb8900320d0c05b408f8d56050404786ab05e627145b189c2828328ec5208b63147102de00c87d5052e001424d8ef300c20ae425f87a503e22c3428a81d307ca146c29d85630aca038c18e844f0602111c0a08093016e1f54713872b0dca068c3e582e105a62f9c5a68c3b13350ae624d82b8852f0d047798061057909be4b4896711e225bc1d983650092107c43341a18b4e20ea083c1910caa071a00cc019171101de2378103007f067c17640199746068400c801100ee2da424c866f0f4a07c400b801d03a6041c49e851b0b4e2e942758417007d041e5b481f1003a005c3d2866f0fce0fac5d240778032004461781071e5a041c0d08077000a3e1413783eb17420b64801426f8032004414b4107800a10ac083846f033204a2083c019002200140d087e704de37bc21b8ba1104216ac1ec85850b1212fc0f881d3020e0c04382877b057509be71387230d7e09bc197896c834306845d1432f9d1611444c841a1834200143d984bd000a01dc00c801103420cbc1968061002212e41c58297075e078c1e2c2f513790ebe17a890e8717119c2b3829705b234b411f8c00865f13c419783670f6506865d184f10342006400887f1002230c42278f2c834317fc00cc0770936068477984bf06ce3dec3d2838f06ee15c428d838b06020bac00c438b863a2e8a0d0c005058e06847b1855f072d06861638ba306ee0d9c0d08842858f0d141968ef2852f0a5c4ae41a185f20f1203bc07716d207c40e984f10932159449e407791f200441c5894111f2004403b82c71e5901de47c87ab00221ed472480770162071c2b581a1058f113c5b641a1826637046e185c31b4d01de19688f90f5601dc00887b503423e1403087d5000a15bc0ba8171018e009c5ba81d503a60ebc163494191f201dc00287e7101b15bc1cb407791f220342ff80111c9200145248e270e561b947b38941034601dc222844f01c611dc54f407780ee29224a0c011149205c40ba80c7186605520d0c1a111f2004400284f10ac215b41cb832d097229247c280610faa00443da82c70acf08142b34761828a26522b3c3eb20450b1e51082d9087e30b4163847314822a7c3b08a1c858f0b1c6888d1919f6131453241a191f200443da80050fce0e5c19f80b50ada159c144808b04c6068424c893c83432adc3ea81a1040a0eba496cec3089124ae133851491f3126c2b28514906f126c40ec5390a2920364f38b68901302141e847f180ee2e8a3dac6551e291eae47d8f0e8f4b07540f8475d832a03340894705832e0552337c02103e1171e3648f588a9f0ce41bd40098936002216ac2cd025a0b5229fc10b178e3da4283c269042d12c6136854e88cf1d743d2413d827a05bc0c780d6865f0cbc00cc01910850f164b5896f102e25b21c5c97b05ea2932197ca7d15762dfc55a42c7903a2dda110c3f3028a0df422541b788d604360a08446811f0bcc4e54077836e0bcc51e8a39148228fc52389551475001602e80050bd208841a18341011e13c4163810d00223a8403b8539170104362788b690bd201ac120810d0a7e0bc44ce813f1f6a16a482042c78b0641045fc408f84420d041a180050bd20174047801100ee020c15ecbf90eae0dec779408f800a17cc035822106820d0c2f4805d02120af41208c3f011e0bac4ce830d0a9d023e0478bf8857b0424002806b0442017425f85870afe127c12282f105d60a1409f8f170642085c25882d0856703ac0a180d702de04ac6054221800a088424c84f116d23df42f48ef3002201c403581ef04820d147b3810d06562d7c29f899d042a2efa110c0050bd208840088f7d1de5088603885e900d60f440028071068a042424e84bf04820acc0128571160a0d141958bb51b7a357c6d88d9504420d7c48b42b385b20a6473582bd05d5042625e81088403163c1598e26821315ac12240058bd2001201fc58f1c4e1c846ef85c706020b540844005807e08b40028b6900ba08041a18401058d00fe0028b6900ba08041a18401007e) (ReplayFast.packedGroup 6 0xee41da8aec935303a4013499182f22642265c5950995026602c89a8806302640184c13874241ca1e2c22d0789264e0c78c348bb7176c4c949ad894226b24afc09712bd268601489a091bf169c46f40bd82b202f25f9c16b15a92bbe0b28aee941702bc50545f9807a17e239fc29d0e7d2c8e0308bf284bf0e7c609420b84be082a38ec5030e3900360068618962b02ac07e499181322c524c7c181131d210611989908dc70cb41c983468b87026c42042b58b020ad229ac18b0b8614d2370cbcb0dc21b8c3758725164612ba64ecc81049508960ff8224993303647b84c978532162a2a5c2130a95324e10881dc8e330a4c38c49bb8a4a18ec4dd44cb892e14b4265428d8a3e0a34810470b8e161552269c52509a532462018b74991f126449c4c8d8162071a644c2cf05a209a40ec450999f6326c08d8b8c81cb0dac0728508990f077c5ca4c8388d20fac7b04573892215cc7fa85149903091c0fc4c7f866e146248ac2f31229172e2e58e19201931f6136819f0bb605c418f8147028605d4157841b01e609b42ed819f063e05c40a38421055d000e1cd800298f705ec0d64b8b816206fa10dc4d704352dd659c834893db02740148f3d1d55227e0438b8a840705ec1014871804200945ba834890ab215444f80dd01c221c244fc89f01b627b263cc081011207123a1caf30be61d0a258c4b105d531de0d38c3a98eb031c0a74aef818e06340a74ad5815601d24f5c9eb15aa2bba639c519205a0922638c81d1c1531be1db85548a7714ec04942e79b4e35fc1738ce091db008c07748c791da037406f88c691db23b406d89f098db01847e04c67995e319c08c8bb098c706640aa4c618b0216241674c5f960a1452421c36b1f2610e2269c4931085010602084d298bb17840024c5b8a3e3ffa62bc367174d315600285ea98a70ddc28c4c51867a009a041c08301662d441cb4c4f8b0e15fc1664c4d873a062c3504c4984da3f12623c11501ee023a43cc877111a0c1443c4c45814e3c62269c1d309a5118623984608ac338e4124441586be013a00ac5610029076671a8216825b04b40898409082a0762620c0b31d8d30fe1958f1a987b05fc7e54c37885a0e02616c17f185930d60958e76886f10dc1a94c338d760f021aac04d000e0d524b1c0a112c530c605187be985f0e3c1e94c2d873a37d215fc5a9057e137c2c54c2982fa094c3504c2780b20964739407384ca0644039404f8146013a605c38f0bfd30062208e0a89a739ac01344cf89a6133a5f8c06b02e92f9e1f189e4878b25741e24bdd8822101c2c54bd9987a2b0a519c3e91465228e42488a297ab08147b4495d85f20bcc4ae446780b2119a5e7c3ab0d412efe0c0863701fd2ebe74283c297530b847b448eb8c4210dc464c00f06a5230e69c8d5f043e2ed243ac2f1032e0baa42ac85511d6037c4614849909221d44644b9d90be247c0d388ae971f034c0a64b8591fa2ee44904b81869207de01281f696f300941a44b6d87c624e23e8c08b0102017414782468f9f0edc23d47cd8f9e1f341b587d096c7018402e8396925b0224030805f1259119e12c84669697160c2c384e4964b3bfc28b434f8b060d3a58ec05f1e012c560ad81ac961f100c1a444b38a3e12ca585c02500460a8a57dc5a1179d2be61cb83671f052bce01182a11de60bc40a5837a956f01847794aa7848a09240568074953f064c73b4a4d84da1452510c0bb090928060ab8a06928b241450081e51289267e7758348918b2f54462899e941f3adc3da4391872202bc1e94a0b872a01d2503c09d0f6a0e1479e49f78c26019a4f3c1870c3127961ae8418927b140449e49dd8942150428a49d99ee63d5a4dec58b09de38d413482bf042902460488026935f2ea425b45f586ee17d201fc199007d26b62d0854109cd26ae1f5854e835f11cc0d749a9806e02841278622899b114426649a7971e0bc240ec4a11039032e06380cb088d269629285951c3514e629c8f329343025c027499d9a72365410e8d5e93372f742ad4963805a258a4cac02d0099264e136854a86a300f41a886a0932300a4032498f817e03fa4c5c0bf027525ce220902a92cb10b40a749638446012a4afc0290099256e0d1808e929b008c1a3494b804a008c5bc4941873e08f4609403182b600c4033490f893213cc25f48f997ea063c0b745c587560e7c23a4529875614da22ac377089509ae29484550b89086e135821a8ce30284338804e91bf128c1ad84ea9183147c1468fb69087155480384ae8a170e740c5895a85cb0de422241d18a3e163c24b8e27063a038c25987230e52062c37e86f90bfa142c264803d05ca074241dca070a1120de1c88f868fe311a479644c5898a36c23f3c6eb0d7e12dc1fec2a507f91efe01b8ea88f6b0e841928352817b02f40bc813a8f67128428a477b8b0616040a38f451eb91a1e31186870ef51eae658906517651dee17983088e3f0d9c28947058a36038a333c45115bd19762c3857f05a119560ef82448c77124c39c873b0e7a1bac37685fd11bd083645d851483a314942c89013092e142c5ec8bdb0746132c0e880a9041918b61cd865c822f045c31d41218136048230fc0990c5903e601c80f88bf3060c33344678072398a21bc0390bf1082e2628fd11cde082a001c11b0cba0d7c31b8713001e000c79844179c22))))) (q (q (q (ReplayFast.packedGroup 6 0x29ca64ec885124201c45318049176a15ac64e4c25936e164c2d785e9153a221449087290d3e298c5dcc0491849231e5088fb703cb2ee45c281e5127d142e28f89830efa2fbc2858554909f17bc1db8c6f0f9e05fc2ad85c504aa213a450ca6f06d629fa42bc857118e228268ec3b919b122fe4448b29152d213e0d48e3c81c3038442788be913f227c64547478e8e2a724b0c961177530562d68c1489bf15fc26f4cc18b0634724ddc0a9198121c62ca89ba9083025c420401d803a21c2230c39d08c106be05381ae8007027c001422180460882041c0371cb901b60368082977f02fc5df49ed870a27b2614c0a5185131160bf8c4488c305fc23041af82fe06ba504cc051411253e17c894e9ae325ac17e88d499ff146c10345c380aa170a5e2c315062633fa11ac23511f9290e5e289ce88ef41740d18477089e3ee246dc8db148535be70f8f771d9a19825a0cb4113a535b65218d6b85e6273217ac01105e9236e17b88da852309041484d69939e0bec46e4d139a26236a6b3c1971c7d29161798a44829305246b384490b1200fa6b3c14908952c2655e8448937f23c4455c8ab05f222b24b0c01112b9251e0db83eb0ec22c2217ac961137e0bd44a34d4194260bd44a7495d92ba0f1449f4535875614d267ac01119e90ac67f482b0971f09046a0446b87c611142258d2908d62e3a6b2ce8b13f9358e47e82fb115d23c617e88f092c30bcc17c896081a303441674d51824a340c0a04d4d88d24072693c3411a4d0fe606f83f89a93330c22243f98b661c8c35f867507f20a9a48ac9151211098e13182169a4f126469342b385660f5a6a3c49b17bd35160cf846e84c7098c1224b05960a405a6a1cfdb048d228e0cb88a29a83282c2b84d3f8b0e1e9425f4d3d879a024a69bcc6103b134c61f18418836f0fac0db4d2f91720bec4854d2987ca162a693c3e7050504ce099812b05a13486186830f012534762c482c30831346e2d6842a9a33104c1a744df8b0a137c20c4d1584a63132689c2fb1399344606282d09a1b16340484d0b8b1a162a5d2c3ed174925fe228853312fd2b1606380f08f3f1e7c5624c1599e23054345841b0bd530565318d09142a2d3468581470b2629a460a8e270e42377c18e876b1f12146c53287b314cd342e713872314be29744e183db0fcd34263458a6c9a0f01c40b84ca58a86024a101c02d04050cd619a8e008d1717843458cf0983b035c09245a18b4215042ee4b558866304a436cca5192a088c5aa42bd857a05ca345c5df10da107c50681570b8208b453187d70fa629a4535887b1386178c53085b50e461bac3458a5b00e2408453382e118391a2e2da872b0dca1ca42fe87230dd61e8c63787cf0bde156c2e28255034a06a471e862703d2241c3458b950a51307611685030492091c4ee8fdb09ee30266bf8bb51abe307401480971cd9252e4a583468337066c20c49db848a0924056828e91f31d7447c48f3847a23ca473c1971811213e070884e8fab239c17d89da8ed31f543b44cc38faa330a048c7d5012108163ea82049a0b1f5471249a98faa26a25fec7d517f931fe3ea8c7e98db1f5463648718faa21c20f6c7d503d92e963ea8ba48a771f5429d4c498faa3122628c7d518a12f563ea8bd485071f541414d038faa3d5241ec7d5107928263ea8a0887171f541c547cb8faa1f2a00bc7d5002d159e3ea856684631f541184b238faa2c8a5fcc7d517f12d463ea8b5083e71f540f94d018faa3f0a67fc7d51f6918f63ea863c8d271f543494c8b8faa322a67ec7d51e7133e63ea8ef481271f5404943e78faa0f9a436ccf914b9038607080dd10d933e62ef8cf89657051c59549f3894e27ca67cccf1169a0fec53581c914bd33de19b85148ba7174c28a4cf591a20bf44b34cf191a233be17d89c28aef15dc2574ced86ce14e2567c07104911e7e3cf8ace99d70edc6da4ce994720bd44b34ce78faa11540a5837718fd22ee45d851885cb16243b640278faa330c17280269763162c19bc7d5066d0af615e8174840f081c2d741fd805e07f25bbcb77176611cc5d84ce380e2092a03cc079009933860bf81ac99b7146c3854cd98a3a155258dc5411635335e17882ef19a3161c14c819f1c7e14521c4c5870b061624275838916950ec629083b10aa9333624f8218999307fc158449f893e074c25f4945870a180a462c8c512891da602f876891d70e7c1d583a51ba91f1e3e38348886f23ac0058436887b10f42a74c3d88e630f2663c3a906ad33161cc838507823a14034409182820242661c3f307e2009a660c39f0aa60f1a233c18708cd1956138865484bb09744e24131826232fe20180f6997b12a428a4cbb88fa0f3a65cc0571c8d30f61cc80a7187a3aba65bc19705d22e3a439c08507ad13166e184c51abd215e463885701c221ca5fecbfd0635012e015809f023a012a65ac059049e39ca657c0b507ad304e6098e650f6932b62c1858709cd27d61bb8f3293cb13fc7a7415382a62c6406a802313c905460cc815091df0edc2ad4205840a009c25490248d2f027434b48a384da0c7a424c849114623bc06d89f49957043c06b4ca998c209a415a4ca7897a3a4a651ce1101e9328604b8fea8d2f0e141cc8696993f13446f74243851e090a61ac5871911234e542852d150d097617d88d284b3097412c8d4a95db) (q (ReplayFast.packedGroup 6 0x2ef40e48a9087db0fac3b68b230ead0d8e2c98bbd1ad907f620f81fd1505097612e85e912c109762f4825d00fe164c20f85ad18ba1d943a085af0e461c846ef870706c61784570838d102e0f6c26686670a0a1c621c6c8cf13910d8e1f585e115c20d8c071844f0e3a11121b1c51b0a5a35a42d38b69093213c42738dff171e39fc123425d80fe079c6128593083e09745de8a9103922a0a12ec1b71fe61a4c67181df0b2616c439186eb0cea1afc7db89cd150635b464c842e83cf079c112c42100fd07f64e387a71235079e4b085930b5e1cac37287230d7e1aac0f3822d00fe045412e8cf10eca0c2c3a083ff17960ecc61d838d02c207f20f3c5930b5e1cac37287230d7e1aac112807f0b5a0fb429081e706c63a2c299463f938a14de1798a3a8a672cc44e44363883e0fac62e85eb0b4611a43f886b1083204ac7be817483cf16b411284cb0b2616bc03f87230d561cac37283ed0d7e23dc2c985af0e461aac39586e507da1afc0f38e8b14e1079e2c985af0e561b9439485fd0e461afc3558157045a04542d68c5d03ce1e8c1b141fd82fe07f2290c7230d7e280a265c3fb18a90fb620f8a81138e107c1798a3d14de29745e583b3068a113c1c383ed1eba2282112c9610b2601fc18582251a2627643a04225822a164c2d7872b0dca1ca42fe8157136e2a743f687eb150629cc4e68d6d09962aac63787cf076e266c2e282248997164c2d7872b0dca1c8c35f8675085e036423b8a910cfa1784557442f8fde2cb470f81df152206dc349824486c730ec5e5838d02fe07f41ff430b883e01fa183c26f1aea0492182c4ff01190ac62d68c5c844b148c05282fe83cf1f4c3eb8a6914b61e8c3e78c6f0bde156c0bf85c50a46393a03fc07f144601fc44381e700fe1c5a0f3c2b100fe089455489d10b2616b474482f3060a2a1c5948a95085e079a182c9230b2616bc39586e50e4219fc39485fd068629dc20d8ab90fee1fd42d68aa10bd61f3c1db85ef18de17040d281a90ab60eac13a86250d121b641858cc90a6d0ac603f85ad044a0a9662e8aa8844b01fc2c985af13a2248c39180f983d20eba03fc0f900fe21da103c94f136101fe03f80f903c31f044d8407f81f224340f085b50e42377c39485fd144a1ef43dd89b100fe178c514877d0a3e260c5f782530316155413e839d0d0d01fe07c89b103c201fc50f85b50e561b9439186bf0b5a0b7c1038a1901be0ffa103ca1d144a24341a18a170f9e17bc0d1844f142a0f3c0248b7683c303e42d6807f18ba287a03fc90d136212540f4807e81f3078407c8d7a83c3078407c8207083616b416f8d6301ee089417d89c7138603740248b3a844b235431f88bc840f164c2d787290d3e16b416f8d6309960bec46c88d100920ee41b241e1844a233407cc0f903c2219c17c886a83c303e40f085930b5e1ca442f87590eaa055c15887211bbe17f42d682df054a11c42f1888d0efa147c4c18bef03160c1c2aa827104fa0e7476e830510f6081c43e84bd19c50c162468d16854b03e43ac875510be07840ab85930b5e1cac37287290bfa220c152855b0aaa09d413e852105ff11ec70b817f1c990a961dc887a83c303e4112888881f30a9407c822505fe25dc18281e101f20a9417f88fd060b164c17c896b16522574217896c85ff0a942f183630a6608b40ab85930b5e1c846ef87290bfa1eb447e87a913ae1df428f898317de0c14183855504fa313417f453386c608944e94363844a0a9407c85930b5e1ca42fe83630a6618fe2c980df0f2514ce2f18a5d151a147c7ff8a6f091a0aee03882ba86c7164c54488bf085e2d02152c0f91a35079e1fd85ea83c324fc25985e313ad03e620d80f8823f11fc29940f9823e16b411282b105be164c2d787290df2213c5cf85fd0d3e03e44e589cf0932270c4e083b90d02012428d851f089e0d8c0f089d681f325845ff85930b5e1ca437c85ad109e2e7c39586e50c7e17f434f87230d560bcc07c8a41148a126451c89c107721a04024851b0a3e113c1b18a4903c30d341f185a3137a339207cc81f0bd603e469c8341080213fc00b8bf915f503e62f5834303ce078415280f914ea0f8c2d1849906d32fb41a0883c81f317ac1a183fb079e0dfc07c8a61151e0ed480040f99e960edc07c83691b69213e2c985af0e561b9439485fd123e23f43c3878505f2213c1a18918823f08945a082b1044a16b416f8343023e17aa40fc1ef0682005a08fca7915460fec3d183cf152e0dfc80040f998de0edc3e785230a42156c0d480f90446047a342c74710a630e2158c2250b2616bc39186eb0b5a0b7c1588685182a14040248bb48d0b2214483886a8563164c2d787230dd6408449042259af2231c2f48bbb0562077c11685930b5e1c8c33a85ad05be358c2658b2d044a198e40f87408997070c45e89cb10d6270c0d3904c844b154417982fb19e221340248343176a13c411242b18b5a10ac38385930b5e358c5b4822d0aa21cac37282e30686089445e89cb10d6270c63b89c4844b164c2d7872b0dca1ca437c866305f609746b4876319e221340ff84cb179630ec02482b102fe06a434282249af7213417d886a9af316b462e88c69aef07fc4e74d7582862ff264ecb51174d231e4638c258b2616bc39186eb2042344a463c5930b5e1c8c37588c70b5a0b7c4db8c9d184a) (ReplayFast.packedGroup 6 0xd040f042038536324a100c1a1024a16241ad8418816f13fc14b401980fe221405b80190b5a126c10182a31a82080463942a3956e17cc2d78306816f01fc00c88850b5a080c15182dd0be631743bd85b5114a02da3bdca2d039228ba16ec2a30b5a221462e82dd1e9e16b423b84ff09ab126c26a8b1a85bb006410185ad110a31743c9877b0032080c15185ad110a31747a784770f26163c71385ad09fe02dc26a82f905b91e4e4dc82f912b10a8e10188850b5a0a8c62e87928ef728c4515884f0b690a8e24d8ab70eea31745fc877b0bd5080e00c88850b5a17a444c890c8033006403f420187ca317455b85eb021a1f9c80b4019910a08042f980190546164c2d685b118ba1fd448a82f3040502de39186bf016e221c427888c8feb242447f884f12090c1e1a081250806050c51a42039226213c4884201854608d200cc019110a178c151815700fe17cc47e8295063611c42d682d9125230ac6998bab040212341018d0e803301fc2f18885003225741a08ab7060e16be24d87f48033223c2c985af0e461afc44982f900322dea449c9c91d1614f2447c885156e25742a0c1470eea178c5fe82ee85470a8c03f42dd89362c6c16e884f130e2634741897c85bb169c4c0898919fe13ba151c5ad110a223c15182dd1e9e13fc2a085ea854701fc2c985af113616b4442888f112622642f982a31142229617987230d7e22944278a511d16293a452ca571d16294a450c5930b5e1c8c35f82f314b23a2c52a489b80fe221444985f3111e226c2d68793893617ac70887990f25226e44285ad113201fa449c07f0b5a223c44942a3854601fa446cd6513e10a8e44285ad1e9e223c15184ff05ba27742f542dd9e9e11dc21285e305ba002414542a3911e164c44d888d0b621c8c35f85ad09363d3c44283f707b222842f984ff1c221e641518938914316b4449489b8b5a221444cc893112f178c004489385b23d3c23b828b04b5223e2d68c5d110922364f889df13d216c4427c7290bfa1c8c355884e910f277c74589e085bb0b7412d479385461e4a442c07f10b2126c629807f1776126c639487d8bc213fa43bcd9f1b460d7c5d54859954e2eea429c5a710791fd614f87f4909f1c046378367109d083e10789da89ab13547068f62909f146c7b144b189621a4c2b8481f96d605d23facf4f08ee0772006c18900191fbe0aa8bf48fcf1eec12280ad0491090e02e80810116090a2a0c541202d1f4e452836b11351f0653d8abb06d62a623ddc545012515d62e883ec8a0b168c3f884690a0911561bb8455089216142e885748f4f238c17b8a4a8f4708c41cb479387d62d5a021c57f0b0229340214753894e0d1a282c6b1128d139e76f8e6b095511b628a8517094e0dea086c46d021910562738504805b00b420a4043967a010c223444d8ea61e4a094c44d02511dee3bd81470be2162a3c9c3371a511df6175887506410dce2018372880b10144bc437386e60d220fdc75d081e07ea3bac14707e20de42254759810e15323abc33701161c623aacb331519148657885208e3b062466f419b8b0616240cf819a8e3315341f6470b86ea14620dbc1b701251be65da8d17023632ca343c3751de50c2e6e9830b17a519fe2a381fd1b850e261ad838883db169c0f684ee8cfb100c20b44d189a22f72333cd2306be347a2bbc393048d13ae5ee84ea834306845d281248ab712845b6452d80460d22291c19308dd14865738acb076e2b62282c893111e0edc44844e789ce229c1da889688ef086c80b422b88ee2e320fec22b03f9139e1d983b91131132e61887bf012e306a23bcd5706be356a229c54d0a2910be6f983ed8a2a145c0308336876312f45c042379a4a301c11b8d4a86e7008c07842a5856613a2115c22b05490d8e04f81b086170d7c6ec42ff8a3e1c2a168cbb51b7a0d7c6d842a590b22ba212ec3b315e9089e6a98dba844b141c16841fd844e2b920f0cd030b1a4092094c7f1055a0dcc052c145024901fe0528a23044a01fc09480a51362286417982fb1426232c1f681c9143501fe094834300fd04a60528a1d03c202942da87230d7e0c2c03f85ad025216d439586e5142e26c450c82f3142611dc50d8955142904a606c89b114320bcc70f8a130996286a03fc0a500fe287c3a8841f1431029609480a513f504a609480a50e2d04a6112812883cf15dc3f34129814a04a455c807f083e2a1c55085930b5e1c8c39485fd022a055c3fa87f70e561b940b08a77168a3dcc55483db152a16b41b14161876e31bc3e785ef0ab6171412a817f1c9d04a62c980a50b5a01fc20f8a8713b20a92052c07f084225840f3825d00fe04540fe841f025210842c987410b5a16c439186bf0eca2334383842f071a387c67885b10e561b9439485fd07720ec44cd855508f6029412a81610ef21dd417f442f87d63f842f585a308d21fc45f68b6706e60492094c07f084204a21b1cbe107d60cfc2f585a308d21d846828ace825301fc2c981e704ba07f41b185b10e561b9439186bf00e204a42908f8f034606e4217845311ee072423d83b914bd114e0e48a96885f01c40a283d7049207bc64e43638b621cac37287290bfa055c20f81150fba1f6c4e38a8915020bcc51e83ed14fe297448d83b90d020ec44e0855b08f6114c291827d1c9907f6612807f03ce164c0fe836307da))) (q (q (ReplayFast.packedGroup 6 0xfcc453474b9fe215bc5f043f3821a0fcc03880e702e60354069824909761d2a1f9c33f12b204340dd8c5d17c201c445380e702e6034c06a824909762d5c40f410d891a1d8c5f0894f07e60cfc1c08959011a330c0868c8d20210fce3b185eb0ec6253c19f83f2929f2e9c059894e87e71d8c5f0876107e60e024acc4bd159d1d864748ace87e701c40a283f30ec205cc0c980c90b3a32342c584bb19c51d8e2f28c5c814b1d8c19f80a4929f0f5c5d345298be614a2495c92b16dd145e66b8fb8855f0abc03b8516928f0f7c2b28cf69273165c22889529233027c76e47d5897a0d2a070c0e10fa924562cc8595146d0dee220837a81af16142c380d6922710041a4491180b23c22486cdbf176e0d7c6d949098a5e0dba343c33f00290e2600f8389034114a624d85350a2a1a1c5048bf91db60bc443a85291bba0a0a482c49b0be631cc6298aa691ef070c61c47f59626175a2bcc5a91a4e1fd2261c579098523d60768c7891db179462e832d14121c1a474c1ef0249199e3338b828acf159c08948e18b1637fc0698b5080a3027c028476f807a016c1d08e72843b094410e876e83cb07945c289cd03c625c20d3c8e1034e2a8a472c56b16b9238e40e85b50e461bac25b902113a207a449148dd8bca31740fc475b85e2161c28c437786ee1d6c2c2851891b312546f286cd0dce12ba1b4c3e306d1175e29a849b202e0f645048bf904da0bc443a877d1bba175a2a1c7230e421b2c6ef85428137026c65a48cf81ee30e2466c9ef01e523261748fa6874f18c434783a711921212433c86704f22222465c749125122860ba88a102e5231e336837a9183021c1e848bf91da03bc2c68d10844f089c5d948559aae0e9c6ae484990ae212429288548aff3a3412342a38afe0a8a45ec50705d522e619f84b91a19229e0468124914b07bc10148a1831a3232068c0d10b15226e1bb8ef28a9f0a742a74865893621947a7469d8d3a1c3a44cc49b08a5224e69e8396911f0d0c00a488d87ca2d4a443c5251c3521960e98c5e90bb11444f5485b8682342a427c4fd11851f9e2cf8d37059507ae0f5885b03d22192388c7111f911b1e088819318c23daa290c3b9118109762908b1104ba2b9a0f5c1eb10b9079625681e48beb31241f6454f87de32aa1bac54f0a3103ee07d812485b701fc14782db0bea01c41ba8247050a15942f0877d0b0e14521bac28f0bea0b6c25683750ade1b1a1bac28f00fe0b6c2fa84ad0b5a1b1c2b58ba706ea0ddc16c8b4d05a231c41ae46c780e2320467145f5851e01fc16d86c70bc225742b183c90bea37b428b46c785b617a43634793867a2822363c4ad03f216b416c828f00fe0b6c2f0895d020a17d440e84fd1a7223143638a0903f234e401280fb043215944ce8b848d8f36f43638d451e2a37042b884731892345a16dc28f0fce0b6c256884f091a01c4648817485b70a3c2d684ad109e0b6c5ff8acf07be3bac21583e30bd6168c68242db8b5a12b442782db0a0212b40fc828b0f25115622a85f4909f107c14787e700e212b44cf82488fcf12b40fc828b0b5a0b6428087939b2a34e411a823b03d224fa22ac14708a91db63b080268ec72cfc0aa471d8ec61c74642476383020614658475b86ee1db22fac3770bea051c0a48ec28e3f3b7c4a68b5087ef1cac37287290bfa1c8c3558f4b02c10a3e03f83f7051e2eec38389dd0e16321c6b4470b849201bc1ec805d17f22f14504428f87ee01fc147870715c223341ec870b063a0c04504470b8a3614943d98d68851f17842f4870b07ee0a3c383876300fe1c541808ae10e6a1144467471587b22822147c7150b621c846ef870715c2272c03f89c9051e26c2385c5e900fe0fdc36c87068a770ddc49683eb1d823d840cc870b072e01bc29d85168e17158c28b46d9925a14d22d7c51b0f65150e266871f202914d61bb85190b0a339a0acce1f0cc205647bb45298f66150c3be44a58db214a21fbc4a505f601fc1fb885903be275c5ca89dd139d12961fb885903be01fc4728b9513ba23721fbc85903be389c1d7c3af0e45077614f81dc8507128414141b7803e06da0eec4a903b9080e252820287b3129c3854371867a30721b0c2610a690c5e0538c2c860f168c6a640279ffa009a16ac2fb11710ae61bd851883cf1bac0f3428f85721334180851b041902de72980b6848714947ff40b797960ecc8108451070e0dc41b0401985f223d200ac0b716d20b541218499003200541a084010505005605b849905aa12fc5b480190b5209241a28aa7048a0cac035828f002a084c27742d5816e006416a849916e62572182c5e312c10b5605b80190b6a1c8c35f83f707b21d6c14c895c82672d446a440b7860a216400c85ad0f261f9c2d780b701da0d042c685a509fe083c25f85851a0603ac09e83070b4a0b54099831717e2024a05bc0b70fcf17843c945af8b5e0c144b045af8b5e1e4e2d6830518aa2162182c5e30b5a21643c985e9109e1f9c1828a49168239f44c1827104890c160828341060a2df23f3c7e712b9083e107826290fb0274662484f8bd202de2d680b68feb0a6479247e780320a643c98ba30b6a1c846ef89fb17d2290a3c9c5e31e9e21642d6800509fd0fde1fb853c8ef73ffc474871f8a361c7a2d7c5ad10fa3d3a183c10f05c20a8a16ec469203d0a8e2c28c3483c3) (ReplayFast.packedGroup 6 0x7b625e825a816b073405a87b51ab1073e3478001013602ac67d80ad1a9e2e340258d5b1aae0e6c01e81cd0aa2154c6b08d5f02c6355477784c1099e3aac2008f7d1ab1058e3eb8c288137102c000c0010016355c6af8411080e0cd2005c085010e012c6ad8d5d08e633ec6458c07171a00a40588d4f039a002c6ac816307060edc04d8d61065a09540e78671182e392c12d41cf84ee353a0b1c085010e012c6ad847319f6322c60380b11a9e09dc04280870096356c2398cfb1916301c5c680b11a9e0e740e680950c06185430d8e710c121aec270802d078615441ab84c1097a13ea005c04b1ab611cc67d80b11a9e02140438c8b180e2e340e68277128a185473887b4800335740008d570016301c0b18cfb0162072c0fb8d5883972e340588d4f03da012c6ad839d039a025404d83c10d6a184c13b8602813702c46a78b8d00aa00f40258d5b073a073404a808501020e0c44e8d4b065a40ac127837d0a06026c3348e610cd6182474b877312be061464d8115199e03342b3409b8466093c196803d0452073c0e58d2516a208e404d81850312333c0668c9a8473182472584e082c72e3404a8029059218546a5823902c60192164c1a3039a18242fd895e83db00f40258d5b073a073404a8d6103da353c0588cfb059235641928385078230f435b86b5062e1a8c48442c99ac207b46a780b119f600f40e6804b1ab60b2422f862b0d6e1acc18b86d30a62118222fc1ed1a9e02c467d817f0096356c1ce81cd012a149c29583170d6e1b5c1e0845f079b0e0c216902a862f07347388cc685932e3467d80550096356c1ce81cd012a311430286b312be0f0408e83831896100c7bd41ed80aa00f40258d5b073a073404a808504e209544dd86b70d6a1acc30486130d42313465c802d031235546678b8d03ee326c014895f1ab203341e681150706044c16489ab1bfe2d42005c0011aae00f46ae81cd0096356c05680ab1a9e33ec0058d5900b607b46b082550aa60c5a0f6cd5d1ab2016c0558cfb02fe02b46a78b8d007a012c6ad81cd010e352c1278653062e13042a887590a923bcc345402d971a096c0168d24801702ac67d817f015a353c01e804b1ab60e740e6809503da0f041c18d5f1a96093c65a800b1ce21342005c0ad1a9e00f404a800b1d2e398405a44d1839a012c6ad839d06a507b60558cfb007a012c6ad839d039a1adc3598e7109a231140058352800300040f68c0709a302b41b08d4e83db35740008b8d06c2353c05881ec86c3093c6a541ed86c2356403e804b1ab60e740e6809503da181430786d30d760f041c184d883db07340f643618096356c1ce81cd09a21adc30483611a9e02b40588c07171a07b60f6895e89c3305c4d044d1839a012c6ad809507820e1460380ad1a9e0d8612a83608003012c6ad8d5d039a00e460380ad0156353c2688b8d19f6012c6ad81cd012a00040f6c4130a11000601b86b70d6618246228001009900e60258d5b1aba0e740e6809500aa104c64d8039031207b226cce0d085a1172268c9bb06c3358461f8d5e847f26ec61f8d6083ef2e340148d4f0096356c0e6827710f907b6350878f0d6610b41e08383070a07b20e6c1cd1abd07b67068d58839b073461f81cd0096356c04a8d61073e07b46ae8def0656327c26084d109b2104c64d803903122e340fb8d4f015a02c46038cfb0a12015423983611896100c4f7823f01ea35540ab826112310d860af8e51022d08fe042808701022fe42c6831883ef00e46ae8d610096356c04a8085010e02042a98bf90b1a0c646aa8ce516b60d820f6c40b039b012c11540b5865a0df41a38d4b0a0612f40e78d24809702d40578d4f180e2e340258d610e9607b44b18ca11a4a305c2af81cc83db012c6b080b319f602bc60380b51a9e025404086070c12184c0f6823f1896187c3b084031bde0cac61f84e109b61f1c20381f68ec32e3401b88550136352a30fcb8d005211f46af855f079e0e0c1e6423f8c0e184c11f861e8e972e340598cfb0bf7142408a811d189617360628e36882f103c28443cd80d209de1198d4a83ef27bc682404b816633ec02581ed82fe05ec6ae840f1935012e13b8d57075202d46a782550a362e3401b80af180e00a402a80b319f6025404286571d2e182430981ed0106012c08a85090a2e312c0878e3683db2e340578c07005202cc67d80b51a9e02540408c1704b612f42e6802303ee07b411684fb09fa019430f8c4b079a10742118157082d17361a38b0f070613b46254277816a353c12a8b8d015e301c0148055016633ec04a8081065638142058413080e357464d8509075605fc041827704b602e4682451799f62e34284811d1d7a312a24fc49f0bf50d561cd80a307821adc738860906a911560388af9075a0a3219fc1470a2d0b4e22a8010857b167c24c863907d6162a06dc8b31202036c43041a7834e22220dac58d05a502960528f8f1a0e031c02f8acf021b0cfc47440a5821a029424d82bd13de06d407585b71bf50af619f8ab70ec1043619f807102e6063405281b50ec6126c2f9810d0bd6314c15e8fa701aa162c1f9c5cd202d06d644b80a4821b01c40b980a5156e126c3b080d513650296038810d036a0fcc1cb8b63067e1d2c0b98acf03de23a40a180a48e9704341f9833f16c6039c3b043f392b20cfc08681bb0e96)) (q (ReplayFast.packedGroup 6 0x35646ab822b1402048a016c3ad010a326c016804f882608aa016c02d02ae301c5c680291a9e01a4692825b1d7e3a440274069805a055c6038b8d1a9e01a46ac832d0102138430386131082352a040c4bd03f240441a34069807233ec0428c9b031e00b40ab8c07000204545c680291a9e02741c283991f5a020403486150aa2154c6108e711ac212f461f84fb1aae13047554085805a055c5c6803919f604646258165199e06046af8403180e2e3401483ad0132355c1158095073602142a8834b0706020204ccb8d006e353c02a8c3f194e3584692825b128102565c68c07075a355c1158085161e13ec19684c113da3562042cd4f180e12f4692825b049623ca016c115171a353c60383ad010a154c6b08d5f187e355c115809519360464625867d06e60e0c25e802c812b00e467d81150002063c0e085cd1896106c07040859abe000408a8b8d007233ec042825b097a0dcc62581191e3e326a042c03919f6000408a8df11aba0e746af8b8d006e353c603809d00aa0eb4042822b187e358412a81c308e206e412f85c3077a08b46928383097a3b82042c029013a013c30786bb078e11c40e14081813a2ebc03340698052013c3038613013a019c353815708e20702025c39f073a35841c58d5c80732e340d185fa801703143524001810202140008583001633ec5c6806902ae00e408a811d0a2e22fc62540398072301c5c680ad1a9e061c6ae800b19f6012c6ad80951a9605fc239839d0132193c0d840698072301c0568d4f171a061c6ae800b19f605fc0258d5b073a01a432780991a9501a60c38d5d001633ec02581af1ab500e60c38d5d001633ec0258d5b08e60e740e6809500d20f0435c864f035e02c4625800b19f600e4042815702b6026a058c04b1ab6061c6ae800b19f611cc1ce81cd012a00bc0af80690d7a019a034c0390096356c1c1838520563562005c085010e322c0588c071a9e09dc0058615010a021c6458c07171a00a401c804b1ab602544a280691ab20e0c815400b819e312c04280871916301c5c681871aba0734738860912be046464d84131aae002c3da81ca819f02c401c81871aba00045778ccf030a05340ea80cf1f3e3082067c085010e322c6038055171a00a40588d4f0096356c0c38d5d073a0734067414d810a021c6458c0700aa2e3401480b11a9e012c6ad81871aba0e740e6825b019f0d842654039830e00042c4842d088e00e40ab804b1ab6061c6ae839d000202140698cb7029a355414c818b1a96033c60380ad01562e346a78cfb013211cc3278363022a145a067c0010072055c65b8d551a96061c6ae818b0096356c1ce8095019e353c0588cfb171a00dc1648c26819f000401c81571a96016465b8d5504b2061c6ae818b04e208cc5c6804b1ab6061c6ae839d0002161c2c18589039a00dc0148c310d2e096c4708d588073012c6ad81871aba0e740e6809502c6301c02a80cf19f602c45c68d4f006e00a401c800b1aae07dc2098c9b0472262c6678277045201946aa8d150c2108e6014803700aa191432386090c2e188c4d0827300c908a60588d4f171a00040e68cb704ee05943148119189507de0c3800b1aae35740dcc18900fb104c64d4039819e33ec0588163180e061c6ae81b900fa00e40fb8d570397072c6ac41b9812a012c6ad81cd030e35741ce8163180e033c67d8b8d0162353c22e80290dae1b5434186090c261ae44d0806504f20f1a067c04b1ab6061c6ae839d0002025404281a308e605fc0dc8d55019e117436d86510a1206b20dcc1871aba012c6ad8163180e06bc0c38d5d02fe012c6ad847300aa0e7404a864904b200e4350803d1aad058e0258d5b030e35741ce8001039a025404280ad01562e346a78cfb006e11cc0dc80cf1aaa06bc0b18648819f033c0bf82c10226117408a86db0ca206b20dcc04b1ab6061c6ae80ab19f611cc0568d4f039a025464d850918f6193432486510c120e9c35d81b9047e355a0c3c04b1ab6061c1cd840b1aad06e65c681cd12be014460380ad1841061e000804b1ab602140c3840b081e355c64d8229171a04843168cfb0c6e12044c78ccf196e0ba446481b908d2041a114c11500022e3408c8c4b019238da0c3cd550102021c11c8cfb1a02353c1298229180e2e34014803700aa00040e680950816103c6ab8c9b030e10dc31387bf02321a6412d8c4b0f6a07540648b511ab108e65c6804b0242356a114c04b1ab602ac5c68cfb0243102c1148d56816b0e646ac409b98ea333a000c0b5180e012c6ad809b1aae00040e68085010e020411c8cfb090234041278d5f005a0c5c25e8d590d1611bc2168c12805b353c692802d1d22048218bc32d090212f41a48b0f0d16244c1a38103081e15f41b8424f81020004043809b1aae02d411c8cfb1a02353c5c68c07039a012c6ad8383070a3564196824f0c121384725802c849f0e0c00080b5180e012c6ad83851ab20cb41bd8ccf0bfe10f404080870136355c11c8cfb1a02353c1cd803d081a103c2c58c9b0a22060432b8d6084732e3402582291ab5073e66789731ab102d604d8d57000207340258d5b012a02b40558b8d082e02d4016804d0056357c62584030faa01bc1d840b58096356c04d8d570736073404a86050c1e1aec0e783c3070602d46af4229881e000c64d40b58d1e199405680b51a9d) (ReplayFast.packedGroup 6 0x102c2098d5d1936062430c86370c16257c5c640038006356c1c7802880072e3404e80311aae0e6c0038c4b005e0cb4005862d009a191c30286070c1e1a3c30986bb06a6003c0018c9b081e35740288cfb009e333c0c2815d1daa0f340334051800e312c0af847300d1013e1968d57006202740058007189600bc026860f0d760e6c302868f06a6003c0018c9b032a103c6ae8409007a0154030800102561d740278093189209346268d54809f355c1cd800b000e312c017809d009a181401e80551ac2357c0278d5504c23132027c00b000e312c017809d009a183c35d860900e63bdc6a784b91376195c34584571129000e005862d0c6e0e6c030800718960004001898f13ce121467d8ccf1aaa3574636837b19f209941c18d611d72353a018c3ad045500362058d5d00620cb47028f850002013c70686b1135610b425088e1001a356c61783d116d2106c1a5400d800e312c0058001073a104c64d800d077611cc1d9803919f603f4603404f87060e3c1c98d5b180e02741ce8039009e326a01cc055000e312c0058001017606243108619049a18cc3b4861309da33ea018cb8d0816001c625802b0016333c0188383071e0e4c6ad804f180e027464d815d0102019a018cf8b1c1900a6000827e800f00a40038d5f080603d40428e92800f001c5c684710016355c0188d5b04560e6c051840300720e0c1aa83c109821adc3048d5f132a349425e85e709f900e60518029000e11c4005800100ea0d14603832d12be35643078385186500c66ab80070052122c67d84030062049c2148c9b0072328a018c0291416301c201800708fa35742458cfb001619f456280f1071e333c0658d5902b610cc4284029800e12240148c0702d633ec0b48ccf02f2015c0ab800708e2002c6ad80a7035a193432886090d7600c46ab803d07363b745c6822b00a2265404a83c704ea34941488d4e806300c45c6409587060e4c05a83c080630cac0148c0702d633ec0b48ccf02f2001c238800b02ae356c05381ad0c9e01746af840308fe2c3c1a28ca7010a341c01881248053001c0148ccf018e108471b4069812e002c4af80950c1635743278ce0805300a40318b2e80532e340148157000e002c0b28ccf0172326c2458d5b00d2013c04d83831f2102e624580bf0302002c05c863101fd02e66ad8b8d0052025c3088fad00ce35641c1832d1f2102c60c0800b0c6219043508e5b1e1a093418182a905c60c646aa409b92be025c7894095814e002c014895f0c0e182c309864f00ce3eb44c88383039d020679b898e800f02540408d5708062e34003834b013604bc211812719f6326c0018d5b079e178400280f48137100c04a80f280cb10546ad4007812a02046ab8403171a001c6ad8c0d1d4e326c01c8dfb19f500e65c6800b072a301c1c78d590072357c1d08325012e095c1c1806506b2130404c8ca102f618141a886310d1a1c4c080836f0182030c2cc84970a5e1bd204cc4ff09fa15b40f64065971a025c01483830d22184c033815702b61c9c66740078102355c005835f000e33ec09080031aba326c23981271121001e00580811aae18b431b80a306be0e6c04a8403025e001c078869902d6183c4af8c06800f0e0c0408d570806002c3da83531ab2001c7be804d180e181c0328613199e019c4c781571bf2326a04ac0c51936031c667800b131e18cc30984031c220e0c29680811aae02546fd8cfb171a027c0018d5b072a395460340958b3a27bc25c8d5e8103100c7498081012a03d2042c4b901090206201832b068a3a4c0408be106ba13c46af40818102100c7498095810a12646f74085882227ba040c4031d260cac0928d0301e6100c749832b068a02940408ccf0016102c093812f0e3a2e3464d8cfb177e00c40ea8bdc8063182c30b809f006e015c1c1800b0002349400e803112c630fc6038d4f1ac20e547be828911d60934311408188063a4c195800b0002017c063806519f6102c6ae8b8d02fe03cc07a815702d2301c0148423080e104462e8d05046e0f5c33d84731ab50196063816501e900e6507895e805b15a46af400b807233ec08a800b1ab6122c0e1803919f6002c6ad848b162e055c0168c07171a00a404b803700aa002c6ad803919f604546af8c410ada35846a78255010201943088e77153e05dc5e78d5c810308b411e88dd1a49012e2f2842a805b00e467d802d0016356c01c8cfb022a0004025848b0381012e5c6800b1ab600e467d8115031e326c08c8ecb1895002e08a8001001600e467d804b037e00e467d818f1936002c08a8b8d0232312c20d80f6809700e467d81150386002e005803919f600b608a800102d6312c5c681191936063c0e38039091a33ea005c1150016326c5c681191896100c016832b069238141ae849913de38da016c03919f602040c68ccf032235540c98d5d005a02240258c07013a0eb46ab822b010a35641968fcd0a0617e46a54085870a2d52040c02d007233ec08a848d1919002e2098c07007233ec0c78115001600b4089801b009602746ab803d007233ec0c781151d7a312c3ae8ccf02ba044c05c80811aaa197c6a54081831e044c00d863c8017301c016800b0102055c625802f075a00e467d81150826355c1158a071ab2018419680730369020601c8cfb031e04545c54069971a00a41d6832d0656)))) (q (q (q (ReplayFast.packedGroup 6 0xb4204ac249012a0d0c19e86010b19025620f841d012a100c0ba829b053a2d4414c85870b5611ac12481850bc207d414e829901d2078425e808905c215fc0b14185853a02542018175083a03a412481df030a1f440f0418585321e9c14c88db17321c220b5c34f0a962d2a09ec4f70cfd025620d809511ea163204ac29b003e107c0c2829d0b0e070c04a813d02d6061c088819303220b2c07f8d42827b107c0e1818507c60cf4195813d01ea2c540c3cc8d048d025620f81c307c609245678bf3012a0cac09e4185883e05e620e82e081d303a414e829b0b0e05565a88518827b05b45598bf481e30a7414c8c6315660552074c5ab204a156c254849b094e106c0748fb316262b741ae812502f22082074c41d083e03a420d9025094e126c254855b0b5603f40c0813d01e2153c7f98124827b0f8c20d8071037a3e3c628813d1cee32342bb83968303320c29d85ea814302841288e07043903a681280e9083e106c25384a902f704945ff80ee81d303a42ad841d012d05e61f181791f660bc4157814b176105e60cf8e8d16b905de2b58500826300845ae4097821e0a7401085ab012e2ea200dccbf0046006c01089a90a5a04c41f7829d0042323c29f41658c7212ec048416380c2017c17387cd1b6d057e3178f6882bb0294383415b81ee1d3c6354153887e09120a8c08707ad05360f483ca82932f6443b413b844634d2099cbc505d504be0e18917173a199a095c8b1076622d2093c2f91395048e24d851511321d64495412182860f6419b8a091ace145208dcf63063623b208cc2fb1099037606e886a817302e429440dd83d2217a06dc0db01ba037c456411785f623f204fcab7013d02560c680948107020c1be403d86ee00f2086c21b093d03d60c886c68193032407a4101832e232207fc5a7040103f624d875281e305440a940e19ffa04ca06bc4d51359033e250875681971264046885303420a641c440c7853201343a140c5853e2d72061cb371395030624d8ab70a3217cc5a885d715e502fe2fe86af0dde12bc248877a817b348456e40b9814a1fd205ac049172d02c62d18be701472c2c4f9409f809a241204ec2791251026e2458b168133219c42f409785c2089204ac167113d02163dd8cf6810700741c040818dba2e7a03ec3e51ecd01ee3e988a880f33cbc6ca4075973635cc1118d2a80e7365c69d8223176d00762f4801d05a62eea034c8331276268c0f18a0480cf049c2e6400f83d6003a00ec067029217842f4892d00d2052c3498245021a17a42f08067125a052400e8693048a15f40fa40698be2112a033c01d088201840338bd70d25019e033801d088209147078b5080cf007422082a105e100767fe8535157a2d9c7fe84451ea60fc4033812500d215ac120801c80d311141f88ffd16ce04947a985890b0209140f78ef880cf20341234065828e147c287836705ca0bc2028cca50f65013e2d689e4809b126c28c81ef15e60de4092403d93c601fa01cc3db0a8500de05289768067031c0b480ee806307fc000402d83ca28445c4802b875e16d2014c5b50e463dcc29e400f90d221bc0f18862801b32545c3811b19e5002e6218c5904462cea003c5911229000e044819901ae0492000cb8d006e00340018d591abe30fc6b083a50002356c051840b0826357464d800f031218d44888d4a8003357c000800707a200c41e94007801a0e0c03e8001001a0aac60380031ab2357c61f8d61074a001c0268d5c800f2e3404b8007189600ac005818900721864667863302ba27da006c02d001a33ec4c98028805b08ac6ad803d000635646ab87b50d32183c01940299936355c0018d59000e312c0058b8d005600a401687b48053001c6258029193602ec0018d591aae0c941d0800d19f6002c1158d5f188201346ae84850c661a8c805836e809b00342418cfa805b1a5434c86370c1e01e430c4029993600b46ad8383005100b61c180031ab2003467d8385180e2b5458a8157199e00b401ec0a3171900b60c08007189602ec6ab800d19f6000c6ac802d0c6618d4321876f027609342198d5d0326322a016c3ad000e312c05d80031ab2355c1d0803d001a33ec02d800b090a35740c98b8d045600ac02680b10c0900360278c9b001a104c016822b0c1200b46ad80a70067001c625800b06462e32006c02d001a356c23980a702fe002c019404f800e312c05d800d005a356c23980a702fe002c0d8864d0c6a1212016c00d02fe001c625800b005a013c64d81170c6a1934028807b03550146006804f1936001c62580bb000635641d1817f00b6002c310809f1719013e0018d59001a0e8c0bf805b000e312c0058b8d0056027c0288ccf032a357c2098d57064a013c041876f1ce20d6426085b90131013e02f8001009d01465c6809f000e312c01680031ab200340bf800b08661d1405e402d800e312c0ab815f1416301a006cd5d081600341158d5d08fa000401683d6801b00346ae404f849a024a006c40b1aae000c6ac80071896103c3da8c9b1c06045a001c00d0006301a018cb8d0062349400580010aa215b41e4855f1a9e096c6b080a104aa258c30686730cb20a047698c06806312f4704402f96a2144a007c0071896002c2098a2119350036000839300ea0cb40058f911efa1c7c20f841d18ba0e440324003800e312c0058003001a) (ReplayFast.packedGroup 6 0x2114416882312aa049a0aac05700b601547a380fd0d52171c414414f80ae016c02a884b105e20947a38f4d1f79052602b8813106a20e441f8843104d033e0678518826304a42f285df00ae016c02c8131106a20e441f88270a1a1c0c3688f3f083a2a02098c07100ae016c02a87d9083a04c4425882f104a3d1c7a68f3e826304c441480fd105904c602d805908a2362a094c5e50bbe01c409481310bbe040c0a484430eda16dc6ff41498bbe04c400480710fda05243f9859b09420dd4470414983be1f6402d805509261bc209ec06b027e050c1228051085d04c609886e30b723d3a098c5df0bca01c4094c7e90fb204a40a3837e825f1f64094c7f90fee03f43dc4127900a203c400880701fa29a206dc0db10bd03f602d805500b21bcc7a340b7895a16b405b805f002502de051896f01fa028c00982070b2602dc3708966816f113c147807f024e02dc5a6897f130902de2d887230e521cac37586ab0d3e1b9405b8ba2824f12b434585e10b6a1ca405f897681fb028c16d89690b5a004c256805e80270b6c03f80fd0ea229bc50c8a5d0b260ecc00985b3150a1c8c39486ab017e0e1c6768a8881fb1d4454040d385e6271a051c0a301a60672051c3c5014603f411685ad0022107c09384a70eea2dcc16f840305f204a447c895b10d5049e07e80d3020a08b40088127095a0d1a094ce270e561b9417c89cb1eee2722093c2db002e008410240fd81a608b45d1875f0a79034e17c81270b6a1cac37287290bfa170417e822d12c21eb43d4850301a627142f089d318de05842f788ef0f9e09542e281a5035208ec3128b950949034e116895d05b60c443c980288163155460c8474814708b45dd407b80c2022c592405f800603bc012c00307c6107c0128403083605cc038807b0b4e23e40b6841900be0cac1a3407b80f6100c012817300e2107c20d841d000601fc47c8bf502da239c02f834706562d641768b3480f70094201817300e2107c3d8841b083a00cc00180fd1bde0b7c02f85eb17ea2534371880900f6028c289407b866e04a400d4025883a009203cc07f1669009620d8025006617aa012c02502d203ac20f8033000601e414285610bca31742b2856b00f60fb403f407b85ae249c46181f503aa1df418d8bd91b4d01e60128169048d0096001803300f6009420f841b00be01e41a3405f883a106c0198c54804b107403f841f05be106c3ae833d065602c40ba832f0e6e0634190802502922d32012c41f0eba106c20e82df00fe0cf41a080b102ea063439b83310656008c012805f028e11bc5ac80ff156a2ab472986e914d62b0c6ef822717d21f0a058c167011e222a03dc41d083600cc2f5800500f60d1c19683310a31028e2ae82d1169901ee20d841f00f301c445082468067000c2f1807b025e028c098841f01a601e43ae8033114201c407e89dd060e0ae2019c0790262107c2f1807b17fe000c09780a30b460f8c07580331a0a092203cc131083e178c03d8bff000604bc05185a307c60ab405880eb02f6341456780788163107c2f180b081a704c420f85e300f62ffc001812f014604f406982ad015a049407580b191f22fd40b688e70b4202c2069c13d0262107c2f1807b17fe000c09780a30b4603f44a58c0301a623a4122413d8262168c1f18ce3014a3b9a098c707025f01ec4ee85df0bc6168c00183e3025e060438583d90bc237fc504835d17c2107c00b85d5026234c2097c07b025e0bc417785870ba504be03d812f07f604f42c38ac6827b04bc0a1807b083e178c5ff85a307c62ec2097c07b13ba000c553812f027a055443a8743129a053a0aac5a307c637fc03d85870542055209ec00300f6107c4ee812f0262168c178875b05de38346688d3082632c6417882ef05420c54089412f883e07ec1834129865a146203dc5df000601fc2d1800307c62b8c20f807b0a0a2b3c6ff812880f72b8c2f0841f0bc6000c16f812f162e04c412e837f00f6100c47c8c66826301c41cb833d070104be57185e10bc604bc5a483ce825f2b8c2f0841f0bc6000c5a4825d06fe0b7c3e08db481df2b8c074c28f1a2502b6012807989520ae2022c1f503ae0ae200dcbf905e1000e2d5800307c637fc05081f48007107c7f780e900f202842d583e3000604c40f940039fde09240748203014202b407780790036106c20e85ab07c640947ce81f3068e043c1ca8071025e0114001840b1d6613a2022c079204a137c022412f89b61374097404589d2104c02240ef848a028420e817681d3028420e84fd0836028420e807901d203bc19e90250956076c1248acf072a0d74097c2e1118604ba077c0a100f203a42d584e720490116022865c8037028403c85ab1cd60d1c567801a8143107c0bc85ab00f20f8c6478c89021e409425d8fef03c1025662e80ee80f71fc403d8db48037006c0774079883a01e414d829d012a017409281e11dd6106c195841f067a161c07485ab05c20284472813d04c62ad461184c4827b308c272407985360a7404a805d024a0784775841b0656107c19e829901d216b442c82e100d6028403c8a6311ca0cac19e82d11182202420181b70fdd02861e7850105a21a2c0b5813c80f3025414d829d00ba04940f08eeb0b5a0cac5a880e9055208b42a888e304c613f442780011a722ed46d88db7122e02841058dc300f2)) (q (ReplayFast.packedGroup 6 0x4a62f28193021217a462e8693038a15c406588fa819304242f280350bc2102c207841f025e001406482d90532063a064c1350192053a01ac109011a00d458e8299012212ec01a8109163a023414c80910932000c2f08297014a17940c740358212023401a8fa90432301406540358212178403f80351fe2032c2f282d9000201fc094403582120234142877d0b12160c2c3818901120cac20c803505de04b43ae842302520002044c77d0b0e160c044883c8313042446f80cb01132824044832081c32d9c0704083831223f203bc01d01062af433685a300ed04a60948926831f2b8c2da818d8e42377c6b48ae117d21c5a0a7c72705e104a655a81ff144d0436452849905322c7404840d3831a2a240868a6f031e035454585b50e5217f40948a8118de271c1798a3d01a62c4c5464129938e0634544818f01aa2a2c2da87290bfa0aa43ed82f30bc62a340698bdb0aaa0c74071825301520e740c5817a81a7034c542818d1512146c28f8196821b14f4094810d150504a606a8a8b0b6a1c8c375853d0e8201c425b81df049103562de85df0bce034c542818f151a1e440948211053206344e38a89123629742d487df1502053c54181e90a422a1c25082f10a32162c06a866d0249053e0c7829901a62a143ef8499012104a62f3818f01a62a1414c853d0fbe2a045e38129150613cc065412994ba21fc0c68a890772271c0a7891a81a714f40c68a890252147454380d3032a2a0a094c7910a7a063c14c81991516167c0948a8d031a034c54187df033a3f2439d873d0dda17f40c381a1150d061e24d8186834306645458129151a16540c684c11512140c24b8547099233641a683ad14ba24342df830a833b303c0c7417781520e740bb419982522a340c7831d06022b743c8417b82f60c22069c0d3151a04a64e3818f16261e22069c18d151212b426085c10332034c094891a8333063454485950a4a3f2431d891a81a70634544852501a606642aa40d3831a2a2429280d30aae066638686eb138e2d9448d40d3873a062c0c782a90fb6094c05481770d12034c184418f817e2a2c2f3818d151202fc5458a1901722a142cc8a5d15020ee43c8818f089e221c0cc418f8e8229740c68a8915020ee405f8a8b01722a147dc8a7f031e06662ef8a8c831f11444d2410d814a1d0205fc0bf031e2a0a05fca5d031a02fc54440b9831a2a240868a8314ba02e454580bf9432164c16d8a6f0b621ca405f807e821b02e40c78a8a817302e454185e71502177c546810d150e28642cb8a5d031a2a241dc819d03320d2a0cec0b91506179c54085df151a04345438a190b2e29740c68a89077229fc22885af1c35066636c89f50eaa336a086ca190b2e29740c68a89077212543bb851f127220ec2278a7f06ce3cb205cc5df14ba063454485e715020ee42798a190fbe2a342cb80b9150e254c17f8939089e1d5453f80cb1f7235c205cc18d09e6166c3ef9017021a40fc77189c705f225ac05280b911aa0bdc51e418f80fe271c1798a3d031e14f20cbc7b3150d06362f085e9151a2a040c6844f08a229fc4e382f3147a3ee4398418d8bca2a2c546818d01c61cd428d88d3060208343c841958f22063e2f98740831b17840c6881d150d06363c8853d151a271c0c78a83092a17940c6874d1515063e3ef84f1019506360f4891a831335dc4d841878a3202e44d388c682bb05744ae403d977600f44ae41858a36405a0c0c5ad005905ee344817680a7014c285416180a605820bcc0530c4505de029862482db014c71e409d958202744bd416b800610aa0b4c7590a8e30bc28c416384da158c2a6415386da054a040c0811a3905562e08148829f01241b280f90d3505262ef8a9a828b15ec4b640b583fe0aa466680b482630ccc19d84ee825b0654066812c825f169c81f412995062a344388a84824f050c2a741239f02241a02dc847106101660529011128e2b3a02bc0b90245014e02b812f0ff2014c02d805902621c8c39086fd1bbe05143ff850d0fee04a456e8301063a1dac093414580ae2c4c09440578f5a1764029807f00ae1fb40a282fb0ef105162f985ec80af014c3de859300fe015c02d828f0b621c8c3658129067e1f8c79f80250fb904be2f48149025e1fb40a287ac825f077c097877900a600543d680a50f0e078c3d0414982921fdc0a787ed00a604bc1588778829f3edc7c08f4882931fa4097877900a605243f680b70f5a0bcc3e482990bc20cfc17587ff0fc60c043d741498f5a04bc3bc82f30f9217cc2ec414583d21e1a098c5b500a7014c3bc812f85f61eb2093c5af0fe5014e3fd85e700a5015606f8a8080a7014c2ec87ac80a7014c02a80590b7a3042029c5df00a503f617882a105de0c5404240538bca01c407e87f9024e014c3f4805b00aa04c43548148824f015c02d883f105e206c7a5841d0d521e5c4124053824e03f43fc806b00e21fa4029805700b204bc178875b054220dc1f68cd305de17d467c8ccb08e63352097c05b02aa2044325881481fb1fa43fc807101fa04a63e482f30f5903f619f87d90fee03f43ff41278bbe179409481270fd20514067814700e204ba093c5e50bbe01c402d8055024e1fa409886a90ff205267a387d882631f8c364805700b63d643dc4127825217942ef80710286033c098844f083a05243ec814f02aa) (ReplayFast.packedGroup 6 0x1f84184868902ed004e0098a99005616d439186eb13a240844fc4013805a2a641c6802f004a004a017ca9715322a6c2c7802b00fe16d439282f3152a28fc14c8082805b272454b802d1536297c03d8a9906520be42f18996805b00ac54b8a99133201ec4c1402b80562a441c689ff0be614ca015c4ad005a00ac05c84ad0a02012c01581df071a2b3c54c85b5016202b43e887290bfa02fc5768555129a146c19b802e817f012c54c85b50e46109417084891b7a0ed44f080f9125d02e654c85b50e4602e40f489c88173240c0f38934816324940f489fc805700ac54c40a9876a012a03dc145152d019615480e880bb02a40d4847a809701742f3805d083a29840258d0900ca297c678807b019229a4506804b14c6019407f80d680f701742f28cf108a2283405885af0162403c05c8b4d14d22b7406082470602172a025c07b14ca017421180b900ba243c02580bf0cde0174487859f09e6179448b828b1fda1e940208c20817f017448780b90932012c5ef80f310f6177c27985e500ca07bc3e8809102ca16247718089198203c4161852302de311a025c05d121e02e427985e50b3e012c69f82b701121f4431c404b8932012c10881f10fa20242032c05d0bbe017403280b9016224b415e87990af22d32032ccef14c6245c4e18a6d11a22d3419f80650246299a05cccf1016202fc05c89c3004a2f2205fc9c3142a298405f8a6d01622d340658a63052a165c08a810b0dfe019452f83db0bee1ba45a784b480cb01742f2833f14d2019453341158b2e042c37386f7169e406a085c491092a299c19f87b30a32297c28d8367164103fe22a8a6681972d341fa89c3017e29b45e4805d0bca29a405285f312a2035a058ca6500f733c4064807b0162032c53340b180ba179c05840fd87b61bda06bca6714be29845f58a5a816303241e78a690162017405f807b098203240fe85471b7e16ec6ec40cb94d2032c50680a508aa298a03dc07b019702fc536407b819229a42928a0d00f61dac39c8b4d19e21bac2f98a631f1a1954388407b86022d3417588bb05420a7c5a8405780f6015a064c5e500b902fe2ef805c8163296c1db8a6080bb29ac2da87211bbe1c8c3758a0d017e170467880b1169a04142f98a6300ba2b740608301049215cc804405d99e202c45068b4d0be629ac02e8c14818301ac05e40bf99e202c45a68a0d0be63422058ca6b016216d439186eb2042299a058ca6719e22d3453580b1017e298c00f807f0fa2032c06080c88197029400a81ef008a021424e8016819329ac05880bf14c6007c5348adb014a2b344058157004a16d4215811507ed030653580b1017e298c00f8a69014a00540f781df122e055c71389830a3e0744391872904e209f418e80e30cea1b2c37e85fd1fe20c042278be504de3ee41ce80250f3e030442e880315922b5c56987331bd620c4149822f054d030636f89ca817f33d467440b19386298c5358bc900fe33c453585b50e42377c53385e914d202942f18917002a07bc3e88a6d169a163c7c481d105320c04532873304dd021602285a5111e07bc1f3885a81071cec4a4403f82120234060803e80f33dd429d405d94c617a405b404580260114045807e808b004c2d680450026022c009870700ba004c2f08ab70b460a7c0c38bba80bb004c0608bba808b022c077401380f21784009804500fe16b42d1802d156e020c090807f0b5a00b402e85ad005a01fc23b8ab709363b640ee86871079020e03c807f0bc2004c02285ad005a2adc00a8de10cde020c0a38e0f0249020e03c85e1002601142d6802d05b201fc2d1805d08ee000406b8207148607fc11a405d956e126c69f8ef305e2269c090902a808b01fc2f9833f007609243e88eeb008a048400d403b80ba01ac07e8143027e0212009c5e300f2004c6b6803b00f2257403f80a5002a07bc3b685d1202d00ee064807900fe257405280ad0162085406b85ad05b200042f185e102ae02fc01d801503be032c06180830b2616cc39586e50e5217f43918675052a0a9c5a0863f01be0582065c9b105e6284a064c5e300f2004c6b640b180f201fc2a2901700f201fc2a28181197a405c23681f5159d01e62f08b1300f2057406540798c7e1e442f180c300f21d446b685b50e5217f45a0818518dd01e62f080d300f20c14052801503de03243e880b10442340c08582dd08d203fa058c079060a0294064811502ae2c4c2f180c30c7e02c44e489d112aa270a058c5b505e61cac37287290bfa030c5a0863f0f8a058203cc5e30bc2032c59583110b6a1cac37287290bfa1c8c345807901622a2435f86eb1d16408458340b18b463dcc0588a8080f3178c2f080cb0d162cac18885b50e561b9439485fd0e46168c03c8aab01630ee405840c98bc603244b040cb8f221d446b640c98b5a178c0b540959fbe3fda045cb130e0d0226771812e80f32c0c4ab8a8080971264275403f803e01e201ac707003f042404685e90bc2007c04480350b06161c1b4804a806b00d401f80890bd2042404685e1003e032c45e808b153e11bc34983eb1816112c2f2814b05c20254610885f081e023a045c109011a178401a801f019600fc25840898bc200d409480c90212023400f80890b0e126445e4089811a12fc0658217175a0db200fc01f01162c740444129820a17940948c5d0c39))) (q (q (ReplayFast.packedGroup 6 0x118c00f8925014e1e544e8893107f20582053c58f0172389c3908ddf0032118c017801f124a09ac02987290bfa08b43db8bef17ca3e244c1878b08ae0efc129816c809b00bc02980150172389c39485fd0032118c17d80c10f0623fc009804d003e27443db892480a702e471387211bbe1ca42fe8019045a17042318471014e0bec3c080c10026007436c892500a62742060ce270e561b9439186cb0d7e0562053c02f0032029405c8e270e561b943908ddf0e461b2c35f846305c61dc4060801308a2205c6b7866117c613347bb8e2b074a191c0c18261014e05e2060c02f003202943b880b91c4e1c846ef87290bfa08b42e0846308e2007436c892500a622da00cc463017211c400c80c100260b4c4df40c18efe02e4228801911e200bc23182e308e2389c5f1873501c61c8c395839f0602146c13086cb0dca3ddc053817d01820d9c21a843907c204e432381790f261e32060c3431ec6004445940198032389c39186bf01823a2c00940c1805e00544788463019222aa00cc02f002a23c42318019115a032400980c1009503260a38ed8803323c402580c1002600640178015004616ac44640c1817200bc23885ad1d062f8c4928c5d025502fe02282d48173045c05c88ae809f126c55b804f0d0e080c42940b98052248448f85e9124a08d411685e308c617cc2da87211bbe1ca42fe87851252014c491402f924200a6256807d005e000c01440b79f3a0a0a05ac445002500a6014895d095a01f42da87230dd6196c5b940b18bd225da041c0770105028e0a180ce813f0284544409d962617aa040c29903de083c5fb406f95ba091c0378d2080f317941e7405d8bde31bc47783ab04aa0172021c489097a0b42013c02301a601f4021807f097a01f40e48026807300e4009402380fa008c021807900fe126c5dd870703de14645798b508047107c012807d00fe01e402180230b5a02041e782df0936012c1a084bd03e200840ea82b9089a38141684081804a01f403f807900860d040f8807d008612f42d682df09362adc01181d30516405c15c8c211b2a146c2f1854111960c7404e4079868601f2021c07f00f2004c03e8015111e010c05281c90a7901e603e849b18a60052021c88500f9008e03f807d004601142d68081013e042440e82d900f2010a04fc81d00fa020401190170a3601143b385e9113616cc00987230e421afc6ef80451d162a042668942810301f4163802380fa008c25e888e8047008c40e807e804701f42d6807f06862c3416c802280fb01ec05b828f00fa178c040811f149216b4025807b051e01f405b8081084a178c08f831b05be38246d38bb510f201243a4408180f60b6c1a5407d802601f402280d31d161b143958e2707d228a203ec07b083602da03dc07b143e01940128a1080f716b4022807f150603bc6b6833f00f606cc009407b9c4e28ca02ec5ef0f9e01740bf816c8087126c0258def05a237b428c402780260204011c89b0936012c6f7807d0046009c779901700f623b4021407b913601f480b8023004e37bc025816305a1010e0b482d0804f010c2ba802680873d3c1f98dfe8047226c6f7804b0146226c0118f91113601f404f8445088e0084070807b008617ac47688a30235010e44d802100fa027c222849b01c23d3c22388e110ca033402182ca813f3d3c3378def1136027c02580a38bc2178c1e782d0813f226c0108b051de6027c65d8def0159027e047849b11da010c39f831a8103126c0098c5301022adc24d808d19863d3c04f80230146102c22284471c0a2382051c81d014602b6168804a814712241e7409f809604945a88027065614e465d82d0811f2adc29a809e81033d3c44d866f00fa3bf45a885a71bfd01ee2f3889b0bca1074016c04b079e3b8c1684013811e2a4c03d802d143602e40098a95014611dc018891c8027023c54980ad151e004c2f28a97005a286c02580811239028e0478a930192220403d802d1436012c05a891c811f004c03d838d005a032444080ad0096179454b8a8f0772107424c859b0bca16f446688f918ce2c5c047407b80f6004c02580a3152e0ee4060407b802602c454880bf1526004c0aa8a9b051a2a542508551123a27240f480cb135e09c403d82b91dd60912065c91d0aa20e340f489af04e2404403d40bf8026134c0a440b98b7a004a016c01301820324440891d1392004c0168a91029a02fa016c02d15360324440891d01722a4c4e480130bca2a5c025838d05f225b40528a7104861a745dc40c98846004a05cc0130846004c06480d501722a44025891d093213cc4e4859f1102012406f88cd168d032600980b91522179454b804b123a13cc1a185e7084e0f3c576888100922f3205cc0130162004c05c80c18bce2a3a05cc013017202fe20e80d48173012c4e485510fca0e3439782f304e201ec51f80c1048d02c62f28a96815b179c00940a38bca004a042c0c1049100b62e08149002700b454d85e10025020e038880d202100b61c6802d1532170400985e9000a25b40518a90805b00b4012838c805b00b454c8a91005f1d44069402d8b82004c002838c805717cc00f401380562a54009802f152d004e0098a99071a00b405280150fa200ac03f8a9b09760212017ca99005601fc2da87211bbe1ca42fe82a90b1e260c5f78f8917ca272417982530316) (ReplayFast.packedGroup 6 0x178c2f98029014a0224004849900620a64048403185b200cc01b836b006a0edc1e78db4801307bc032821716260b640048031004d00e62f185f3005200ac052844f010a03b40508038810b00ac22785e30be600a40528085006602861b5803500ae3c8c36780370d5e1c0204fc3db00ad02162f183410baa0c9c00b407d8be6029403f80610baa0bb42c485ff0105018603f807d0026018419c801a80fb01fc04240778bca007438a83270bc2041403e80710412027c03b8abd0542040c64e8cfd1a0d027e2f0810500e208240528893027e05cc68387cb16e901f62f2807c813b2b4423c8be480b7016c05a40979b7610cc66e4095811a36f2047c3db11b1012e1b2804a811b0d7c0254047808e012a024c0490095022e1dc804a811310b41bf4013888e004a042c4490025020e225801281031194009407f828e004a031c3f10025016e1f5801280a32294040404da01e014201fc29d01a1007e1d68c56803b01f42f0803f00860cfc01f801f048a0a147f7801d00b2021463f877d086238340cd403f803e09141248063050a0a1c7f7801d0052178401f8013009a0c3c781813700ae00cc1b5805a809b1df4218819b06562fe201fcd210efa10c4174819f1611007e2f0801d0bd20c0400f82c70046207403280030926077c2ca84b500861ba419f8ddf009a172200fc01f008600fc0a38f20807f00740ef8029003e000c009803f026e015c01983db0df500fe01f82f080b30a845fd403f803e0a7c0fa401d803a17a401f80430056341c8088ff3020215bc02c403f832200fc03f85e1086101fe0c8803f050a0a1c02f8b1d012500fe02f804301060c341048245007e01fa041c5e90322020c0e380ab048d020e7f887ca80b3016403b8ba680ff059c790407d804a010a001c003155901ee001888a80cb000c55a405f80062cd202ec0030809015e0018a8a80a7000c3fe404f80060972026c00314f901160018b888087000c57140398006206201bc003154900d60018abe8067000c53d402f80062752014c0031575009e0018a268047000c561401980062bda00ac003160100260018926800b2bfc001c019000a008c00180150011001601480051ad9008e002895c802b0014019895c800b008c00c8015000616b4002807d05322c74013833f010a2b745d683df1dd60d7438c85e900b20abc15c805f0b0a2e82013c181000b006400a80030b5a17cc002802f1132405c1368a088033005400185ad177600e455b802710b20064063803480331c6c00c402780722eec00a85ad004e042427f4027800600e47a78bbb011a2adc0b280268033006401489cc8033000c5dd8ab7003200dc084808d1e9e1c1c0b280c6806f00dc0018bbb002a015c38340378116006601480190e0e000c5dd80150b5a00d601f8057177600ce0198044803301944da4015802a00a403d8019053200a400a8d6c8033000c2508b6d02820d2400ac0030942009c2d48035002a2db47b3858a802b00d4013800300322adc2c6835b0842005402585ad05c2010a01ac5ad0006009c00c8035156e351c2508037009a1a1c31c803d0505013625e8034807b108431782e1056900d62d48ab7094201347a7401980062adc0138d470b52006425080351e9e078401e804d82ca18e410884ea807b16a40168f25056e022201ac035097a005201ac003004e00d44528ab7117100de26b821101f500d625e802700060064027895c805f378434340278b5a0b640134019903a000e00c85ad005e317400c8003005e00d44b0401980322d0c001c037007a000c0178019014a2b8201ec07f005e005401b81ef000600f400c8ae0807b000c00c802f014216b404a8a49053204346a8809701ce049a01bc00300322e8a001c03700062eea01bc0030e0e01fc01780031c4e006414c810d0319000e2c7802f0bd2000c01b801503be00f403f804b009a274c04f83f908422222026c07f009a389c39485fd03a2316c53a89c5021a14da026c07f1c4e1ca42fe89d105e629dc1218ab1021a291a01ec0370162389c39485fd0006012c026897518b625a201bc003006e00f4026c4b3183d00f601b802f014a00f40018e270e42377c0268bef13f50136026807f0552004c22d845909ea260c3ce893f04fa09d4179817a809b389c3908ddf0b1e3e2427a4037805e17a401b402f807200640148aaf0b1e00bc03f85b50e42377c39485fd055200a40018aa90fd62aac4c18be51f122fbc13a818b02ee1a2418480291ad500be2f4807f0032014c017804d00ba16d414c87211bbe023c04180131056051c1808f651611023e0148aae81071c94014845117862b7c0128afd06d62baa02ec07f0532020a029c02905e901360148a9c8033006403f8b130bc6030a00cc0450066006201cc0291a2500be0148d6c803311c44b04003846a0064231802f0be6000c6978023808a2c4c0114019805e118c05c84710b5a007c00c809d00450066231802f003e2494116800301720114485879b05f602fc2da80a50e521cac49985fd0dca01741fb400381720064231802f009a023c00f89250072012c1dc8bd1126e000c011404d805e00642c784630172004c228804d003e2494340804a809b004c2288705202d00e6017801908c602e4713804d0936023c01c404d809a00bc029801503be02e4713872b0dca1ca42fe80190b1e)) (q (ReplayFast.packedGroup 6 0xac010803d059e2d2c5ff835b17a9003e0078001004200cc0058015007a0acc1eb809b094202bc01f8e3702e9003e015800b0002003c010803d05963464166400f8002138c056400d80420c7c7588213195a2e42005c033000200540108013079e0544439809b063e00ac5ff800b042200442c2800d080e2d82006c01300020054010800b195e0844162803317fe0544439831f079e026c05e806f015e07c40b88c7d008601fc006800e802300840208b5f0942005c15d80108017000400a801300560544439831f0042002c5c9804108261284152401380660084000802b015a004c15f841317222e4c14e8cad020e228c001872c802700ac20380ac8017008420482b4800f03dc0e18684800b0054018801a8003013c00a8005002637bc017808d000602b401b8d350096087c000828a800b004c0198003004200540a88873195e153400382a3000a013418f807304b60a6410b8bdd08a62dc400c800b008a2122003c003004200f4209840903b2096c01b80068033011c0248021055201cc12d886d001602ec03a804b0752119c00c8b790a0d004e6f78055011a00bc02c8057023a01440108013072a0e3c029840f0222043c033805d00b63194634896507b90176033817480af01440158d1680ab00ac6d840518066008407a8e76809b008401e804d000a325c18f404d804232a47eb82b480430054028803300120134439811300423af40a8875d0826000c10a802b000e2fd4014404d80a2104c026402d80060054016401b800600cc00d40518066002402a891f00120154028888280ab002402a805700b300cc42f405780660054444808b005e32bc0a8802b176a30846ca8223098e34e202ac01500aa01444924055802a0024045802f162e014e01586f880a30124027c02b1769013601580ac801f07e400780991a5900e601c83cf082a00ba018c08b0ec900a607b81c301b62e7461c401d838600746238030803b03dc0e18029173a1d1c06983ff0d861bbc623801d10d5012e09d8d8e808b00540288010800b1f9c0024043921e0012020cbc1000900f62cf8004807713cc0024039884e001201bc4bd133d00d62de80048067108c00240018002083c0a9402f805e0012018c66310d500be2dc8dbc805716e4002401f800a012400f85bf167500a600285e711ed006e42b801a803f01245a3400d83f2003400f87aa804f012c7b9869a804b01544e540238bbe001200fc06908a2231200ec4c30cf1006e0e181a7119d00665d58d3304463632003cdb1184232bc00340158bca0012009c079000900262f38005800a010a003c0951769000e20e8043083a009402e841d0005001602f8003808a000c58980048007001c28180050bc20054189800300e2173c009807f05d2404473588d70011004e001807102e6341c00285e3002a0c54189801301da2b3c07580931c1e01b2009c00300e205cc6838005002a175418a8313000e140c02980930f9602cc59c8013001330dc1cb4003800a00542ea80050bc60014003802f0bc200240128061000600cc1b58035006e034c1ed87010d5a1b9c36083fd1f6d005600482eb018a0c9c73f800505d6161c2c1858905de002400380150bc23b9c4ed40158a06178413385dd05b224f403284f904f630042624007800a1784004822d02ae00a44ee8b130076054c27c82d91811001600385e9020a006409f814300360ba40028029003a0054186833708a616a405b8041007900560828e3f19ed001600c8007003601fc09f81370012000c00284312022007c20d84950029007e00385e900690016281801900360ba4003807f027e17a4082830d083616ac0138023000a0f6c00f402780e239ac61b87a28047001c20d80090006125400c807f026e005600a851f00660dac59380568037001c20d801b05d5007e0048003092a006403f813f026e001c08285e900ae013c0728b2700660d9c1188ba68037006403f809f000e006403f81370bd2006c366801f0052028c1b38f3f01a5007e38786cd1bca00cc8088271006a013c21d801f0ab1006e004802f0532000c0118029092a006a011c6e70cee001c004802f0526006409f85e9000600740ef82a701b2015c06f8f8d00f601940dd8bf100990076082813d0491006e01186f7004d00660038019084a002400d894d1c6e001c246816e803701c46838acf091e05cc70780eb19390066003801900e2341c0b981bb00b203ca00cc0090695004e00980630035001e003807f0031001e0038019803200741774019806a15442f540078bd604dc03b8033003a008c0048003006e001c014849500321b34175802f004a0a6402b80fd004d001e228801d103a22ec1068add00ca0d9c28d8007163e3d6200cc36b1eb220c40128a80802b00640478014801300c4004802b0be600a40528038809f00d428f8022807300cc01a802301520272018c009005604142f9802900fe018422785eb0102121c0b8806b01260bc4177801b0b12160c2ed826901060d9c098806516fe008a004cb1305b200240188085049500c603e8039001200c42f980a5011200ac3e885e300d60f54049813f009e025c6da4085805601f42f980a50112178c0148fd500660dac01a8ceb006d00c60438313048a04cc13385830bb9002603e85e3014a00ac2f9802900122eb40448030801307bc015807d0fa2) (ReplayFast.packedGroup 3 0x6a008c00480330002003400580150006006c07b8029000e007c02480250116009c0694001800a0004010803d0076003c209903e801f000424c800500420b141618016801b21ac0058118800b002c0008021000a00441658b93001e0032008c00100420844015800b03860084000803d0022004c00c8d170e8e100406e8ee71a7100660e186f8802700541a186f900710046010815b003a010c0b2802c800b002c00a8873000a00ba007c03b00060072005c00b00420004007801100260b0c00b84a30932000c1a4401782be0082009c021007a313c20984ee80230004019800b001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28250 : (runProg 6 (evenMask 217) (s28250,get4 s28250 0) p28250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h52 h64 h66 h68 h84 h85 h90 h96 h98 h100 h103 h107 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s28250 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4471 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z928,(R Z5397 u90 90),Z928,Z928⟩,⟨(R u108 (R u98 Z2164 98) 108),(R Z6949 u28 28),(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,Z3339⟩,⟨⟨(R u71 Z318 71),(R (R Z4830 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1205,(R (R Z5610 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u108 Z2487 108),(R Z7170 u52 52),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3579⟩,⟨⟨(R Z518 u43 43),(R (R Z5078 u84 84) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1553,Z5788,Z1553,Z1553⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7421 u52 52),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3806⟩,⟨⟨(R u7 Z716 7),(R Z5251 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1923 u103 103),(R Z6790 u68 68),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u121 Z2956 121),(R (R Z7651 u28 28) u85 85),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4125 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4578,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,(R (R Z5438 u32 32) u96 96),Z976,Z976⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z7020 u52 52),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3385⟩,⟨⟨(R u7 Z340 7),Z4865,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R (R Z5634 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2544 121),(R Z7225 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3661⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z5121 u32 32) u84 84) u96 96),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1604 u96 96),(R Z6720 u68 68),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2828,Z7474,Z2828,Z2828⟩,Z3858⟩,⟨⟨Z754,Z5296,Z754,Z754⟩,⟨(R u7 Z1990 7),(R (R Z6829 u28 28) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3055 121),(R Z7735 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4203 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4674,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R (R Z5514 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2336,Z7084,Z2336,Z2336⟩,Z3441⟩,⟨⟨(R u1 Z401 1),(R Z4946 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1379,(R (R Z5651 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2613,(R Z7276 u52 52),Z2613,Z2613⟩,Z3710⟩,⟨⟨Z629,(R Z5198 u90 90),Z629,Z629⟩,⟨(R u98 Z1746 98),(R Z6742 u68 68),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2862,Z7547,Z2862,Z2862⟩,Z3895⟩,⟨⟨Z806,(R Z5336 u90 90),Z806,Z806⟩,⟨Z2052,(R (R Z6867 u52 52) u68 68),Z2052,Z2052⟩,⟨Z3211,(R (R Z7766 u28 28) u52 52),Z3211,Z3211⟩,Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4758 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2426 u43 43),(R Z7126 u52 52),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3506⟩,⟨⟨Z459,(R (R Z4988 u32 32) u96 96),Z459,Z459⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5701 u100 100),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2656,(R (R Z7360 u28 28) u52 52),Z2656,Z2656⟩,Z3759⟩,⟨⟨(R u30 Z664 30),Z5229,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),(R Z6763 u68 68),(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,⟨Z2911,(R Z7596 u28 28),Z2911,Z2911⟩,Z4012⟩,⟨⟨Z866,(R Z5365 u90 90),Z866,Z866⟩,⟨(R u57 Z2102 57),Z6896,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u128 (R u126 Z3292 126) 128),(R (R Z4437 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4506 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R Z5410 u90 90),Z940,Z940⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6964,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3353⟩,⟨⟨(R u71 Z324 71),(R (R Z4835 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5614 u32 32) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u128 (R u108 Z2497 108) 128),Z7181,(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,Z3611⟩,⟨⟨(R u107 Z526 107),(R (R Z5085 u84 84) u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1574 u32 32),Z5833,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7437,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3825⟩,⟨⟨(R u7 Z723 7),Z5261,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6806 u68 68) u85 85),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R (R Z7671 u52 52) u85 85),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4635,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R (R Z5442 u32 32) u96 96),Z1046,Z1046⟩,⟨(R u108 Z2287 108),Z7048,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3412⟩,⟨⟨(R u7 Z344 7),Z4899,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R (R Z5639 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u121 Z2551 121),Z7243,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3671⟩,⟨⟨Z578,(R (R (R Z5126 u32 32) u84 84) u96 96),Z578,Z578⟩,⟨(R u1 Z1675 1),(R Z6726 u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2833,Z7496,Z2833,Z2833⟩,Z3862⟩,⟨⟨Z776,Z5306,Z776,Z776⟩,⟨(R u7 Z1996 7),(R Z6838 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),(R Z7740 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4261 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z161,Z4726,Z161,Z161⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R Z5518 u32 32) u96 96),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7096,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3469⟩,⟨⟨(R u65 Z421 65),(R Z4951 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,(R Z5656 u100 100),Z1386,Z1386⟩,⟨(R Z2634 u52 52),(R Z7292 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3733⟩,⟨⟨Z641,(R Z5204 u90 90),Z641,Z641⟩,⟨(R (R u98 (R Z1762 u66 66) 98) u100 100),(R Z6747 u68 68),(R (R u98 (R Z1762 u66 66) 98) u100 100),(R (R u98 (R Z1762 u66 66) 98) u100 100)⟩,⟨(R Z2874 u103 103),(R Z7559 u52 52),(R Z2874 u103 103),(R Z2874 u103 103)⟩,Z3947⟩,⟨⟨(R Z810 u96 96),(R (R (R Z5344 u32 32) u90 90) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z2070,(R (R Z6872 u52 52) u68 68),Z2070,Z2070⟩,⟨(R (R Z3234 u61 61) u64 64),Z7820,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4371 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,Z4778,Z270,Z270⟩,⟨(R u71 Z1172 71),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2439 107),(R Z7134 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3521⟩,⟨⟨Z470,Z5015,Z470,Z470⟩,⟨Z1485,(R Z5706 u100 100),Z1485,Z1485⟩,⟨Z2662,Z7378,Z2662,Z2662⟩,Z3775⟩,⟨⟨Z683,(R (R Z5236 u32 32) u96 96),Z683,Z683⟩,⟨Z1877,(R Z6776 u68 68),Z1877,Z1877⟩,⟨(R u128 Z2921 128),(R Z7616 u52 52),(R u128 Z2921 128),(R u128 Z2921 128)⟩,Z4030⟩,⟨⟨Z879,(R Z5375 u90 90),Z879,Z879⟩,⟨(R u121 Z2119 121),Z6912,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u128 (R u126 Z3304 126) 128),(R (R Z4443 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4523,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R Z5417 u90 90),Z958,Z958⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R Z6972 u28 28) u85 85),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3372⟩,⟨⟨(R u71 Z330 71),(R Z4842 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5626 u32 32) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2507,Z7197,Z2507,Z2507⟩,Z3644⟩,⟨⟨(R u107 Z538 107),(R Z5104 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1592,Z5850,Z1592,Z1592⟩,⟨Z2757,(R Z7446 u28 28),Z2757,Z2757⟩,Z3829⟩,⟨⟨(R u71 Z739 71),Z5270,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1954,(R Z6812 u68 68),Z1954,Z1954⟩,⟨(R u57 Z3020 57),(R Z7692 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4650,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z1078 30),Z5493,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2308,Z7061,Z2308,Z2308⟩,Z3422⟩,⟨⟨(R u71 Z368 71),(R Z4910 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1363 u28 28),(R (R Z5643 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7254 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3677⟩,⟨⟨(R u108 Z588 108),(R Z5144 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6732 u68 68),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2843,Z7517,Z2843,Z2843⟩,Z3868⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5314 u32 32) u90 90) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2036,(R (R Z6843 u28 28) u68 68),Z2036,Z2036⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7752 u28 28) u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨Z166,Z4743,Z166,Z166⟩,⟨(R u7 Z1135 7),Z5534,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2404,(R Z7105 u52 52),Z2404,Z2404⟩,Z3475⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R Z5669 u100 100),Z1391,Z1391⟩,⟨Z2642,Z7325,Z2642,Z2642⟩,Z3739⟩,⟨⟨Z649,(R Z5210 u100 100),Z649,Z649⟩,⟨Z1771,(R Z6751 u68 68),Z1771,Z1771⟩,⟨Z2878,Z7581,Z2878,Z2878⟩,(R Z3978 u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z6882 u68 68),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u128 Z3245 128),(R Z7830 u52 52),(R u128 Z3245 128),(R u128 Z3245 128)⟩,Z4408⟩⟩,⟨⟨⟨Z293,(R Z4794 u90 90),Z293,Z293⟩,⟨Z1182,(R (R Z5600 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2454,Z7155,Z2454,Z2454⟩,Z3547⟩,⟨⟨(R Z488 u66 66),(R (R (R Z5060 u32 32) u84 84) u96 96),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),Z5736,(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,⟨Z2693,Z7400,Z2693,Z2693⟩,Z3782⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5241 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1897,(R Z6780 u68 68),Z1897,Z1897⟩,⟨(R Z2927 u118 118),(R Z7630 u52 52),(R Z2927 u118 118),(R Z2927 u118 118)⟩,(R Z4049 u84 84)⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z5379 u90 90),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u121 Z2126 121),Z6933,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3319,(R (R Z4450 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4548,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R (R Z5433 u32 32) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u107 Z2241 107),(R Z6994 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3378⟩,⟨⟨(R u7 Z336 7),Z4856,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),(R (R Z5630 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2535 121),Z7210,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨Z548,(R (R (R Z5116 u32 32) u84 84) u96 96),Z548,Z548⟩,⟨(R Z1600 u96 96),(R Z6714 u68 68),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),(R Z7452 u28 28),(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩,Z3835⟩,⟨⟨(R u71 Z746 71),Z5288,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1981 7),(R Z6817 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),Z7713,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4663,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1084 30),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7072 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3428⟩,⟨⟨Z387,(R Z4920 u84 84),Z387,Z387⟩,⟨Z1370,(R (R Z5647 u32 32) u96 96),Z1370,Z1370⟩,⟨(R u98 Z2589 98),Z7260,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3692⟩,⟨⟨Z620,(R Z5172 u84 84),Z620,Z620⟩,⟨(R u65 Z1703 65),(R Z6737 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2852,(R (R Z7529 u28 28) u52 52),Z2852,Z2852⟩,Z3882⟩,⟨⟨Z795,(R Z5324 u90 90),Z795,Z795⟩,⟨Z2047,(R Z6853 u68 68),Z2047,Z2047⟩,⟨(R u128 (R u108 Z3114 108) 128),(R Z7758 u28 28),(R u128 (R u108 Z3114 108) 128),(R u128 (R u108 Z3114 108) 128)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4750,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z5563,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2415,(R Z7118 u28 28),Z2415,Z2415⟩,Z3498⟩,⟨⟨Z440,(R (R Z4984 u32 32) u96 96),Z440,Z440⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5691 u100 100),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2647,Z7346,Z2647,Z2647⟩,Z3754⟩,⟨⟨Z653,Z5219,Z653,Z653⟩,⟨(R Z1791 u43 43),(R Z6758 u68 68),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7591 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z3999 u32 32) u96 96)⟩,⟨⟨(R u65 Z851 65),(R (R Z5352 u90 90) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2083,Z6890,Z2083,Z2083⟩,⟨Z3256,(R Z7848 u52 52),Z3256,Z3256⟩,(R (R Z4427 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4813 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1195,(R (R Z5605 u32 32) u96 96),Z1195,Z1195⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7161 u52 52),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3568⟩,⟨⟨Z496,(R Z5066 u84 84),Z496,Z496⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5763,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2714 u84 84),Z7412,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3789⟩,⟨⟨(R u7 Z707 7),(R (R Z5245 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1914,(R Z6784 u68 68),Z1914,Z1914⟩,⟨(R u57 Z2946 57),(R (R Z7645 u28 28) u85 85),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R Z5391 u90 90),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6941,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3328,(R (R Z4459 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4485 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,(R Z5401 u90 90),Z932,Z932⟩,⟨(R u108 (R u98 Z2177 98) 108),Z6952,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,Z3341⟩,⟨⟨(R u71 Z319 71),(R (R Z4831 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1206 u32 32),(R (R Z5611 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u128 Z2488 128),(R Z7172 u52 52),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3598⟩,⟨⟨(R Z519 u43 43),(R (R Z5080 u84 84) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1564,Z5817,Z1564,Z1564⟩,⟨Z2719,(R Z7427 u85 85),Z2719,Z2719⟩,Z3808⟩,⟨⟨(R u7 Z719 7),(R Z5256 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1924,(R (R Z6791 u52 52) u68 68),Z1924,Z1924⟩,⟨(R u121 Z2957 121),(R (R Z7658 u52 52) u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R (R Z5439 u32 32) u96 96),Z982,Z982⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z7029 u52 52),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3386⟩,⟨⟨(R u7 Z341 7),Z4867,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1282 u90 90),(R (R Z5635 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2547 121),(R Z7233 u85 85),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩,⟨⟨Z573,(R (R (R Z5123 u32 32) u84 84) u96 96),Z573,Z573⟩,⟨Z1605,(R (R Z6721 u28 28) u68 68),Z1605,Z1605⟩,⟨Z2829,(R Z7481 u52 52),Z2829,Z2829⟩,Z3859⟩,⟨⟨Z758,Z5302,Z758,Z758⟩,⟨(R u7 Z1992 7),(R Z6832 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7736 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R (R Z4204 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4702,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1123 u85 85) u94 94),(R (R Z5515 u32 32) u96 96),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨Z2339,(R Z7085 u28 28),Z2339,Z2339⟩,Z3443⟩,⟨⟨(R u1 Z402 1),(R Z4947 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1381,(R (R Z5652 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2629,Z7278,Z2629,Z2629⟩,Z3712⟩,⟨⟨Z631,(R Z5200 u90 90),Z631,Z631⟩,⟨(R u98 Z1755 98),(R Z6743 u68 68),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2864,Z7549,Z2864,Z2864⟩,(R Z3903 u84 84)⟩,⟨⟨(R Z807 u96 96),(R (R (R (R Z5340 u32 32) u90 90) u96 96) u100 100),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z2053,(R Z6868 u68 68),Z2053,Z2053⟩,⟨Z3231,(R (R Z7768 u28 28) u52 52),Z3231,Z3231⟩,Z4350⟩⟩,⟨⟨⟨Z247,(R Z4762 u84 84),Z247,Z247⟩,⟨(R u71 Z1161 71),(R (R (R Z5592 u32 32) u96 96) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2428 107),(R Z7130 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3512⟩,⟨⟨Z461,(R (R Z4989 u32 32) u96 96),Z461,Z461⟩,⟨Z1447,(R Z5702 u100 100),Z1447,Z1447⟩,⟨Z2658,(R Z7361 u28 28),Z2658,Z2658⟩,Z3760⟩,⟨⟨(R u30 Z666 30),Z5233,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6764 u68 68),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u128 Z2912 128),(R Z7603 u52 52),(R u128 Z2912 128),(R u128 Z2912 128)⟩,Z4018⟩,⟨⟨Z875,(R Z5371 u90 90),Z875,Z875⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6899 u52 52),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u128 (R u126 Z3293 126) 128),(R (R Z4439 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4509 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z942,(R Z5411 u90 90),Z942,Z942⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6965,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3355⟩,⟨⟨(R u71 Z325 71),(R (R Z4836 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5615 u32 32) u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u108 Z2498 108),Z7185,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3613⟩,⟨⟨(R u107 Z529 107),(R (R Z5087 u84 84) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1577 u32 32),Z5837,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7439,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3826⟩,⟨⟨(R u7 Z725 7),Z5266,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R Z6807 u68 68),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7675 u85 85),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4145 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4638,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,Z5463,Z1049,Z1049⟩,⟨(R u108 (R Z2294 u100 100) 108),Z7050,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3413⟩,⟨⟨(R u71 Z362 71),(R Z4904 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1355,(R (R Z5640 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2556,(R Z7250 u28 28),Z2556,Z2556⟩,Z3672⟩,⟨⟨(R u108 Z579 108),(R (R Z5136 u84 84) u100 100),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z6729 u52 52) u68 68),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2834,(R (R Z7502 u28 28) u85 85),Z2834,Z2834⟩,Z3863⟩,⟨⟨(R Z779 u32 32),Z5308,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u7 Z1997 7),(R (R Z6839 u28 28) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7748 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R (R (R Z4262 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z162,Z4727,Z162,Z162⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5519 u32 32) u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7097 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3470⟩,⟨⟨(R u65 Z422 65),(R (R Z4953 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,(R Z5661 u100 100),Z1388,Z1388⟩,⟨(R Z2635 u52 52),(R Z7295 u85 85),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3735⟩,⟨⟨Z644,(R Z5206 u90 90),Z644,Z644⟩,⟨(R (R u98 (R Z1764 u66 66) 98) u100 100),(R Z6748 u68 68),(R (R u98 (R Z1764 u66 66) 98) u100 100),(R (R u98 (R Z1764 u66 66) 98) u100 100)⟩,⟨(R Z2875 u103 103),(R (R Z7568 u28 28) u85 85),(R Z2875 u103 103),(R Z2875 u103 103)⟩,Z3963⟩,⟨⟨Z811,(R (R (R Z5345 u32 32) u90 90) u96 96),Z811,Z811⟩,⟨Z2071,(R Z6873 u68 68),Z2071,Z2071⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7821 u52 52),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4374 u100 100)⟩⟩,⟨⟨⟨Z287,(R (R (R Z4786 u32 32) u90 90) u96 96),Z287,Z287⟩,⟨(R u71 Z1174 71),(R (R (R Z5596 u32 32) u96 96) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2440 107),(R (R Z7135 u28 28) u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3524⟩,⟨⟨Z473,Z5016,Z473,Z473⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),Z5711,(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨Z2663,(R Z7381 u52 52),Z2663,Z2663⟩,Z3776⟩,⟨⟨Z689,(R (R Z5237 u32 32) u96 96),Z689,Z689⟩,⟨Z1879,(R (R Z6777 u52 52) u68 68),Z1879,Z1879⟩,⟨(R u128 Z2922 128),(R Z7621 u52 52),(R u128 Z2922 128),(R u128 Z2922 128)⟩,Z4038⟩,⟨⟨Z882,(R Z5376 u90 90),Z882,Z882⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6915 u52 52),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u128 (R Z3315 u96 96) 128),(R (R Z4445 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4527,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R (R Z5418 u32 32) u96 96),Z961,Z961⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6982 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3373⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4846 u100 100),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1235,(R (R Z5627 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u57 Z2509 57),(R Z7200 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩,⟨⟨Z540,(R Z5108 u84 84),Z540,Z540⟩,⟨Z1594,Z5864,Z1594,Z1594⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7448 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3830⟩,⟨⟨(R u71 Z740 71),Z5275,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1957 98),(R Z6813 u68 68),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z3022 57),(R Z7694 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4654,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,Z5498,Z1079,Z1079⟩,⟨Z2310,Z7068,Z2310,Z2310⟩,Z3424⟩,⟨⟨(R u71 Z369 71),(R Z4911 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1364 u28 28),(R (R Z5644 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R Z7255 u28 28) u52 52),(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩,Z3689⟩,⟨⟨(R u108 Z591 108),(R Z5147 u84 84),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u65 Z1698 65),(R Z6733 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2848,(R Z7522 u28 28),Z2848,Z2848⟩,Z3875⟩,⟨⟨(R Z784 u32 32),(R Z5320 u90 90),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2041,(R (R Z6845 u28 28) u68 68),Z2041,Z2041⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7753 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨Z194,Z4745,Z194,Z194⟩,⟨(R u7 Z1137 7),Z5544,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2405,Z7106,Z2405,Z2405⟩,Z3489⟩,⟨⟨(R u65 Z430 65),(R (R Z4980 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,(R Z5680 u100 100),Z1392,Z1392⟩,⟨Z2644,(R Z7338 u85 85),Z2644,Z2644⟩,Z3750⟩,⟨⟨Z650,Z5214,Z650,Z650⟩,⟨(R Z1787 u43 43),(R Z6753 u68 68),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2888,Z7583,Z2888,Z2888⟩,(R Z3988 u90 90)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2079 u100 100) u103 103),(R (R Z6883 u52 52) u68 68),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u128 Z3246 128),(R Z7832 u52 52),(R u128 Z3246 128),(R u128 Z3246 128)⟩,(R (R (R Z4421 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4796 u90 90),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1183,(R (R Z5602 u32 32) u96 96),Z1183,Z1183⟩,⟨Z2463,(R Z7156 u52 52),Z2463,Z2463⟩,Z3550⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R Z5061 u84 84) u100 100),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5737,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2694,(R Z7401 u28 28),Z2694,Z2694⟩,Z3784⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5242 u32 32) u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1902,(R (R Z6781 u68 68) u85 85),Z1902,Z1902⟩,⟨(R u57 Z2939 57),(R (R Z7633 u28 28) u85 85),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4060 u90 90)⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R Z5380 u90 90),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u121 Z2128 121),Z6935,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3321,(R (R Z4451 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4551,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),(R (R Z5435 u32 32) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6996 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3380⟩,⟨⟨(R u7 Z337 7),Z4857,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R (R Z5631 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2538 121),(R Z7217 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3653⟩,⟨⟨Z551,(R (R (R Z5117 u32 32) u84 84) u96 96),Z551,Z551⟩,⟨(R Z1601 u96 96),(R Z6716 u68 68),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2825,Z7454,Z2825,Z2825⟩,Z3837⟩,⟨⟨(R u71 Z748 71),Z5290,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1984 7),(R (R (R Z6819 u28 28) u68 68) u85 85),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),(R Z7716 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4185 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4666,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1087 30),(R (R Z5510 u32 32) u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7075,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3430⟩,⟨⟨(R u1 Z389 1),(R (R Z4924 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R (R Z5648 u32 32) u96 96),Z1372,Z1372⟩,⟨(R u98 Z2596 98),Z7262,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3696⟩,⟨⟨Z621,(R Z5182 u84 84),Z621,Z621⟩,⟨(R u65 Z1704 65),(R (R Z6738 u28 28) u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2855,(R Z7530 u28 28),Z2855,Z2855⟩,Z3883⟩,⟨⟨Z797,(R Z5326 u90 90),Z797,Z797⟩,⟨Z2048,(R Z6863 u68 68),Z2048,Z2048⟩,⟨(R u128 Z3115 128),(R Z7760 u28 28),(R u128 Z3115 128),(R u128 Z3115 128)⟩,(R (R Z4317 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4751 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5587 u32 32) u96 96) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2417,Z7121,Z2417,Z2417⟩,Z3500⟩,⟨⟨Z452,(R (R Z4985 u32 32) u96 96),Z452,Z452⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5692 u100 100),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2651,(R Z7355 u28 28),Z2651,Z2651⟩,Z3756⟩,⟨⟨Z654,Z5221,Z654,Z654⟩,⟨(R u107 Z1805 107),(R Z6759 u68 68),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7592 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4002 u100 100)⟩,⟨⟨(R u65 Z853 65),(R (R Z5353 u90 90) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2089 57),(R Z6891 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3257,(R Z7852 u52 52),Z3257,Z3257⟩,(R (R Z4429 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R Z4826 u32 32) u96 96) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1198,(R (R Z5606 u32 32) u96 96),Z1198,Z1198⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7164,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3569⟩,⟨⟨Z499,(R Z5072 u84 84),Z499,Z499⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5764,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7413 u28 28),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3801⟩,⟨⟨(R u7 Z710 7),(R (R Z5246 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1919 u103 103),(R Z6786 u68 68),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z2947 57),(R (R Z7647 u28 28) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4084⟩,⟨⟨Z919,(R Z5393 u90 90),Z919,Z919⟩,⟨(R (R (R Z2160 u34 34) u44 44) u58 58),Z6943,(R (R (R Z2160 u34 34) u44 44) u58 58),(R (R (R Z2160 u34 34) u44 44) u58 58)⟩,Z3333,(R (R Z4463 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4487 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,(R Z5407 u90 90),Z935,Z935⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6954,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3351⟩,⟨⟨(R u71 Z320 71),(R (R Z4832 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1212,(R (R Z5612 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2489,(R Z7178 u28 28),Z2489,Z2489⟩,Z3606⟩,⟨⟨(R u107 Z523 107),(R (R Z5081 u84 84) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1566,Z5822,Z1566,Z1566⟩,⟨Z2731,(R (R Z7432 u52 52) u85 85),Z2731,Z2731⟩,Z3823⟩,⟨⟨(R u7 Z720 7),(R Z5257 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1928,(R Z6792 u68 68),Z1928,Z1928⟩,⟨(R u121 Z2961 121),(R Z7667 u85 85),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4137 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4587,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5440 u32 32) u96 96),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u108 Z2281 108),(R Z7043 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3388⟩,⟨⟨(R u7 Z342 7),Z4881,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1305 30),(R (R Z5636 u32 32) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u121 Z2548 121),(R Z7238 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3668⟩,⟨⟨Z575,(R (R (R Z5124 u32 32) u84 84) u96 96),Z575,Z575⟩,⟨(R u1 Z1672 1),(R Z6724 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2830,(R Z7491 u28 28),Z2830,Z2830⟩,Z3860⟩,⟨⟨Z765,Z5303,Z765,Z765⟩,⟨(R u7 Z1993 7),(R Z6834 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3057 121),(R Z7738 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨Z156,Z4711,Z156,Z156⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R Z5516 u32 32) u96 96),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7088,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3445⟩,⟨⟨(R u65 Z415 65),(R Z4948 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R Z5653 u100 100),Z1384,Z1384⟩,⟨Z2632,Z7284,Z2632,Z2632⟩,Z3713⟩,⟨⟨Z632,(R Z5201 u90 90),Z632,Z632⟩,⟨(R (R u98 (R Z1760 u66 66) 98) u100 100),(R Z6745 u68 68),(R (R u98 (R Z1760 u66 66) 98) u100 100),(R (R u98 (R Z1760 u66 66) 98) u100 100)⟩,⟨Z2866,(R Z7550 u52 52),Z2866,Z2866⟩,(R (R Z3923 u32 32) u96 96)⟩,⟨⟨(R Z808 u96 96),(R (R (R Z5341 u32 32) u90 90) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z2054,(R Z6869 u68 68),Z2054,Z2054⟩,⟨(R (R Z3232 u61 61) u64 64),Z7777,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4369 u32 32) u96 96)⟩⟩,⟨⟨⟨Z268,(R Z4768 u90 90),Z268,Z268⟩,⟨(R u71 Z1163 71),(R (R (R Z5593 u32 32) u96 96) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2431,(R Z7131 u28 28),Z2431,Z2431⟩,Z3517⟩,⟨⟨Z462,(R (R Z4990 u32 32) u96 96),Z462,Z462⟩,⟨(R u30 Z1449 30),(R Z5704 u100 100),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2660,Z7367,Z2660,Z2660⟩,Z3762⟩,⟨⟨Z679,Z5234,Z679,Z679⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),(R Z6766 u68 68),(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,⟨(R u128 Z2913 128),Z7612,(R u128 Z2913 128),(R u128 Z2913 128)⟩,Z4022⟩,⟨⟨Z877,(R Z5372 u90 90),Z877,Z877⟩,⟨(R u121 Z2115 121),(R Z6907 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u128 (R u126 Z3301 126) 128),(R (R Z4440 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4510 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,(R Z5413 u90 90),Z943,Z943⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6966,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3357⟩,⟨⟨(R u71 Z327 71),(R (R Z4837 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1232 u96 96),(R (R Z5616 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u128 (R u108 Z2499 108) 128),(R Z7192 u28 28),(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,Z3620⟩,⟨⟨(R u107 Z532 107),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1590,Z5848,Z1590,Z1590⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7442 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3827⟩,⟨⟨(R u71 Z733 71),Z5267,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R Z6808 u28 28) u68 68),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨Z3018,(R Z7688 u28 28),Z3018,Z3018⟩,(R Z4149 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,Z5470,Z1076,Z1076⟩,⟨Z2295,(R Z7051 u52 52),Z2295,Z2295⟩,Z3415⟩,⟨⟨(R u71 Z363 71),(R (R Z4905 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R (R Z5641 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2560,(R Z7251 u28 28),Z2560,Z2560⟩,Z3674⟩,⟨⟨(R u108 Z582 108),(R (R Z5137 u84 84) u100 100),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z6730 u68 68),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2836,(R Z7512 u28 28),Z2836,Z2836⟩,Z3864⟩,⟨⟨Z780,Z5309,Z780,Z780⟩,⟨Z2030,(R (R Z6841 u28 28) u68 68),Z2030,Z2030⟩,⟨Z3071,(R Z7749 u28 28),Z3071,Z3071⟩,(R (R (R Z4263 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z163,(R (R Z4738 u32 32) u96 96),Z163,Z163⟩,⟨Z1129,(R (R Z5520 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z2347 u125 125),Z7100,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3471⟩,⟨⟨(R u65 Z424 65),(R (R Z4966 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R Z5662 u100 100),Z1389,Z1389⟩,⟨(R Z2637 u52 52),Z7300,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3737⟩,⟨⟨Z646,(R Z5207 u90 90),Z646,Z646⟩,⟨Z1765,(R Z6749 u68 68),Z1765,Z1765⟩,⟨(R Z2876 u103 103),(R Z7571 u85 85),(R Z2876 u103 103),(R Z2876 u103 103)⟩,Z3974⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2072,(R (R Z6876 u52 52) u68 68),Z2072,Z2072⟩,⟨(R u128 Z3242 128),Z7822,(R u128 Z3242 128),(R u128 Z3242 128)⟩,Z4380⟩⟩,⟨⟨⟨Z288,(R (R Z4787 u90 90) u100 100),Z288,Z288⟩,⟨(R u71 Z1175 71),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2443,Z7152,Z2443,Z2443⟩,Z3525⟩,⟨⟨Z479,Z5018,Z479,Z479⟩,⟨(R (R Z1496 u94 94) u125 125),Z5725,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2664,Z7398,Z2664,Z2664⟩,Z3778⟩,⟨⟨(R Z699 u94 94),(R (R Z5239 u32 32) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1893,(R Z6778 u68 68),Z1893,Z1893⟩,⟨Z2923,Z7624,Z2923,Z2923⟩,Z4042⟩,⟨⟨Z887,(R Z5377 u90 90),Z887,Z887⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6925,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3317,(R (R Z4447 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4539,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5431 u32 32) u96 96) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6985,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3375⟩,⟨⟨Z334,(R Z4848 u100 100),Z334,Z334⟩,⟨(R u57 Z1239 57),(R (R Z5628 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2512 57),(R Z7205 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩,⟨⟨Z546,(R Z5112 u84 84),Z546,Z546⟩,⟨Z1595,Z5871,Z1595,Z1595⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),(R Z7450 u28 28),(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩,Z3831⟩,⟨⟨(R u71 Z742 71),Z5276,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1963 98),(R Z6815 u68 68),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z3029 57),(R (R Z7695 u28 28) u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4173 u84 84)⟩⟩,⟨⟨⟨Z88,Z4659,Z88,Z88⟩,⟨(R u30 Z1081 30),Z5502,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7069,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3425⟩,⟨⟨(R u71 Z370 71),(R Z4914 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1368,(R (R Z5645 u32 32) u96 96),Z1368,Z1368⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7256 u28 28),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3690⟩,⟨⟨(R Z593 u68 68),(R Z5149 u84 84),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R u65 Z1700 65),(R Z6734 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2850,(R Z7524 u28 28),Z2850,Z2850⟩,Z3880⟩,⟨⟨Z785,(R Z5321 u90 90),Z785,Z785⟩,⟨Z2042,(R (R (R Z6846 u28 28) u52 52) u68 68),Z2042,Z2042⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7754 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4746,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z5548,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2409,(R Z7111 u85 85),Z2409,Z2409⟩,Z3491⟩,⟨⟨(R u65 Z431 65),(R (R Z4981 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z5684 u100 100),Z1393,Z1393⟩,⟨Z2645,(R Z7340 u85 85),Z2645,Z2645⟩,Z3752⟩,⟨⟨Z651,Z5215,Z651,Z651⟩,⟨Z1788,(R (R Z6754 u28 28) u68 68),Z1788,Z1788⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7588 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z3997 u32 32) u96 96)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2080 u103 103),Z6886,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u128 Z3247 128),Z7834,(R u128 Z3247 128),(R u128 Z3247 128)⟩,(R (R (R Z4422 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4798 u90 90),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1189,(R (R Z5603 u32 32) u96 96),Z1189,Z1189⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7157,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3564⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R Z5063 u84 84),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5750,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2703,Z7404,Z2703,Z2703⟩,Z3786⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5243 u32 32) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1903,(R Z6782 u68 68),Z1903,Z1903⟩,⟨(R u57 Z2940 57),(R Z7636 u85 85),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4069 u32 32) u96 96)⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5381 u90 90),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z2136,Z6939,Z2136,Z2136⟩,Z3326,(R (R Z4453 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4562,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R (R Z5436 u32 32) u96 96),Z971,Z971⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z6999 u28 28) u52 52),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3382⟩,⟨⟨(R u7 Z338 7),Z4862,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R (R Z5632 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2541 121),Z7220,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3654⟩,⟨⟨Z557,(R (R (R Z5119 u32 32) u84 84) u96 96),Z557,Z557⟩,⟨(R Z1602 u96 96),(R Z6717 u68 68),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2826,Z7471,Z2826,Z2826⟩,Z3840⟩,⟨⟨(R u71 Z749 71),Z5291,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1986 7),(R (R Z6822 u68 68) u85 85),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7725 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4201 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z5511 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2332,(R Z7080 u52 52),Z2332,Z2332⟩,Z3434⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1374,(R (R Z5649 u32 32) u96 96),Z1374,Z1374⟩,⟨(R u98 Z2602 98),Z7273,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3707⟩,⟨⟨Z626,(R Z5193 u90 90),Z626,Z626⟩,⟨(R u98 Z1743 98),(R Z6739 u68 68),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2856,Z7532,Z2856,Z2856⟩,Z3884⟩,⟨⟨Z799,(R (R (R Z5327 u32 32) u90 90) u96 96),Z799,Z799⟩,⟨Z2049,(R Z6864 u68 68),Z2049,Z2049⟩,⟨(R u128 (R u108 Z3116 108) 128),(R (R Z7761 u28 28) u52 52),(R u128 (R u108 Z3116 108) 128),(R u128 (R u108 Z3116 108) 128)⟩,(R (R Z4319 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4752 u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2423 u43 43),Z7122,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3501⟩,⟨⟨Z453,(R (R Z4986 u32 32) u96 96),Z453,Z453⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5698 u100 100),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2652,(R Z7357 u28 28),Z2652,Z2652⟩,Z3757⟩,⟨⟨Z657,(R (R Z5222 u32 32) u96 96),Z657,Z657⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6761 u68 68),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u128 Z2909 128),(R Z7594 u28 28),(R u128 Z2909 128),(R u128 Z2909 128)⟩,Z4006⟩,⟨⟨(R Z859 u85 85),(R (R Z5361 u90 90) u100 100),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u57 Z2091 57),Z6894,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z3263 u125 125),(R (R Z4431 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4827 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1201,(R (R Z5607 u32 32) u96 96),Z1201,Z1201⟩,⟨(R u108 Z2485 108),(R Z7165 u52 52),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3570⟩,⟨⟨Z514,(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),Z514,Z514⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5775,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7416,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3803⟩,⟨⟨(R u7 Z713 7),(R Z5247 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1920 u103 103),(R Z6787 u68 68),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7649 u28 28) u85 85),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4094⟩,⟨⟨Z922,(R Z5394 u90 90),Z922,Z922⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z6944 u52 52),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,Z3335,(R (R Z4464 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4499 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z938,(R Z5408 u90 90),Z938,Z938⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6961 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3352⟩,⟨⟨(R u71 Z321 71),(R (R Z4834 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1224,(R (R Z5613 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u128 Z2490 128),Z7179,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3610⟩,⟨⟨Z525,(R (R Z5084 u84 84) u90 90),Z525,Z525⟩,⟨Z1571,Z5832,Z1571,Z1571⟩,⟨Z2735,(R Z7434 u28 28),Z2735,Z2735⟩,Z3824⟩,⟨⟨(R u7 Z722 7),Z5260,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R Z6796 u28 28) u68 68),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R Z7668 u85 85),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4623,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1044,(R (R Z5441 u32 32) u96 96),Z1044,Z1044⟩,⟨(R u108 Z2284 108),Z7046,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3390⟩,⟨⟨(R u7 Z343 7),Z4886,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5637 u32 32) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2550 121),Z7241,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3670⟩,⟨⟨(R u108 Z576 108),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u1 Z1674 1),(R Z6725 u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2832,Z7494,Z2832,Z2832⟩,Z3861⟩,⟨⟨Z771,Z5305,Z771,Z771⟩,⟨(R u7 Z1995 7),(R Z6836 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7739 u28 28) u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4226⟩⟩,⟨⟨⟨Z160,Z4722,Z160,Z160⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R Z5517 u32 32) u96 96),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7090,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3446⟩,⟨⟨(R u65 Z418 65),(R Z4949 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,(R Z5655 u100 100),Z1385,Z1385⟩,⟨Z2633,(R Z7285 u52 52),Z2633,Z2633⟩,Z3715⟩,⟨⟨Z635,(R Z5202 u90 90),Z635,Z635⟩,⟨(R (R u98 (R Z1761 u66 66) 98) u100 100),(R (R Z6746 u52 52) u68 68),(R (R u98 (R Z1761 u66 66) 98) u100 100),(R (R u98 (R Z1761 u66 66) 98) u100 100)⟩,⟨(R Z2872 u103 103),Z7558,(R Z2872 u103 103),(R Z2872 u103 103)⟩,Z3931⟩,⟨⟨(R Z809 u96 96),(R (R (R Z5342 u32 32) u90 90) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2055,(R Z6871 u68 68),Z2055,Z2055⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7785 u52 52),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,(R (R Z4771 u32 32) u96 96),Z269,Z269⟩,⟨(R u71 Z1165 71),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2434 107),(R Z7132 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3519⟩,⟨⟨Z467,(R Z4992 u100 100),Z467,Z467⟩,⟨Z1461,(R Z5705 u100 100),Z1461,Z1461⟩,⟨Z2661,Z7377,Z2661,Z2661⟩,Z3763⟩,⟨⟨Z680,(R (R (R Z5235 u32 32) u96 96) u100 100),Z680,Z680⟩,⟨Z1871,(R Z6772 u68 68),Z1871,Z1871⟩,⟨Z2914,Z7613,Z2914,Z2914⟩,Z4026⟩,⟨⟨Z878,(R Z5374 u90 90),Z878,Z878⟩,⟨(R u121 Z2117 121),Z6910,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u128 (R u126 Z3302 126) 128),(R (R Z4442 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4511 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z954,(R Z5414 u90 90),Z954,Z954⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6969 u52 52),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3359⟩,⟨⟨(R u71 Z328 71),(R Z4838 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5625 u32 32) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u128 Z2500 128),Z7195,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3642⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5102 u32 32) u84 84) u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1591,Z5849,Z1591,Z1591⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7444 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3828⟩,⟨⟨(R u71 Z736 71),Z5269,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1951 98),(R Z6811 u68 68),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z3019 57),(R Z7690 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4647,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,Z5485,Z1077,Z1077⟩,⟨Z2306,(R Z7058 u28 28),Z2306,Z2306⟩,Z3418⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1361,(R (R Z5642 u32 32) u96 96),Z1361,Z1361⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z7252 u28 28),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3675⟩,⟨⟨(R u108 Z585 108),(R Z5140 u84 84),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z6731 u68 68),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2838,Z7515,Z2838,Z2838⟩,Z3866⟩,⟨⟨(R Z782 u32 32),Z5312,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z2035,(R (R Z6842 u28 28) u68 68),Z2035,Z2035⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7751 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨Z164,(R Z4739 u100 100),Z164,Z164⟩,⟨(R u7 Z1132 7),Z5532,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2401,Z7102,Z2401,Z2401⟩,Z3472⟩,⟨⟨(R u65 Z427 65),Z4975,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R Z5665 u100 100),Z1390,Z1390⟩,⟨Z2640,(R Z7322 u28 28),Z2640,Z2640⟩,Z3738⟩,⟨⟨Z647,(R (R Z5209 u32 32) u96 96),Z647,Z647⟩,⟨Z1768,(R Z6750 u68 68),Z1768,Z1768⟩,⟨(R Z2877 u103 103),(R Z7578 u28 28),(R Z2877 u103 103),(R Z2877 u103 103)⟩,Z3976⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z6881 u52 52) u68 68),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u128 Z3244 128),(R Z7825 u52 52),(R u128 Z3244 128),(R u128 Z3244 128)⟩,Z4392⟩⟩,⟨⟨⟨Z289,(R Z4793 u90 90),Z289,Z289⟩,⟨(R Z1177 u85 85),(R (R Z5598 u32 32) u96 96),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R Z2451 u103 103),Z7153,(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3545⟩,⟨⟨(R (R Z487 u66 66) u90 90),Z5020,(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),Z5729,(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨Z2665,(R Z7399 u85 85),Z2665,Z2665⟩,Z3780⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5240 u32 32) u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1894,(R Z6779 u68 68),Z1894,Z1894⟩,⟨(R u128 Z2924 128),(R Z7625 u52 52),(R u128 Z2924 128),(R u128 Z2924 128)⟩,Z4046⟩,⟨⟨Z897,(R Z5378 u90 90),Z897,Z897⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6932,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3318,(R (R Z4448 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4542,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R (R Z5432 u32 32) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u107 Z2230 107),(R Z6990 u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3376⟩,⟨⟨(R u7 Z335 7),Z4852,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R (R Z5629 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2518 57),Z7208,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩,⟨⟨Z547,(R (R (R (R Z5115 u32 32) u84 84) u96 96) u100 100),Z547,Z547⟩,⟨Z1597,(R Z6713 u68 68),Z1597,Z1597⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R Z7451 u28 28) u52 52),(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩,Z3833⟩,⟨⟨(R u71 Z745 71),Z5285,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z6816 u52 52) u68 68),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3031 57),(R Z7696 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4662,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z5508,Z1082,Z1082⟩,⟨(R (R Z2318 u46 46) u61 61),Z7071,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3427⟩,⟨⟨(R Z386 u68 68),(R Z4917 u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1369,(R (R Z5646 u32 32) u96 96),Z1369,Z1369⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z7258,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3691⟩,⟨⟨Z599,(R Z5153 u84 84),Z599,Z599⟩,⟨(R u65 Z1701 65),(R Z6735 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2851,(R Z7526 u28 28),Z2851,Z2851⟩,Z3881⟩,⟨⟨Z788,(R Z5323 u90 90),Z788,Z788⟩,⟨Z2044,(R (R Z6847 u28 28) u68 68),Z2044,Z2044⟩,⟨(R u128 (R u108 Z3103 108) 128),(R (R Z7757 u28 28) u52 52),(R u128 (R u108 Z3103 108) 128),(R u128 (R u108 Z3103 108) 128)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4748,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5559,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2411,(R (R Z7116 u52 52) u85 85),Z2411,Z2411⟩,Z3495⟩,⟨⟨Z436,(R (R Z4983 u32 32) u96 96),Z436,Z436⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5688 u100 100),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2646,(R Z7343 u28 28),Z2646,Z2646⟩,Z3753⟩,⟨⟨Z652,Z5218,Z652,Z652⟩,⟨(R Z1790 u43 43),(R Z6757 u68 68),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7590 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z3998 u32 32) u96 96)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z2081 u100 100) u103 103),Z6888,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3255,(R Z7846 u52 52),Z3255,Z3255⟩,(R (R (R Z4423 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4800 u32 32) u96 96),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1194,(R (R Z5604 u32 32) u96 96),Z1194,Z1194⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7158,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3566⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R Z5065 u84 84),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5752,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2713 u100 100),Z7406,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3787⟩,⟨⟨Z705,(R (R Z5244 u32 32) u96 96),Z705,Z705⟩,⟨Z1905,(R (R Z6783 u28 28) u68 68),Z1905,Z1905⟩,⟨(R u57 Z2945 57),(R (R Z7643 u28 28) u85 85),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5390 u90 90),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z6940,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,Z3327,(R (R Z4455 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4570,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,(R (R Z5437 u32 32) u96 96),Z973,Z973⟩,⟨(R u108 (R u107 Z2272 107) 108),Z7017,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3384⟩,⟨⟨(R u7 Z339 7),Z4863,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R (R Z5633 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2542 121),Z7222,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3656⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R (R Z5120 u32 32) u84 84) u96 96),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1603 u96 96),(R Z6718 u68 68),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2827,(R Z7472 u52 52),Z2827,Z2827⟩,Z3854⟩,⟨⟨(R u71 Z751 71),Z5292,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1987 7),(R (R Z6826 u68 68) u85 85),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),(R Z7734 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4671,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1090 30),(R (R Z5513 u32 32) u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2334,Z7082,Z2334,Z2334⟩,Z3437⟩,⟨⟨(R u1 Z398 1),(R (R Z4940 u90 90) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,(R (R Z5650 u32 32) u96 96),Z1378,Z1378⟩,⟨(R (R Z2608 u118 118) u122 122),Z7275,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3708⟩,⟨⟨Z628,(R (R (R Z5195 u32 32) u90 90) u96 96),Z628,Z628⟩,⟨(R u98 Z1744 98),(R Z6741 u68 68),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2858,Z7546,Z2858,Z2858⟩,Z3885⟩,⟨⟨(R Z805 u96 96),(R Z5334 u90 90),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z2050,(R Z6866 u68 68),Z2050,Z2050⟩,⟨(R u108 Z3117 108),(R Z7762 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4755 u32 32) u84 84) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2425,Z7123,Z2425,Z2425⟩,Z3505⟩,⟨⟨Z456,(R (R Z4987 u32 32) u96 96),Z456,Z456⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5699 u100 100),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2655,(R Z7359 u28 28),Z2655,Z2655⟩,Z3758⟩,⟨⟨Z663,Z5225,Z663,Z663⟩,⟨Z1825,(R (R Z6762 u52 52) u68 68),Z1825,Z1825⟩,⟨Z2910,(R (R Z7595 u28 28) u52 52),Z2910,Z2910⟩,Z4010⟩,⟨⟨Z864,(R Z5363 u90 90),Z864,Z864⟩,⟨(R u57 Z2093 57),Z6895,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u128 (R u126 Z3291 126) 128),(R (R Z4432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4828 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1203 u32 32),(R (R Z5609 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u128 (R u108 Z2486 108) 128),Z7166,(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,Z3572⟩,⟨⟨(R Z515 u43 43),(R (R Z5077 u84 84) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R u30 Z1521 30) u32 32),Z5786,(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7418,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3805⟩,⟨⟨(R u7 Z714 7),(R Z5250 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1921 u103 103),(R Z6788 u68 68),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u121 Z2955 121),(R (R (R Z7650 u28 28) u52 52) u85 85),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4102⟩,⟨⟨Z926,(R Z5395 u90 90),Z926,Z926⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z6948,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,Z3337,(R (R Z4467 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28250 ok28250)
