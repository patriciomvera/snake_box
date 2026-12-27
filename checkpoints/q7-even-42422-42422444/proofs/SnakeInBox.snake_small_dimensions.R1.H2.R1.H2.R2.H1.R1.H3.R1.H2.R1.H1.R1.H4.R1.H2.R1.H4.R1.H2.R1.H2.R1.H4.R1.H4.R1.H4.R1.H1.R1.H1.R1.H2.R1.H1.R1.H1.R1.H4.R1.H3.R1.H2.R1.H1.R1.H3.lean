import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s31341 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100064887128118) (lf 155653) (lf 155653)) (node (lf 7046832167) (lf 1008900880973905964) (lf 7046832167) (lf 7046832167)) (node (lf 13758980293) (lf 125358553464916) (lf 13758980293) (lf 13758980293)) (node (lf 2023603) (lf 6125012663782550487052) (lf 2023603) (lf 2023603))) (node (node (lf 80999653353768227677749252) (lf 918820090991050776) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 1116992771199549494) (lf 16040452263) (lf 16040452263)) (node (lf 14967038103) (lf 1130511267736879112) (lf 14967038103) (lf 14967038103)) (node (lf 3252619) (lf 882806692369694746) (lf 3252619) (lf 3252619))) (node (node (lf 118209782145171) (lf 1035944469373550616) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124077) (lf 116554273030202) (lf 4094124077) (lf 4094124077)) (node (lf 15101305037) (lf 1130507971080994852) (lf 15101305037) (lf 15101305037)) (node (lf 3244351) (lf 909828291207708714) (lf 3244351) (lf 3244351))) (node (node (lf 14966579351) (lf 7896071240443822080028) (lf 14966579351) (lf 14966579351)) (node (lf 125907571876035) (lf 116561655005256) (lf 125907571876035) (lf 125907571876035)) (node (lf 16577847527) (lf 6051207670890045292552) (lf 16577847527) (lf 16577847527)) (lf 3408249))) (node (node (node (lf 1597587) (lf 105562445135936) (lf 1597587) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 7822320301741961707564) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679505) (lf 126458199326806) (lf 1679505) (lf 1679505)) (node (lf 7986798647) (lf 7010528436916257636364) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187979) (lf 94564040146968) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 9150503894947532996662) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 1130514566540247052) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260685) (lf 972878685319921696) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 123152416636952) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372719) (lf 1117018059967332410) (lf 106115691372719) (lf 106115691372719)) (node (lf 123160269340830) (lf 138001058709546) (lf 123160269340830) (lf 123160269340830)) (node (lf 3457357) (lf 104465953521726) (lf 3457357) (lf 3457357))) (node (node (lf 123708011454623) (lf 918820091930968092) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172896167501956) (lf 126457259802696) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 59930564976683) (lf 7969714090555602108424) (lf 59930564976683) (lf 59930564976683)) (lf 85771235328007))) (node (node (node (lf 13221601413) (lf 1008922874092453972) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 8265096202707324796972) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 963886882651390098) (lf 9150612004428334268512) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 140754200477880) (lf 7969687076654419230742) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11879456909) (lf 7114014744) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161687) (lf 8412724203990356328502) (lf 65425170161687) (lf 65425170161687)) (node (lf 136903762026697) (lf 1130534358420930582) (lf 136903762026697) (lf 136903762026697)) (node (lf 3375389) (lf 7453250307880231714852) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736280076) (lf 774704903854850076) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115691323553) (lf 8412634137495366893632) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746397716005191840) (lf 138002266783818) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3490139) (lf 1071975465952804952) (lf 3490139) (lf 3490139))) (node (node (lf 12013838499) (lf 117658213859356) (lf 12013838499) (lf 12013838499)) (node (lf 1646789) (lf 112157300310092) (lf 1646789) (lf 1646789)) (node (lf 7315497005) (lf 6494019600652427411464) (lf 7315497005) (lf 7315497005)) (lf 864776894657298439))) (node (node (node (lf 13422952585) (lf 15033171979) (lf 13422952585) (lf 13422952585)) (node (lf 4228259887) (lf 1026915280154820652) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 137999850315814) (lf 1761367) (lf 1761367)) (node (lf 2056413) (lf 972859989864153110) (lf 2056413) (lf 2056413))) (node (node (lf 10403111059) (lf 1008916274136809496) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 1008911876090232890) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 1130494776672829472) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244331) (lf 765703203097755686) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 100066027552796) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 123158187999296) (lf 14161584323) (lf 14161584323)) (node (lf 107598678058756990325784612) (lf 138002266128458) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3457383)) (node (node (lf 15369281669) (lf 10469851164) (lf 15369281669) (lf 15369281669)) (node (lf 58829979639883) (lf 136353133035596) (lf 58829979639883) (lf 58829979639883)) (node (lf 17248936113) (lf 7969849198544423469064) (lf 17248936113) (lf 17248936113)) (lf 1026915282369413164)))) (node (node (node (node (lf 286739) (lf 109960491499578) (lf 286739) (lf 286739)) (node (lf 7046733833) (lf 1116987273641410604) (lf 7046733833) (lf 7046733833)) (node (lf 14832738501) (lf 136353669906516) (lf 14832738501) (lf 14832738501)) (node (lf 1859795) (lf 7010456379322219577356) (lf 1859795) (lf 1859795))) (node (node (lf 112710479126669) (lf 1008892084880637976) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362477615) (lf 7822284278442500816950) (lf 4362477615) (lf 4362477615)) (node (lf 48934106603593) (lf 137997836943368) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 7453340374375221149722) (lf 3318163) (lf 3318163))) (node (node (lf 117659959222418) (lf 117653784674328) (lf 117659959222418) (lf 117659959222418)) (node (lf 4094009373) (lf 1008923970718318650) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 1130534359360454692) (lf 14832738461) (lf 14832738461)) (node (lf 3408193) (lf 7453367404769078444074) (lf 3408193) (lf 3408193))) (node (node (lf 35736342732825) (lf 8486367050803601473564) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747322053) (lf 9150548940839411433544) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755045) (lf 7969669054559328321544) (lf 66527500755045) (lf 66527500755045)) (lf 3506553))) (node (node (node (lf 872488965) (lf 1008916277022687304) (lf 872488965) (lf 872488965)) (node (lf 95669055742090) (lf 9150485875051465343020) (lf 95669055742090) (lf 95669055742090)) (node (lf 1843345) (lf 1035951066443415642) (lf 1843345) (lf 1843345)) (node (lf 16712130743) (lf 7010555458514021908492) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433739) (lf 1116987273641295896) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 8265096208204882935862) (lf 12282388643) (lf 12282388643)) (node (lf 53332287234073) (lf 1130488178931875862) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260687) (lf 7969876233336327274528) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897477251082) (lf 15301640216) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935485086) (lf 136347495776314) (lf 105565935485086) (lf 105565935485086)) (node (lf 12986944728738600517664) (lf 1130522265135022122) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391829) (lf 111063023288394) (lf 3391829) (lf 3391829))) (node (node (lf 123708011454609) (lf 9150503880653881835548) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503909059) (lf 954875277229064268) (lf 15503909059) (lf 15503909059)) (node (lf 58830516477995) (lf 6493992579054663139336) (lf 58830516477995) (lf 58830516477995)) (lf 9328607256))) (node (node (node (lf 73735) (lf 117657073172566) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 8265105209906579554348) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308438262711230546) (lf 1117015860944126048) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2056315) (lf 6272631657866327261206) (lf 2056315) (lf 2056315))) (node (node (lf 1187977) (lf 918839882200645656) (lf 1187977) (lf 1187977)) (node (lf 105015777091751) (lf 9150611981338590085174) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454570708) (lf 765696606900404250) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522845) (lf 7010555471708161441828) (lf 3522845) (lf 3522845))) (node (node (lf 88521223397517) (lf 774704904928591900) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197695649) (lf 9150539929242110165056) (lf 141300197695649) (lf 141300197695649)) (node (lf 6778806339) (lf 138004682702958) (lf 6778806339) (lf 6778806339)) (lf 3277151)) (node (node (lf 15235080355) (lf 10469720092) (lf 15235080355) (lf 15235080355)) (node (lf 1646729) (lf 8486511192379956658252) (lf 1646729) (lf 1646729)) (node (lf 15906676941) (lf 765686710423339016) (lf 15906676941) (lf 15906676941)) (lf 1008892087766876188))) (node (node (node (lf 352267) (lf 15301959780) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 9150620983040286703660) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 138004682154094) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754267504860) (lf 7969714100451206758426) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1745043) (lf 13422362648) (lf 1745043) (lf 1745043)) (node (lf 16711688377) (lf 1116998268757737530) (lf 16711688377) (lf 16711688377)) (node (lf 6510321755) (lf 1130507970812559392) (lf 6510321755) (lf 6510321755)) (node (lf 3391789) (lf 792724800862027814) (lf 3391789) (lf 3391789))) (node (node (lf 6375596059) (lf 954848888547131420) (lf 6375596059) (lf 6375596059)) (node (lf 1859779) (lf 136352327729216) (lf 1859779) (lf 1859779)) (node (lf 130307497435301) (lf 1130534362850115672) (lf 130307497435301) (lf 130307497435301)) (lf 3457387)) (node (node (lf 6912663591) (lf 7527091331768779194412) (lf 6912663591) (lf 6912663591)) (node (lf 99740291233317385855918090) (lf 117661971955796) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140753462198448) (lf 7969876220142187741192) (lf 140753462198448) (lf 140753462198448)) (lf 11543863340)))) (node (node (node (node (lf 1138821) (lf 123154631229498) (lf 1138821) (lf 1138821)) (node (lf 1333122667527831560) (lf 7822284272944942678060) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 8707854107422429315212) (lf 14362034262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 991349) (lf 6272631652368769122316) (lf 991349) (lf 991349))) (node (node (lf 7526974222789667537028) (lf 1116978477548142616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702701) (lf 105565330604086) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769431) (lf 720652914447876108) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 828752502127362080) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346057) (lf 117654858416152) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356211759) (lf 123151745499194) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034767) (lf 1130507971215212582) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522881) (lf 855785096081817648) (lf 3522881) (lf 3522881))) (node (node (lf 53330676293657) (lf 7527172387765978988572) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377247941) (lf 13422510152) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121032807) (lf 828747002958528520) (lf 8121032807) (lf 8121032807)) (lf 3375485))) (node (node (node (lf 4630618117) (lf 13422911560) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 8265060173910305767468) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 1117018059967332442) (lf 6107603027) (lf 6107603027)) (node (lf 1117028512710705334) (lf 909828289194442764) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1140957193) (lf 1026920777309929496) (lf 1140957193) (lf 1140957193)) (node (lf 1466533) (lf 963870381855916086) (lf 1466533) (lf 1466533)) (node (lf 123709622509781) (lf 1130496975025029142) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227927) (lf 6272640672762163413028) (lf 3227927) (lf 3227927))) (node (node (lf 85772310036618) (lf 16643981336) (lf 85772310036618) (lf 85772310036618)) (node (lf 35738356260913) (lf 7822320312737077985344) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101321433) (lf 138001058758704) (lf 15101321433) (lf 15101321433)) (node (lf 3539285) (lf 130854232637544) (lf 3539285) (lf 3539285))) (node (node (lf 1008911880453079184) (lf 8412670146501176623132) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15436792008) (lf 9150539935839179931724) (lf 15436792008) (lf 15436792008)) (node (lf 109412288167125515646877738) (lf 7969732104954111623176) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 9328869400))) (node (node (node (lf 1677860873) (lf 125353654517850) (lf 1677860873) (lf 1677860873)) (node (lf 130304007577741) (lf 1008900880974168108) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564368595) (lf 126459138850916) (lf 14564368595) (lf 14564368595)) (node (lf 1007725) (lf 7969741119849947774998) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 1008911876090232856) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 1116992771199942710) (lf 135802102669479) (lf 135802102669479)) (node (lf 52233044189267) (lf 1130507970409906202) (lf 52233044189267) (lf 52233044189267)) (node (lf 3277089) (lf 101166076461092) (lf 3277089) (lf 3277089))) (node (node (lf 10805813389) (lf 7084369465202851627036) (lf 10805813389) (lf 10805813389)) (node (lf 1153027620231119008) (lf 8412679173491640680512) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15369789603) (lf 1130525565012131902) (lf 15369789603) (lf 15369789603)) (lf 3490145)) (node (node (lf 1351717) (lf 9150593952646429409308) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 8486529206778466173004) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030076833871) (lf 792708308187611144) (lf 61030076833871) (lf 61030076833871)) (lf 10469212171))) (node (node (node (lf 1400971) (lf 1138794) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 136350985551916) (lf 11879702699) (lf 11879702699)) (node (lf 119311441748119) (lf 720650715021967368) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105569) (lf 828752501724708890) (lf 2105569) (lf 2105569))) (node (node (lf 1745029) (lf 1008918473160097816) (lf 1745029) (lf 1745029)) (node (lf 33539064422427) (lf 109957203165242) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321749) (lf 1130522264463933472) (lf 6510321749) (lf 6510321749)) (node (lf 3359031) (lf 972878685722574886) (lf 3359031) (lf 3359031))) (node (node (lf 10805829787) (lf 1026906483658801180) (lf 10805829787) (lf 10805829787)) (node (lf 55530236715075) (lf 8486421118188385828936) (lf 55530236715075) (lf 55530236715075)) (node (lf 1062975421309026468) (lf 5682227753418909384712) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3309935)) (node (node (lf 100067236438178) (lf 9150404810258172526636) (lf 100067236438178) (lf 100067236438178)) (node (lf 13624688778) (lf 14227816532) (lf 13624688778) (lf 13624688778)) (node (lf 1007715) (lf 972852293282758664) (lf 1007715) (lf 1007715)) (lf 900819990360948790)))) (node (node (node (node (lf 1204363) (lf 475147) (lf 1204363) (lf 1204363)) (node (lf 58827831894059) (lf 8486367059599694495788) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101173961) (lf 123159664394326) (lf 15101173961) (lf 15101173961)) (node (lf 8121147495) (lf 828753600296828940) (lf 8121147495) (lf 8121147495))) (node (node (lf 385041) (lf 900814488306286616) (lf 385041) (lf 385041)) (node (lf 11879686289) (lf 7822338321638029361206) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882073) (lf 1130496974353940492) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326217) (lf 747685506053357600) (lf 3326217) (lf 3326217))) (node (node (lf 10330573015638421454856) (lf 136347495645208) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 96111964126363120197550110) (lf 123152416636986) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913148743045081579550) (lf 91267720347686) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3490121) (lf 972874283515314224) (lf 3490121) (lf 3490121))) (node (node (lf 87046201075363972919787536) (lf 9150485866255372320796) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7822338331541218279556) (lf 1026930673317609544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258185) (lf 6272613635771236352008) (lf 7047258185) (lf 7047258185)) (lf 3473789))) (node (node (node (lf 11074084997) (lf 1026932874555457612) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898317) (lf 9150503889449974857772) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916739) (lf 136347495776346) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 909804097522712588) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288473609) (lf 116553870163992) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680295) (lf 117659958689846) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930391) (lf 1130514567211335702) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162395) (lf 7969741127546529169444) (lf 3162395) (lf 3162395))) (node (node (lf 33537319477275) (lf 7379472334386467536924) (lf 33537319477275) (lf 33537319477275)) (node (lf 1441187619047702560) (lf 9150485886046581620800) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101304993) (lf 1130525564072607792) (lf 15101304993) (lf 15101304993)) (node (lf 3359067) (lf 1071964470836527172) (lf 3359067) (lf 3359067))) (node (node (lf 2885984291) (lf 116558702215196) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 117661435084876) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742797) (lf 828753600028393480) (lf 7315742797) (lf 7315742797)) (lf 196619))) (node (node (node (lf 9664798852) (lf 737291) (lf 9664798852) (lf 9664798852)) (node (lf 1062946280693858444) (lf 8486511174787770613804) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832836821) (lf 15435907174) (lf 14832836821) (lf 14832836821)) (node (lf 761917) (lf 7969786155846221561878) (lf 761917) (lf 761917))) (node (node (lf 1237139) (lf 918844280247222296) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651925158) (lf 918839882200645690) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905947) (lf 1130525562596212762) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408169) (lf 972867686445547556) (lf 3408169) (lf 3408169))) (node (node (lf 990879889489084556) (lf 819740900128636956) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033730115) (lf 8412724209487914467392) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 1130525565414785092) (lf 1876069) (lf 1876069)) (lf 3424613)) (node (node (lf 15369281699) (lf 1035913683316555804) (lf 15369281699) (lf 15369281699)) (node (lf 58829174317131) (lf 1035940071595622476) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040902830) (lf 972878683709308936) (lf 16040902830) (lf 16040902830)) (lf 900814492802809900))) (node (node (node (lf 24740957921293) (lf 819740897712504856) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745452199) (lf 963870381587251254) (lf 11745452199) (lf 11745452199)) (node (lf 14564384919) (lf 1130496974085505032) (lf 14564384919) (lf 14564384919)) (node (lf 3187075) (lf 828755800259641370) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 963886874261880856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94905178124558541550665770) (lf 954875276826345530) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820701) (lf 1130494776941264932) (lf 6241820701) (lf 6241820701)) (node (lf 3391803) (lf 972868785957175334) (lf 3391803) (lf 3391803))) (node (node (lf 10671579287) (lf 10469457948) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 7896161336625625464904) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400238713586335782) (lf 7231754255613330292744) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3391859)) (node (node (lf 3288653861) (lf 918828887084318764) (lf 3288653861) (lf 3288653861)) (node (lf 59928551710733) (lf 9150593983432754987092) (lf 59928551710733) (lf 59928551710733)) (node (lf 111830139851395718072385586) (lf 828744804203675660) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 100064886997046))))) (node (node (node (node (node (lf 286725) (lf 12214255627) (lf 286725) (lf 286725)) (node (lf 7046750217) (lf 1026915279751823404) (lf 7046750217) (lf 7046750217)) (node (lf 14832738507) (lf 126458065109076) (lf 14832738507) (lf 14832738507)) (node (lf 2056419) (lf 6272586616372495335436) (lf 2056419) (lf 2056419))) (node (node (lf 81000833945388945089052676) (lf 954848888546885656) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 12214288438) (lf 16040583343) (lf 16040583343)) (node (lf 9076798002144061571222) (lf 1130514566271811592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 909828290133966874) (lf 3260675) (lf 3260675))) (node (node (lf 118209782210711) (lf 116555346771992) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 1008922871206674490) (lf 4094124061) (lf 4094124061)) (node (lf 15101304989) (lf 1130514568150859812) (lf 15101304989) (lf 15101304989)) (node (lf 3277119) (lf 972878685991010346) (lf 3277119) (lf 3277119))) (node (node (lf 14966841503) (lf 864776896402423836) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 963880277460566088) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911015) (lf 6272568599774962565128) (lf 16040911015) (lf 16040911015)) (lf 3424633))) (node (node (node (lf 1597603) (lf 1026926277485690944) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 8412616112101741101100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1843401) (lf 1117010363385987158) (lf 1843401) (lf 1843401)) (node (lf 7986667575) (lf 7453250294686092181516) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302673) (lf 1008900880973791256) (lf 1302673) (lf 1302673)) (node (lf 1499315) (lf 112162400469046) (lf 1499315) (lf 1499315)) (node (lf 48933972287513) (lf 1130525561656688652) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162383) (lf 999900283084193824) (lf 3162383) (lf 3162383))) (node (node (lf 50031738707987) (lf 1117015860944044056) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691372703) (lf 15301640250) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967029918) (lf 1130507971483648042) (lf 14967029918) (lf 14967029918)) (node (lf 3490125) (lf 909834889216999492) (lf 3490125) (lf 3490125))) (node (node (lf 106113677893777) (lf 8265060165114212745244) (lf 106113677893777) (lf 106113677893777)) (node (lf 14430052547) (lf 1117002666804592712) (lf 14430052547) (lf 14430052547)) (node (lf 61030076801099) (lf 720650714149552136) (lf 61030076801099) (lf 61030076801099)) (lf 85771235328024))) (node (node (node (lf 1351813) (lf 1026937272601968724) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651596) (lf 954857686116761644) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1744981) (lf 125359358771296) (lf 1744981) (lf 1744981)) (node (lf 1153058410315055288) (lf 8191048005539336503318) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1187981) (lf 136347495383064) (lf 1187981) (lf 1187981)) (node (lf 11437512784544503578662) (lf 8486511180285328752694) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930377) (lf 1130491477735243802) (lf 136904298930377) (lf 136904298930377)) (node (lf 3391773) (lf 7969759141945038684196) (lf 3391773) (lf 3391773))) (node (node (lf 10478164998020038606860) (lf 8264916049926136627228) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 141300197744801) (lf 8486421113790339317824) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859683) (lf 138003206307928) (lf 1859683) (lf 1859683)) (lf 3178845)) (node (node (lf 15235063971) (lf 1026906483659063324) (lf 15235063971) (lf 15235063971)) (node (lf 14564270277) (lf 1117004865827717196) (lf 14564270277) (lf 14564270277)) (node (lf 1941733) (lf 7010528434717234380808) (lf 1941733) (lf 1941733)) (lf 900805696709787676))) (node (node (node (lf 1138699) (lf 15033524320) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 9150611975841031946284) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 138000118751274) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105581) (lf 6272613645666841002010) (lf 2105581) (lf 2105581))) (node (node (lf 14161207443) (lf 1026930672914726936) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 1026926274868150330) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357895706) (lf 1130496975696117792) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260715) (lf 828759099599880230) (lf 3260715) (lf 3260715))) (node (node (lf 6375612447) (lf 864776894657544220) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 125357211287616) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076771388835266596) (lf 1130534361910591562) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359083)) (node (node (lf 1026915284114751620) (lf 136349911810076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 8265105231896812109908) (lf 58829979607107) (lf 58829979607107)) (node (lf 1958065) (lf 8191210127429340741640) (lf 1958065) (lf 1958065)) (lf 94567328989228)))) (node (node (node (node (lf 548883) (lf 112159514787898) (lf 548883) (lf 548883)) (node (lf 7046832137) (lf 11543199788) (lf 7046832137) (lf 7046832137)) (node (lf 15906480325) (lf 1008923970718351446) (lf 15906480325) (lf 15906480325)) (node (lf 1859763) (lf 7453178237092054122508) (lf 1859763) (lf 1859763))) (node (node (lf 95118293049477) (lf 1026906483658555416) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477613) (lf 7896071254737473241142) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882133) (lf 1130534357481406472) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326211) (lf 972862188887408666) (lf 3326211) (lf 3326211))) (node (node (lf 117659959279767) (lf 1008923970718318616) (lf 117659959279767) (lf 117659959279767)) (node (lf 1564735) (lf 1026938369496236090) (lf 1564735) (lf 1564735)) (node (lf 1008927826794610844) (lf 1130496976098770982) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3440961) (lf 882798992432857130) (lf 3440961) (lf 3440961))) (node (node (lf 53328528777241) (lf 864776897476165660) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840344261) (lf 117661166649416) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498697) (lf 675614717875765256) (lf 57731273498697) (lf 57731273498697)) (lf 3539321))) (node (node (node (lf 2483101701) (lf 1026930675532202056) (lf 2483101701) (lf 2483101701)) (node (lf 94569476931722) (lf 109962706092076) (lf 94569476931722) (lf 94569476931722)) (node (lf 123158994157712) (lf 123152416637018) (lf 123158994157712) (lf 123158994157712)) (node (lf 16577781975) (lf 7969786150348663422988) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433759) (lf 11543085080) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 8412670160794827784246) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 1130491477466808342) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293455) (lf 7969903254934091546656) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 15435874328) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144030826654) (lf 868410) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457348640) (lf 1130525563669954602) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3424597) (lf 999917876880851032) (lf 3424597) (lf 3424597))) (node (node (lf 864779649745649808) (lf 112160655638556) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14362935490) (lf 8265096220299510841420) (lf 14362935490) (lf 14362935490)) (node (lf 109412288176133265261609034) (lf 828752500516749320) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 109960491499544))) (node (node (node (lf 188423) (lf 14362001419) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 8412679162496524402732) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486623812) (lf 15033253984) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007723) (lf 7969732112650693017622) (lf 1007723) (lf 1007723))) (node (node (lf 11879587985) (lf 954868679756480536) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 125356540198966) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117012018962530504) (lf 1130496975293464602) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3178785) (lf 7969786163542802956324) (lf 3178785) (lf 3178785))) (node (node (lf 10537361549) (lf 9150359765465805717532) (lf 10537361549) (lf 10537361549)) (node (lf 141300197630113) (lf 116561118134336) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181492323) (lf 1130511271360757822) (lf 7181492323) (lf 7181492323)) (lf 3318163)) (node (node (lf 12013887651) (lf 8412724189696705167388) (lf 12013887651) (lf 12013887651)) (node (lf 14564270217) (lf 1008918473831350348) (lf 14564270217) (lf 14564270217)) (node (lf 15906676909) (lf 828759097586614280) (lf 15906676909) (lf 15906676909)) (lf 1026906486276390940))) (node (node (node (lf 614411) (lf 15435874315) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 126455380754476) (lf 4228243495) (lf 4228243495)) (node (lf 12618104419557713788950) (lf 1130480481410842632) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2105593) (lf 8191075029336124031002) (lf 2105593) (lf 2105593))) (node (node (lf 1286277) (lf 954875276826345496) (lf 1286277) (lf 1286277)) (node (lf 136352328261814) (lf 12885426234) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869909) (lf 1130511269347491872) (lf 6241869909) (lf 6241869909)) (node (lf 3457325) (lf 855785095410728998) (lf 3457325) (lf 3457325))) (node (node (lf 4228112407) (lf 963856087936090140) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 918844281186779208) (lf 14161633475) (lf 14161633475)) (node (lf 129757741859012) (lf 138003608305758) (lf 129757741859012) (lf 129757741859012)) (lf 3506539)) (node (node (lf 88859811120685952352403462) (lf 819749696221659180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 1008922871206723668) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007735) (lf 882780300735184904) (lf 1007735) (lf 1007735)) (lf 100059450884103)))) (node (node (node (node (lf 1204357) (lf 125353654517818) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 7896071249239915102252) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 8412724221582542372950) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 7010501415318493364236) (lf 958565) (lf 958565))) (node (node (lf 7527046280383705464964) (lf 10469212184) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460911) (lf 7896107283534492270646) (lf 12953460911) (lf 12953460911)) (node (lf 53332287348761) (lf 1130491476795719692) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211529) (lf 7969732118148251156512) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233353) (lf 1117010363385823256) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356211743) (lf 7114276922) (lf 35738356211743) (lf 35738356211743)) (node (lf 105784551419033653416149022) (lf 1130514568285077542) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3547567) (lf 972878686393663536) (lf 3547567) (lf 3547567))) (node (node (lf 87045020344130017658339344) (lf 7822320292945868685340) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840311429) (lf 9150593976835685220424) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274569) (lf 7969687068957837836296) (lf 7047274569) (lf 7047274569)) (lf 3391869))) (node (node (node (lf 4630814725) (lf 954875280517398604) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 8412634126500250615852) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 15301640282) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 972878683977744396) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 12214255640) (lf 2214731789) (lf 2214731789)) (node (lf 1515685) (lf 8265105215404137693238) (lf 1515685) (lf 1515685)) (node (lf 119311441764553) (lf 1130500273559961622) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277079) (lf 6494001601647080685604) (lf 3277079) (lf 3277079))) (node (node (lf 86871821664394) (lf 6715389547731715719196) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356260897) (lf 7896107289032050409536) (lf 35738356260897) (lf 35738356260897)) (node (lf 17248821471) (lf 1130507971886301232) (lf 17248821471) (lf 17248821471)) (node (lf 3359063) (lf 882809987549134910) (lf 3359063) (lf 3359063))) (node (node (lf 1008911880453062800) (lf 8486457122796149047324) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15436792002) (lf 116561923440716) (lf 15436792002) (lf 15436792002)) (node (lf 109412288176132714901618730) (lf 738665112659066888) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 123154631229464))) (node (node (node (lf 40133852274697) (lf 9329000538) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062946280693907620) (lf 94565114265644) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510330785989) (lf 1117018059967381604) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007709) (lf 828755799991205910) (lf 1007709) (lf 1007709))) (node (node (lf 1812127763) (lf 1026926274868150296) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 12214681654) (lf 105015642841239) (lf 105015642841239)) (node (lf 52233044189211) (lf 1130511268944838682) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227943) (lf 855774096133701668) (lf 3227943) (lf 3227943))) (node (node (lf 14832378013) (lf 7527091322972686172188) (lf 14832378013) (lf 14832378013)) (node (lf 1153027620231053472) (lf 117660629778496) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15504007363) (lf 138001460822078) (lf 15504007363) (lf 15504007363)) (lf 3514795)) (node (node (lf 6778363941) (lf 123155772080156) (lf 6778363941) (lf 6778363941)) (node (lf 14564270217) (lf 1026932872340865100) (lf 14564270217) (lf 14564270217)) (node (lf 1648378493627121710) (lf 855785093397463048) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 10470121500))) (node (node (node (lf 1663115) (lf 16643981323) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 864791188308705334) (lf 11879702695) (lf 11879702695)) (node (lf 14967054551) (lf 1130491476527284232) (lf 14967054551) (lf 14967054551)) (node (lf 2105537) (lf 6272640667264605274138) (lf 2105537) (lf 2105537))) (node (node (lf 116558702723204) (lf 1026932871938015256) (lf 116558702723204) (lf 116558702723204)) (node (lf 34638576115755) (lf 1008916274136809530) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 1130525562998865952) (lf 6510321741) (lf 6510321741)) (node (lf 3408183) (lf 999900283486847014) (lf 3408183) (lf 3408183))) (node (node (lf 10805829783) (lf 1035913683047759900) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 918844282260521032) (lf 46734412161093) (lf 46734412161093)) (node (lf 129757741613220) (lf 6051162634893771505672) (lf 129757741613220) (lf 129757741613220)) (lf 3342703)) (node (node (lf 126455515504802) (lf 100067101294636) (lf 126455515504802) (lf 126455515504802)) (node (lf 1679437) (lf 8412724220483030745172) (lf 1679437) (lf 1679437)) (node (lf 1007699) (lf 1071931485487693832) (lf 1007699) (lf 1007699)) (lf 918834384642424843)))) (node (node (node (node (lf 1335435) (lf 1138746) (lf 1335435) (lf 1335435)) (node (lf 58827831861283) (lf 9150449846254446313516) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679561) (lf 9150611998930776129622) (lf 1679561) (lf 1679561)) (node (lf 8121147479) (lf 747674510937079820) (lf 8121147479) (lf 8121147479))) (node (node (lf 647185) (lf 918828887084204056) (lf 647185) (lf 647185)) (node (lf 12953460881) (lf 8265060179407863906358) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332425) (lf 1130500272888872972) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 7453250305681208459296) (lf 3178765) (lf 3178765))) (node (node (lf 1261056276323049480) (lf 737304) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 11732417495893935505438) (lf 1117015860944044090) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025162911) (lf 137999850209318) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162443) (lf 882809992917844030) (lf 3162443) (lf 3162443))) (node (node (lf 87046201075363972785569808) (lf 109961632350236) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 8412634141899923931268) (lf 9150611991234194735176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121032777) (lf 828750301493461000) (lf 8121032777) (lf 8121032777)) (lf 3506557))) (node (node (node (lf 13221568645) (lf 112159515033676) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 112161729380396) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916691) (lf 868442) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988130267224) (lf 972854492306014220) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3288604689) (lf 6040272920) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680279) (lf 1026920777310224438) (lf 34638307680279) (lf 34638307680279)) (node (lf 136903762043081) (lf 1130522263792844822) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195163) (lf 747687705076613156) (lf 3195163) (lf 3195163))) (node (node (lf 51129505521691) (lf 7527046286976412385308) (lf 51129505521691) (lf 51129505521691)) (node (lf 1441187618913386528) (lf 109964048269376) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 17248821465) (lf 138000521297968) (lf 17248821465) (lf 17248821465)) (node (lf 3391835) (lf 8191327257303536304202) (lf 3391835) (lf 3391835))) (node (node (lf 2886000675) (lf 8265105201110486532124) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 1008918473160212556) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742765) (lf 7010510420318724866056) (lf 7315742765) (lf 7315742765)) (lf 1138712))) (node (node (node (lf 109960827576452) (lf 1138778) (lf 109960827576452) (lf 109960827576452)) (node (lf 1433647) (lf 1008900881645305900) (lf 1433647) (lf 1433647)) (node (lf 14564368581) (lf 136354877866086) (lf 14564368581) (lf 14564368581)) (node (lf 14020074998952721350716) (lf 972878684648833046) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1269907) (lf 954873077803057176) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651925142) (lf 954868679756480570) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 137999044902938) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 6494019617145101828134) (lf 3457321) (lf 3457321))) (node (node (lf 1302559) (lf 8264961085922410414108) (lf 1302559) (lf 1302559)) (node (lf 5570601027) (lf 8486511185782886891584) (lf 5570601027) (lf 5570601027)) (node (lf 57731139018789) (lf 1130534361507938372) (lf 57731139018789) (lf 57731139018789)) (lf 3457381)) (node (node (lf 11611185285) (lf 9150620974244193681436) (lf 11611185285) (lf 11611185285)) (node (lf 50032947060803) (lf 126457528238156) (lf 50032947060803) (lf 50032947060803)) (node (lf 1958125) (lf 999900281473581064) (lf 1958125) (lf 1958125)) (lf 94564040146955))) (node (node (node (lf 42334217707533) (lf 85765799510040) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819226795) (lf 100061598400566) (lf 12819226795) (lf 12819226795)) (node (lf 14967038163) (lf 1130500272620437512) (lf 14967038163) (lf 14967038163)) (node (lf 3195139) (lf 7453250302382673575962) (lf 3195139) (lf 3195139))) (node (node (lf 84023517438318590189256710) (lf 116554273030168) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124558541550665754) (lf 1035940071326974010) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241755165) (lf 1130496975964553252) (lf 6241755165) (lf 6241755165)) (node (lf 3473723) (lf 999890383721447462) (lf 3473723) (lf 3473723))) (node (node (lf 12819095707) (lf 7379562406379015110684) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 8265096218100487585864) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911075) (lf 7453115184498247565320) (lf 16040911075) (lf 16040911075)) (lf 3539315)) (node (node (lf 2617548809) (lf 954857684640153644) (lf 2617548809) (lf 2617548809)) (node (lf 12249124504285601153092) (lf 123159530176596) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2056439) (lf 675616916899020812) (lf 2056439) (lf 2056439)) (lf 1008906381418037302))))) (node (node (node (node (node (lf 548869) (lf 12214951990) (lf 548869) (lf 548869)) (node (lf 3288637449) (lf 1035922479140782124) (lf 3288637449) (lf 3288637449)) (node (lf 15906480331) (lf 1117009263874359380) (lf 15906480331) (lf 15906480331)) (node (lf 2056403) (lf 6493947545257412608012) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017446539126980612) (lf 963856087935844376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 7379562420672666271798) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 1130522262853320712) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 999900282681540634) (lf 3285391) (lf 3285391))) (node (node (lf 100066162565266) (lf 1117009263874179096) (lf 100066162565266) (lf 100066162565266)) (node (lf 4362575917) (lf 116555346772026) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 1130525563267301412) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 101166479114282) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104918) (lf 8265006121918684200988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311491) (lf 8265105225299742343240) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577781927) (lf 6493929528659879837704) (lf 16577781927) (lf 16577781927)) (lf 3449251))) (node (node (node (lf 873787397950750852) (lf 12885426187) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 96218878664867) (lf 8486403088396713525292) (lf 96218878664867) (lf 96218878664867)) (node (lf 15101141137) (lf 14362165334) (lf 15101141137) (lf 15101141137)) (node (lf 16712130791) (lf 7969759128750899150860) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 1026915279751708696) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 7896161326730020814902) (lf 1466531) (lf 1466531)) (node (lf 66526426865689) (lf 137998105378828) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 101165808025632) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 15033171992) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935550638) (lf 1117019159478976570) (lf 105565935550638) (lf 105565935550638)) (node (lf 1843297) (lf 1130511270018580522) (lf 1843297) (lf 1843297)) (node (lf 3342675) (lf 972885284000301124) (lf 3342675) (lf 3342675))) (node (node (lf 123705863938193) (lf 8412634117704157593628) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503794371) (lf 13422641224) (lf 15503794371) (lf 15503794371)) (node (lf 61030076801067) (lf 6125057697579801018376) (lf 61030076801067) (lf 61030076801067)) (lf 94567328481304))) (node (node (node (lf 1613957) (lf 116557561544788) (lf 1613957) (lf 1613957)) (node (lf 90673421238057828838834188) (lf 9150539918246993887276) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132995625029) (lf 1035951066711900256) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905708208312) (lf 828750302432985110) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10805715081) (lf 475160) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578646) (lf 123157516910646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9150593986187843240136) (lf 1130493676758532122) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3440925) (lf 765702103586127908) (lf 3440925) (lf 3440925))) (node (node (lf 10478164998020239958028) (lf 8412490002516081475612) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 106115288670369) (lf 112163071557696) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 138003608961118) (lf 6913040483) (lf 6913040483)) (lf 3162463)) (node (node (lf 11476983971) (lf 85769021243420) (lf 11476983971) (lf 11476983971)) (node (lf 13490495625) (lf 13690945612) (lf 13490495625) (lf 13490495625)) (node (lf 1941709) (lf 7231889363602151653384) (lf 1941709) (lf 1941709)) (lf 918820095219302428))) (node (node (node (lf 106507) (lf 125353654567012) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 125355869110316) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470487) (lf 138000521404464) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105565) (lf 828750302701420570) (lf 2105565) (lf 2105565))) (node (node (lf 1286291) (lf 109958276907032) (lf 1286291) (lf 1286291)) (node (lf 16711622839) (lf 1035933474257109050) (lf 16711622839) (lf 16711622839)) (node (lf 104576584816600607743361050) (lf 1130500274231050272) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3309867) (lf 7010555472807673069606) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 900805692213379100) (lf 2080595991) (lf 2080595991)) (node (lf 1663171) (lf 126456722931776) (lf 1663171) (lf 1663171)) (node (lf 107598678076773038304034852) (lf 1130525566756962392) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391851)) (node (node (lf 1368103) (lf 819749694074175532) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 8412679184486756958292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941681) (lf 855758702970912776) (lf 1941681) (lf 1941681)) (lf 1116987274916986924)))) (node (node (node (node (lf 548899) (lf 116557561364538) (lf 548899) (lf 548899)) (node (lf 1333122667527847972) (lf 7379562415175108132908) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 13758931085) (lf 117654858448982) (lf 13758931085) (lf 13758931085)) (node (lf 1728691) (lf 6272613637970259607564) (lf 1728691) (lf 1728691))) (node (node (lf 112711552966797) (lf 1035913683047514136) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605713) (lf 8265006136212335362102) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106603545) (lf 1130485979237498892) (lf 48934106603545) (lf 48934106603545)) (node (lf 3514795) (lf 6125057710773940551712) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768329) (lf 1026938369496236056) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244535) (lf 1117010363385823290) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 1130500274633703462) (lf 1826911) (lf 1826911)) (node (lf 3473729) (lf 909820590197129258) (lf 3473729) (lf 3473729))) (node (node (lf 53330676293661) (lf 9150449837458353291292) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377215173) (lf 109958277054536) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274597) (lf 6051225685288554807304) (lf 7047274597) (lf 7047274597)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 109960491778120) (lf 4630585349) (lf 4630585349)) (node (lf 95668988559498) (lf 7822338316140471222316) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728595) (lf 1117015860944044122) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 792710507210866700) (lf 16577781943) (lf 16577781943))) (node (node (lf 95668115996810) (lf 954863182198259736) (lf 95668115996810) (lf 95668115996810)) (node (lf 12416606373) (lf 8486457137089800208438) (lf 12416606373) (lf 12416606373)) (node (lf 66526426767385) (lf 1130493676490096662) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162391) (lf 909815092638990368) (lf 3162391) (lf 3162391))) (node (node (lf 711654513434574986) (lf 136347495776280) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015575691422) (lf 16643981370) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401323098144) (lf 138000118644778) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3473749) (lf 118759604682840) (lf 3473749) (lf 3473749))) (node (node (lf 1008894837821505680) (lf 954848888949997596) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15436677314) (lf 8486457149184428113996) (lf 15436677314) (lf 15436677314)) (node (lf 109412288176133265261609002) (lf 7010501413119470108680) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 112159514787864))) (node (node (node (lf 319495) (lf 14362435670) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 9150548925446248644652) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262509879364) (lf 136354475212896) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007707) (lf 738672809240461334) (lf 1007707) (lf 1007707))) (node (node (lf 1319057) (lf 963875879145439256) (lf 1319057) (lf 1319057)) (node (lf 135802505339063) (lf 9150620988537844842550) (lf 135802505339063) (lf 135802505339063)) (node (lf 1117015867454570696) (lf 1130500273828397082) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3211553) (lf 792723701350400036) (lf 3211553) (lf 3211553))) (node (node (lf 14832345243) (lf 94568469331996) (lf 14832345243) (lf 14832345243)) (node (lf 869299194036617376) (lf 963875879414054976) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504023779) (lf 1130514569895690302) (lf 15504023779) (lf 15504023779)) (lf 3375457)) (node (node (lf 15235113123) (lf 8486511165991677591580) (lf 15235113123) (lf 15235113123)) (node (lf 14564270277) (lf 9150593979034708475980) (lf 14564270277) (lf 14564270277)) (node (lf 15906480301) (lf 7010555456314998652936) (lf 15906480301) (lf 15906480301)) (lf 85771235967004))) (node (node (node (lf 1155211) (lf 136348770959466) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 1116987273641803820) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856315822102) (lf 1130485978969063432) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 17249018081) (lf 6272631660065350516762) (lf 17249018081) (lf 17249018081))) (node (node (lf 14295474309) (lf 963882476215304216) (lf 14295474309) (lf 14295474309)) (node (lf 34638710399019) (lf 918844280247222330) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241869901) (lf 1130514567882424352) (lf 6241869901) (lf 6241869901)) (node (lf 3522861) (lf 882806693175001126) (lf 3522861) (lf 3522861))) (node (node (lf 6375596055) (lf 85767947239452) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 8265060189303468556360) (lf 15235375299) (lf 15235375299)) (node (lf 129757741858980) (lf 1130534363252768862) (lf 129757741858980) (lf 129757741858980)) (lf 3244399)) (node (node (lf 127005875298467) (lf 8412535047308448284716) (lf 127005875298467) (lf 127005875298467)) (node (lf 112163810721930) (lf 116555346821204) (lf 112163810721930) (lf 112163810721930)) (node (lf 974947) (lf 8781532959386884407304) (lf 974947) (lf 974947)) (lf 100064886734902)))) (node (node (node (node (lf 1335429) (lf 9329000506) (lf 1335429) (lf 1335429)) (node (lf 58827026571307) (lf 8265006130714777223212) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 1008923971389489238) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 7969732107153134878732) (lf 958549) (lf 958549))) (node (node (lf 7527046286980976582794) (lf 94561892663320) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 8265042165009354391606) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882121) (lf 1130493675819008012) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 738678306798600224) (lf 3227913) (lf 3227913))) (node (node (lf 1261056276323049494) (lf 14362001432) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 34638576148527) (lf 136347495645242) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393756454942) (lf 1130522264866586662) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195205) (lf 101166881767472) (lf 3195205) (lf 3195205))) (node (node (lf 87046200935750735069642768) (lf 900805693421453340) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182341) (lf 123158724870216) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738633) (lf 6051252706886319079432) (lf 66527500738633) (lf 66527500738633)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 112159514902604) (lf 9463472261) (lf 9463472261)) (node (lf 33538124898341) (lf 8486421102795223040044) (lf 33538124898341) (lf 33538124898341)) (node (lf 102157552558725185994768402) (lf 1117019159478976602) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872496543863466164312) (lf 101164465848332) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3288473613) (lf 105557411708952) (lf 3288473613) (lf 3288473613)) (node (lf 12349489316) (lf 8412679167994082541622) (lf 12349489316) (lf 12349489316)) (node (lf 136903762043093) (lf 138001058545686) (lf 136903762043093) (lf 136903762043093)) (node (lf 3490073) (lf 828753601907441700) (lf 3490073) (lf 3490073))) (node (node (lf 1286173) (lf 774704901707366428) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 8265042170506912530496) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321377) (lf 1130514568956166192) (lf 15101321377) (lf 15101321377)) (node (lf 3424599) (lf 972881980096708670) (lf 3424599) (lf 3424599))) (node (node (lf 1335331) (lf 954848890023739420) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 8265105227498765598796) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 6272640657369000624136) (lf 1941613) (lf 1941613)) (lf 125353654517784))) (node (node (node (lf 4899151881) (lf 136348770959450) (lf 4899151881) (lf 4899151881)) (node (lf 1062946280693907596) (lf 1116987273641672748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14832804051) (lf 15301689444) (lf 14832804051) (lf 14832804051)) (node (lf 1007677) (lf 7453250300183650320406) (lf 1007677) (lf 1007677))) (node (node (lf 5570224147) (lf 105560230330392) (lf 5570224147) (lf 5570224147)) (node (lf 105015642742935) (lf 136351656640566) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133398278171) (lf 1130514567479771162) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260711) (lf 7453367401470543560740) (lf 3260711) (lf 3260711))) (node (node (lf 121506840682637) (lf 7822239228152575868956) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027619828400288) (lf 1008911876090445888) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504007331) (lf 1130534361105285182) (lf 15504007331) (lf 15504007331)) (lf 3375461)) (node (node (lf 11611185315) (lf 9150611967044938924060) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 9150611993433217990732) (lf 1663051) (lf 1663051)) (node (lf 1648378493358686254) (lf 882806691161735176) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 94561892663303))) (node (node (node (lf 1155085) (lf 16644137080) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 918834384642457654) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881943) (lf 1130493675550572552) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248821441) (lf 828753601236353050) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237015) (lf 1117004865827602456) (lf 1237015) (lf 1237015)) (node (lf 34638576115739) (lf 109958276907066) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321693) (lf 137999447556128) (lf 6510321693) (lf 6510321693)) (node (lf 3522871) (lf 101166210678822) (lf 3522871) (lf 3522871))) (node (node (lf 12819112095) (lf 85769020981276) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 9150503904843137646664) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 6272523563778688778248) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 126456052375714) (lf 864785690750566444) (lf 126456052375714) (lf 126456052375714)) (node (lf 42336231399437) (lf 8486511196778003169364) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 6051207673089068548108) (lf 811091) (lf 811091)) (lf 918834388870463542)))) (node (node (node (node (lf 1597579) (lf 918839886428602432) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 105564659515436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1843405) (lf 125358687682646) (lf 1843405) (lf 1843405)) (node (lf 8121147447) (lf 6494019602851450667020) (lf 8121147447) (lf 8121147447))) (node (node (lf 647215) (lf 954857684640038936) (lf 647215) (lf 647215)) (node (lf 864788446912544912) (lf 8412634131997808754742) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 138001058463756) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 828759099197227040) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 1026943867054456856) (lf 1269787) (lf 1269787)) (node (lf 11732417495893667069982) (lf 15033172026) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15034212566) (lf 1130534359494672422) (lf 15034212566) (lf 15034212566)) (node (lf 3195211) (lf 972881985465417790) (lf 3195211) (lf 3195211))) (node (node (lf 106113677910173) (lf 7822338307344378200092) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670170696942895236) (lf 125357748158536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030211084363) (lf 7010483398720960593928) (lf 61030211084363) (lf 61030211084363)) (lf 3539325))) (node (node (node (lf 1155205) (lf 1117004867103031372) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 7896161321232462676012) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 16643981402) (lf 14430134467) (lf 14430134467)) (node (lf 136905775325369) (lf 6051225692985136201750) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9731940489) (lf 123151745237016) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 1116992771199811638) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493385) (lf 1130525562327777302) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244315) (lf 6494019616045590200356) (lf 3244315) (lf 3244315))) (node (node (lf 51129505521677) (lf 7822194192156302082076) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691389105) (lf 7896125303430559924288) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101272225) (lf 1130534360165761072) (lf 15101272225) (lf 15101272225)) (node (lf 3440987) (lf 972888577166475338) (lf 3440987) (lf 3440987))) (node (node (lf 11208532131) (lf 8412679153700431380508) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745161) (lf 1026932871938129996) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693645) (lf 7969741112153366380552) (lf 7315693645) (lf 7315693645)) (lf 819740903416971292))) (node (node (node (lf 109960827576452) (lf 1026943869671735392) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719403) (lf 9150593961442522431532) (lf 3288719403) (lf 3288719403)) (node (lf 14832804037) (lf 16643981418) (lf 14832804037) (lf 14832804037)) (node (lf 2105595) (lf 999900282413105174) (lf 2105595) (lf 2105595))) (node (node (lf 1466515) (lf 963880277192015896) (lf 1466515) (lf 1466515)) (node (lf 9076626847213796245654) (lf 963875879145439290) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 1130534358689366042) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522857) (lf 828755801064947750) (lf 3522857) (lf 3522857))) (node (node (lf 2214846491) (lf 8412535038512355262492) (lf 2214846491) (lf 2214846491)) (node (lf 1614019) (lf 1008911876761583680) (lf 1614019) (lf 1614019)) (node (lf 107598678076773038304280644) (lf 1130522267282505802) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506533)) (node (node (lf 15369347237) (lf 126454307012636) (lf 15369347237) (lf 15369347237)) (node (lf 58829040083011) (lf 1117004865827848268) (lf 58829040083011) (lf 58829040083011)) (node (lf 16040960177) (lf 101164197412872) (lf 16040960177) (lf 16040960177)) (lf 94567328858156))) (node (node (node (lf 42334217674757) (lf 864776894657298456) (lf 42334217674757) (lf 42334217674757)) (node (lf 16040452267) (lf 1026920777309962294) (lf 16040452267) (lf 16040452267)) (node (lf 14430134423) (lf 138001058430984) (lf 14430134423) (lf 14430134423)) (node (lf 3219847) (lf 765696606027989018) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546408279848181766) (lf 1008922871206674456) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 94905178115550791936065562) (lf 112157300195386) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 105180088500219139439820828) (lf 1130500274499485732) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3506491) (lf 7969786166841337839658) (lf 3506491) (lf 3506491))) (node (node (lf 14966579355) (lf 7527136358968959959068) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 954873079279550536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 7969624018563054534664) (lf 131407143526567) (lf 131407143526567)) (lf 3252619)) (node (node (lf 7046750245) (lf 963864884029112364) (lf 7046750245) (lf 7046750245)) (node (lf 100344827939107644646129676) (lf 8486529211176512684116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023651) (lf 5903651734897633214476) (lf 2023651) (lf 2023651)) (lf 1026920779927552054))))) (node (node (node (node (node (lf 548871) (lf 105557411708935) (lf 548871) (lf 548871)) (node (lf 7046832165) (lf 94565114003500) (lf 7046832165) (lf 7046832165)) (node (lf 13758980237) (lf 14227947604) (lf 13758980237) (lf 13758980237)) (node (lf 2056371) (lf 828747003226963980) (lf 2056371) (lf 2056371))) (node (node (lf 95118293082253) (lf 85767946993688) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 7527136373262611120182) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 1130525561388253192) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293443) (lf 101165405372442) (lf 3293443) (lf 3293443))) (node (node (lf 117658348609682) (lf 14227767320) (lf 117658348609682) (lf 117658348609682)) (node (lf 4362575901) (lf 14227767354) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 137999715991588) (lf 14832803997) (lf 14832803997)) (node (lf 3375425) (lf 7453340383171314171946) (lf 3375425) (lf 3375425))) (node (node (lf 1318945) (lf 8412580074508629049372) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 8412679177889687191624) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 828744803935240200) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473785))) (node (node (node (lf 1089541) (lf 109960491647048) (lf 1089541) (lf 1089541)) (node (lf 783720904639398026) (lf 900814490588217388) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1646737) (lf 136353804124246) (lf 1646737) (lf 1646737)) (node (lf 16712130775) (lf 765688909446594572) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302667) (lf 1035922479140667416) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 954863182601158710) (lf 1466515) (lf 1466515)) (node (lf 66526963769417) (lf 1130534357749841932) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 855771897110446112) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 1117018059967332376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935550622) (lf 15435874362) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690018337) (lf 1130514568553513002) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375445) (lf 999906881764573252) (lf 3375445) (lf 3375445))) (node (node (lf 123708011454621) (lf 918820093004709916) (lf 123708011454621) (lf 123708011454621)) (node (lf 15503909065) (lf 136352864600136) (lf 15503909065) (lf 15503909065)) (node (lf 61030076604459) (lf 6272631650169745866760) (lf 61030076604459) (lf 61030076604459)) (lf 100064886702104))) (node (node (node (lf 13221798021) (lf 14227767307) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307602444) (lf 116559775957036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400632900) (lf 126458870415456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140754200232120) (lf 720658410730946582) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 11879456905) (lf 900825483422728216) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 1026920777712959542) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008925627905638600) (lf 1130494776270176282) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3490077) (lf 828759099465662500) (lf 3490077) (lf 3490077))) (node (node (lf 10805813403) (lf 8486276978811053899804) (lf 10805813403) (lf 10805813403)) (node (lf 141300197695665) (lf 8265096213702441074752) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181475939) (lf 16845832296) (lf 7181475939) (lf 7181475939)) (lf 3244383)) (node (node (lf 12013854883) (lf 1116978477548650524) (lf 12013854883) (lf 12013854883)) (node (lf 1777865) (lf 8412724216084984234060) (lf 1777865) (lf 1777865)) (node (lf 1941677) (lf 7969759126551875895304) (lf 1941677) (lf 1941677)) (lf 85771235835932))) (node (node (node (lf 221195) (lf 15301640203) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 1035922479409578028) (lf 4228243499) (lf 4228243499)) (node (lf 65427317907479) (lf 138002266234954) (lf 65427317907479) (lf 65427317907479)) (node (lf 1941725) (lf 7453205266386399789082) (lf 1941725) (lf 1941725))) (node (node (lf 14295474323) (lf 1117002666804314136) (lf 14295474323) (lf 14295474323)) (node (lf 136902151184567) (lf 105560230330426) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 138001058627616) (lf 1810525) (lf 1810525)) (node (lf 3326251) (lf 7969786164642314584102) (lf 3326251) (lf 3326251))) (node (node (lf 4228112411) (lf 918820090991296540) (lf 4228112411) (lf 4228112411)) (node (lf 1728707) (lf 12885770304) (lf 1728707) (lf 1728707)) (node (lf 125909316706469) (lf 138003205652568) (lf 125909316706469) (lf 125909316706469)) (lf 3441003)) (node (node (lf 3691307043) (lf 7084369473998944649260) (lf 3691307043) (lf 3691307043)) (node (lf 99740291179273090748661770) (lf 9150548947436481200212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105521) (lf 7453367386077380771848) (lf 2105521) (lf 2105521)) (lf 11543085067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328869434) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122666856742920) (lf 7527136367765052981292) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 14832738445) (lf 1117010363385856086) (lf 14832738445) (lf 14832738445)) (node (lf 1126035161941164210) (lf 7453205258689818394636) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 6346382602072256233604) (lf 85769020735512) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 8412580088802280210486) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287348809) (lf 1130488178260787212) (lf 53332287348809) (lf 53332287348809)) (node (lf 3547567) (lf 6272631663363885400096) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233367) (lf 1035945568885194776) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356244527) (lf 14362001466) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034775) (lf 138001058676774) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506497) (lf 972870984980430890) (lf 3506497) (lf 3506497))) (node (node (lf 35736342700049) (lf 105563585773596) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907571875973) (lf 1117002666804461640) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755017) (lf 6272586614173472079880) (lf 66527500755017) (lf 66527500755017)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 13422362635) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 918828888023990316) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 15033172058) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 855785093665898508) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 963870381587218456) (lf 1187857) (lf 1187857)) (node (lf 1515699) (lf 116560447045686) (lf 1515699) (lf 1515699)) (node (lf 103972048137830297584173080) (lf 1130494776001740822) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3211543) (lf 972865487422292000) (lf 3211543) (lf 3211543))) (node (node (lf 86871888846986) (lf 868376) (lf 86871888846986) (lf 86871888846986)) (node (lf 1581121) (lf 7527172407557188288576) (lf 1581121) (lf 1581121)) (node (lf 15101321437) (lf 1130534359763107882) (lf 15101321437) (lf 15101321437)) (node (lf 3490133) (lf 122058139566174) (lf 3490133) (lf 3490133))) (node (node (lf 1008911880453079196) (lf 8265096193911231774748) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126458200129730) (lf 954875278302806092) (lf 126458200129730) (lf 126458200129730)) (node (lf 109412288176133265261412394) (lf 7231862342004387381256) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 116557561364504))) (node (node (node (lf 1122313) (lf 123154631229530) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 117659287601196) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308438262711230532) (lf 9150621013826612281444) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1007675) (lf 828753600967917590) (lf 1007675) (lf 1007675))) (node (node (lf 1450129) (lf 105559156588568) (lf 1450129) (lf 1450129)) (node (lf 101717107859607) (lf 126456051843126) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867454554312) (lf 138001058578458) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244321) (lf 855785095276511268) (lf 3244321) (lf 3244321))) (node (node (lf 121506572230797) (lf 819740897981153308) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231119024) (lf 8265105220901695832128) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789635) (lf 1130522266477199422) (lf 15369789635) (lf 15369789635)) (lf 3408225)) (node (node (lf 8338730055520019054755) (lf 1008892085552283676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495625) (lf 123158993305676) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 7969786148149640167432) (lf 1957999) (lf 1957999)) (lf 1116978478823964700))) (node (node (node (lf 1269899) (lf 868363) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 11543593004) (lf 7449600047) (lf 7449600047)) (node (lf 14564384979) (lf 1130488177992351752) (lf 14564384979) (lf 14564384979)) (node (lf 17249018049) (lf 6493992588950267789338) (lf 17249018049) (lf 17249018049))) (node (node (lf 1745053) (lf 112156226453528) (lf 1745053) (lf 1745053)) (node (lf 34638710399003) (lf 963880277192015930) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241869853) (lf 972865488294707232) (lf 6241869853) (lf 6241869853)) (node (lf 3309873) (lf 909828290939273254) (lf 3309873) (lf 3309873))) (node (node (lf 6375858207) (lf 1008892084880883740) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 8412634141893413404744) (lf 1613893) (lf 1613893)) (node (lf 125909249589412) (lf 138004682096744) (lf 125909249589412) (lf 125909249589412)) (lf 3285391)) (node (node (lf 127005875364007) (lf 819749697295401004) (lf 127005875364007) (lf 127005875364007)) (node (lf 13691871370) (lf 1117009263874228308) (lf 13691871370) (lf 13691871370)) (node (lf 974931) (lf 909801898499457032) (lf 974931) (lf 974931)) (lf 864791193341919286)))) (node (node (node (node (lf 1597573) (lf 136348770959418) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 8412580083304722071596) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 9150593984532266614870) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 738667311682322444) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 864785690750451736) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460909) (lf 109963377180726) (lf 12953460909) (lf 12953460909)) (node (lf 48934106505241) (lf 1130494775330652172) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260681) (lf 828753601639006240) (lf 3260681) (lf 3260681))) (node (node (lf 1261056275853262856) (lf 123151745499160) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 34638576148511) (lf 737338) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913153249393488019486) (lf 1130525563401519142) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3342661) (lf 855780693203468336) (lf 3342661) (lf 3342661))) (node (node (lf 87046201075363972919820304) (lf 8265042150715703230492) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172896167502018) (lf 8486529204579442917448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121032805) (lf 6125039683181291503624) (lf 8121032805) (lf 8121032805)) (lf 3441021))) (node (node (node (lf 1122437) (lf 1008918476045942860) (lf 1122437) (lf 1122437)) (node (lf 24741897609229) (lf 918828889097732140) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 15435874394) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988264583272) (lf 7453340366678639755276) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214731785) (lf 112155286781976) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 8486466144289054965814) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 1130507970141470742) (lf 123709622509769) (lf 123709622509769)) (node (lf 3522841) (lf 7010510435711887654948) (lf 3522841) (lf 3522841))) (node (node (lf 18143888236557) (lf 7084324429206577840156) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047702576) (lf 900825485704495168) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305049) (lf 1130522265537675312) (lf 15101305049) (lf 15101305049)) (node (lf 3227993) (lf 909834883848290372) (lf 3227993) (lf 3227993))) (node (node (lf 2617548835) (lf 9150539909450900865052) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 9150548943038434689100) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742821) (lf 6494001586253917896712) (lf 7315742821) (lf 7315742821)) (lf 9329000472))) (node (node (node (lf 79791760533807327459983364) (lf 737287) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062944631225090188) (lf 11543461932) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916741) (lf 136354743648356) (lf 14295916741) (lf 14295916741)) (node (lf 893021) (lf 8191120063133374562326) (lf 893021) (lf 893021))) (node (node (lf 5570256915) (lf 12885426200) (lf 5570256915) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 900825483422728250) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398212635) (lf 1130522264061280282) (lf 51133398212635) (lf 51133398212635)) (node (lf 3309863) (lf 882795693897973796) (lf 3309863) (lf 3309863))) (node (node (lf 14832345229) (lf 7896026204447548293148) (lf 14832345229) (lf 14832345229)) (node (lf 1597507) (lf 12885639232) (lf 1597507) (lf 1597507)) (node (lf 1035953273856082082) (lf 1130514570298343492) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391845)) (node (node (lf 125905692565667) (lf 125354795368476) (lf 125905692565667) (lf 125905692565667)) (node (lf 50033081294923) (lf 125358016593996) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911023) (lf 909828288926007304) (lf 16040911023) (lf 16040911023)) (lf 94567328596012))) (node (node (node (lf 24740152582149) (lf 774704900767711256) (lf 24740152582149) (lf 24740152582149)) (node (lf 16040468655) (lf 954863182198292534) (lf 16040468655) (lf 16040468655)) (node (lf 16577667287) (lf 1130494775062216712) (lf 16577667287) (lf 16577667287)) (node (lf 3162371) (lf 6494019610548032061466) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 13690830872) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576050203) (lf 13422362682) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 1130534359092019232) (lf 6241820749) (lf 6241820749)) (node (lf 3359035) (lf 855775195645329446) (lf 3359035) (lf 3359035))) (node (node (lf 14966595743) (lf 1116978477548388380) (lf 14966595743) (lf 14966595743)) (node (lf 55531042054213) (lf 112163608428616) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012188368994) (lf 6493884492663606050824) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3359091)) (node (node (lf 126456052433063) (lf 900814488306401324) (lf 126456052433063) (lf 126456052433063)) (node (lf 51132458688525) (lf 1008922871877861460) (lf 51132458688525) (lf 51132458688525)) (node (lf 679987) (lf 6272568601973985820684) (lf 679987) (lf 679987)) (lf 954863185889493046)))) (node (node (node (node (lf 1335443) (lf 954868683447631936) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 7527172396562072010796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101173905) (lf 9150621006130030886998) (lf 15101173905) (lf 15101173905)) (node (lf 7986798679) (lf 828755799320117260) (lf 7986798679) (lf 7986798679))) (node (node (lf 81605370723245044590002182) (lf 963864884028997656) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 8486421108292781178934) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 1130507969470382092) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 855785095008075808) (lf 3244301) (lf 3244301))) (node (node (lf 50029725442067) (lf 1035951066443415576) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732412989545260630046) (lf 125351439925306) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15034212510) (lf 1130500274902138922) (lf 15034212510) (lf 15034212510)) (node (lf 3260747) (lf 999903583229689918) (lf 3260747) (lf 3260747))) (node (node (lf 123705863954589) (lf 7896125283639350624284) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172895966150788) (lf 9150620998433449492552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030211084331) (lf 7231844327605877866504) (lf 61030211084331) (lf 61030211084331)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 116557561413716) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350157) (lf 954857685043019820) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134419) (lf 8486529217773582450784) (lf 14430134419) (lf 14430134419)) (node (lf 140754200477912) (lf 828747003898052630) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10805715085) (lf 125351036928024) (lf 10805715085) (lf 10805715085)) (node (lf 65425170161703) (lf 12214550582) (lf 65425170161703) (lf 65425170161703)) (node (lf 136904298930389) (lf 137998776467478) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277083) (lf 7010528450110397169700) (lf 3277083) (lf 3277083))) (node (node (lf 10478164998020239958042) (lf 7895981168451274506268) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 106115691389089) (lf 8265060184905422045248) (lf 106115691389089) (lf 106115691389089)) (node (lf 17248821409) (lf 138001461477438) (lf 17248821409) (lf 17248821409)) (node (lf 3473755) (lf 999917871512141912) (lf 3473755) (lf 3473755))) (node (node (lf 11476967587) (lf 9150548916650155622428) (lf 11476967587) (lf 11476967587)) (node (lf 12101532535098123517960) (lf 1035940071327088716) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7315693613) (lf 747672311913824264) (lf 7315693613) (lf 7315693613)) (lf 85771235573788))) (node (node (node (lf 13422895236) (lf 123154631311456) (lf 13422895236) (lf 13422895236)) (node (lf 3288719399) (lf 123156845821996) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573217476) (lf 137998776573974) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056429) (lf 101165136936982) (lf 2056429) (lf 2056429))) (node (node (lf 1728659) (lf 109957203165208) (lf 1728659) (lf 1728659)) (node (lf 9076653869361651826838) (lf 105559156588602) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961290) (lf 1130493677161185312) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195179) (lf 7453250308979743342630) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 819740901202378780) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 9150593972437638709312) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 1130525565817438282) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3539301)) (node (node (lf 125905692565637) (lf 1116978477548781596) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 13691076684) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105583) (lf 7231979435594699227144) (lf 2105583) (lf 2105583)) (lf 1008900883859898412))) (node (node (node (lf 42334217805837) (lf 900805692213133336) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 100062672142390) (lf 12819226791) (lf 12819226791)) (node (lf 16577716439) (lf 1130507969201946632) (lf 16577716439) (lf 16577716439)) (node (lf 3227907) (lf 828759098794573850) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279781031942) (lf 1026937269984591896) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575931) (lf 13690830906) (lf 4362575931) (lf 4362575931)) (node (lf 15101305045) (lf 138001058660388) (lf 15101305045) (lf 15101305045)) (node (lf 3522875) (lf 792726999885283370) (lf 3522875) (lf 3522875))) (node (node (lf 12819095703) (lf 7822284264148849655836) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853827) (lf 9150539933640156676168) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007335) (lf 5682272789415183171592) (lf 15504007335) (lf 15504007335)) (lf 3375481)) (node (node (lf 3288653833) (lf 94564040261676) (lf 3288653833) (lf 3288653833)) (node (lf 12249124504285601103884) (lf 9150611997831264501844) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2023635) (lf 6051225687487578062860) (lf 2023635) (lf 2023635)) (lf 1035927979182309430))))))
set_option maxRecDepth 524288 in
private def p31341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197c13f806d2056094c10c8015003e008c803902d0146056c0c181750126023c1f883f3026a001c0bf8326800f007c80381b5002a197c13f902b04a601a413490190096001c5298ccd1a7234d4069841709b6169c1f49013024d294e10282310cfa0164641467d84d201a420a85a714a6087c36f867d0d4a027c05d8cc309b633ca003ccfd198a337c6828d0301a602ec003502d84fe0cb41648d4900b233fc698820518f9406632f827f2056094c7f4832d05920b5465a4fe9803e401c011818302fe0fc46598cad195232e465e82310b4e136c5294327864e32c27e9c2c90569352632e80a3017e3f4a193cce31a3e332c6958d270176098c03380d3000f105c26d80068433197c7f4821900da0c9c80c827f1a92094c815c1c50459352680c90251a9140a61e0839a9ab706e4034840d080e356c6b1803306b2003a813c32f0325409619e902385920c9280cc3271a12086480c8d1d03f63fdc64546bf865e0adc192432784323fa41278d3d007e40641938d1d03fe1afa193c27f037a0c9c0f8501d84fe0b727fec151035505260a4812e9fd707fc69e46bf80b2322a10cc219014e3ff210ccca71fd2406c80a8cf7016609d403286610cbe407469782570d7e3ff40c1817f02f635b46608cdd02b204dc10c810d20450866069804b1fc63fac805809f04ca34740f882b701f21abc33e86bb024a08644f04ffd9fd2406c13a8ffca047322c810c0431f311afe7f4901b04ea1afc7fecffd06511afe6538fe92036405467b801f200e337409b901d1a5e197c12b81bd1a3a0994026802301663fac032818302fe0fc46b68cc11ac63f8c06984db0d7d407e3c786baa03b329c7f4901b202a33dc0598feb04ea01941178249045a342400f8023005e401c66e813701021a6c33c86b9203a0ca40c1817f07e235b46608d6301a6136c093501d9fd23ff480dc65f04aa0964038827b0e3d40667f4865f0142028c0528329052a030c12a901784b21c7e0df822c8d7f049c04f86bb0d0b1e3c3524007824e1aec35f867d0d0a1a9438f809f000e0f9280ac17504ea0d041944fe99fd23522809c6bf0ede1c7a805c0d30096402a7eac65d1fa904be037812e9fcf3f9c09b806d194d4046051829ca01f05d419f8328a01b034c04f900b8d461a9435386790cfa1a0436586bb0d620654093850f01f540260ff8d1ca00f05ec7e5500581b20412800c6b30ede1b527f8c6ad0f1a1a427f4d00520020b8c7f48ff31a5e0ca4051829d1fe140167f48ff31a5e09d47f850019fd23fcc6978325067a3fc669e8231056634227f4cfe9200235241718ff1065940067f48ff106513fa68008fe89fe3029413f82751a3a34f40ff81f91916342401c80589fd31f747f880a3030605fc0bd81751ada330466e80d31fd23f82801c3c900b540060c1817b1ada33747ffc4db1fc13ff619e8d489fe701c47f94ffb880e0fba7fcc07307e13fde01a80588ecb1e543b24ff5859604127f9c27b04513fc67f58cf71fe233740b28cc11a920b2c19f83249fe33fac67b815b1fdf01bc7f6c147025d0f461e8805e9fd7056c0ae815f19ba3304070c06f01c204ca7f4ccdd19ee3f9c7f180670cc2136c4a0812702b21afc01e80930d0a0fcc38f83e506b210346ad4fe7826a04dc6538fe5807a023a7f1c4131fc33e4c6b14fdf814602941964fdd84fe3f6e0de81f09fb309fc7ebc1bd03e53f5605280c71fa70d541944fd180760f3a7e7c0bd00b93f363308605071a117a7e5c06f02653f2625688aa864f0b246a44325864e02ac1924fc7850617621c4c3890deb141422f468f8d1e1bd27e2c1c70392183a044c509011118e6224872f0c721a3634687888e0f1c1c19c4fc38c32163c31a4fc1824204fa7d5cfab0ded3efe31482e50c853ef6314866f05ce190a7ddc7510d1a1c3c19c4fb98cd618fa7dbc1c100493ed638386f18f3e1bc27d9c6110c713ec607b82c48e571e1439547398e721e7c36046b58d1a1ad27d7c7410ea61bf27d6c79f0e713eae3cf877e9f53032c14e4fa78e4e1cce3cf87329f4b0a6c14980ac8113068c04481589f47188c24980f708d13e8613c82269f3f15ac333845e9f3b1854244842f088d3e6e009802107313e6606380589f2f199427f81af035a05d41a74f9586ca0fb27c9c07306ca0fc27c8c3ad0c560eaa7c7c0c500b53e363b786b29f17184c2b281c38cb61d643c28796838307040e1860e9f1318fc312862707653e1e06683d387a6016a220c0df08813e162fe860909053e0e33786469f0318943224f7f818a01623a2c78d0e8906ce06c80f2835f06cc05181ae9efb130c32343ed80e60fb27bdc53f0a7219a2299c5330a5e19a27bccc8309b6321a7bbc4830c563dd2200c07306be10027bac3c11ee70d741d64f7182ee14d428f4f6f87920eb21e7c0c9079e016a200c40107d93db61e483aa9ed710f421f860d1ed33d9415a4f678cb60cdc3c987950e113d960f081d900493d8e30e84ab0c713d863028f5f8a1219a27aec4ed0c9a0f7c2dc84df0cb61ce47adc79f0f213d6632685b907be16ba7abc6110c6e157c7aac7810eaf1e543ab4f5384823d4632d86eb0eea1e627a7c5cd1e9b14043344f4b8c9a13b41ef84e49e93184430d84990c713d1e308861d0c7110ee21c843b00493d1632782a1061a0bfc17c4f4383d2083231ac6110c69) (ReplayFast.packedGroup 6 0xacc65650c98dee434466690c9198641bc63781ff199e331c1678ca9021a24ba864d0c920e231ba85dcccd040a42ea868d0ab219f31bc864d0c919b5433666290cb8182093c14e50c9841242ee85d8ccea18f01b4060824f208943163c1870aa187071413c822c8d0f1b94007874b0d0d430613981f0a17f18dc859c65b0f021e543c946db8eea1b6a37bc6f7216601bc070909301b604c47e58147015624bc85a90bf2182043402a8ad301ee0af46128ba519c20e9c0fb50c18cba429c852830b06a6197c6358ad3057a31dc858902b18ea31e412b823714dd42fe6788cbb18da01541e38ba4a17b1dbc3544cf199e232ac0898c6c99e304440878c72997732ec678810d190942ce37b90a7214a0c2c32e90b3195224bc85e8c6f006e016406380c506a542f60868ccf19860d14666820521770acc66250b58146294a859c0d9020a042405181730302336485990b4a173178c66e50b59986312c293847919ad42ce330865d0a8212dc0308c6f125e01545d246398c2210c425284eb0c711a36346872ea16309cc7ed50ad867a0c9237bc6f7165505b60b68d0c8e771e5439d46f78dee2d9c43890ad125e42cc668833f1fbe42c4661810d14a631ba859c0db20a604c47e590b3028e03ac0518ce900b2043463f50ada15a34fa37bc64905fe2b4c15082fb0dee1e7c3a6832f064a34fc85980f519a217ec30282eb216a143449780f71876309424184b5090a12e46038c4b09d642de0c8852ca16b01bc6a8817d01b604ca383c6f70f3e1c1a3c1c7850f0542ce66880e1196d42c633c90afa0a632a2394c7950e5142b68298ccea157031c52950a9845a348a853c32f2147428c59550a595ce428e569830d16cd42860d38352a13f353420a8d54a13701bc84d509d82f60cb284dc22b0452007c0558fca829305c40a450998b123d5a84bd02d06a903860bc80e0a12701bc849509580de00a464f909381b6052c098502d817e40b2848c40d0125421e66585a719a91a061439087000e1a048484fd5814603147ea50878d02421c848cd0f03f207fc67f8c7d211700e48354f799ef231ba843c2832107160c2ec500f84ba097c6854681a10e1a04164906f18ee08141598cf88d03421c143816d21060a0c807908d209e3fcc8178325065a0cbc0c1908b195e342c3408d1700960974147908f8826418a845c1f1002a06f4835908b19120814683508d82fe0b2c1965083850e05b4141817b2105422e103820b056631d27f2c0a3014e3f92844c0bb1925421e83790849feb05fc7fa5085856641d2841d0830659413e8278ca902ba32aa83ec28720f941ce04f86850dbd4136839904d1931420e1718328a0fb41bc83e5081882a3e4c650907f87923f3e01a8fcea0fb05b40ff8201191141ee7c98d26a0f300a40415077817202d4635507583f207fc63a5073847a08cc67d5071818a294a837c03720d7032402c50698d9e41863be8694a0bb3e4c641416d82da19e60bf82cb200905b600390190d0232bc33c815f02da4184670501980c6019c0348cc71a1605ec80c4681815e417233cc007195e415c025821920ca098c04f86a30d4e19e434086cb0d6241a4685906b19c205d4807833f014a0c9415b905f08c2148c0d88d1708c614f468a506ba0d604340878c771a2a41b601b83cb00bd41ae82b804b01f203ec15b8461064a0cbc0cc85250a3a345c2878c3b1f26169c689506980e209ec114822d203600540df8cf9040a31dc833c0bd00b1419620a90639f26344a830cf711a2d417e025809f206e03fa82ec0b9016a31dc7fb8c96a0af03440699056a0b71e7c37b5059819a14f40d85057a00e331a82ac0bb017231ca829c17b20a3036c7e5504f82be05946614c0d88c63032826c23119293e3e01b8f8ea097181c2fd8175201e0b7419650498f1e1a727adc5f90cb63d6c3bb50479a62328a822c03f011d410e3c786dea083069c1aa503f82ba04dc04f8083207b1a8c3c6869aa06b01b401a808e80b700dc02d4ffb80da3fea819c65d0c0e17ec16e8355064940667e5827b003e08b2698c4810a450c9e20a8f931a69001e003901b1fe608641938d311a41352635880f89a630864003832704fe19740348d311a920d541928329056e0b54051815b030605ec65a8a53203135266988219000e0c9c80d827f02ea352464e428f851e027a6a4c2331a923fa606680ac9a9301cc3f185a71a8134c610c8007064e34c2529c03700b119f603980ac864f406c7f9827f0cc20b248078fdf065a07c4053815b030605ec00a8023036a06f40ac83f1064e19f46728ccd193633f468f8d391a6a04dc26d8237128119f60258d4914a619f411882331929294e0258a531a0535263308159193233ec6658ce31a4e34ac11e813709b62502193c17f014e3fcc7f48cb0800f09fc00381bd064e001c13f82190cba3524819815b030605fc0bd817506aa0c9415b9034a07740dc04f50398efa1ac281ac06d205634c481a803f00b140de358877d0d4d40d68178cb5203331f402582630172339c6679019021a034c3548f8d01f11a263448c7ca06709fc6a486ef80da02b2344c20b1a8d0a3e355828f0d121bba818c5a7197140be0338069199540b603681511fc93f4e3c686ac800f001c13f86071fa607c2806c04b2019406665a8d450096105c04f501384fe0c9e16481f0800f)) (q (ReplayFast.packedGroup 6 0x449c8948d0b213608b4117801f004604c41f881351a2601ac34e8335157e343488b824b0ede325c35080808d3b0434893814903261b443b786a12126020464b4215815643c4896869d2246085234ec06900ca01ac64c8ffb1a4d08568788d6f221205c40bd815b009208546918ce3016e0434813809f0d4e1a743be80011a91409e878826f04c234bc2f18d1e8d3b44240b890f119c6043405b817b1a4644b46b7815b014602ac05380490d461a9c3c6877d0d361b2c35880f9220e034419783350262347c09a829d222608bc0404215a21205c40bd815b014e012434e8215021a339c67490eb04ce00a406d809f02621a8c09a878d0d36020411b90d2842b1a746b7910902f6056c02482150002425407c82672075085634e8d6f221205ec0ad80ab014e012410a8131003e034407c86b30ede1aa404f826704d207cc2c18d548d3b05c402780b720aa02c48138ce4842b05c40278215223e05ec10a912f026a44b46b7811d1fda056c024809f0d52444c3b7869d0e0608cc10b831f1a6544be133825d1a650856896817b02b6012410a90272226027c13382690bc63552889cd6f221205c4354876f21d6445c48d50eba126324a813c11d1fda05c405b8c931ff6444c6764215826a43c408e8fed02e205ec0ad80490cba01d4058869d045e085411b809f0d461e3436590d9204e1a7e15983508d3b02c46b7910902f6056c024808121d61a7c34e83b50efa1e3c35886a501fa027c230826704d235542c183b0a25b43c46b7910902e205f40bd815b014602ac05380491aa233cc69580b7021a01a4133912d013e1a8c353878d0efa1a6c36586b1220e03e4197833501a2000469c8131053a04d4849822f0102328a896c17d221b4434895cf931abd44360558415210635b26b7cd6f02fa0adc8858d17221a34141048d6a9adf4424885817102f6056c05580a7009235bc0a48d1119c2043484791272252342c84d822d045e007c01181bf02620fc467c81351a2601ac895878f0d3a020464b824b040a3432895c6a50d9a027c1888192a253442c08e8fed1f26344c2d38d1d1a36082c2f18d0ca24f00a48498c96a24b012401683bb00ad448e20b90831fc544861378d2ea227169c2f18cf69adf0adc0558d6f22263f6c88ecf931a05444e6b782b70156029c0f8802307e208246b04d6fa1e20adc08e8fed1ade169c886911199f60824696510d81563f6a6b7c2b7015607c40fb81bd0b0634241048d6ea213038488482b7197e444c1058cb2a21303840be8cbd221205ec65b910b195e43c4658826702e232ac05b815b009201a404f86a90ede1c0c8868cb3066a0c72886c0e102fa32f4884817b196e442c65790f11962099c0b88cab016e056c0248069013e1aac3a587710156444465681bd03e615d42ea910ca2230384888511381c2442c65790b1195a44461048cbea21704747f6817102fa05ec070815b0156029c02486070bf607941709111222632ac65b8cbd016e09ac884911d2216424c04f8c8d0d4600a43c6869b03f632b41248cb101b604c409a8081042e2a0a88ec0e1222607fc659511382e2013c889911d223f02dc82a8ce4a23b444c88880e102f6181c2fd81e505c204747f6817102fa056c055804903fe07ec69c8ce521f2440c3b79117157d446e20b8fe2a22702ac0b881fb0406444c88880e102f6181c2fd81e505c204747f6817d02b6012468391030ede2afc0b8817d19ea445c6b551199f2633b288bc6d10d66056c0538049021a03e407e80d10a1e04c409a81949a0f341c1248d2ca22b338c1248cdea22702dc67a510782b6029c024810d01f2064c0689106a22305ec88882bd0406354a888c17b01c244440ff9104a22303840be8cbd221205ec65b826b02e232ac05b811d1fda056c05580a70092442c04f86a30f1a1a6c8498c8d0052036c0988135010602041f9822f07de426c65c910f9962169c886c5e31981442e03480651962092c646510988263e4c65c5107826a04c2882cd33057a32ca813c15b014602ac32f825719be409c14e510384ca06ec03486a90daa027c0f585750ba217647f18d6ca20309d484e50ff81a6059403482f7057a049487390390d7943f68538ae69fdf05c47f74685801e027c342867aa1f705cc80246e58d5608743a586e4a1f333f468f871f80e21c7a87bc2cb215943d687a8cdc849306fc1244475830211d408350f585ee34ba125c06d049608a281ed03d013d052605b80b119c2052464b50f39a3e0bdc69950f180e2430a877c135026e431c64e424980e2092411550ed850217a2809c1bd202532ee6788cbaa1d70124058808100ae43a6830869ea1cf034c07c50e589d210cc28784e0a1c3032c87050e382f609d419450e182e2038403786070bf6405417090df84e602b286ec0690439436e85e809ea1b309cc14e80a320a140ae182828b06753fb6864806f205605c47f650d78cbe096412b90af84e208b2815c6f720560b8c85746f98f2a1be2868c049016e057c0c980f920721b3a857d0c901c21bdc30385fb20a60b6a815d0c901c21bdc30385fb20560b6c16e817b04fe0ca2815d0c90dee24bc070806f0c0e17ec32f90d121ae0434857902b1965435e070806f0c0e17ec32f8ce520a640ae84980db05c204cc13980a320560a7486ac2b304ad434610290d121a70acc66f50d1821a) (ReplayFast.packedGroup 6 0x85407a86070bf60c2c17083190d3a080c6b54c9d845e087234ec177040633d2288ccd902ee330a18cd0a7057a2afc135830b065e03d40a4850d030a0c640a4851108c6143c66b853d15891446401814902b60124330865f1f26335420983df1546144404f905f0d4e00243be86d303d61a742ba8f75082114467c98149015602e40588ccd191e092c84390b886330c2c07a81490a1a061455f815b0bf6181403380d3150604844b0819f11662b1428785111572417c2418053078e2a5a147c21501ea052405586070bf6331c670904b02ee0b846888d17051e0c3c26d9062861f2afc1868b16851f085467081771a2e423c05580f5209634440a48cc700ce056c0538049061e342c1168229004608bc1f88d1309b62d5c14b8d0d01720984147430f842a338405580f5209634440a48cc705ee2bac05580f5042a33848258d1104ce05dc68b908f033a0c3c68683451a1d0c3e0a48cc700ce056c05180a7009202e4147822f046608c464b904519f1085610a8319061e327466782b7215a343a667cc9d042a0c6418781831a2e423c82b90190292331c08680b702b602ac02490e721a21acc09b876f192e1aa4125809f1a1609a42f18d1c993b0c6410a830f0e03343436ac20b1a350c3e18781ff0cef080c69d430f861e0adc0c190ad1a8a19dc0fd8cfe8cef05246678067021a02dc0ad8049049243bc690900b04ca027c2098f931a810c3e0a481ff061e3334667833d1a0d0c3e0ad81ff021a02dc024806701a6439c86886b3026a04dc3b78d070d521b540fd830f067a32748638cfe8633085408680b70292056c0248677212207fc18c8cd11a66034c87390d10d5a04d409b878d20f2327c3488057218e00ac680431982b619dc8488215021a061c05580a70092197413581fb040642a411490eb01a6439c86886b1026a04dc3be8d070e020d4c18c82f71932431c67d50eb8292336a854d0910cee061c32e8d07052e0d4a848c677030e03d40a48185042a04340ad80ab0092331c68880d321ce424486886b1192e04d43be87011fca42a46858267204f0bdc18c4677830e03d40a48185042a04340558677198e34448488c9721d604d47f290a91a160bdc87f9027116943fe687865f0566094a854c24b049a42a2875d091192e0524663810d016e056c05580a7009235bc17b8d0b045a092c0df90a99a1a081467c50918292331c0338215021a02dc0ad80ab014e012409b81931ade1b4417b876f1a161a84114822f00520202813c2971fc935be069806721d6049233bc1870292043405b815b0092198432e82bd19a242a403380d30cee04d40ac8d6f032600f41a986cf0efa19fc34a86b101f611848138057001e0ed41ab83aaa04f028c053802b005a34046a5824f212119de15e8676842b0cbc10a82b7064a409c15e8d6f0cef42a483c814919a2034c033818701ea061408680b702b6029c024910700ae1a443c686770d5a003c07d835708c20fc428e8d4d0a4a43fa883c0a3014e009c014802d193e441c6a550ff8292334403380b702b6012402b86910d2a1e343be86770d9e003c0ca83592212352a854c0ab014e06d40dd90a8a0f3061c07a8149030a0ed483c8d4b0772353c23985310a3941e60a48cd101a6019c08680b702b6028c02490ff01f61ab43c6869b0d9644240ca852508560fcc2069079193d442605180a7026e327c01e9107881a024287fc461220535be0a482b7064a0af466880d3030e03d40c2810d016e056c024813521fe0654367877d0d2a1ac46b780fb076a118428e85311a9e0ee46a5910386ba0eaa87fc661030e05240ac82b7064a0af466880d301ea0614086815b0092149428e846101f61ab43c686911ade43fc2398d4ea1ff0ed429280a3077210ac2068d4a9adf19840c3814902b204d415b8325057a334407a81850a1a043405b804900ae00ac0ff8d6f220943ae35e86bb0efa1e3c35886cd01f643360ca84610a4a1472813c32f042a0adc192810d1a220a2618688c4842b0cbc08680b701ea05240ad8049042a341c663806721ce1ab4359878d0ede1a6c3549027013e0a2467c82091a350a260a48cc700ce0cbc05b80a301560a2468690c7053a325c117909580524252813c6070bf6423c68b818305c2344455f90a707c2418a683c1491a0e080c66d4d0782b607fc08680b70092019c87386b30ede1aa436a8d0703f60c3a683d02703f6080c6835095826e020281dcd2f04923422813c049021a056c87386b30ede1b8c36a86a900ce02dc05180ab0376099404f81eb0aea0a742ec822f043e087488185d105ee060c6aa430f82b602ac87c81bb04ca027c0f583270aea176469e4215865e061c0a4866102b2085434e80670cc2061c0a48159009204340ad869d21ce07ec0ff86b10efa1af4069813501560c3c093812509b635bc87c8d390426060c8794d6f8156092c8658d0519f6060c87f8d008d3b052405581ff03f61a726a4cf9319a90c3e0c3830e8d3b4334666430f8cc205240ac80ab03fe07ec7c98d03219634d210ac661030e05240ac8135021a02dc07a815b0092331c03380d321ce1acc358876f0efa1aa435e8125024e08547fd8d12842b019c0ad86070bf6136c68b818305c23444853830f07c2027a0a4c15b0156029c30385fb01c205ec0be8171221644246b7821505c205246888d1719c2))) (q (q (ReplayFast.packedGroup 6 0x1b7c7c99083013a048c092800901a6088c8188cc082471afc001809d0d4e1df435886a30f1a1b2c0c1850d02b6048c17b8fe319d10276353877d0d621a8c3c686cb030603d48788d231ade338a001c6bf0302000c682809d0443119467b409d81ea43c409c809d023e048409a9045029240bc0ad80a3009204dc11084151f2632e4650810d218e3f94681822f005606e410e86e10efa19fc34a86b1001e015c8548357076a0f9e23083aa844304dc04e811f02423f847f38ca707c20f5c117824f15fa08846848d5b0dc21df433f4139a0f6105469740038d7e060c07a90f11a0a000c82b90cc80071afc0c18d05024204d40a480f521e240bc0ad80a3014e012404f86a30d4a1a9c3c6878f0efa1a4436586bb0dbe1c74358900d1f26000c67b8ccf19da00342d383e704420fcc03f822f012a324a001c11f09de048409a8181030641140a480f521e240bc0ad80490c9204e409b8c9d021a42a4873846108660adc28e8525033216a4001859f0b4a169c6a68c670575000e086814901ea43c481780490446429c001907900ad16a615b864918d235547f090a70b52168415d4c9d991a431c64e500d829203d4878902f02b6012404f86a70efa1ac4351878d0d964114691907b211e431c88846bfa08a052407a90f1205e056c02490ef221242540c28d05043209a404f86a30d4e1e343be86cb0d62434c8068cbd0d7e33ca806d0d301ea43c48778149212a0614682821904d24114884902f02b6136c7c98ced1972043480650d3829203d4878902f208a44240ad804921de42540c28d05043209a404f86a50f1e1b7c09a8121220e048409a814901ea43c481790452212056c02490ef212a0614682821904d2027c352878f0dbe136c7c98ced026e32848638fe5045e434a84ac0f5208a442487890ef029240bc0ad804902fe43e417b8267013e43fc352878f0d761b7c0928009043a08bc0a480f521e240bc0ad8049013e1aa43b78703208a028c0559095063544262f1911b221943fe09a80f521e243bc0bf90f904ce0bdc0a4902f02b6012404f86a50d521e3c3b786df0e06341487f8d6d220f33cc7c981371abe328c2d38fe5045e088287fd0f904ce0bdc26d8fe1063643fc7c98214a1ff062446250f99aa23e4c26d8d4ca1df41ec26d8d2aa1d7034c65850cd9a4609a46aa4fe39fc6043486690a88d7f04340c986bf21cd434e0a480f521e240bc10e8221037234242d3911ca1a342c415982daa173116c2674c9d996232346568fe503723272854c049021a03ea84ac32f0539424607a90f102923fb67f69087a10e33721f5c5a707d535be0a480f521e2332c0ad80491add423e07a90f119c60524665815b0092198464c8159026e418c6958d6f830232c408690e71ade0c340c9506389b6272282bc2672241412e0868d6e9eb740946a244678b4e2caa006c26705ee002c006812b07c6088a232c41519f6105c82542c18462282a15dc2c105763d6a17ac0d309b6168c2ce812b024e145428c82f509ea119c2328f5aa09705dc89550458cba197c68285e8a01704348734fe39aa2060465b4d1ba1e2082c6964d0581ea02ac8414cf9841635823bcc20b1aa51c0619a82f713e90a3e89782611a4503d614787010bc603d21f8c0b90bc63392147c0f503fe080c2f18d3a81eb03d40bf828f057f0afc136826f1a210afe68e826b1aa90a3e67c80f502e605fc14780ab014e0afc68e8cf71aaa35b41f88d2f045a06fc0fd8d0887e3052466e806702b601247f1809f0d4a1e3c36f86bb0146029c17b81bb043a08bc7f381250252000426d8d6307de0fcc81f8ffb194d0afe67c80f502fe0a3c0a482bf1a2e354466c83f11a560bdc3bc8c95882a44aa3bcc3f11a5606ec0a48cd900ce056c024809f0d4a1e3c36f82230b4e44aa1f8c0ab014e08b40df81fb1a090afe07a817302fe19743bc8353057e32541f8900b19c234446898d1b1a19406619a8b56a01702ac0ff81fb21f1346e19a84db16ad341e26d8d34992b052464a42bf8ef2052415f8c95998e07fc666477982921de47f68cc7192a3e4c8434c95829209240fd8cc48ef303d40b982bf0ef233840fd91148ef3105c67c815b0092019c04f82bf07e21aa43b787490d461e3434d80f502e6052405580a70ef2325426d8d270452092c11790951941325607a817302b6180c2fd85190a2a11842938c951a520f1c680c587076132560a480ab0cc2092c1248159139204dc0fd8c948ef319846898d0b09b6092c0ac8c97026e27221f8c0ab014e0f541f88023045a41ea15fc41719f2056c0248067013e1aa43b7870301ea05cc0bf8f9302b6085415f87791a990afe32482f706362c5c18f8b2b0666136c26c84d30b4a167c6898c6705730afc15c8f5a842b08546744cff8b4e2c4a67cc0f502e605fc1478149015602dc05c80b1198633a46798cf719ca324c1258ffb19c6085667682f70b4e136c58940f581ea08523bcc4db0633169c61d428f81ea060410accaf040632fa07ac6070bf603d410a828f06321de418582e119f133ee20a911899f305241018cdb03f607fc15e8cf919ca445417b8a8299f307ec0ff82bd01562a0c17b90f919f20d145484cf99a42092467f4cf58b4e348a667c177030633a218cc3190ef30a3c10a80f5015607ec1018d532096434c673469d8f2a1de42fc4319851e) (ReplayFast.packedGroup 6 0x343a15cc07304d3033c056409b9f26026a094c2191aa903d601480848137136c04d80f51a9a09fc13a812881eb136c07a8d270136096c052802b1ac6319c26984d9223605a403380030092192417b8b2b0b3e169413482731a6a02e404f86a90ede1c0c3a4831f06360adc1978335066233b415d8221021606c423085250a2d09a601584db1ac603d469382f70136096c88d816900ce0124134809f00a22312134c4db1a2606ec17b8b2b0b4a167c63384d309b205a403386490d4a1aa43c7876f0dbe1c0c10e831f06360c1415c40f58136136c1388d350152430c07a409d813e1aac3a587710ba9026e01584db1ac6134c26c911b02d2019c001804907d2349c134809b1a9a0cb415b809d013e1a9435386a90f1e1df43b786df0d621c0c1f883ea813b02dc05c809d19d9026e69382f7103602b4067809a87e30fc400343e989b60fa21f8c2d5202a08848058cec87d7000c68983f11a9a0fac19443f19a2606ec1348c6702d2019c32482f7043a088c18d831f0b760c142d282b887d301c41f443eb83fe350419e8d3487d3430c1168d13037e07ec681402b8056178c69c820b1ad5052619e8d44805700ac26d8f9302910bd668f821583fe342a0a4c28104ee04a669a80f583fe344a04ed0151a69026e69a8d270616197432f80cd018633b41a98ca104aa02661198700800b197c0388229045a02b40df80048057000c015807307de014e21080ac8057178c26d8cf91a6900361188680800b030c12c40038292000c05c80b1000a33346478ffb0bc64242002c0f5015600140ba81771f260034841802b00a635446af8d6d05ee33fa029c00d162e00ac05580f5210600347c9800502ee05d40b985fb0c0a0bdc65b8d551a9a169c0298483181a353a029c00502ea02ac07a8003210600ac17b8d5501623e4c6a685a7193e003405183c70a7a2e34215840d1a960eec6a9402b81ea0034002817702e643c46588d2b005630442318d29078e2e441d5835d1a4a0eec696402b81ea000c878800502ee34ac0b98cb101a6003404d815b009217ec3028461090614641e3874717221df402986b101f5003600180b11f2600140bb817502e603d487885fb0c0a43e4877802b05ee00346af8099090635742318b0e813300140bb80f5000602c40ba90f91f26003465090f121de0bdc05183c70a7a2bdc215840d1aae0eec6b0400d800a05dc07a8003017202c4006812321e243bc0ba90f905ee05cc01584db0b4e02646b281111181026600181770162328c05183c70a7a2bd4215840d1ab20eec6b5402b84423fec646400d8bc6326c69c8ffb1a0d001600180b9016e03d46728005204a339a002c003016e02c46498ffb19da03d48788ce3000a33dc2d38ce9001a0bdc1ac8b1319d60f6c2068afc801b000c05b80b119263fec67680f521e2338c0028cf70b4e02e46728099029240bc30385fb19d2085417b8cf3030232ac069800d21a2337a006c049005606e43438222800b000c05b83f0800703d405580031f26420c8484003a08a052407a90f1205e056c0558049000600140b9817502ee1194884809f0d4a1aa43c7876f0d761b7c38e874921060034093812921d500367c982f5013a0034069812b05ee0c646a6409d998202746aa42f58c92318c691907b196234ac69780d3025630ec18182f4813b034c17b812a800b000c0a480f521e240bc0ad80ab00920fa40c1818108ca34140028f93013a04a435d878f0d4a0fac04f4129824e04a406982f7196d027605580f5030611940a490f1205e056c0248139013a027a002cd0507d2060c00181350b5200147c983eb8d7e427a002c1350b52341405580f507d2060c232818100060524878902f02b6028c024809f0d461a943c6878f0d221aec36f871d0cfe3e4c00680d302560bdc6748d4d20f204341f5800500ad003665b8cb9001a0faa2d4cd05015603d41f4818308ca43c409c900c87d303d487883e91a0a02ac232821904d241148128d2087d3341407a90452212000c0a490f1205e056c024809f07d240940bf8219029203d4878902f02b6012404f86a50f1e1c7400185a91f2631a400580d307d632e2634c5a919ce3e4c0a480f521e240bc0ad8049013e1a9c3be86b10d4a1e3c38e86a30f1a1a440018cb5215204342308c6907d63502634c04906ae00141d583b500ad16a607a90f11a410fa6354876f0e921a943c7871d0dbe1aec817815b01460fa40948127001616a417b8d551f260fac6a645a98d521dbc3a486a50f1e1c7483d8ce31a560f941f985150a4a149c69483c708550fa60ad80a3014e04d42d4867f0d7e33a47c981371a9a327c2d3803d07d20fcc04846bf85ee2c5a33fccf71aaa3f9c17b822f0256002410e45a999c634ac28a818b1235000e822814901ea43c4817815b01560124001817302ea05dc87c846521de442417b809f0d4a1aa43c7876f0d761c0c6828f93024608842d480d3024916a617b864909de119c6af8c6709b22cac18d831f0b3e169418382ba88cf0bdc2334221997a136c65c41239ffe35b2001c0f502b602ac35f81830302000c23281230b523e4c841909f05ee1a5433f82208d2b330420a8cb88cff012482545a9a1e2420c09c446588ca099c13490831aa911968788d232106415a091c0030d7e06040a480f521e240bc0ad80ab0092027c352878f0d76)) (q (ReplayFast.packedGroup 6 0xc6e19a8ade800b04ac2cf82f500090c3e11989fe851f0c3c5ab424b825602bc015865d0496446c10a828f082a44ac7b8835319f63e4c80c8d4c851f34bc03890c3201108561938d3c825702bc1f4812b042a001c18d4215825604a61f48003009e0a0c196812905921a22094c3e902521b52095c215063e019c02483e9015e1364878828f013e1a943c786df0d76346c3bc82810056019c00182f7101e04ac004821d046602b4061820b194913660028215815e1192094c1ff07d100161f48005025207fc688400587d202bc0028214863f059c0ae831f06610fa605783e909b2001c33b8d0c89b30fa405782831a76420c1018d0c87d302bc1f484658cba197c2f443e9815e00ac00183e887d70bdc15e8a7a863707fc18d4005800600121f4c00521e62c5a057c0af04e600ac00180cf07d10c6604f83190d490fa642d80ac8663059c0b48d50825300ac35f40af815e00ac2f1821904ea000c194833d1f26033c6a080ad00e2214c2d38d20815f0cc4067802b0006178c0948f931a9a0fa40568271015d0fa60388cf510a50cc601580030c0e17ec0b383e907d6148c28f85e30a4a3e4c698847305c21a54187833120ca0fbe15e8abe8663013c1988d691ee21ab46788cf70f1a17521f5c5e3223632546b643e982ce019c02483e90bc60afc04f86a70efa1ac41f583e902ce019c02480030056178c15f809f0d461e34365851f0a4a148c230804f0c0e17ec04d8f710a6234c41708cab19760c3c0cc43e982ce019c02485e3057e027c354876f0e9200ac35f800307d2098c69543e982ce178c01580030c0617ec28c885b0a2a118406780ad04e20fa41da8d0087d300ac2fd865d17220f1c694863f092230f21edc13720c50c663c7871c85ab01c413880ac8573015448d426384e201c411480fd853202b2057c3191a4500ae001802b01fa098c05780b7017202c418f83e907de09d437742638056000c32e826305720b5413f8329065a0b247b8835485ab0ae413190f101fa34cc7c982f5051e427c26c42b984c600ac001851f023a013c33082731ee20ae419682d50a62033c65d90df00da1ea40ac81210f450ae613182732106000c15c80fd213e1192131c02b0006148c230811d07b6173c28b85a504c63dc4698904f206605b42d481ff064d175636581988b53019c024809f0d4e1df435881ff07d232cc06990a88b4b145c01580030a46181c2fd827506520cb419e848105b9145e1ed85cf01fa145c2cfcf93213d0f6e01580fd0252178c1ed81290506000c194851f009e19747b8853108520d548468cbb0f7602b21edc02b01fa000c291851f0bc614942308067009e344469983db063e3e4c69880051ee2403c678815d1a9a32dc69184d907c2034c0dd90a90d5a1acc3c6876f0d961b8c0ca81210445119623284d88a2f0afc26cc02b0006148c23080fd00ce01246988473196e353c06981650222134e04f903701f50f6e2988d4e863f3dc4674426d85aa0cb2131c26304da343207ec02b0006181c2fd830b01fa02bc05b80b901620fa418f82f707de01b486f8f931ee233b46708d3107b60b846558cf708430af41f8c5a714fd0fbe7b88c9287d33dc4672431f9ee2338c0a48c9281fb00ac07e80730006147c20e83ee81fb03f417b81670056019c00180490a46147c2308525063e34c42398cb91aba034c08880fb0d5a1ac43c6877d0d961af409283e91ee233b40cc8137066a328469a806d04e609a21f4ccb90616181c2fd8d1305c20f5e15e8a82863f00ac07e831f0006147c17b83d707c2107457e43db84ee09a218fc0fd04ce059c01580670006012404f86a70efa1ac418f84671a6232e429180d308c211cc07d81111ab90c7e07e826700ce059c024809f0d4e1df4358802b0006148c230833105ea0fac18f809b1a6232e2198c0030a461184024813908e6034c07d81111ad10c7e01580030a3e03f4133806702ce012404f86a70efa1ac4352878f0dbe0bdc1f581bb04460f7c20e8afe827334c4660409b82ce019c04d40fd9f26000c125831f01fa105409c8071218641940ff83db1a6903f618f826f02ce00ac03380030092027c353877d0d6203f48788d311962148c069846108e603ec0888d2881fb0c7c015833107d200ac0b3826f00ce012404f86a70efa1ac407e83eb800601246988caf0a46034c230847301f6044468a40fd84de012404f86a70efa1ac418580030a461184698847303fe01248828d371966044407e43e980e2000c1edc27104d10cc6137806702ce000c6858d31066232c218fc24b1a5e01c48618d1d063e3faa198c52301a60af4230905e863f34bc03890c31a3a07ec81d424b84960bd614090828497000c2f1800505e9047e130826b1a19001613e80048137034c15e905e80573e4c015809b1ada357c08f80b7017202c46798d39194640546a88331029309c4125411f8056026c6af811f1aa2052468b8f5b000d052604d831f000609d40a48328823f00ac04d8d6d023e43c4198c4671a55047e015809b1ada10540338167009209bc04f86a50f1e1b7c68b811f1a56169c17b81bb0445047e04d8d17005635b420a806702ce0124137809f023e0c7e0ff8d38823f01c4352878f0cf61a8c3c6869b0136019c0248271049608a41168ca3045e06d401480f501020f6c08f800e857309cc15c431b82da) (ReplayFast.packedGroup 6 0x33dc67d8c93016a026c6988caa87df059c033833501760fc464b81370f820fba1f8c16700ce01341f78137194e105404d904719190f5e32e802706a60f5c83f800318e63de480c43d7864e0294330815914a6000c63983d7190d0cc632e8353023e34346728215009a088c69c8511193602cc2918461013634c4659432780e2197c80b82288447047c0b3806709b62d5c48d8191031e145404f90bd0e91087609b898e8133009c04c807104fa08b40df8015043a028c193900304450c9e00a831f8006400c63d421d8cbe01c413e8229045a06fc12c8015043a419c111c00320ea31da10ec00318f602f40564099804e02646898d350402358204cc31f0146009c04c817302ee02bc28b8ff7064d02be01380af04961362057c65f04aa181c2fd82e1000631e468f8d0b1a5632c426d82bd015e27aa04cc31f0146009c30385fb0cba0d4c18d818105c2026419882f71fee000c63b8c7b18e631b419a82bd14e5026632e802706a6181c2fd831f0156176418d818105c20a3c2ba811f02ce019c330865f04aa056428b82f707e208746708099192d087602681bb043a07ac10082bd197d08760dd804d0dae1b4c3a5877d0d561b84111821d07c208cc844809e87e3181c2fd82e11a1a339488283f11935145e68f8d0b040234b218fc02700060c7c6418d2705ee108415f8d271a6a197c12a8ca10466282a210cd2705ee34d432e835319da0cd4575431f804e0fac7b8830f8842136412582bf1ee2000c18f8c8684970bdc013811f02ce019c32f8255061e092c11980b513fe1f5450384db07c2345c04f81bb0dc90c3e0018f79061e31aa26cc2f71ee2000c32f8c7b1a72136c03b825319fa27fc11b902d19351086001907118f10fae013811f02ce019c001865d06a6108463b8d0b1a1a338406482f7066a02ec4038ae715be0f7c1f084db15b2027c68b86a30a3e1e3429284190d96065c09b83eb192d108632e802706a6047c18d851f0a461494230842109b20bdc28b907f0b4916a620c805c8b4b000c6399055066a2b9c56f83e10b3f026c6988c6c8a2f009c18d811f0cba0d4c28f852508421446001907f18f51366001907f18f11086026816700ce198432f825502b2136417b81bb0a22108428b8c93046602d4503821d07c241ca28bc51705ee1084330865f066a1c04573904d07be00e456c83cf879e104228bc00318e602646354511800641bc63d44d982ce019c68f8c9919c604dc05a833507df065c4c589830da20f8486d43db8d52027a18dc65d004e0d4c18d907f0cc2197c12a815907b60bdc1f7842109b633cc04c8ca288432b7c4ff83350466324a1f7cce5193634e409b84db12d90f6e68f8c9919c634ac09b833509b6260a18dc00318f231ec6398f7905ee0c6a15fc0351efd092e32f82551936328c26d89ff015f413403bc0391efd009e00186070bf6181401380a70156056c03b8cd119aa31bc663806b009a09ac2f183cb19ba09240a48229045a10546628c8f045e005401780af005602cc2888cc30a1a05cc7c382e11952335c24182bd08c62ae2057c00318de0fd41e78cd280ef009c1258077000641bc64140778bc60afc01380ab014e198430386030bf60f6c170807702ee02bc1248149045a056401183ef00ce000c63b8c6d191631cc63a8c6b009a0af420a802f026e02cc4af903f07be2562057c02707b6178c30385fb05c242d405743f1826e253a03bc6070bf60f6c17085e3004e02ac053860300ee08b401183e907df161c7b743e9800631dc6368f7907dd01de1f482f700ee0fc21f4cd0b19620af41f443db804e028c0b9818114a60f8a091c3db05ee1afc26d812319e6328c2d3813712e90fc653f8a7b0b4e048a1edcc9919c60f6c69543e3800619847bc8c8718e61afc63c814902b20f5e1ed8c6a8663028c0018ff718f1098e0018f790d7e31e2125c003216a31fa092c2f707e102be0018c7905ee1082013c263004d021600a8058805740f40424027804e02bc668816b005634c465440af82ce05941988d31196d009e81780030496178c1e584d90a62181c2fd82e105ee009c68983d71971009e30385fb05c202bc17b8421018e009c28b82bd08ce330203bc6bf09b6088415e8d16804f0bdc3f587ed14f629fc1f084db0252169c1f180d31a3a35b40dd852308c2026c07f86b30d621dbc3be86830dc61af4007821d024a009c03b822f026a023c6534531a15631fa28bc4671a3910860018c7718da108464544d98bc60f2c30385fb04960b84057800318f2348c6938d0b196234bc06382bd082a0fa4291846101363dc41e48ce3016632641f5c03500b90fa68778abe864f181c2fd82e1000631dc6368c7f1ef20faa125c24b0bc60f2c85583268797421c8644327800631fc6418c8b05ee169c5898d311ef10c7e26d80030d7e31fa125c003215631e202dc6a90ede1d2402d8d311a55016e0018c791a4e34bc20a8ccb09b6145428c891b092634a41e5805a815f02bc13382651a2102be0578d228433438c880833d05b904a60948cc0825734d468f85a71a79001615e80fe8007000c828812b000a42ea095cf930bc6000c828800304c600147f641298b4e32c2057c26b1a1500ae0b5816f197a038466c400580560014028891a800b02bc095800502520864003821503fe4192094c129000b00ac12586bf0009)))) (q (q (q (ReplayFast.packedGroup 6 0xca40c19015000631dc7bc809f0006432c63a81fd1911027e0018c73219219840ac8c6b026e2712015c009000a09d419e83290306028c053901521ee413c035802b005f09240a48ff3215e08bc00a8059000631bc6398f7918ea31ac069802f026e02cc04081270d361e3435c402b800a09d419e8329014600ac14e8ff700b7197c81082568057000c0574009800a09d419e8329030643dc65482210012443c61d40098006001487b8c6d04ea0cf419481831952088462f90151956029c143830b0cc219240a490af02b2323400a813700b6260c4b689a105fe0fe41fb8f66800b0014004802b0189016e330865f079d009e03280b5047a00bc0404009800a3fbc002800300b6002401390f10cba0d4c002802b000631ec6398335000631e463d865f212631ac12a82331439016e0158c7e804f001400480270057036c85a8fca804f000c63b908518f50026013800500de00240b88133003e438486040098056009c878800501c2047430385fb0cba197c004835105b6436437b90b12182095c02d809e8013009c002811d00121bdc8608015003e3f2c0518059013f009c87880ba801342ac15b802721e200140708003190631cc6368c7900d6058402582670bc6322c20a85a705c643645b3822f0ba61db43b887730efa1d2c38286b10d561b9c04f821f031e002407c4027800a01bc01381710266007c8578005004e038430385fb05c201bc0b881330026047405e86f6818b000c63e40bd8196016405dc003190602be63c85a70bc6322a013c0270057000c2984027800a038430385fb05c242ac08e86f701c2000c63b8c8318e631b4026826b00d6058415e85e3191610542d38c79213609240a4822f18ea31ac059802f00560f7c55f4005804e00140018c6f21163334662820719b50016013800521e2178c1e54027815e009c001907118fd02be0139071004e00148788f7104c502160b980ac804f001401382f508c900d60de81e2804f00140018273004e021401a8c7e810b009c00282730006021401a8c82810b178c013800504e6021401ac0c70cc2197c1e4805d0022005c01a803b04d23db4208851b0855021687880031916119c63c4027800614c4042800521e2349c67680031906198432f8027204232840ac82571a0604dc11b894c810b00142f183e321e2198401381590245009e0638ff6800b00146638027199a080466d4005800a009c0428d10813709f42ec409980720172042cd330402354a02dc01520cd00160028f71000a009c001805b190602bc0018c8300ee021202dc05b000a02640138003017a026c05d811f190e02be062807100ee02bc02c411f882a047c0b386070bf6136c14782e102e641c40338125025302fc7fe412590ae0c9c83b80a5013e06c435485250ede1d2428a40bb804e0c3c002409b8176026a05ec003191602f469e405b800a009c001805b1906344c69a807703f2340a042cd031a6a197c693825305ee0b0202dc65d004e0d3c19780050132000c02d8125025231dc68b84db10ae41fc0424129824a0cbc0268085057e0b8c87d83e8810b105405d8071023e059c033865f064e0294055812900ee0964042822a8253000c7bc8c8720ee027c354876f0e061d2418e8519056e118408583e8824b02ec0018c8b017b01dc09540bb80e2000c63d80c500ee0c7c057c015006a435c115405b804e0014001809b015e016c63b8d0b057e092a057c027000a181c2fd865f014605cc0ce82e1015e0fa403b82532069016e0138099000a026c05d8005082a016c05f806d0132009c14280ac80b7013401380050136026408f816700ce000c057824b193231e405a80c500b6027a05dc0030cbe322c69790f51ada01dc26d82531a1208c44ff409b89b2347a002c099004e047c30385fb0cba0d4c00280bd1a2634d4676804d066a02ec04d8d5f03020b8410a8cb8817b001405580a70cba009c1a98099017a14340c0812504520c9c126812919c233940fc8cde8253181c2fd82e1051e135c26e864902520cd4852812b0b46167409c8c61195e2a4415d82ef15d504e60fc8a91057a32b2095cd1d03f23422094c6070bf60b8414784dd1a1a31948828a910666429c7ae8a83051e04844b0808d1545049630385fb05c219741a9811f025604a46708ce319ee32ac15e812482530a3c0b38067066a02ec85283e10252012c04f86a90ede1c0c09c85a71a16085615e8a908273059c68e8d2f057a409a095c12b21e643f205ec65d004e0d4c04c831b07ae343467282151a72013411140058cba009c1a98099023e059c0338003000a320c6898d351ac633b4026833501761084038809b1abe02f403a851f07de1b443b786a92102027a05ecced0cc232840ac821c8137000c6418ced02ce019c330911b013e2d5c57586a302421e344c786cb006e05640cb80bd0a4e0f4c6ae40058cba009c1a9809907d60cc41eb809b000a000c83f8c72800b01c408f816700ce000c19a80bb000a347463b90650a3e0fbc368876f0d52027c0258d31195d001605d833500e2059c033804d000a105404f86a30f1a1b2c09c83ef0a3d04e605d84150006148c230859e800b013405d833500e2059c0018c8b0a3e148c23083ef0d9e1df4358813901a600121f7c525017a00d40cb81350b52024204dc50d023e19840ac851f0a46149423083ef19c2) (ReplayFast.packedGroup 6 0x323675f8e49057a3ac2645c3df09bd322624f8c8788621122642c6231f61320e217848d089132062348c7f9f4e112263ec019002203ca63dc21707be3c1c72a82bd1dbd31e62a3821718ef0f7c2d64c75847a39da639c06d00e201bc6ff8e6d046639ba637c66702b11a8e327807100de0bf466486a298db171c12a4c6b861e0f5c2ae4c6983ba095a57ac64f06022bd2633c12110a51a3e30e868e8de71be4379468f858a3ecc347878a98cb16ec4004c63908a127442f4c618d1a1122321c6270c85317e00c80a702091d0e3a182f4981b1dbc2234b8d8eae0c742f8855e88a709e40e281f28697032c58981bd218218b413981e3053a170c2a6856b06820a8c1a5860f05b6114c0a981b2962709cc7eb4af58b76085c18d905b05f1072e0e581cd0c1d2b7e06583450539134e06984d294ff082c77a412d82f604b253dc175015927fe010879d087603ca4f5cf550b45158e2a3856292bf011c35348c18c223d1c18290b290af136c1f2480784ea0a72195c27506551fb6210831e8fd701c413d80ac8fab09fc0f844d38096134a3e0c04700491e7e0dc823721b91e762a9879b8c5a183a3ccc0c101251e5e13a832c8f2b1ac41aa47938a8a157a3c8c42f090e11223c7c4ff0cd11e3627f87028f0b13fc22f477d8cd619023bdc45f0c1215aa3bcc5310ecd0e863358668872f0e5c00b83a08eef030c049477586be0e623b9c63f0bfa15b23b8c60b0ae11dbe1fb831e8edb19b4334476989d214a238bc5b70e2d1d8e39487570aba17d422347618c5e0b6a3adc30f07d216b21b0c6090ada15ac023836107311d661c885708ea719c433447518cea069c1a8474b87d60c7a3a4c38d1f3d1d1e2a880248e871cac224474184f60ca239bc6730cd11cd63c184490bde3eca397c36f0ab91c962a8854f00491c5627a87148e470f4c18d40fd852203f2380c4eb0e0106968628338833f06940cf80ac8e431e0c7a3471d8d8a11943c183310bd63eca38dd0b30c691c662608fb88e2f01ac03487048e2b019c0328307031a0502389c24d0e7a1c463c18fb28e0b151c2d647038cea19a2380c43109c902262848089015a01b40ac46ff8082024237bcfd30d351bbe2e684108d53020435481948ddb051c09646eb82e60d040d84581830614822bdc57b0b02183a374c5570c1d1b9e28386688dc70da41b3860e84a340b40a8803d04a21b8a372c17506511b8e2078f7b069606ba370cf7b035d0d2e1a586688dbf10dc22f46dd878e0ec236bc3470cd11b5615182b48da719cc1a846d182fe02b2365c0570d9343a404146c783020412361c01100b109de13b829c8d7f00f404746bd815606aa35dc5e70bca19a235cc5c50cd11ade28286688d67171c12b46b184ea060c134411d83060472356c0f301ba0ad2355c4b3086e0e22354d0490d991a9e1b1839c8d4b02940518328881f030c0ab840f01211a8e82d831a8d2b008c1cd468b8382078a344c2b31c611a1e0bf90048d071374198467f85060ca233dc1c30ac519de1ae839a85df1a3c177465b81861034049464986ba0e7231dc0cd035918de19884dd06710d8e1b183610c1d17e633586468bab033421542df85be041a2e9c43106e6111a16fc62f05b10b5e16b860105bd16ce2838f9682db057c85440f580ca03d2003c00702d9015e02480568b63192c2d945af8c9616ba2d6c64b0b6116ae32585ac8b4b192c2d544e38c9a138a26fc64d09bd158630985608ac7184c2b1412780ce049a040c065010107ae02681ea81ff012c07f40fb809603ea1f2c06b07c9020e032808288971854225444f8c2a113a226c6150899112630a84488b47184431b42f98c9e0be2272c64d09c9138632684e085fb193c17e42fb8c9e0bea2cfc6110c75111e30a84468acb184c2b2455d8c2615722afc6130abd16763c287348a631e143ac431d8f2a0c7228cc7950dd1145e3ca86c28a231df439b44fd8f1a1c6a26ec7130e21136638986fe89af1c4c37644678e261b72232c7130d9110d638986b688431d4c3a843f98ea61d021fbc7530e5d0fc63a9872287df1d4c38c43eb8ea61b1a1f4c7750ed10f8e3ba876087c31dd439043d78eea1d6a160c79f05810f4e3cf876285771c1415d43cf8e0a1c5a1e5c76f0e910cd63b786d084c71e3c13143338f1e1c52198c79d0cb50c7e3cd865a863b1e4c32d431b8f22196a187c7990cb50bd63cb865a85df1dec2fc42c18eee17e215fc74309f90aee3928434801f1a2c00742638cf6003a126c64d21c9092e0388fa0812f01b404b409380da024a116c0710459089e0388226845301c4114422b80e208aa048c06d0121023e036808e812b01b404a412d80de04b2098c06f026100261ea80088447000c82e42218c4a3ee210fc365075508760018c8a8433000c64242158006320a0c7c0031901059e0018c7a82c3000c63c4149800631da09cc00318e904ce0018c728257000c6364125800631aa091c00318fd047e0018c88823b0a0c05640f98226065205ec2b31e0102ee3ba86ea816b19d47a640af8b9a094a04fc0d9216a041202dc53d035d00be0bb8522805719941a74009800a181c2fd800901c20862004d0ab018a001480a827500d60cf487b8329209e029c0518183001200bc0028275067a0ca4051802b1fee001413a833d0652028c02d829c805700ac0028275067a)) (q (ReplayFast.packedGroup 6 0x176264bcfc503e103fe0b280d301fd325621e836d0c1d05ae0b580fe992706942cf4c8fa0a2056239fc3e90e7d323608382e098f707cc00d80ac98f31e043ab855c8e731ce40a04c75886e31ce317860e95eb16f457a4c67806e017a632c37718c7151c2ae4af586ea16542ae484986122122438c66702b200f404948638a9a15aa426c3f10eb91dd62b6856b008e1dd2424c5c100fe0c3c1f083fe905b0e041c78024900b16fc18281d30516091a400c041012d1ffe3af846704191fee0f48ef48ff31b0c03c47f78c4a18e203cc81b00f21fa41ec87d300f6216c090887100e201bc73c46a389f2320a03cc6a300f221d23fac56d0c160ad23f8c1d30ac91ef62da8f5f062d1eee30a87428f4f16e463c46a380f619bc35186410c4e21323c6c4bb0c851a8e351880508c201ec62f80a9014e0cb4290807100de3a1478f82f70f7603dc72b46a390c6143c42d46398cde190226cc7ed0a510be63b78c88847712e43214079900a317c63d807b0fd201e417c86390fa61a8c11d878d109d08ee30880a900da01c400d806f09de048415083010c9e39e47038e3f04760cc426c82fb057a07c473a46a38fd201e462f8c7b00f60be43e982a106021844327806d002201bc2da866310b613bc09083310d46381c71f84d9046608dc17d8e7f1ce20c2c15e8351069639d231cc07918fa0be607782f88a570fdc22342f987b221043d987fb0c3a18e442740898b8619a203cc7e900f20be404483010c22193c07787c70f4613a47b18781063a16ec3e640898fa6022427884e9107d022629283010c9e02243d3849d0a551e9e64d85bb108914ae0c38c7509a7108429640898a4a0c0432780a9014e01bc0448c950b821cd464d43178b82324a17cc3010c22193c63287bd01de1fdc278831f07ee1e9c27882f8862b13c429642f999121fe203cc07b00f21fe409081350a4a029c050806f18e61e9a03ccc5f00f61fa43f884f500f218443f483010c9e16fc18e87811ec61eea03cc61d09ea149418086110c9e01cc036806300e201bc3fa831f063a10843c08f631f66129c24882f9054213d410b8af51cf2394c70f8f01062e0c5403c813709a6104c29542f9890a04d4036806f18c62124416843718ce0e2417c8e068feb01cc03685b50b8216ec6498869108a14141c884108fe313d43f483010c22193c03d849d0fe21fd430e8fb30f020c742df88688feb319439a47f180e2127427a813506021844327806d00de1fc47a38781063a16ec6338e790476381a3f8c071060218443278c6510020cc410b84d71e0a166c2c887f10ffe170c2a6856d0ad607441c5824500fe1fd263ac3010c22193c3c4831f1e8e3192639c1ad0316399203dc07b0d861fa2634c5b90fc52b7e27d84ef10691ff6036807121a91e8603680710e43172c6344711897a117a361c06d00e20a5c63646858b8e19a21eec66704a901ee03d881a87b301b40378c8e8693105404e42f980fe20ea03dc2e910ea317c390807b05660be4054801b03e208bc0388eb106923af41008ec4869301bc0388e6d0152006c0f8833d15be1ff217cc0a9003607c4117807105f20f641a48db504123b821a4c0a900da01c40fd83491b0635d419e8adf1b86366415e81370f790f6605086c285f301c40378e7303fa39f20f3c59710d101ee03d8c5f05d221d4390821709ce0c0432786110f9a319c63e85051076170403f833108ca050a03ec71105e901ee1178c7b002201ec1a28f7f03ce0be4652807d18e50be6054801b03e201c40378e731cee07fc6c741e780223dfc1a280a9003607c403881e705660be41a48db5040a3b6a1a4c1fb03f2370217cc0a9003607c40388c9683cf0cfc1a2822f00da0bdc0f3807d1945079e11b82311c5101f61a486690022006c2e181e280f7317c17488750e4231ec1598c8d18ea329c054801b03e201cc036806300e219cc33485c50b86319c17c81d31d7a32747608e111d623a3c724825f0f7a1e843e283d907ba01ec03e815f01a6079c3424c8d98ea329c054801b03e201c41a3833d0cd2170c17c81d30ffb323464e87bc85f302a400d81f105f21ff2653c21718cd31d6653821718ea32941598c7298eb08bc0368011003601bc1a386690b8a170c41d87cd03c631d44324ca780da01c40378e03056639b411e86bb1ced3296036806f046e08c47024ca39c2608cc7644c9f8a8e157a438c21710e1327603680711c2204dc7474c7b8152029c039832d000931d603f81d31bfd0be615980a114a61714039807105f20cf42e1883910a231ec43242f98b8a0d4c185806d00de0be410b87cd1076319c03f8c731c0207ec6b842f985420c0417c86fd07d6170c3e58851060201c403784ef0242050c63a8c72992f3af46d381ff1d61319e63387cc8e4301b40378721191f140c0d381588e43028400880590152006c0f883010c9e029c039806f0e423254284808905660d1419f834901de001433485b50b92325c39a87fb191e217264bc0a9003607c43fb8843191f074c647473589e21cd2390cc970b820c04327861101de326c39a87b30ff6129439082f48e6b184424e831f05ea0fdc39a4c9b8c221ebc3fb884121663d8a64bc4f709e603bc4204c958602193c30887ad0fea20dc7b1878319260bd427880ef1065324e2dd883a991f01c46398c8d05ee3adc6d681ff1d91) (ReplayFast.packedGroup 6 0x23e281bc6410c8e189c2634fa38866143c7d1503586e63ac2819c38f0add40c63258c5ca05f0a040f850278a9a15ba6a6c61b1a9940962e18cc297d7170c2b94bbb97762faa1f0c43107be126c1b9844707f60f843965019a03217042dc8a42a0332ebc2dd8a2c8b1f163c535501788623d2a807c01500460e625f5cbeb09e613a45d44beb975613b45f5479b8a9a1e6a7f0c64b1fc128c680785b90b7628c2807cbcb0b82296a806c49d094212944704f7797f6129c5c04cd397f612ac483444b99a6112a6a0d0fb1eed2fe6145833697132fe45c48d4120192fe65fc9017201d2fe65f18bf9092a2dea80bc48b09422e12807cb930912305a806cbe7091e2dfa805c61d0c322b3a804c61100f9400e2558491094e23727ffcfff093212b45c24fff91c212544854ffd8c3a186c5454ffb836205627fbc271044d3fb618d8fad1e953fae7f585b90b7628ea7f5ca6f0b822f7a536ca6d0b7216ec51c4a6d94da17045ee4fe78b860e827f2c54d07593f8e21b84b508bd353e2e48d4e9fc3193461d4fc18c9a3ac27dac36d0ad52fb627884e917d91cf627a84f3134d167639e859d1f453ec61af83ec9f5f167439e4fa78a1e2ae27d0c62d0aaa183a7cfcf9f185a13bc4e84f9f89d213d44e34f9d80aa046a7cbcf9709d213cc5e24f97979e13b46174983930613a44c2471b8c221c6a7c3c45f1eff0dbc4f54f7d9eaa18d27bcc35f008a0e6a7b7c5c310c53db630c8c468ac70dbc2b14f638c56183a7aec5b70b7625127adcf5b135213cc4e84f5b89f613d45e64bc7978e13cc27a89a492fb25f459f84fb130925f627984f512f92f1e5e384fb13953c7e78f8bcf09f6274a78fc4f309ea26aa783cc4309e62f5a780cbf109da2eca51fca3f09d229024f5c5b713d6318a76fc5bf06393b6e631852b8a561d72760c42f181d30ae27584f118553afe2de837918193af627584f717893ade298870a9d6310c46064e8f86f21d8a73fc1d31ead39de182831e977713ac27b84f1177539ce20e8f949ce327cc52780f7115536666cc875c9cdf13dc325830507f915de2c784951f661e1c1f185769cdb151430c90988e8f15cc2b683930e8d399631682dc9caf13748154c0d8c2a303272ac731086a046a724c0f71c7f1cc421a81149c531654632475b89863ee201fc03f012d0ff61bc85b90c2a0c7c17a875b07e214c41fe82371a01384e245849d182528ce2db8a329c23033c14e4bd397a616fc2de8a3697a729842e08bd2946716ec2dc8a329347268c708899d09e626ba708c4f509f62eaa4d1c4f709e213e44d14e05807e0242700c18d0c6d37fe14382529ba316e42db8bc69b8716e42db8bd49b6b030c0484d9f8b7216dc4d24d9987ee113a6c3c5bd18f11dbe3b7844e9b07122c4dd4d718386157a6b7c49511c535b61a28059018935a60c68189123934a669489869acb129c25588e29ac706344474d5f861a34ca6aecfaf05f9348630d8d209ab700847fc4d538156354a6acc43d00491c162db87049aaf11346aac3f70eb907360e681bf0ad9354e1168d5180463fe26a7c38b10c53536245807c9a930c746a2c7810b3d349624f8d249a8312442538b789a7b10fc3074d398b6e2d6214ac29504b134de05581b09a6b0ddc7ce4d33834a3d1a698c171015934be1bb85629a571e0431a4d298316234a693c6130eb52e2624d849d090e2e22692c49b090e2372691c49111f11d6e32585b70a8e1d6a690c49100f9212627d88488e3b184438e46a981661aa263fc61b18fd31e62c48c788ff716443fd40f9816e03e2680c5b71a0133ce1818cf28dd7032c3754c8989d63222632c5b718c91c4627f8710997319cc65c4d1f82e6041a2b1c5b70ac509b60bf826c8f2313c43c840f5816203d268ec66d1ef9346e033806b1a9104be0988021025e3fe40bd80049a2f18447b1423b8cda08ea634c5c118d13456327881a881f00f42074d138f06168a688c4b308bd1e4e2c681d30b7e1e4a686c27303ed1b663ab86d89a1706f40fa4d0981860252683c1830a3d31fe2178c7e99ff27041818b0e98ff33fc2458c7e9a0b1ca422449a189d62682681cf291e62169c7824d0186f2158a67fc48b085e11aa4d0c4f909ee268267ec88310fe1284448461f8c3e186c62d48fb91f613bc4414cfb8c5e18b41d74cf997420dd45ed4cf7806e06ca67ac93b128a0de449e417d82fa04ba679c4ef1f8133c6307836319db1554012424b838a092a094c173025133ae28186710d0932561518c9499d31234249849917f1339e2de855c98f318642a28c790b4533962758431088d338e3c084eb0862338a3f6c7ed0a59338e394844699c314ec29b866899bf18bc1704cdd8f0e167a66bc2171e89334e346859e99a3186c7d94ccf89fe03ca666cef103fe3c4a664cdcf1b7a08046f8400d801a0582663c0090429321e2758c86998b151c2db855e998715342b64ca7994e36fa660c5450ab90f9618c83e4997f06446cf4cbd8b8615aa1bec02d00ae0df419986928fe316fc3f84cb9852e0d5265bc3771ba90b9e31482e70c7132d62e58668996710bc2234cb183f207ec6e74caf9bb2043c6c34cad821a3a8a655c5c5085532a6312877c994f07e46e847718b9607743b882b48e9b1ccc3a64ca59f6a0ce2651c6090c1a073a64ec50708bd0f4601d83d084db09fc1364c9b814a))) (q (q (ReplayFast.packedGroup 6 0x163e2e18cc30ada153c2a880eb099e38940728c670b1e00946f887a500aa1f6277ec0a1014e3fea761c073225138ae2cd8a2a9c4b38942b6458f8b1e4422712c5510456385670a8efd1c5608dc7654e159c2a08c411e8e249c2b38541198ec28eeb059c002800d801a04e21f0c3e10d3e201c3ba80050d75326e05080a905391dd62e187751936153c1c2856a993701cc0728f650e8d1dd61f6854f0ee909c613882288ba743441d5403b8076017a1f0c5030a0e3ddc28485030a0e139c64d85d307c1326e2e191310a1244f40f085030a0e198433283610856326c05080c91ede400c7cd908f098a0acc86e45d3a27a078428485030a0e19842e185d31ede3e6c1cc8361003a400c84784c519c70acc79645d38d3e167c3c087290c223f84284850709ce338c7f585d305fe352289ed1310b86330c33285030a12326a89dc0a30855326e2158c9b0bd144e6023856aa26b0a2c10851318a12140c87b501181564042895c2ff1415201e3528806a1ef033c215469f8082170c33990f70a06069c34f50f781de43da893cff30d0208cc0b0469f8cd2180c895869f0ae143de33980410b86449c898866903ba19cc34f84cf226a01dc10c8167024a43dc1198161226f06fc1155135a02a44ce7c980048d3f0564829869ea263054c8984de980aa37a27f2c54f1fc944c6893867305660d54284912f853610aa896c0a50855449e33980410b86447c89386690c0615c489581a3099e018410c8125027243dc11e823702ce05841498228a2570564037911901b6414c022800522530d7c01243e198120f8462651278a12170c891c56d0ae6153c890c0450731447e14b8258a23b127445c43e198ba2e9c5f083e11879446e13d822c801b3fcc00645d3960e2c5c57b85d315fd4466011801f200e445e7fc8004a22b0b7416c817f020d444e639904da1fe41325fcc30517f133366668dd8a2230acc062510f8146148a886c41d0eed3f0e13f81f2808301047e1806d220929a65348a70a2172cb41868ad48083170c02085710aa23f0c03690f981d643e2857c6111a910b7e15182de98e70a8c63942df85be0b5a7e1c5c30082153c2b54ce39f86338a760d0af1d822fba884c5911449441e180830515d544160728f64a20318b432d860ea1c3170c0ee8cc2a10316445d0500386ba43ca7ffd0031ffd41ee83d908081c70b74071860e94d3317410b8b2c80834384020458f8b1e29a287fc62f1a7929a62c98a68a1fb15b42a7855121f3039401250f3854a0a9c012407d8c22402c03e465b855243ca020c0410cb543de4818d24a1eb297c52b850f149d43ce1558024a1c3077487050ef9e2e37940ff8ef6a1d70a040f950e99f8e0012873cf0f1e6a0bdc74550e589e614b2870c0ef008202342e183990a9e15b21f0c5b907c134ce18682ff1a65437e0e6822ca1bb3c4c1058dd8a1b7377478a81ff1de94036317843f0556183a3a9c5030ea53dde6928cdfa01a3dda28fcd070a3e14740c08cde9f872cec5a28373169534965d38c0909363132671cb6916ca2cec5a58b5719c63f0a46dcd2511b5436648d850f1229435e17f82fca1ab037406f860e9b97435477182031b951bbe28486eea1ab08041058db89e03140c3814ebd9236128c5c84b7d9d7a3c0247cc4a111f1240e48184a1094a2262481ca21095a2272472c90309421294472490396fa12b448150d3a1a6128425288e8a1a72e0447cc4ad120d237686988dd094212b447c48dda1a62e0425288dca1a7122c24a8b80880b1014334503f886213ac81f50d18c56161a244d0d10912128c2468b8aa1a32f9c482849716fd1226473848912252bd62a38af4a197084c86550cd8bfe117a865c3d50b5943163168586a187074485d50bd86de31e2859c379216540fe81f831a990313ac217862301ee320285dc2eb056942d6312875aa1670ddc5ba50af886210cc5f3441f883e02b2609c91d0932304a39fc73f1e9542a624890a8a1130e9c2674f49a1123d22854c4ab12192f962488be49a43184469050a78ce63e941aa4fed8c9613b47f650a58c56183c676c55319d9427e7d08024a13712644925099894a249284ac61d1cfd4246023839b0046078a847c62b19e142263c08729190539fe2a385b71cfd337666e855e993f16dc64f471389221c4a1fec43307f9421e023868a9cff165c73f443d887a154c7b1508586f236646804ce59aaa339234dc4fd0d3533761eb8cdc98c3074c630859e993f18d4630cf55193d242e252848b1215144e630863487fb188c07b850f07f913863118c1888d3355468043fd88d213821edc64b07f90f2e1ed83cb0a25420e1728f80a10330bc2758bfaa0f713c42748bf0a0f31aec1aa507786ee2eca1fec3df07f941d6335862905ca1902839c62709763ee2833c04300694196284904ea0c712ec322505d8e9e14b282bc0ef17e141562788a3ea09f17141d045ab8a8e16aa7d7c64b0386318a234cfaf08d1169639f85a4a07b03dc08c43ef896a08821dfc75d07de0efa5e9c363073528ce5198bd28b3b10cc287859d049940ee1bc8eda96f3147c24148dba0762de424988da970b40f45c2848d11c138fe0c88e3e9cef192c2dd8e768e27186c389504d887a3d92825c6151caf0c140c88e570661411e1728644a08b10f4307503f9f5a138281ec4890946242a81dc48f0952) (ReplayFast.packedGroup 6 0x16e427d831c9dd33ba44b784f112d13ba627a84f916053b1e7be8c6292db3b1c58884f512d93b1e27784e912dd2d564e484f5185d260e4c184f509de2d52060c2570182024275dc30909ea0c7273ec37918c52136810835487ff16f41ff884d0ac90aee0d38540801f0aec00746ff8186103437f4e5b8b6e3eba0d2c61d034939665fa84ab1201392e24e84a5123d37fe2eb85e89bb343644924dcf8c5a0b826c9c48309660eb2470c0ef11fa0de41bb88f108362382140c2811a1a17a26c7cef51cbe0af4790421385fe0c347a28337042637fa0e3c27f1fba07c40e382b49b1b09fc64b4241860209023b1c7631a551a5600a86949b1343048588d85854a0ad26c0c5cb0ad93446282839108bd32be8858024994f07a48aa4c8b9916329c6d94c8b991607fc0fd8ecc99173aec1028ee895e3197c129877486bf445c1af800495db13fc2588831808a117a3d1c43319151dde2e485728d9b101c01e87768d8f10dc688451180e209f47f444af80d2019c73e447f842e2bb41ef8af085a309f4116426d8c4207a48a4419b83363b4478a81f91de9066e0cd820703fa3b8a0cdcec704023ad20ccc37519cd065e2fb846a8103185427c831c804f32bc089810d1cb500060138001033213fc22d8fd104d9009e000819908b63f440cd8027032e020410282071b15065e0c38675025b0acc1aa402781663f4422d8199000204b4197852502be043408781971bb21b341599049004e02020cdc19b0226043472c419b83363612136c18719761aea040c0810226392a0cdc10f1b9d02066d8810f1b0101d60fb81f305a23f12000c423030e19d427f845b0a8201d4881851b191e0004001842306ba3e4422b8f75008a02cc096832f0a4a066c36690490052020c1f9839b0a9a183c3d190f2800304b400083d90f45000627f8675030e116c2a084232206146c2308f7506ba3e44136832f0a4a04b4059819b0d9a412436785112072066422b8fd100ea110c82881590d8e12bc00080d101ba02040af80fa810304ac307854d1b1616544454001830e01d40ac910306ba3e4402280b3004a02040af800081030d7402280251eea3e4409582a519e1000623080fb0002034c040817d08fe07046c782371b191b1e6c48d9302be19e606980fa84db04b421180ef10fd049e0698126833313fc33a818708b615047e8819901b20b8c36341998cea066433a84ff20f10666200800504da19e46638354825b13fc33a8135025a3f4409b817d008a19a420583b50b8619da0bec12f219d04b60c3867509fe05f432f812d0d760d4a096c0e909fe116c7e88423030e04dc1978525025a20c40cc88e8906319d42a08ff506aa20c4358412d826a04b26bfc3c1220505f627f8675030e116c2a08137026a3f440be90cf0cd106666bf81989c8300a402b4d7f8226043c6bf41998166364c720802902be04348a9819885f70a8417d49cd8302042a446c06900ce380a13cc9cd111a06444c441c5838a09e40f8516b83ee02ac0855169a2d22d8446b818b131d45a68b489d3031224928b4c191031a224a2c4c04b009a0b1a2bcc5890af1459e2e38252a2cb03640844281850207da668c17f02151da628787688d1b1a34668513d8cda44f226cc4f509b1418e3139062a2c713e4227505d8e52417272ace55089d458630686010905290652088a3093a22728afca4514ba127c4544a4189561294520515d85c61b528adc29722b319cc1a94d498c2213ec1838d489d87011c76151578c9e062c18187ec97bb314c2de8bdc88ff11fc23d81ca8d970ee41fa86ca81f3149c0b180f886870d0c3344e4b821a392a72ec4f3063932b672e8cad1bb50936090824c81ab0354224515585420b0a0c9c0b70326454e8348056a2a30e3465e41c38386339a8a7c5bf19b9453627c871aa29710bc289514985420c3416151478b8e19cc14b85e8a28b170c8a1c38d10c544f6313913c8ddf023437745ab8b6e16aa631c5b718c51d662e4875883af172c0eb4d1f81b2347a4ffc02313fd0d2603583489dbf184c76f4b8d8c262e328a0c4ed05e944fe0228f9b01e544f625c863ea26312f42a04295881e09620d2c1a50b45021e04382949dfb01bc0368efca25301b40398410a24f040416e510b8cb643fa884c2cd0c1d43a62a783870ad53f062758fc08f671ecc25384ab0f551ece3d984ad1051087680a8004839b060c1944041808208740ee81cc9a4313cc69050dd87da00120ebc55103ae15b2847c5d7045934de0528d36a08b442c5b44ffb9f2a00120e6c5c304ae07346924f138aa2163a719c62f2089389676c8df103f63be2692c25704b20a44116421d81de087471988e59ede170c6618047083a1f661ae83988d3f056407287d887c30a8c3ce421d81de087420e8e32843b0f8434f80410b860874692875301d63e5402f8005024a201c8938166843b0f8434f80410b8638cc3a9800301d63e54472805f1c4a43a40028215024a44dc10e88070b4e449c6e04e339eee0f825d5c4ab1755090610b824087c30f8420e85c307c21a7c02087531f2a389400286a5100e0264715c167224e0492712c5c30ea6180c2b643e181de1a7c1f08b691812313430a84f114e231348188c5d0b76395c4984d3d8c5634f23ecc06f0049163e2e1856c87c301041f0858f226e0acc2678f2d1e063c4c71982331c55)) (q (ReplayFast.packedGroup 6 0x2146331834e909f33a460b8ce9093e2f9a422c845124624142438912908b211448588fc908b1274691484391d623c424e88f4908317fc30682da907f02ac0f947dd852e0d3a013c0270fb920ee21b8d109073172c2b84837885e0de427b8446906b0c1476f48338b2e310a414c64d0c2a40fa413c60b0bfa0b6211ec28314f508ce1198eff046e3b32119c23d04663b12411c1bd0f810ab615687c090433f140f9481f8afe1614307481d816e044c02b48158b9a3382409c1cb045907ae0f5900101fd1f061b187c090231714438480f856a203602180f2901716fc2de8a3a901310dc6c94805894a12ac5f947e98416081476c47e396ca2c9c1868ace88ef2b2c5b1830d164511be23b846f0c1d1f8650e87df93e60c34505428991660a2446b47dd9d42366c0888e448faf3d1c56545798a8a15e23e9cb4b16c212745b447cd826206123e5c59114d51f26520915e8f8f196c3b047c582061f0e31784828f7f008c1d947bd808e0e7a3dac597183d1eb63d68ed11dea07ec6ee47ad8f5a080c0fe8daa8f5b3ad41048db88f53372c86d473585661902391d06d06810f6e1ed8e8d040636521edc20903fa365a1a0cc8b07b63acc1a08c8b07b63acc6d4469f83e60b822d2caaf160e0c345a545a1961e2ae41868b5287b7322c103820903fa36da1a0c2011b490ce65a1807f13110ca659d830705fe259218fc64f15ed04f609e8804862f16f450f42f9860a0c1c49c429d8b723fb211ac4371ec5079e2e48f80817b02f4429829d06820044194806d0036007434f8503017a217c2848d1501de1f2430881e70f42205442287b7062e1f8c18082f8817b0d04008832900da006c00e869f0a12140c33086651a2a03bc3e4829d017a08d418f822f0f7a0c042d083391042207440f83db10450ce618086111cee0c3c1fb83e906721c8c10b807300e20f7c3d38e9b0f6a064442e4339906a1eb44198c89106d0c7e05e834100220ca4036801b003a1a7c28487c9053a169441c806d01de004400d801d0d3e140c284823505fe34542dc87230b7201b407780110036007434f8509046a0f7c17f801100da006c00e869f0a0634540778611063a0c7c38483f70e6a1ebc420819120a20ce239ac0ef086211242268843094a127447045a58b4a1f4a11ac011003a0e7c68a807300e220343d4880f1016204c252843106f216f484283df1e1230340e8823510561f5a05ec81b0f421fa41a08011065201b400d801d0d3e14243d083170a06345407787c9053a18441808723017a1eb441982f9106d1c8e41f8735109d02f610b830106820044194806d0036007434f85090f420c5c68a87c9053a1844391832900e601c41ef806d0682004400d801d0d3e14243d0831700de31bc2d68543017a15b23d2cf471f563d122d0c011003637043fc434186521f241a085a10f8616943e987a50f8e1efc3e587c50f9a085c18083df1a4d169614e86c30b491e963e988390fba214440987a510c91f762cb829c8fa70a742cb87e08f870d042d0829d10724364194829d0b2e01cc037885110261ed4432812103120f7c73347a5842e1e3a2d0cc7d0b860d0419487a10b421e943e947ab8b8616523d2c32900e601bc3d58a3b0fc61e943eb83df02423354733818b0b2a1f7a3d5c32900e601b43d587c300fe1f743d4881507be383c650818b0b2a20423eec32900da01bc0908217219237f43db818b0b2a217a3e1c80b042e20ea3d5c07100de1e3c40587ad0242332c731818b0b2a20da3c7c07300da01c4037807f1c46380c1ef81211029168603680710f621f1c41a87dd00fe3fa47068c990316213c2cac6710f1d0d0614e841b0682209c2ca8adf10a10d0614e841d083620a43d985c5065218cc03785a10f561f0c404818b024239a42678f810681168614e841d083620a43d983290f921844039807100de165456f87cb10261ed48ab81210316219473385a11cc52b7e2e2801900223e040794829853a166c41447c980da0074008801b09ce2b7c34f87c709da13a43e2841d0f912b7e27a84ef15be107442750d98b2e1f2a421c7b5094a210a7c0c505072244a26bbc38d0d8d333e407880b07be2052634cc69106e13a441a4c6989da13cc4274839853a165c41c482b80da01c43594341853a165c4154317862e31a451d43298152029c050801d068206c40d581e70b860ca488b87528b4b165c41141e783ce0a721a0c7f922ba006c361801103c6169436180a100e601b400880590ce6170c3348005068238aa2d2c0a7014200640088153199e06b214ec29d10e9137e1ef85b90b4a137a14ec01d053a0eb483983b2853b4364312910b22a645543208d7721b202848a98011014e442c00e83ab036201b400d806f1f0231bc02e80a900e20acc0f8829ca2ab199477e5153a21600746bb83ab0c4a4364053801918fa12d421b8b79020a3e0631282a305ca412416d84791f01442e17487f69aef0f1c110429d84ae0a743f48eb31aed436600e8875227a0eac85a83b2a0f317347af505180e601c40378e9b05ee399a759c2030416082475950498152029c1944c6d80da01c46364fe9901e085c4294d7780da01c46bacd751fd235cc1188d769fd308cc11b8da89b83078c8ae4da7826e06526bacd751b4e08f46e047478b921d1a7d7c60105693df62e4856a8743171c1d04f158c96) (q (ReplayFast.packedGroup 6 0x9ec4094f4393ca0c244a7477b871a130431f86630cca1dea784c28103d236fa719c58d1e851d262fe85ff09821d22705c551037a15b2698c06f1a61135e0e9824189ae0902661c39d073217246614d4d80ca01ac7054caf8c2618545ff484f8c363c22422ce33195d1d0e4278844880b100c20243e186061d0a1b5c36b07c1267e4ce89a9133e26846a64f8b8b7a3e2a819c64f164d40a630890be97a3118c0b74b7196e22eb41bb8bd09e9b3d344bc4f398a1e2e2a785cf391e16169c79b501d861227ea800cc09093e313272dc65b22111b4e0bf81730da640420efc5cb03be075c4164d9989ee0de46cc88649473180430585868b17162c5ea85c114c5162e2df85bd147106662c5854503311bce68886090eb109b67a886f304d920a63098e5a8e8710c4090864f10521d0c293874a8e0f0c343838f509f3b12a47ce4fed8b2e275a7f4c51b0f89077e2b5872503be15ca3e3c0a90cb61f1a1e5c06709b6104c1e54f4d9e9a263a3e3c62f203a1f1a7dbc41520bd3eae21b87849c0313d47004fa1861a18da7c0c64f215d3d4618682fa9e9b0c344b04bab894a2eaa7a4c91d0b6e248269cc5b717bd2d7669c8b5c84d709ac1338edc9ac7358c5ae89cf031224827a2c97b0322265a409c6010c0e18344094f098c3a2ae235cc5050d71391630d8c108cf3057433c4e418b7a3912715c0cd0479332e0168cca848316ec12047a389da1e8a2bcc6190af129fe0ff8a7e9c470f1c71142bb8cea0aea6b5c525050d09de06782769ac3406c7154d3b81623902696c29722cd336e2e3911e97cf05445f3488d80ca2232576c43715d91a060ba80cd050619f411e80bd1ac201bc66d8f711ad6136c80a8d3b00da197c28882550d023fa469649ff803a27fa77fc2a3209932062468c80992b18bc64a4d4d8c2a3532071c2ab01c53b6e2e38d249da316dc81d48dd8b6e3b6a2bbc61b0aed122646e84889d9b149482a4ec585523e8275bc3c10855369e0218fb68cf302cc6d3416f82ca19e204ec16f01393ace13f81f69d370d748144d639ac6062c0c8898a9ac7358c46a476389e60de424e87629b6f12d46db4e938c4e12d431f46e78b8e1b9a747c30d1cb13a3607b86d89cd30c6c82d82fa994f188465346d788121b5a733c5070d8d0efe0cc8375077d398e3c98eb72055073e0f681ce9cb30a846424e4b81b2041a3cac6750f2a1d42722c4f71d1d217630a885c8577140c15d4d7383a635ca716c4f91e91389e1c88f6e8fbb19cc3ee4247861201fc27d8f51048d2f8e264842309952e161c58cbc96f72fa4252891491b7236c5c28b7b11fa125c5f14e238a7a17526a0cd410a81385e2a68f629c1b07a4163c0f7058d380e16d82dd04fe20826fec11f027207f40a44dcb9d2e393c0868db89b830b9436a445588aa19a26dbc43708be36d602286769b570a8c8894da98c9e0a8434e4da58cde0ba43c64d978096012408c4d95890e20da6c9cba7172a12445c54d679f4a45626acd05302b1258e15982dc82bf057c0ca477787161dda49ac963126e0bfc49a4963860a0c044b14d2786120c1c50a4d2386120c0c504476f8c2a1dba68ac6e3075533ce00a801f01e51af605286bc99d303ac0728cec8d4f01143534cd5861a2cea665c3b901f241a440e48578826215a649c2f50be21572645c0df1ab132261518c6f87c2427a632c5bd0b72315241cc72503ba20e23a5c3030e9633ca60fc03d1b692f9e05f8adf807a024253dc5971739290624e871a9023171c4084989803e004c0f140398072017a4b2c64f0606402249cce930ab63aa21b6c36d07d9242e282904e91d717143388f4c91c30c340c481a4841b1b6c10648718c46165c245914a90cb0de467346d18be23d5a2bec54d206511c6021915c88970624649428788e230bc3688c330c3a2afc2f6891b0afa45745ab8597089627240c4830710ca167c3c4878b0d6a137408d833b040a0a1c66e85b50ce217a2432c619186e186c60884ad074e2e4236cc59f022a1ad43c4444b8bde03bc5f884a508960de41bb8bc508322e422afc59703a616fc145855f19ba1d7c26e84672056044c108457d8c36304430c8c370da230cc48d83a903a21b642cb90d10c120e9c61d8b91198a12b402a857d077d1b6630c8c37123615fc61981d10b2e079436c861d157e186461b81ed0546216c30d8c110bda31d487f8bf1004a12940ed914f14ad1b660018c3b198a1b6410746d18c3230dc30e8abf0c36304442d83a71722166c7b78fd1023e1b42238c471185d0bde7908f0505ee3a1a2bec36f06ee2fc4258878488e311c42cd84b788462e42238c61d157e0a8c42d8619186e186c60886170bae30ec23882e3123615f45f884a50b3e1e043ab84b70da230cc6318c6506f22e4442fc41b17891b46151854d2226409225bcc3b1ace12dc5c88c6518663dbc7e8811e8afb12c421b8aed0f0a03a4678835f211a1a9408e848288e3186461b861d157e0a8c42d861b1822185c2388bf1096210dc576878501d2351c67844718c2e186c608861d157e186461b85d70546246c25284710afa216c368858305b915f642d885f0d4911c6151876105b215f47968d4708e231ca42fc0a30352429a1a5c2a322ba0b8c1a7835105b2010c1a5485d89f21d0a427cce9109e12942558be290a7392c72c4233846638b470b82311c4d) (ReplayFast.packedGroup 6 0x5ee0bd867ea203381412a50eb81d23d92840c0bd0ae615b41ca872486c30d842624f9b807200ec2b94b899eca153c6d548518aa235023ecc50f188d1f168a38e2b0fb9147e7e190eb16262142262c59b21010d8622085c306c213142208f6f204a147c02387d88a3f0d848cd844086c318cc22083611ede4094023854d0b8602f428f87c521d210dc880835f0d4a10aa28fc3611ede40941c884cf1eee147c1af82190d4a026228fc54d017a36aa1b0c5c30a3e0d84262d0e907550d868cd8f6f204a011c2e180bd06c23e6c2628b8921160864644519b9ede0e141d5482384324352204c4090111147e7b79025008e15342e180bd0a3e1f14874843722020d7c1918fa5230603240618d608f8b0ea41cc451f9ede40941c884cf1eee147c01c82188a3f02f47b79025008e0e1432d854d0c5a40344228823218a147c2eb87c500a5466608382daa32f0c1418389448e3b1c740a2515f942e0c045714bad89e213cc5d64ae594320c04572490f895612444874eab87be3aaa26cc50f09b123fe48e849d11fd39762de8e5c89b30c1c26c4935926a457c181830913e94656011801703c5464e5358301164d110622091918b2e1644628518f9a3e0b5a61fc591187d46367ba86c6a31720cc2558454a31306741a84b978b2e166c5cb48518ce621442f4518785460b8c8ae906705b1461617187dc9ec3419c420ce4b05b91f1608183230b8a19cc31687c522c210fc7b0884105c204c42c18185068a17a28c1c673017a3e946ff80aca3033e941a9516d93ae299403f8bd6935b13b44d64ced8646177e190917288ab165c49444418546110453d862d017a45b420d842701e203a40778c1f00b233b48c085df0bb6178c6b08454a2db02f453d91830bb6177c20d82a3088218b47ca800522da115622a860ea30729ec2209181817a18b48be81ed22ff0e946a0517d817a161c8b6c55522d945ee6638d60853b048414e5175887644028b8c3071e29384e6328bd697e7165c6004be59c26165c5f28bf29c27165c7094553802a45ea220c553054629ec8b8863322ea13243a1862d074a0f2410c860f22ea11022a9c0bd22ea154c2aa90f921b545ee0ed9179807a3b6a8bbc59714c945d61d38a7aa2e7109c0565171884629ea4ffc01713fd436e8b7859721b545be2cb8c1ca2db154c6a04aef893212b45774d4181e235028afc307126929ee2cd8a7a962313ac2788b10a2b33c5482689ac9f572bb47d551578cce19942f4515595da12c47d5c39b1f55454e2568b8a96f72dec2458499120d436e4948c011c5a275a84dd09b183212ac48a509b8922426a5cdc2d917360b727b1c0db02613b7e2e082469a8303a40124b9b8646041a5b5c64b18a9265606c82dc81c7038c88a4795860e020237ecc8b1ec51b7e06d80f28d8b37c471287e921823c62286cb6b17362652271c5070dbd11fe0008ba686530dbc0a1c4b11f5504fe1848ede80032a5c30e832922aa0c7c5ce899b0f2a454c0008b9509ea45642db8ba480032bdc1508795133619cc27f8143090a04fc18590db171610dc8ab8fab1a822e4428684ef06be00043608fad20b6138c17e868511d628ac23f8ba4827f12143ca899b15ee436c09f8b8a82871e544cd8b9d15ee187437e814322ae3eac5c884ef00021b143c1915e82872e745c58b9102862bda37ecaf7173a12c45c58b9102871874308843322da36a42a38ba4827f455c7d582fb17221bf427783eb000304fc0008142a2db1e048afc5970c690ca68aa8a9706522bdc5ce899b1676457c5ca818d22ae1c1a8afc99b0c3a0c7c20e8b770b7a13ec8acc5972051455e0908b90a2ab03bc54b91538c3a2bdc5ce8b81054223a42528611063e2e942cb85470c6a1e0434e84311721428633a90a08f2b2bdc181899a8577069c1ec87950575453e3948c8699ab453c542914f19aa2b5a8a7caf7061a2a5a6aec2171ab9452e0e5822aa283184c63550ff83a639b239fc12108661cfa6aec3df086604846ae84e4972f16445cb47398e72139239fc73f0f4d0ff609083fc9e9710dc8524e9182423d2a5b5c4ef09f62daa5cdc4ed13212e1e5c384fb09ea2db25c3c99709e626425c1c173021507ee08681fb1d21238e5cd88e309322e1a46fcb8f11be12645c14ca5861a06446528e5893ef43fc56b830513ed38ce30d90289967074c3c9828b0ebe119c719497b8b2e34aa3aec30703120cea17cc2f912f60c2450643f78eba0fdc65943178b7e0c5a673c1d1198914ae27b83790ec617b42f7852b19cd34ae7208d2a9a8b12946a251298b7e16dc513485d894a217288fc5cd011a095a889c61d205109063c981d3051609043af4d459c823512884c30105e943fe18082ff1419436e24c88e8a1b32dfc8598b9a9f7721946aa88368a5b3eec296438387061bd2862c1ed21893a3624c8e8c8a2717ac2f98512a19307742e587f4816b172405a50bf8b7a413284fc66506a9423633986b8a08319d48205085885e36a239bc5c50e6d41a6218885ca0bf054c65c50558b1a3302659c48d19651356338808887b70f6c74a8da303f63a62007c4d5001d413632691409fe33fc40b747638b7a1d8a346c48b0d1a13e482641c38b7a15140e1505185fe3d42826c48b196536f61028dbca07f13d438d4c4f86020c0c4a54b9fa07e313c2cc8b9ea07f164c2c68b9aa077)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ab40c28c3f008d0e961c68bea830b022c0778047098a108c0458361017a0e941d380fd0a3a45947b18297064a06bc0c244558c1a180464b8a38874b109c20d85c7220207142a9809104b20754847917d0c56455c1d285fd22f90e961e385871afe4332045c91f0116011c26283610846122c1d291470136402c7e389af1a5a3ecc8ad81dd0f12061c2698832874b011c55d808b23210e06675819d85d634fa045c04721c22a7c2e384c50846109c0459183033a456c1858be5156e262422a82a10d1e03dc1d3916e8117131454f804721c2022c7158361064a108c5f2804703aa2a7c31980bd070243e478e83a917c5022e02384c506c218cc05e90bb054a3b6c1d2808b21e52a7e2628427153d30fe8c88abb86c218cc5724a9f808e13141b0863315762a7a572c2eb21912a7e86d8047098a0d843198a9f157743848648423155a0baa54fca9f23212ab605e8aad228d2a7e1d384c4940b2b9418282ff14090f0e1e1848291ff40cc47f900894b32aec55547cba33e457a1cac619153d011e2628423098a1f2c61f839514b23fac5dd8fe1008e0d844d7807d0b22464a1cac5c3017a45441ca80e781ce1c925ecc5bb17b12e1630582a5054e20b64168cbc94b330fc3e584c5017a1ddc5c2854f2209229e45384ab14b11f2e26284230f95359e60084a51251214660184a512551f2e3e584c510a230fa556c5d91f8e02ac6b34a17a32e285c4c34851817a209e2e1915121d22142411c823128e0c0c502482386120c044b947cba256011c2628823104e13d420d87ca946b2b0c24e8aac8f97208c51a83090f9528d67f5836100fa164481948ff94ce28d2402c80511fd44ae02389ae9fdb0c245054d678ce606b48c04c3f808e46425f9c021002e03ca419c597187d0e06319836105d5011e1c080ef008d0e062628423106613146a78bbb07012aa627b8a869067359c4194a9995322a6c27b8aa8953313cc2788a9890670e0441984f117e50e061c08d678846131250ec2b501d643ca4f2d107225628721c0c047098a02f44f28f6f204a0e0488249e593ca45dc1808988958f06741a949e59fc2247c51984c50c220c743c089e493cf029405181a3065a359a4f2cab70c3a2f947d9495392a60c1417f89e492a729cc18089e6923f106c26247d392a613d427d8a9a8d1b1a344dc84f713551a3627c824789f62eca023c4c5008e091c8a2841b0846165c5e34247808e131420d84231345011e5638935098a1a346a78feb06c22b1c023902503a245147f08423109e18cc3e990090f92247c1458246958f1a3426291451a9e3dbc1c783a7098a109c319805908461d0c33984c90432142c04449ef860a253220bcf470f1613743c08fe1066e467441a87e0813b105c04e47d38c662a4430e87d3201127b656389ed0b6e27ba563c5bb0b7e2b1a715c3610b2e11da614c5bb18a9203640682b49313165c591468d9fda2624262841b14661a3455b861d0846462c8044989861245da406c98910192f961d38be4956f0d8455b402ba2ae00ac715835492a7254c279895a939f1cf44e74b4386f22d1255bc59715951a362cb8b6a898b1a342624a9f8c36187455b4a678b8216e45334a3597b228d454f4afb89da13cc6144a35946a2d0c8cd8afaa203440412951a38072031205fc0bf04a92dce5b98a1f0b72289a5b9c5bb0b822dca894c4f5133543ae18f8b9513363aec5154b99a252288c2dd8b988d6f173435b4ecd870e38161528d4094f7030c702468d8d1a29ec2e190e9204a02f48754dff87523eaa4e1c9c309da269250bc309142d2ef62778bbc918316ec460468d8d1a166c5c0468d86c229ec6ff80471ede0dbc31980410b361a32023d02503b23dbc02380bd0a9a18ac766832506be183c21f87c09bff166c5c08a7b0b363dbc1b78633008237fc3464d5d85423572346cb8b0d1a266a6ffc36114f6170c812867303b237fc7b78fd1008e153405e862b07523b347b28ff9087e183c0a48cc7234308040b34dffa16237fc0f8519f85fe0c14501519d96c631545328b232337085c3d24abb89d62aea766c0bd075243ca528c1dd0ae528fe7668a3f09d629427b6c3851ef9239622988e49b0743540794bf5886e15346394bad975a2f2427b8bf499db0d4435885408cff153c428417f8bfa182c30186091c06036408380ab02fe19fa472c1f304e6094a220c0bd1ec90d861b084230881208e2c889dc8fdb075c6a0439580260e5441190808a3f277427784fb177d11061b084410a3e1fb42624823a1d202f42b586090c0617f46d347ed8852170c87480bd0a9a175c05683ab086e12c47f4451f88820d8447284c486c311042e183610a3e45442a880bd21d2350228fc44106c2170c05e8ced03c207646c1802121f21104411836119da077428f89af0836122c7f0893522d21fb26c1c0bd1b0533b622088230b863dd42b9451f8b8602f423882e322ba076428f8ced1b0720b4392856a99db02f406c8ced05ad122e24585911759122e24584f70b222f22413c591188d1fb63088feb0fda209a4d7c59110a5209e7b690088cff15440f98826891716445fa42478c221274245867f048e2ed2411c63308820d8405e85c310c640941c08f65211645141d384c90e86153431688228baf18b42eb81ef0b0d247e5fd849117d119fe6c189ae84f309e40c4818d123d) (ReplayFast.packedGroup 6 0x1be426e82b50426181c152821b1db62b7c475896d22260c1c4bc41fb8b8e003c2db861d0c9618cc175808b0c6a1e043bf87890eae1bc435a8cc518c607441b782b50c1a181c14f82a51db641fc01e86ad0b2a06bc10d80910dea260c192902913fa0a6445a86ab000207ec7ce818b1e990a66319841b0999086e2e380a50532204c129400f8b6e1874325863301160b0c7a38c9f0efe074485d8607053e0d2400788eb058203bc10d400f8c66022c30e82c3193e074485d86070c0218341a4914b1e8e1e0414f80ef0eae11b4230800f043638a420d847e801f18747638f470f02184432585470d3a0d6c3bf85b7001e0b0669582c108d6444a007cf470f021d9438b861d1d8e327c01985470b6e192c56d9113001e074c4fd446d8116192c2db863305d6132444e8f03139e444a1a4c633011618741618c9f03a242ec30382eb1d8e03bc7a3878b09ba1e043b286f90b8e0d24109882b19d62a9c50e847f1e5a0e8c26442c38c3a022c31a82c30f021d5c66280ef08da17460e98a111a56283a236c0ef0c660fcc5a58e2908da11fa161c08b0c660bac30e80ef0b8e151c2db86350f021d5c3b28cc518c607441b790bb0a92181c14f82a50ea63b6c83f815105862344464876311950b0e192861d0c6a1dfc37881fb0b4a34ac5a241fb85860b140fd8dd287a30f4406245ab89ea42ba2c4c2050eb915de2ca8605018a1c4463345158a922a1a289c1911a65020627c8513010113464e289c288db106c5a2446b85fe0c144fc421b9e8e1e0437c865281af122c889400f9e8e1dfc37887810df2187430882a120a21e9410d8da90b12035c0074415a07e23421f2c3a321e50dc62588dfe869316dc1a4433b8f42172c19d4349993e151c76381d106de152219dc0eb21f90c4e18382ff129d0c46183830512650afe5258cd7161504fe3258a1313022d4409f84ef16990a363ac81e70cfd04ee1508a0f167a085c09d8e8c832f000404583950c6a1e040cb86f9051a0afc4528cd7117d0afe04588e116450a3604583950c6a1e043bf86f10f121ad43c584dd032e18441838f150c961d9437c8757198a16dc1b8831d09de267c45d8717060e0624225833b1b2e0c4c18883e50fc108c6183818908960cec6cb831306220a341188705069216aa0cbc98f072a022c31a8781082a000404586350f021be40cb887719ae21ea0cbcf5d011618d43bf87330de21e043ab8443032e0664445419793de152c32585250df2184418e899f12d603dc2bb819708da11ac2e8831309a214543a282be882b1be44a38cd712e50f9614682310e0a16ac20a83e490f321e44a8488b911626f44c38e8f12e120e607480f110711fb63d085cb21d21fb24bac9751ad234a45ac46cb81621b2a368c6050da12e7e17f8ca484db0bfc136452b893a14aa5cbcb97173d19462f586508e8f2f4c3a34be38aaa43125e9c54f1ed92f2e0338d4c978318446574bbd8c26324a3a5c64f0e95238617f88e0948313c4520480f8546203a365c0310d951b463048efe8ca3194436844df89da137a5d7c4f71da120e63d0883896bb441450e4549a23e432c377437186e215242ae49cb9ac616dc4ba8d691a522d724bac987111606444e5487992b6064443c493d927a0c0c80e493d92d20c0449e494992920c24180897497530c0c4994949940e0c0c4a44b018c3a327a56dcb0114220c0456d4b01860a0bfc4fd48b5916a0c1c17f887a94f32c0453c849916ab21f4184889695c3349c4c24a7994260c244c04a7394e60c0c4a848b590fa0c0c45a49fd930a0c0c57049f583163a3244eca790c6a1dfc378878112a624d432c854701de27f444e830115b62d5456e489d8c222274509908513e927f649a8a7901de18d43bf86f10f02254c32c830505fe22744fe8b55885e3412588c30505fe281a466c4ad11992c06182830710ee126449f4ae7860e0bfc43d849912d529e630d861d1ffa0bfc53c498b95f22b9c181898a95f30c1c17f897495db171c2ca4ae3a1123e124f0c08b125e27845698b6711c22caa55dc7431e592ade1b18ab5808a0e7a488c4ad092a24344f58910955b03c45e949af935e1c42553c37706ea2be2466c49511992a7e21b8aed01d2429251fcaa309f62582222c33b066e28fc14442c18c22151c4f58445058104ee09d82fc947f06247a64a3d96aa13a427789d2914313bc450495989de40a24aac95509f213ac4ac4955954e13bc4aa4a39955613c456049c598562712501d1131581227650889fb147a3a3c44e49cf947e273c61582171621273e4e28217160213a458149c597da2fda42ec71b0bde18744598aaf10ba25820cbc0f7032e32124e1cfe10116444a4dac4f511e1269e4da89c509da269a4dac4ef09f62f0239ec73d139e13ec5e549af86fe35024d6c84f2051267e8cd8f51061a357c09d893f1cb221da4c4c45f08723502426c077109925160d3850301b6056248fc91f12e20c24501491f86020c0c4a24833906625c41838ae2923b229418088be90670bfc18189868f3342a4609468f923a13d44454653980e2c1c5a58cd7148d161e07484391ec9093e12787988afb07842be448b938613ec5de42479342091c24544d389de2ea2262c4c5136a13dc4d344c589f213ec5d7448b8ca619644d089ad133d061655a84991161022e04580ef098a011c0c28423084e)) (q (ReplayFast.packedGroup 6 0x1874319829f8b6e151c06ac0d51eae0a7c86140d78c3a022c18885a30f021d5c007816b058612640ce864b062625ac0a186ab06de367c63180d68627187404585a30f021d5c161819d06260c44007819d15cd0c4600784ad06220b1459d4311801e12b4000808b0c3a0674007849905860c442d187810eae18441948f15066e050c355836f18c62d0219bc2c3001e126430e808b16a203541508adc8653022c18885a30f021d5c1818add0627050c1b78c6310650c464c080f5130d0b0e00782c3094a12ac5fd42c3801e12ac2568499033a18740458611058605ac2d187810622077414682c516da45c44cb4311972a1874325831116121aac6e8911309ce2f1c7bf86c686230c1c4b742c3801e12ac2568499033a18740458b4f05862cd2162c38d10710b0e355897d167e16e432589fd205109e6476849511b108c6442849510fd07ee2db85b911e506760fd82790c6633ac1448325033907ee13c81fb0c3a022c2d187810eca18cc00780ef0c96337c3a18231100a16dc2a389eb1eae0dbc0e8854910860de447e84f322260bfc45c42318f42077411890ba84f307ec045800f02d612940778b0683f707ec46b423181d60f920fdc00f01de06962528b4a82d718742d1877f0de20bfc150830d058a043c0d2413b969e35dc59a40f5865227aa06ac5a30f02192c308854713d61a741b78230801f003c569800f125e03d406a800f15f2278207ac08b001e18cc17580d5027605ac07a808b0c3a18d43c584dd03f640ac5fc8191061a2c620fdca070a26296a0b5c08b0c660bac007861d0c6a1e043c584dd01aa04ec0b580ef1622171419281fb0ea6134432b8417051629ba0fdd0a31a7d05ae077816b03f629845fc830d163d07ee7208a3715fa0c345fc416b94862fe41868b048277003c06a863305d604ec62581911a662caa09dcceb21460c9469f40f58b8604ea06acb67001f003c459808b02d6167c3c584dd01ea03541458bf90eba3d3206ac08b001e035407a816b062224cc3f0844a81eb0354007863305d605ac31980f50b7627b42dc833713d103d6325808b0c6603d407785c312a642bc020841b1a8e1d4c54c40f58c96022c07789f3060a03d452c90ae82d7003c54840f58b76318206ac63305d60b0c10d808b001e0b0c13c83130b3e1e2435a87810e52145c117864b03f6255485785b70b7225745558189089638b436c811b028a03540b586f701e907ee2e3808b04f20b0c007863305d607ec0d78ea5031221e213cc00f01160b0c325863305d6171c10d8a8f0b6e09e40fd895514e6217213cc00f0c660bac04582c312a22a340d78278858718cc57282c2866f106c02042c381160b0c007863305d6171c09d80ef066e16dc56543378c960cdc51c90af05fe29f219bc59f0f021d943ab864b0a8e337463181d106de152454c90af05fe29dc7208a748587003c31982eb01161fbc2cf82c30f022a3c39480ef0ee22d74544836f070a2aa422742c38a8e16dc2cf8cdd0f0207443ab876501de318c544836f1b321452160d0f305690a661808a40846310b4388408181de133a007c08b0c3a18d43c584dd0c660bac00782310436020414c8307058222ac145844485830c1c30e86350f1613740c4844b20561f7a14cc08b0c3a18d43c086f90532335c4bc429984362532040c08b0c3a18d43c087290c660bac00782310436020414c898f05820b0c2dd864b126a022c30e914d16950b0e5068a1109f2113c1b9841d141d0b06045863305d6003c118808104360a642e181fa853318cc1758299099e3cb214cc61d0c9618cc175898f0586187431a81af0f0e1b6c32582990b760c242d58b3500aa0b044be90ae85830a341c881d11ede083c0f48b5a8533285413cc18b1d49020631982eb001e08c410d808b0102108c31982eb0c3a18d43c0864b035e3a9413c82990312063445188fd0b761e5214cc64b13a60644441887709e2230213cc63305d60e948a28d0b0ff609e2040c423001e18cc175823104361874325808b05320b0404082c396aa225c2dd8414810318cc17581af1d4a187431a878103162b8450a8b470b760202160c64b0116261449b897f0b7624d45204299874a451420d81e11a16025c3fd8e350672286210dc7a103ba1dc415a8ecd043508c600786330082003c2e1863305d6022c09d863305d6003c20d80ef15ca1874076808b1e5a13241d38d0b0ff628145d688fe81db170c31982eb0fe9039e07680e6843733cc8bc86ac83f716542bb83d11a85003e0078197811618cc175832508ee3c8209dcd470ea5003e30e864b011616dc00781fb02763d1c7638c9f0f0224d48898197043610740e98cf50f2a3524516421b84363ba20cbc2990846107400781fb0116187409d8c9f126a3d1c3bf86f10f021be432585b722263b1c1b782990286267c3c584dd0f121ad43b287570002065c57a857512ce22dc11889f88533192c2db813b0116003c0fd861d193e24d4889896d04373d1c3c584dd0efe1bc430e830d229207e419b413b83f6003c2db861d0c96022c31a87810eae331449a82990b56086c09d841d0ba104ee30e86350f021d5c631836f198a192c2db8935053216ac10d81430df218448578f15083a232409d8ad88533074c49b421b83a628520fdc00f0b6e1874325863305d6022c2e381fb1e8e327c3c0878b03a2) (ReplayFast.packedGroup 6 0x194e3398cdb081e1a122e8ceaf1be2043473045a79c4a16640238b2118a6298c493821700aa371a2c3c2e91f5e18e22bbd0c10faa0d4a2aec55d196236c40ff8eca8abb3b9c6de8eb88a9301145f9839c8a2b01141ce45139a5a1f7481d82b489e73dec31d44ed8d861f12274c41d0bca33847ca8cc689a7010c0e0860f1b4e153c0f1440388060fb2268c3950e35129e1748f82891f42c47ee834e88db169c7a0446b97e60eaa226c96506122252225c0a5015606b2222c2a30c5a0b6419182a30c5a2102216c53d06a90f8630a83e0882f2e4479c8b94846f371411b8dae882b37146f685a71bcd0f466b0834e872337bc6e485a71be50e26454849714990d6e3918eb306a501ee171807a86930d24254848f12250d264918497182d0ce68ae82a306463d8219bc2e922ba0a8c314832106463f5c4204329856a0c4e02181b2862315fc16e42c38e9a3e8a15fc38d0566409a14fc373109109e657d8bbf09d22f22123c4ed09f6272206bc65901ae134c4ce423191561264527421b983a126449441fb83f613ec276894083f724ec2778a2e834b168c3c087830eae2ef20cec65120510616327911282d71d5c394855d0bea113209fc07100da095a09dc4370de903d62dd90ae81af16e48ac40d58cae091a007cbd31eca1d1a000c001125e000400784a5180e035400784ab095a00046258ba502860dbc27f86ab074e35dc5ef8c591b0e315206ac00f09323094000c0011166000400784a5155e035c00784ab095a126400084850116035407a813b027e13fc6bb8a96827f20ec325895b152a1f4c54d83070b7204fa09dc4ab095a12642428a9302762aca07aca8b150a2a3427f8d7681ab035c00784ab095a1264000808b152203d406a8a9702860dbc30886ab074e402c2d189eb0f0225748b88a9c81ab192c560895b152a03542db830709ce04fe8148619074e2b0a07ac49912ae03d42778ab081eb0c1c0c285b70c9626b206bc00f094a03bc0008aae81ab2b045598a950b6e0e9c36390bd1585000600080d50c3a022c06b85a30f161374455828917f1035e46b80018116035c0078001094a05ac58340d7801e12945a5800181aa1874325800f090a022c308800101ae03bc07a819d0b461e043c1813f107607ec0d2911283f716ec2dc889a827f187404585a30f0206742428611027e08c478a827903ce1bcc2c38d10827f187404585a30f021e0c0ce864b090a18447e6838d027e16ec88984e708be037c21c81a503ce3d94379413f8c3a022c2d18781033a184443b889f1e2a124444d88eb114503d6077800101aa1874325808b112e21f45aa85bb12b2233a06bc00101aa187400784850116035c2d187810eae04fc21b80ef03f603d437a41fb833a1874325808b1466086c889419d860e0c1443b413f8002035430e800f011603bc53c819d046207ec09f419d801e035400080ef14f2022c30e85a30f021d5c325819d0b76444c10d829f03a23314494429f801e12141c4860d0c6642ea10dc5a30f061e0430881a5834a3c5427788ee834b221c8268880833b192c43b88a50b6e2284889413f9ade243206bc00101aa225c84a88d28003035430e864b001e12140458499095a12ac00080d702d604fc27f819d107635dc5b980ef05f21434814419d801e035c045816b15de003c06a8499095a12ac00080d7011605ac09f8485027504fe045864b090a2c2441d8a3115e60e346bb8e6709ce444c18383051285035e000800f095612b424c80d50c3a121406b84ff027e35dc59d413f966604ee1c687850c1232f206bc64b0116285409d85bb09ce141c57090288003003c25680d50c3a192c04586110b461e043ab80ef027e035c0a1836f18c6000450b86ab1466122c18e40d7801e187404580d70b461e040b5849901aa06940ce8aee834b1be415f419d8c6604fc30e808b053d04fe00780ef0c3a022c06b85a30f0212ac256849901aa184409f819d173243aa0cec64b01161aac519819d142e2f1c501419d8c3a168c3c0864b13d60dbc36384e7106a444c1838942827f192c0078a490f3226ec41a84ef1815035e00784ab095a126406a861d011618442d187810eae035c077813f02860dbc6318b6281af2cd45a786ab01de2cfc5708f1513090356319819d01aa0bac10d40d581aa035c0ce81a511260b0c2db89288587187404585a30f02192c3ca8906834b035c46b40d58c660c440d280d70c3a022c2d187810eae03540a180f586de318c49440d581ea035c0ce861d001e022c31980d504620c1c0fd890d092a238a0fdc64b0c6616dc81484ef11be125448440d581ae035449440f5834a035c30e808b11a603d406b800f119a231c06ac5470b6e069430e808b0c6603520d2c6330622035c0ce861d0c96003c242808b11ae069421b81fb05860c1c18991130b6e35947a4431389ce3e1c34742c39112129c43f41fb8c3a168c3c0864b0c221aac0fd8893060e40a478a89b4834b192c3cc85b7034a0c1c81484f509de245a0d2c8890922221206bc0d7001e12942568b810116003c0d2816b01ae0b0c252819d12d218742d187810c220c1c78a84191765069606b81a5001d035e31980d7062307743d088391d9a42ea06bc00f095a000430e808b0622168c3c087570586184406b83071e2a0c4c0a186ab06de318c5eb4313801e126460e808b0586))) (q (q (ReplayFast.packedGroup 6 0x85c4bb42158c0e0ad42fd876105b2461c0028101037a2c4c7618f6e816b001410a8d6121620022015c075069609a4015847122ba02d403a862f054611b41d783a888db10dc07481c109a6079c0f143a985462032015c0b50752115403a802b0e6d11666278d2312ed1156636807887530ea414b80b508aa0eb45e9919488ab01d422a43a980ea0a5c03c82690c5611642368269075218ac15a860d0c1608dc2f185d288db0ac440682b11ed63f94307446b89e61c6a22cd08d01690c461518d8306520c4222ac2b50f5a0a9486044458c4e18e21d7cfe51b050d1e0229002816b44bc33980750e0901ee0778f77043101d603a8f93000a0cf40b3907d1f8e047c1008583029101d603a807b0a121cda03dc07500f602d41a2c5030d7502d6897807b80ea01ec8508f01034e10a46758811200e004c886894480f710ac03a807b05c6279a03ac075067a44cc03a80b5068a102c36b4345816a0d147f28f7c868b01d414b8345016a01d41a382e9083a1ae4267434585660d121c8cf3d08da3c3a1a2c0750d7601d405a8347068a0ba417185050a0233cc7bb85771fee169c23f423784e6325a05ac075016a0ba435d853708b2133a05ac0b500ea1aec33382b31fca15b205ac2b300ea02d41cb845d0d7502d603a8347068a0ba41718269183e033c2158143052e178c6798bf30aee0fb47fb847f0b4e0cfc05a83bd076e08dc6bc4075856601d21c3c5c31ef502d61cb80b511f2249c496890521663c2a05ac055094612b41c88c04811f07642a686fc80eb01d40478387016a0a346798f93000a446c5784387811e170c7f28571227e40941b8c3870759023e03a841d06e2023c679807505c614f433a857706810dc6047839705d20b8c1b8818f0432047c1db847e86e3023c67980750cea0ba4171865306e20d4c5f3847f04560ebc19f83ff84660ef46ba433f92060cfa1d7ce150d1d0dc60478cf305c61f541a0433f948a128c454408f80ea107403a826902860b8c1b8869503ea0d0203ac67305d201d42678f7705c60eba03ac2af00ea01ec171826901d203c4047833f08960ffc35c80af827211140b3408f80ea03c41a982e30d7204e47ef81671ac2023c05781c5088b07e40a440758ce6175403a43ff83e207dc01191171e950d6e22f86670ae101d660f82e906b6133c07880e904d210dc1a982af00f63584852807506810d6e17482e306b63ddc1d7ccf30a2615721c4c5c30ae10d6e60f80f101d209a421b8353055e01ec1718d61214a0d6c7f2858e80eb09fc03a435b886e0d6c22f86950a260d021adc66705020d0219cd15d065909a6633826882ff15340bf43378aa2153c87c42bb85c6419c222402b8ce600aa134c26906720aec17487f701de131c820875105260cdc0fb84e885770ce407784ca84d30ce4253804107120d2c1ff826920ce465422283ae84d309a43398339094e0e240778489043219a41a582bb00f20d6a1ffc2690ce60ce4253838901de122410c8669057645741ff82b487130acc1c443ff8b8a0ec421585db014a11521c4c339094e03bc244826904320abc1d886bb1a2a16142ae435b8b8a0d6a134c3390a0e140c263833904d2129c020426987120d2c36c826887130acc134c3390a061424339915d07121fe40a983550bc609a21c4c07b22ba0ce4281850906b7279c215433998ce0ce4159835b08d6116c30b846b06b61b1422b8339055e03c433984ff01d201ec17482e30dfe100466d84ed091e022435d847f19b619cc1a081c503ea0ffc02383bd1aea0e2230bc33908d60d6c03d86168d8b11ac19c835b00f60ba426683490c2f0864247835d1a81144e2bb844b03e10d6e19c82b306720ba428984cd083a0d6c60f8cda86b70d6c1d544518b32315a1adc3390ce611ac1748513099a39cc171802308a207d429e84e906b511462768451055e207c27483408a2711ac289845f08720eaa289c46b067201ec33084ff0a0a0ec41d5826908720abc2bd4269a2ae0a4c89d826889e7252464f891e89db1dd419e800487ff0dbc35c8cf11002185c488838909da249c44888f503a613ec03f83fe89db015424b8bb7137e306c03f8d72891f19cc35c86f70d290af66c582bd1b7d0ce66338338869713b465c43398672457415a84f30c0e180430686750f5a36246c6834e8673144c19c807908d613cc1a586c5083a42421a5c4f30cea0ce4247846b09fe0d2c3c286050e231aec3d4434b89e619d419c848f08590ce623584f309fe19d428980e9067210748488089070e110408f433988d603a415184f309fe19d419c80891ede17ec3888b9a867313cc289867508d61d143c285ff0c0a0ce41a5474589e6144c833842d8cea13a421647119fb22c4c1a7469da18e425a279c46b0d3a0ad430386730d7213cc22e86bb0e0b17541aa44f38d3a0ad4303846b0ce61ae4289915d00f21834382845f0cce44ec27990a68e0b161c26646f39f3e22a452a89f11412297452683fd12951a7623586730d3a13341a482190d72144c37990910def117404446f38a260ec47b786d9a32a0eaa34ecf830ce611ac31c85fb1216116433485e50baa1a721a4c3491b251b160ec863b870e3502289c51303aa0a5c2e38cb90fba18ec0d4911b083a440231dc1750c750d267ff83488d5b3bc40888e4e8d3b0ba433783548d1f1b142cc804714c5) (ReplayFast.packedGroup 6 0xac1c685710cbe198c30781f70876328c11482711fe60f4a36bc793148d1b4e85d86c5884600aa35cc0e50546075487c87c106d61bba34ec2031dcd016605380a1015231ec02c834083e70d8c32941c983921c9405481f28d2b01b476d4279978e09e40e981fa8d1f40a430c88a6884b109463342bd857a3792342c5131e4919ee1838e008cef2f5461883df18a5194e0e086e885e31cec3b2831d05e2405a315c85321fe1f22310c4ab22390bc61788f588c2f193c18084548c170f7c602460785fe1c1a22ac455215d176e6e18bdc88ab115481445d3894a22f22d3cf4306022ea22cec61105ea1c6c39585ef0c3618742248aa4844f33cc113446b83a6093a226cfe1011611ac0e9844c8b0b10bc2438bae8a5307d46858d8489a34154268875483870de40e144f3856a07546a044ed83b21362262c08b0c6a1e043ab81d30f2613cc3288cc513b216ac6224491898a30c4590812113a90e5637984ed03a60e52023c0470f32074c29484ab0922227a294c8a309322922226c5850a5240242c2844d031625044998fa3127d1136226887684ff022c7f0891f178e42ba0fccef91db238940fc90ab1e3107de68681f704fe0f4a086ce951c9a04346d944ed88b2122c2764425884a016226cc725105913463788ca68897063426c43fd824209b21e9c44b06a5023e2688a5c808f28cc0238799011e39b4487408f87fa33143aa83d3011e22f445188f10f4e245a047c08f0932292458487a718150ff660a849912410e565198279072a1164379823d09da13442ce85a70eaa33143c987b5164a276c56683fd1869169e37885a7157a30d458a8c0f0542188470645a787a61ccc2d387a715423e8c5db45a795023e8c586459d9652308c56889df07fa30e2268cc17163630b462489d10e7e2f321caca331fc20e5402384f309a109e67ad8279178d16165008965128515de20c83ec8abb03c47a544e989d226341818ae88aa313bc3a5453797c213ec4f145138622436227cc6130cf5085e10b8c5289db2f546298b2113aa2b246188a631aba306a274c30705fe25da262cc411862306c493859d1591120e0128c8b01b2120a06bc4c513421e043c180d689a7150c397448f89922aea244c5bf127511fe07480f1004a0d8c4c443d98c9e17cc57f83d9160d11b62f6824e88ab186430e8a3486532bac181898e85270a4c50d82930651111627f8785106219da216cba316ea0f7c5c743d986f2355c43243d191ee241c295892484f339b413c43af85fe13dc75f43a988b615221a6cc27126203dc56a4347869a0d1a1c3c429013109a60788268842f2c8410b8a6286ab133c7bb8f34869b0c041828ae8868f282417f8a1a868b2c745b0830d15890ce612b81570cd10ca6183894a862f0c5c5b785c114450306060825286230c441948bfe865b444c565432986e60ddc5ea431186ea0ddc5d8429b8fca085c40b429386120c144c64283831606245af4269887626ba127c6131ae108f6496889112262464461892711ea1cfc454423791f613e42758886834314740d041bda31e0d320d4c3010f75068e05e90e71035068605a8f2a82fb400449841058afe1bf205acc4d187a143c613408f893212ac5da407b8a1e2ee203ad00b0b4500ae63380750056023c8ae847100f6069c1ec850320821d441918321191e107c127407b811e00ac07780b505ce01ea05ac08f005602d483a8040816b01d4015808f016a45742388105011e09a43178471054600ac03a80e522ba00d4269847d05b9041600d81e2811f00ac03a808f2082041430382b5216204967c98cc6820b00ac0478075068a4102047c02b00ea09a404780ef088a01ee267807a811f00ac03a808f016b19cc82f8684811f01e40158075011e19cc1a78355034608f465585e8811f00ac14d842b0a121aea015c0750056023c08280b500ea023c01582690476049205ac075011e00ac05a8105852e32e43ee901b0352107456f40b580ea023c30382b5005619d434e8f930169023e015867500ea09a4047915d08e2041431782a31e9e07740be880f065210fc1888e0282fb2ab40a14105805619d403a8105069e09a4047862f054611c48ae817d05ba06f40d08fc30a9a08d46c141a1811e4574134862f00ea0a8c015817d20ce0b720bec26922ba18bc1518471065210dc0a18c750382159c0f14105811e00ac03a826902fa18bc151847122ba360c19482dd0afe2c4a047c02b0cea01d40478355070e04142e38f7a820b00ac33a8075011e0d544758105069e06840e38269232a42440a1880d0c160cb41d682830ba50416015867500ea023c1a783550342071c22a8269056a0ce430582a705060d1c0a180f3002e174c1d6408f80560a5c03c808f03423e92047c02b0cea0a4c044823703c209a414b8079020a023c03a81e104d200ac14b8079075203cc1a8c0210759041603a829704d200ac03c83a9020a19d41a887970a3614dc8b0410586521b4c153810485270a5c0158237216209a403a8079075219d41a8880d0f2e1b4c28d83ae846f09a403a802b052e19d41a88293056a0ce430686010da6146c11b83af885a45821d4c675096213fc67642158962050c1ae8faa82fb13fc35d402b80ea031401541258c0e0ad432e869d07a2181c15a913702c2197434e812502fa085480a8133026e047c1b089df1296)) (q (ReplayFast.packedGroup 6 0x8a45ef429d9546351455742478b7e11aa0fbc1f70001086e20d802a83ef00ac20d859703ee086c4d5830315fd07de06b81d103ee091c69c821b8b2e18cc10d81f7035e45a41758ea4848f3c7c06a421b81ae086c14b85c703aa451c53d82d104a9086e2de81f701ae074478f819d833a03520fbc6c50001035e02c80d717ae07dc10d805901ae18444eb892918662c8c0c485508437016463241f7808e01645b180d781ae0e2c19480d6834b07dc692419b8286134c63a40d7834a035c023861113562bfc0cd8551178906962db80d717bd051630887090e16086c18e40d7848e3c7c1c480d7048e16f41b081a506de011c1b09169035e0a8c3088fe1053a0cc48578465090a426c21b845f028a19841fa8c7506da3ab214ec9d3112625e42558f80848f0e2406b82470b7a0d840d2836f028618447f0838f205217bc30d8e45161e0a746124395884609e21c7c9791382193c71940d78b7a0e241b080d71346069411483790c9626e45fd85ab09560f4206bc3890b7a0d843088fe101ae17bc6b5868d034a0c6c1bc8fad160e26e47488c0687170c1c17f89788653011c1944389808e00020d2c611034a17b42f58c6a870701fc1ef8e3886e317c41ec435b89fe44c20e7c555039d0cee0ee833a867b10e41c143378e921dea15fcf93043a0014683865d0cc2060c291847304ea073419e8ced017a00447cc811e84df13bc39c416982d20f2a04ec26f01390aa61d3918c8453312c2958c06808f457402382971a5a336c83f81c506810356328846d2051011e8ae808b008e016436280d5005603a407783a70212213c1148a33213618d43c082bf066e0d6c78f837112c20aa444943718612074c5c6435b8c2227040e986511d750cde562892518320aa607b82a8857f297c4f9894d115627d452742a983a63932114c05904510356362805914662eec15480d507a2074c32882bf17f612ac8578301160d0afe25282bf179e2a8c68b8cdd0f0217d468242bf8a5634ac30e8ac485532eec02c8a330c222994402859f0f062c8c327910881ab297c51d852b148d01e61bc83751701011e06a863300f203bc02342299e3e28cc6218a651252275c8b684ab03160c2438e40d580b2464402c8a330d8a18cc06a862b100903563628bbb00b228cc80580d514ca185c59140d58c6a1e043ab80d504522f6a153ceb306810a961808a64851b18bc080843f16f109fe0808e0283ef00f40fb427984f2126424a88e884f3454c48a40d78c22168c06b9028847b07b41704231800a0cf406241cf8552073a116cfc91455031e0638258843717ac6894185893a426202cc185067601620c2c0590b9606146798edb0dfe15ca0fbc0c115be029411641858fda0162076c3370b1d01668128beb030a18cc076915d01d60394020858f1e26136464d80590e4903b60c280ed000200ac1c780e503931c942c74185a04a2fac118818522ba24d40e4838b04363f84428868d1fd618640fb421b84620e2c0c2915d0392022c10d423183922fcc1d6421b9fc224d43468feb215d0726812818522ba086c1468feb1fc224d404586110392050c8b48f1f215e40a418e868f0c321c248158b64839306148ae821b01e203a41c482a30bfa1c940e480a72092323210dd025071a0dc20cdcb45031223da0c2c0ed0c66011c0008777005503b603c800081ab34ac31a8f550461011e02380d50002022c0ce8a3301da066c0c2419d84363fb44bc419b8056139c34686c706de0e9c63c851e830b061432790290bda187412781d313e506165418a0b0c3a074c0ce40ed9466247c2458b23030a2b2a06ac04701aa03b4015819b0c9e086c34683a720163fac0fb421b86020c0c4a641f7a05240242c8885083371a345838a8312f22bfc505861d0612170446284a504350356023843701da00ac074838d096603c4392835a811f2ec403f8a44808f023c02382a5045634248b281f6811f023c0cd80d484531e4c51d419b8336011c000802b054a45fa0cdc047011e00040158fe10c1a0a944d782a7021207d41578a330336169c48f88231cda07a40e98e711c9d066e4278f1f205240242cb8798812f1eb47cc819a811f011c0768b850055011e023808f01b2004c04b801f045607de4f18be114e20d34534807f1bed023e04790bb03ee035606a884f146608a45bd821a8463300c36b8c0083ef022c7f0802b109e163c339860301122fac273836f03ee18d43c08729089e24f480c859c83ef108c3a1408f81d2011e02381f71a120424812808e83ef07dc0238d09021203cc85d802b0afa213c3468b7b047a08c4551897b159508c6118859710e234ac5dc4231925208c460e423d920e26e45d98be9155e3004523807f01ee165c6fd423181ee31fa10dcfb320121e04394821a845324f42d3891f10e233fa10dc64f0be607ee2248b06811f278c5f08a71069a023c11441f7821204c40fb81fb043508a603f8df484372cb44f18c3d069a023c0908e3c83f707dc519884f03f6196448f89491cfe08c45058965129907ee4278fe11466086c51f81fb091642544d3421ba05240242cb821a83ef011c85d802b057e0ad2047cc5703a629c2023c1f70da608a40238491047a023c2498c26845328cc13c8395109e022c31a877f0f121ccc210827f098a43d422641f78da618c40fb8bf3076507de07890bb0e4a) (q (ReplayFast.packedGroup 6 0x3bb401680df076a02e409a86cb1c3205440a58e971cea3fc440e41878782037a0b8c4810a4104260178db881bf002c06f866b206d038e83091251de9037e06f800b099d037e778800b1eee037c335864281bf3bc400588da80c331f4022864906ba43cc7b4405780c236e2017c65114a5002e328800b085600bc02b8eef01be0ed47768359088602e4363840f1c3200c41fa837b079e1a6469d816c81bf02e428e817080af002c7ca402f8016194475b400b8a0a0fcc687802f1d2e015c0058fd10e21002e6878eed0dea17fc306843701be038c0848e4f030e002c0b6c3c91b71002e1da8ef107e6110c016881d0d221a4c7e9833306f6002c0b681a788c6147477941879a1e345202bc44320da116c6dc8eed00ae054e1dd8ef480af02dc1e3802d0172015c34886931fa60ccc1bd835700160eac230847902da393a017c1530d5602e401781719bb23bca0a9c50518ce343c38840b98ca2343c0c38e9702e236e41288ef10d5a05cc87d8153017206c47de8f77211a175205cc651030e3a5c0b88db904a21ab40b980d921f61bb473a81531a3e18bc05c8e19005202c468785350a7e3bcc0d58135034e3dec0d686d505620b7c8248b8912be3bb42e98eef080a3e520d6c539028610dc20584d50889054e0c38e9702e236e412886ad01b205cc376826b1dc6061c74b81711b720944356817302a619440d687eb1dba097429a8ef30a4a347c23090fb0172386405880491a1e39d40b48eef192a15da0d6c1871d2e054c29a8ef3083214941358ee302e236e412886ad1a3e118405c8e190162012477582610825054e0c38e9702e236e412886ad02e643ec06c82df030e3a5c0b88db904a219443568173035a051c73a8153026a06c468f90fb0c5e02e470c80290162343c19082d3068619f47778f711de60aa42e98eed08162adc2b486d484d7061c74b81711b72094435681730ca20c6420c82d5202a061c74b85351de614940b88db904a21ab468f84610172386405880491dd609ac209cfef1f2a39d40b48eee8633061c74b81711b72094435690fb01b205cc37582de84a30f1c0c38e970a7a196c0c38e9702e236e46878e230a1229fc35d8ee282e3061c094d0711d2d02e60c38e9702a2061c74b865120fe36e405c81ad0a7a1ab45f38419025102e683f8db900921bfc77681871d2e343c0ad817102ee05d473a8ef31dd6019c1288be71dc60fcc20380b904c23bbc1ac84130632215a32dc02b035d04a60158128835700ac0d541878ca2061c28fca531b71061e0c3804f0226372c77880d90cb611e428f838f0db9196e027818702263bc46e580d90546147a32cc045004919460648db9019e29fc77146459c1640ba318c8fd031a220a315c423008118863ff87928c3f353c020461b85ca370430bd08b018917ce30181dd1b0117c6002917b202603122f7cd531f950e260ee9122837f3fec33441bda1e20a8c171915d037e09241c4911b0c5e06f22f5cda50055177e5f78bc306e62e3a2e9c35907ea215c34d8082826f04dc71a41f198522992092c01700be008c0f88149024a174c00b805f234107c632e865f218243b40f845d3802e017c08f45b380560c922d5c65f1f36047a2bcc02b00010f8e0ee805884f32e2c30f8b9717422e745d28ba70a8a16dc2d18f571cfe1e1c0e88a2b07c6319c13c811f0b8e15e40fc84cb0b2a13322bccba103ca15e22d3c2e5043d167631290750cd6087c320423d8c1a17fc11e457d8b4618645d0457186c22e9a0c2cdd31dd6080c790417d830a05f22aec5c30aa30fb42008fb48a9f43bc2a7820b04063b922a7cdcd040236ea28fc4790211134e6eb8ddb09b63642088c36101a9043e08781111b45124e1928004855f124c2468bfa843f00ac1578325043e0012102c4d31da63c5c1028de489a7134c6e682091d910abe01582eb07620abc3128d1489a7081c1058dac87ab319c192800507aa088a263c0a1085513162e3849480f32e7403c8b76893319b47a74495a0fe031c03044919e8a062c0c48b34889b16cc84f40e38bfe038a14dc29b10d9112e05e807300e2340c436427f8086076413f8daa8873153431682a30c8a190422586d50cc6197421c87c110c510ee1458ede871b18a4151843b03b21b5201ac2a30c5200d4074844d0da9085e4ea8b21186219dc10b81211cf5039e1c680e70ad509fe30486030a9e18bc32d827f004902fe05f9100882318bc208448ba022148a225c6290cda19021c9c64d08950e161c283930cb511ce074855c871f18b41c7446d8696419a16bc2d700560a8c31785df05b111ae2c68c5a88cb184c72e438b8c520e2c25a864487170b9c314838a806b0a8c01a843b03aa1b52224cc0d0bea450201ac2a3006a1122226d1151fb23f5c16d80ab020d00d615186d501d6039401a9114889333cc21dc43b1f86265488a443b85b60b6441f8e4a85af0c8c08182d68873007c0098021201a45d426344118556449a1ecc3232311038e304860d01c50f4e30984f703850f4610f910308210f2e03c90768767072c060438f9cca036488a425580e201b412a438b85460064053904923310e2688d90f105b10a7605585d88453000410dc08b0056108c0fb80ef030a07dc077821b008e07441e8822916020a721b6c2b3004d06160c28cd2865318cc5d58842860718842e98b028453) (ReplayFast.packedGroup 6 0x2f0c8348bb0811f3f842a88d09011e042408e80fb11ea2dd42518bb0823b24645f784a3171d04264488999094626da07dc0fb067e01fc08489050c2a0a7a084c0550946182c6bd40fb91ce28a45d18b39031201fc1ef8e0e811f29b414985371fc203e404788e7171e2e8c5ba8b3903123aaa047ca6d1fc2023c07d9069178503ee30a8fe106e63ac44248a54811f241404780551af903e629b8999138e26a481a89b681e744e42b640dd9d0e04dc75240b388460e1c7e88bea8133278c538807f17c1025604a8523016610747ca8183000a037c04c915b01f502ce04c85c30ce217a4870829c813314bc20e80951f2a170c04c85230306001438140998b8619c420e80950166443c24585e9023a06fa04ac5c3012a180c29940958852107405980dd227a108c02080951f2a170c2b680990be214ca06ec429227a146c07e862b083a170c338852f01f102ce3d0841d1f2a042489e8423005601042e18671193602cc06e85e8816701b400e80111ede02cc079839917ea0002084c0a70a4503ee2978671196a404207cc1bf0fd6440206fc5c3083a154406f40f3817a1f943e7886d107a0e0c42a40df8b8619c47bd80df0d0208742f440e38bfa169c32040df8b8619c420e8539037d037605485d8801f003c1ce40d996d231340c689e281a303c4134802303aa0b0205cc08b13d502de0f4800a81673dbc8128fd10be102ae0558dc110ea02ac07480f1039102c680882d48157076405582e5066e0e2c21c838c815702ac15985c3016200e40628595099a0682058c17f22a102ae055907501620d2427f85ab09a902ae24280ab0b8602c41a48f9b016603a415990808167170c062859481630e948a882b302fd02ae3149046810714a400540618072125202bc2e30086123a027c08b1c650136280850301ad010e1d3803120de031413f804300160adc837846100de01c4031806d00e602f471a8ddd1e0a3ca474380b104ca01340278e5f1e6205940698fb6809b41bc021800b00e202f478282651bba01b471a80b100de3a1c0398f29009a41cc230804f0896340c23c84810f6e3cb479784ab02d1013e05483a70bb1010e1d3803120de342c7eb80a9018a09fa018c3c117d500be1468d0701561a7a005c02f1c9e036403080310016343c021804f07563e440a1847d19ee3bd405e8da70f59013e030804f0062002c1b3878517e500be0278ef10062002c29280b90ca2015c01080db1cea020c01781ad0d221a5c7e9833502de2f441f38ef3083214d456f8e970cf23862041c0611dda013c77883b71de9015e0308eed009e3bc43288083076a0ee402b4083816639d405b81091d2e0184776804f1de200c40058525017219440418697066a19e470c806d007a1afc56f80f3067a381427940b7801602dc29a8ef2816f02cc73a804f1de202e43288bd11f1a1a5c28f8031001602e43288d0f1a76386429f86bf1e9e2b7a059c0310261020e016881c80c3002c041850108ba199c022835d00c20e7c3fa84411de9020e005841d008a002c68784d51d35018601880610dfe3862030c35d0782036472780db1cea0594068804f1de2002c29280b907ce03ec81c8f8d0d9e1a5c33c8e971f1e36e469d83bd1de9013e018800b1a1e013c1e380831dda011422d835d00c2192489080dd0a0217241e883ad0a9a34f2041c65114a636e40a9800b078e020c018804f1c3202e443f889900fe107446c40838016343c2e38ce0809f194400580311a1e1afc40a8ade8087108c005403180863bb40188e1902a23a5c0a58e7502ba002c09a85250172020c6dc80b7009d020e0188e19007a002c32885a90062386401e800b0ca2343c6758092808700c470c803d0016103406f403181663a5c0218db900623bb4022800b0a06343c0418ef108b60f3429d8ce1081602241cb4083826a020c06fc3c11afe08ec0208e9a810700a40588d0f07e6102c04185330d423bcc19a80f88167010c6dc80311dda04d400581471cea02cc7278d1f08c202c40248525017214d42008ef31dde05a426d825b0f62067a059c0b902ca14d429e8ef31de22f44357901f024e136c2008eee808700c47e88eec806300c405880b3025236e2018c00b00623bc406f8e4f20da04d429280b91b7214f474b804302bd037e0188ef1001604d429280b90ca2036423a8ef314a636e429e8e9702c6013e0ca804381c61b3a018c1350ca2147c01880b90772013c36583f31f2a3bba005c0b901be0ed40c38eed02e2002c09a804307e6101c70c803102da013e69d80b10d91010e7ca81708017194428f800b01be00840b8841b07d9002e027800b008603ca0b8c17103563bc20b8c1871dda19445298db9005a037c1da82511c3205c440e81ad02a23a5a0b8c2511c3219440d38a531b72061c7768eef06b21a4434b84fd066a05c40c0817302f23bcc74b8e7501f2215c09a83f315bd05c61288e190016069c0d98651034e294c0c382511c3236e4776813502a23a5c66581711de506ce01e81b284a33bd4328800b034e294c0c380df1b723bb47778359076a02e436580b107ea04d41be855b06263ad20d3c1ab1de2069c01b804380861eb20d5c3c701bd069e72781ab08c2069a0d5c0df0792393c77780df076a002c05c8db9035606b43488fd302de1b7c73a41ad9b7202e469d87a90f5a431c70c41ab830e))))) (q (q (q (ReplayFast.packedGroup 6 0x33743c085f50e5207ea06ac229220e03261b0907b0b7e074c06a40c783a604d40fb8361061216fc117855901aa031c27784f50546032401582e320ce03fc1438f5681ff41ec27381f71cda0d842f685a30f021d5c2b2836f0d8e0e3c62340c783ee0d8418485bf01aa13d48ae80ff0f021e2c26e80c716c103fe2d185ed16c2157c49240c9861216fc0fb836101aa13d427780c9050e168a064c7810f1613744c180c7827a40aa060c02f1b6a03040778143035d030600c82eb005e031c0648f79018200642498aec818303bc00c80c08193031c077801902860302063c02f042a10ac06780c91d3a366c1058ea4818303640fb897480df1adc0178cb51b6d00be1e080190d8e199c332802f056201bc12a80c701820bac1d184f2818f1b1c037802f0cca0acc09680cd089901be14b80190d8e199401780c105d61aac0ea8325074601bc6a040c185661e32017c02f0097189c38c402f80321b1c333802f027e0bac07883e5056900be14b86c70cce0a5200cc2a302a6006401786ab00960dfc06083ed000a0e9c3178fd912c60404845825a818300641518153005e012c3178437074e07ca025c62f086e1b1c33083a70dc6194a018c6730dcd00be077802f0032054c01882a30c5e10dc015804b03e6050c06081af172e45a4752404b972e00e408f402f8032076c025802f082203061598018805f00bc06085cd0a0a0a8c7a586bb04a9030621b82a3005e1e74317801902a6455407484c71b4d012e017862f086e054c151804b18e900be11b801981de00bc8ae84b30d560a8c21b80c708be20c41bf86d5018231d407f80190aaa1a52060c62f0cbe06940608fb1044a00140e682cb078503fe3558153054618bc21b8c750b8e0942063c02f0d5618bc21b86670cc2031a017c5c7005d012e3718fc5103e155a017c0f1009604fc6a082a3005e31d402580d38aaa0eb2025c2a3005e18bc3714033a2d206bc1ed402f839600bc0c18143056e118409c818f025600cc025825700460d5c69290931a36433c07f80d30d5e098c0db81b9029243c40b0425784ae09847fc8d0700090986317880884bb331c0b342578256031415b84610aea3e4c00282c920a6052466390cf036e059c12f81ea830704fc0a982a3086e116c3e1835d075a0e6c00c82bf222e094c13d8d070306107a00cc437003231ba0e5c13f02a60a8c317843702020974022802f04b60d8c1cd80250396447c37f825684b73e4c12d425d886e0974330847908bd0976077862f086e031c28286f50daa0b3c35d8722818f031c0d2425b818a3fd40024153854617cc63a85cb03ba04fc33f405d818a3f5402e403180620a8c25a862f0c360b946e0838b02a500c622e803084a3155c32980c7802a0eca018c4b51fc619947df402f9f9e031c02e401982260404317802f087e0f1400c801f074e0aac0108d4104a200c420e8ab484a30acc0628e02805f044c080862f04a2007c21f83a707860aac0174251879a044a11bc2b32345044e0898351056600e41234113804208dc0748514821f17440878112848f10fc1558411018a207a11bc01300be10fc08082ab004218bc11b87c70822031470b8820846f004c02f843f0556008400c801f0c5e08dc24183510f363fe42f982bf0ee908de1728029217101ce1c28567108901be05e807300e201bc17b8ccf1e5108762a2858d048d072610d880483872e0c4e685408383071468682528227362c0898e46837f319c10c41b39d6634341a741ad9f7623da0d5c60506be1e120d3c125222d068e1ca909a834303bc83d4199896a13042d341958c9e0bfc7d041938242181a0c3c2e50e3212d410f417985ca1d6c25c821e82e718c4465413d860a16fc28c813d171905c6197802b076a064a0b7cf2d08c205c473082cf02dd05c60368e3b00e23c3c0378e8b1e5a0adc07f86af208605bc1648f3521ce099c3cf82b31db105be15981f882d716f427b837902d505b61b085a282d3163414581d30c4105960ea825882c7408c899415f899e3cfa0aec2e90c7100d6172803482a710dc0e0847e800f42b400341478c960bc209bc06f034504c630981c2806f00dc212412989d60f82093c1e109d904761da833e8213127c432837919c903ee17290b5227a087a07cc12521b9001e7e3800681eb00e426240e7850236fa071c5b918ed037e1728629054600ec06286a681bb0b0c3b440b38a8e13e2055c5c301cd026627b8d351aaa066204ac1891ca9023e21684a3181100a604a80df0ce200a404784ff097e1502047c02920ea170c04c808f084610740798399024a00a489e84230b4e02ac2fc4099805244f4211867101c5023e014913d0846170c33880e30ad500a60598423083a0104047805901160f8c01f811f013200a405590d31c7500a620e808f00b202cc045842300820f8c01f809903c2025406f8525056600a2055c5c319c100a6015808b1bba3a947978163126a00a436f80dc805300a47f0899b00aa022c11b8cfd0d5203d44474099823e1eaa047c423008200ac0598095083a037c2e18671011e13fc3f685411a1212c405582eb064a411404c8e2e811f14dc7f0802b07120a4c536808f090a03e407d810917de177c3b7410994da0a4c08488e7120a0dcc7e0410994da0a4c0848b4916fe2914145818900aa1d746388682821329b4149906881f7) (ReplayFast.packedGroup 6 0x2fc206dc2b90cd6050452b8139186e164c1da80db157e07a407a80e681b7050452b80db18660ed401a82e501be319c65b8bf08283036c6198c370b260ed40e987930ebe119c108828b025904e661b80db186615142c981250b8a0efc5e2412d80562d5a06dc91b00aa30dc2c983b50cd6170c7cd80db056e3c22092c91b095a12a424b8c3d185e44f4608409982722e441bb80b9025a074407d832f03a6295c04c8c2f0936246c02a81911ca902666e08b9106ee110c2ac8125178a0e5c0a08c110b3a026461b4141972212e407a891b1d7a37a2092c499064a0a3c0928553073a352a09cc141029604e20a0c0b920ea2afc0a09073182210bc09680fb0ab6111c39884350b1a082461b90b5185e246c0c8903c827303ec05c9073182210bc09c8141817241cc608848d123504e646e8c3a825b04e405ccc3d025a2f141bc8c3b011602e429582868273110c2ac814117220ddc2cc813913922e44335891b00aa05341cb8ed7007237aa0a6c5c51ebe319c08f41418282052e1bc885e828341cc60880fb0282088461b85450b1a246c1fb8560828341d455f90731822130c617891b027b2e7c58b413986ee04e409e872d07ae34bc61d413d890a0ddc8b141398b3219ac1108fbf186e2afc2a281e90ac21d7c23382b9041d04b620e8c2f04520d8424e859f0f12108407d90b7123503ee221907b083a2df206dd075157d03565ab8ca9044203ec0cc891b1fc230ec617907b17e216ec825407d856e01f461e910b01aa07a461b407d80560adc10d8c3307c601640f08a5703a204b406d8d0b186e164448d841b0052109c5e28c2f1f2e346404985c11a2e12ac03e8e1b0f0e08fc10640db856e086c61980db005504b615b821b186600ac0f48c3701b7353c1d38c1101b62c5a079c0291865036e1f18a57178a170432783011a4200a461740d585d2442c04140c9819207fc1058ef881931a7478c40bb88fa207a044c19117f501ce0398b7f16ea2ce45d18e6f145101ce251811d176230145a48e7707e20fea037c02f00de108c05a406f824200bc037851d221e294c8678aec80df048409a8cd900de01cc57681ae80e701bc0908e85005e0b8c5c1834d1c8501be090893119b239ac0c5806f189a19d41ad406f92622bb4141406b858a03bc41381e70fca1f3c42a883d05361e3a034c3050439019e184821c80cb105c28e8f3f1e76022c216406390de01a4031806f01161c5c044876703a21e0c29880d70b3e318c24281a306de019c271806480cf01bc04580630e2e1d9c2988c6306de1e0c2cf81a30ed60fe4033806b028602ea034c06300de022c43787170ece1e0c298859f18c612140d1836f0276211c25287b880cb01bc423849d10c1018e437806f00ca0cbc000808b00c61d9c3c1816d0b3e219c30c81a310d601a4242806f1a9e20ec41784a1108d018e0378065065e000406a886b00c6219c034c06f00ca0cbc000854d204a175c037808b00d601a438f855d1e19018e0378065065e000406a886b00ce01ac03480730bda17d40b687810e76219c713802900c641ec2e784e50b5e16ec03783e30fb501ce0378065065e000406a886b00d601a42d885cf10ce018e2e2806f00ca0cbc000863300c6153430f90251ede03240798be300e635fa06ac06f00ca01ac03486190a9605b42d688670f0216ec01485170fce218419d87150fa10196412806500de018c06d821b00564574171846d08460b5c06a40db80ca219a06ac06f00ce216443087131095019641280d5100600a4032806f0f72345c43040bb90b21c044234065904a02ec03780db00ce019403482e3037a387c8498e7881b7086c43340d581aa01ba05dc06f0f0202ec06ac361005611c41f1915d03b2018c26c80db226e12ba05dc06f07c61be428c881900de00ac02c81d10fce019c032806906020bf412282a10b82106c3f940b78c5a43541b58024811333143bc871680df02dc412808900de1f9a044c089060e019c03280690516035405d82430cae05041f5870f205503560968088817702ec386902a811302243e8406f811202dc033806b00ca21643e88825060e01bc4238431027101be43980d510c219b404487d1016e209418388590192019c035806509fe01bc4258433027309bc096c1890f7103fe07d8ca881ab02243e884f5016e209438a80ff0d81022643980b701120b9406a806700d60194718814b1d05022640c80d5104a0c94249806700d6019417f8803061a0bec7448e370df6053c1f4866b0112219c38b886e81ab035409c812d00ca01a43f3814b02a638840a6813c82a72094032806921c60a2c70e414d85ca387a06ac0d5027104f64128819061a200a09cc12d027235441154139911a1b34096c12d027a2f2c032806b194204e209ec13d00ca04b40348c9920ca3e5209ecd530e820354096806700ca38244128819061a200c1728e06827305341d0412d8296346c0ab83a081ff216482d8fad00ce01ac03484e5103220942fb90d681ab356c2f740c9825e346a05bc8730cde0ba488582e7036621ac05b8802806b006401a40c781aa03fc11480c9018e16fc117855903a639b44ee862d025a24d451e8110825b0a8c8ae802b01d20b8c83386ab222903fe2df822f01aa07dc06b8f1f06c207440ce40d581de032683d85bf04520d8406a915d03a2032418083030b3e)) (q (ReplayFast.packedGroup 6 0x141518c670682404440382e11c9600346fe8dc104e2003c81281cf087a2e7487c8ba701ae1074013400f800a0a8c6338dfd1b822e9c1b080590afa2e745cc8781004e1d5c475819b00f2003a012cdc1000a2e9c36a82cf18ce0014474802b06c201645ce803b04e63ea4012810c8077001402c8b9d18ce0d8436a82cf11d2092c515823303a640b40864027818e28aa012c1d31455008e47481af09223a9200fc08119c603bc7bb4017800a0a8c01582b51b8223a400e84cf1eee005c0fc8575059e114c08781af02a21aca00ec00511d20a8c6e082b50056006407784cd069206bc0fc82cf021d005e031800511d200ac2678f771be207e43f4804900a20b3c1648f19021e0d5406581b102ee02740af4011800a2e82007c7f119822892004c1d318ad0016002801106ba00ac00b800920921962004c01106ba0a8c67d8005001e00741d680170076002417082db007a15fc1728235003e0ab4038813710ea12b425087ae803f0d741d68045198500761ae803b001233ec1518d14802f0d7408983aa801300ac06283ad07561184004400f8022003c00b81012205005e01d910308fa096c639400f8022440c008800506ba0eb42a682a30c12180c40f803b19f600ac28a854d0c06182400c90871a82003664d8340800b00441ae80d3003e00ec1ae8cfb05460014881847d04b6183a002c01f003600541ae82a30056003c22d839d1eca1b5417284cb08de3e4c0b18005198e059c2f9800c801f006c1ae82a3002e003c077802b0d7a06bc1d683ab0dca06ac54f400f86ba006c0074017802e00541ae8cfb0546009c65d82e50c1e115c67980410739005e00d801506ba33ec151802b075a0eac0f6846105ba0b840048e5b003e006c00a835d19f60a8c1d683ab03da3d2c16e839d05ca24c43688058801f007c00a800f201d0046151801100460074010801706ca0d9c1b48025000a0132012c01106d20d9c00b8021003a008c151805f004a0174026c84518de0ec2012c36500460a8c16682c90dc6331c88d82b315e1004605d8cfb054600ac1d583ad18ce118400480a1009a00f400880a903de373c23e81011d8a15ec01282850aa6452a01ec2a308f211bc2bf8dce8023014c008842b0b8a023a008c08f0756050c05d83ad00a600ac633846100120284026807305ca0a8c3318667002202b4081851b1fd2373c7c28541047a160c0828d31033e089c7c9803d06c224c403680a51b5615ba036c3bd076e128c20a8c04807b033c159803d01cd00460a1801b00e2004403680bd02de039c01481e2811f02ec1d5805305ca023c05680bd02de21d425084ad0f66050c3d7408f81760eac1d6802b18ce118400480a10546029c0818dcf03da15fc40f900d0dfa11ec01580eb0dc21f32039c2a30b8e095405681031b9e07b42bf86fd03b600f4051404d805602ec2f2804d0ffa326a026c02b0bca028405d83ad18ce0eac230800900a60b9415180c31c2202c4808827703de3dbc2f386bb1b9e139c201847901c203342ca8753083a2f0451980a50566013449882170622023c03940a5814a033a066cc6705ca00ac21581b102763d7c7bb80cd019f0e448738b2a818700ac05080bb075a319c1d584610012030c639900d08fa08f42a98024819b0d8406c8ea907763682061c3ad07560a8c2bf8dcf020603f2050c02b01760eb463383ab08c20024172904905920b2c05088070bca178c358801921a23e146708ae2814302ec1648c6701420d02051c5c704b1028615980ba801315d415b822302c6445c00481490596059c095825f0142433c0f5907d036a06ec8478160814305ec83e405398ce030c06780531ac2445a029c3ab01760b9467d8053020210fc05180e90852133c5bc405381420eb41d582a30056014c0128c6f08fa1a9411e405381760acc02940a586c21142029c0cd0146029405083ad075602ec17282a3005603ac2398f6f00a610a406b84cf01b23ddc1888ea881cf0ffc08e40bb81ce33ec1d683ab18ce031405d802b2092091c15181ed0afe009411a80eb101d039e67d83ad0756319c06280bb0056412412382a31cca11f46d382b481770a8c3b080bb05b1037e68581c081b7302462689e302522cb206acb6316862d2a05cc66f109a161a055c4691b2902660eb85c321be0b4414885e880fb02ac61e907501722afc03e8b57015630f406d8b910c4a039c61980990e322fc205cc0b914ae03540e28d0b1a1a459a06acabf186e07a448d807d16ae02ac61e80db17222c5c192830d20e6304477b8b9f0b1a03cc61740b992362afc03e8b57015630f406d8b9101aa41cc61b8c1103d205a46198029027a30ba055c0db172202ac30c8e45074e30da055c0df185e18cc05581d100b230cc2cb82290b4645743c4878b16ae1ad426e80b912362fc4255819101de046c2c489c8815702ac61985970b461e0461985970eae331461d40ab81be30bc30880db1722216c1f18a571fc230ec04585bb0b461e0475d89c901562fc414c8b1681bf12dc06dc0db076a00ac5ab8c3d0b3604942cf87890d6a246c02a80df1392062408d40df81b6037c61983b500562d5c05c905681bf036c61e859b024a167c3c386db076a246c02a805900560f8c0e88b57226a295a06dc3b50056036c06f80e7a1c2035452b40df98660ed409680db195208843128099030e) (ReplayFast.packedGroup 6 0x68c01e84bd15da00dc10c4077845200f4041804d001e1e04394878306c21844211907b06e201dc0b58329089e156406a8aff05fe34e417a407781060d84026842320f60dc4007878116962fec58382ff08ca2eca026c051007300e40408a6e807300e410d800f0f021d5c1b08cc503a2457201cc039010203bc11489e5009a01f403b8a46810301e4063404d8b6e16fc537403983ee279401e841b009a202c00787810c2200e403e404d807a106c2ac80810b7a0132040c61113ca07dc0078783007a106c04089aa810f08a400787810eae0d8406b8ce70e79020e20d803c8103413403e4079884600f203bc4eb002d01d61b98006802b01dc32f801504b241fc03b865f002a094c87880ae802b197c03b808700ea349403c80151ad901d6046907f00e901e6330865f1a4a44640ac4077a2224084330865d00ee0d4c83f8d5880eb3e5411840738d4612347244035806a0012008cb6900e601c40088c4c80e701cc008c011007501ce03e80ef02fa3134604914f0e9e0c52038c191126101b620d800480d33c9c79184db1d01019631182c6806b0b14260908300690186114806080c70f2c00340618056065a02fc3750846001a02ec005043d014e1bb800680a31b0c8c28321064645cc002404d89122692024cc6517ae33145ef404580d6001201dd045064a0e02003c045007632a400340458076169c01d913d000a00ac59d8b95152e014c5ce8613008a2e9447485b70322065457b404583422e54003899b031a13d401d8625044232a4242818720ba2e04006cc8700f9001e5d0802b00a201140028a97001a01342ba804900760c7c0f4808300c2009433580ef000e2e747af8b810b1a04c45bb400d93360174183800c80bb2e942a58051009a012418f8005152e014c5ce86130b6e0c7418d870920b6163412781d100562cec1098af680a7009401d4051807600940268b9d001a0c7c0348a2a809b15d401d802b000a2cec54b81e9009a28ac659802517390136002802b09ce012401d808300c2001c3b6907b172a03bc8944007800e33540914049809200ec32f8667074101260158b3b14562e940268b9d00922bdc01d8241174244f42ce40498cce197c01d904f009a00ac5ce861313ee16d418f907519aa0c94029830f00a20f5c02e804900be0a2c50f8a271cfa081c680405f941a2cbc59b81d31a01017601d86670cbe413c0158db701de23a42d38491035e3a7a029c1a1170d01460268b9d0c2600ac4fb85b5063e3d9c1988a0d166e135c56b404d8cce197c7f3803a809328841458b4a808b00ac59d82ff15ed00f60158005000100ee0028579174d00e632684ef0639009e0d78c90804b0094173866b0052170c2c3815d0ff217f401e856a804b41d433585c300720094013901100520cac33585c306be01143b9803b081243da022c0290cd600940138c9b007b0764159863b0c8e0f3481b403b8b860f342b940258b8619ac01287730566191a012c5c30cd617a483a864520da00941a040398ae615ac2fe8734804f19ac2e580990f4207740768a510dfe1c82011c00f00e9007e88082d1002a02440b240138056004c0ee8d2c8027451c36181df0026109c14b86730b96039413e841b0052024419386690a16450c2ec401d8192332200bc00f0f0218447f0831c801f003c008c4230009003e1b0859f213605b430c83610b3e003c62384ab1255003e1d38004801b00ac59d4005801a00e40e88005063e00ac83a800f002207745ce8017003a047c20e8aed0a1a007c59c899916ea144c1838f8a803f005c20e800516ee0014474800f001a00440ee8b9d003a005c20e8039023e2bb4015801f0a1a07446a285bd16620c1c088401f932635144c84017800a0034007801f06c2005a00fc00520ea2e9a008c0050056003c17c907511d20c7c00880290922007c5b98b87174e0d848578145045a40ac59d401f80560014474800f002200a424881af001a076483a831f17a6005c05e83611a822ce45148ba31726133c7bb907b0b7633bc72b401780560acc0114011a0ea0014474802b173a2e9c5158ba50a8e157c59d400f800a003483a8041001e005c01c801d003e1d4c6759195083a0c5c5ce81d100562e9c7368025193617740088be321f1009615987a8803b001483a8570802f00e408f814904023e4c12e400fa0ea003401c8005007641d4020800d001e33ac833400f800a41d40208b9d001e03bc006801f172e0d8405e80811eee18b4151895f05661ae4342400d801a3704633803d004a171c00e8ceb01de01042678f77172e07e400b84531e82094c2f08338803b00342e38025007a319c6e080050056011401388e503ae33cc5cb801c808b0c7c0148aed11d62e745cb80d71672316c4cc8b7516fe0c1c1e9402791d206bc24883da804b00f4006802519d6009a01ecc671b82001401dc571023d009e006802521c20a8c6338dc1000a27fc57688eb0a2a035c1f6842d0a26379c79b82091da9009600685c7027e00148708b9d0546319c6e086d511d200ac01381af092204cc1ed89ff059e07b46a08515099e3ddc012402798ce009c0f68be30bc60d02013c00d21c218b415180ef1b823ddc26781bf0d4e171c09f8ce901d6001442280b70dde0192012c939021d003e0028027174d00366e08005001a17f4317862d0b1e09e2006c0250056))) (q (q (ReplayFast.packedGroup 6 0x52007c017009e004403c801f0002028c0178021001e00fc03f80a30022010c000861300be023421d80111a12009a00dc0110061005e01e801b0836001400b80210022020400086130152007c030802b824201f200dc011083600c2009c0110012006426680a68023002400c802b083601ac000801b22ba03bc0e8804700260044027808b0a8a021c028801f049d008e077800880370024015841b0046006c009806b01de007c0008613008e020c028831b1f5a006401c807d0012006402a87a3007d008e00480190cea00ac25e84ff03860164009800901de0084015841b007e01ac684800f014601fc6fa82b31bf10026011803b001200ac211803680770024047849f09e2004c020800f00fa011c01e84310351004615d915c801300f401d8011001100ee01d807d008200142118090807701f4004804917820104026803b003e020400b80a1004100ee0048049178200ec021907b0082013402382ff00e10126572806d0b8e02c2004c04300ae02940148bc1001e00241458023008e010407d80491ea502960078047008641ec0208023006e185405240b183ae077419d81a48083010401f80af8b72006a020c041000202a62db801a808300a4020841b0056001403e80430042023400b81930079010620d8040814f06bc0468ea080cf1f64610404b813620a2017c01b008e02ca00cc04b005e00640158325009a023c1758c67000e374a017c06b074e012c0178001011603bc053865500cd029e025802f0146012c077801f0002022c2a2841b005e013c03e864d0b1a093a033c01f001e019c010404b80960fbc7b98fe30cca3a4a00cc019014e0cdc00240a7808a00663178019086e03c405380a922ba000400c80ef086e18bc07880a700f210dc00c862f01e2029c051807d0c2600140778437003218bc07880a7003e106c02780e90c9a0bd429880af18e6150c12780bd1912021a057c6610036158c36340a98d160acc30b40a78c361a2c6e04071806e01c431b40a59cae023a051c009001d0286090806080ab00dc2878038800f0154003409d8b26001a04dc599000d02661dd80068127128c00340859a6e021203bc63d02f10106012804080d70cdc03540618c9e39a2018c0050099007e018841d003d00c601084fb007d007e01b84f50041005601b80430cf60082009c02b0036106c8a38013052e19cc2e38fc722b6005404d80be802b00543348ac702aa14441ee4013802600042a38423228e106c2e7801f00620e9c03e806100ee137c01f401f8b8e109c8a382970836007a000c00118ad0046000801080e3000403840458002011201dc0010075002600080088123000406d406f800201ba035c00100d5023e0008930811b000406c408b8002316a043c00108d5020e00085da81030004274407980020a4a03bc0011d81018600080b480b300041a6405780020d1a028c00108b1013e000858a809b00048224049800229a2023c0012061010e0008b68807f00045f0403d80022cb201cc001184d00de0008c4c8047000460440218002278a00dc00118b9005e0008ad4801f0004538400d8042049c8ca4001802e003c000800d007a0b8c8a8804302fd005e006800f007a00043fc8826801f003400780790c6600f402c83a701160acc247400f81063f84007807920f60004006808b00b2342c01e8013084e44dc00b801b004616ec22a8301150600e40f480931dc208e470d4023a0f63f848058b2b01160c047f5902880373f840458a6f20f6282c51d85b908aa152c011877f0de21e043b2807d01c60bb465389f2802f29ac7f0907b0116005c8c98454802f299c5ec400f800201e4006808b0c66015c01e4001800200341f1800f09ce020c7f589e5002d003e01e841b001e00341f1803d00f2006c49a83e300023fac00b401b98d20132007c0791dfa003402c803d01ca049a006c0370036275c006803714ca315400d807d001e035c01f8bd7232a01fc1ef83ed0d11003e0248047001a106c0078060809313bc03e400f801e1e0c01b8b6b0c2207c417a404780ee00360238049001e1e0439480371802359c0064049806e011c600808b159618746b386350f021ca400640478036011c01b8869007a034420d804e808f022c01b8c4313ae24a40c584ab0b3e1e242108037188600f420d90e517ad006e03c803d0836006c01b804716460004024803716c6003c3c0803716d6184417f8e130639012601b8f068037006c024807d001e1e04394803700a203bc6438c0080a300dc07788048093000401881c9000219cc03e803120f6005483c81d1006e1f5c3c087570092000401b861117ae31545918c01028e173c8a34049802a19cc83c808b0091006e01e8051003600dc5b5808b01de41ec1968077806e0a94591401b81de01dc00787810c6600dc5b5861120f6201418e87cb123a19cc8ae847105c6039483381e307b2213416f801b05ae13240838ccd202a0db203bc03d00a3106c519404d904e41ea01cc1e100b100de026822906c2003c3c08757010600e406b81d1198a1e0c03e80370c22262c85f404d809a08a2027c2b301ad00e6077807680630054018403780ee03bc0fb8083007200dc0288b44806f00dc0418afe806f0bfc327832f010601dc2ac86330072030401b8bdf177216dc02780ef010d00de04180770ab218cc01c832f0182) (ReplayFast.packedGroup 6 0x540428005007a005c0298011006a171405b800a802f0054042800500ba319c00b805f1b6a377c7998007013600d200bc0010186001401e800b006a00cc040804a801b005c02d800d000a00046da801d225a43dc02e8c67002a08147ed854e803b319c00a806b0076020c0038cbe801b005c02d8015000a00042e280850186012405b800d003a01ac01d8071000e025200ec005001a18547f080490186002c040801d00f201fc029809b089100767f08049018618dc2968f48801b017400a8069001a008c04d8ea6802f01746338015003a00ac0368123002e017c043401780ba319c00a801d005601b409185c5016e24ac005c00500ba319c00380170116002c01b809b00f23672015c063000a005404e809300a6023404e85c500ba319c00a8123016e022c4628893116600ac136408b80ba319c045409380ba319c00a806f011624a2046c06b000e024c07d809500eb0114038406380ba319c00a80690246171405b8012803b007403a8005002a01a405280a7014202a403185bd09a101d600e8c67002a00146da8075001e01ac01d80071bd501d60028db500ba027403a80531e6501d604e805d18ce005403a81e9011901d66da805d18ce00544588a9d000e01d46ef401d802a01b402e8c67003a02d40028007015e36d467c8dde803b0054036805d18ce00146da801d1bbe001c495401d80ea02f2004c009003901de004807680470024011403b801200ea008c00900210036004800c818f002415740638012018a022c045029903160048bfa8187002483d40c18012152205fc00912a902f60048b70817700246794069801201a205cc045050102de0228f5e807b002401e40878012021a05ac009120102ce00489068163002445640af80122ff2056c009180502a60048bb2814f002455740a580123002051c00917d102860048b06813f007c60e40498012121446d804900ad02661a087bf03e9025e153820481230054343408f80aa00da009c0090025013e004803d091a00fa023c00920f62b2c60e8c43005a300407b848d1c7e320a00cc00917d22c1c5cf8aae801300640238009008a013c2ff83c108bd023677b8d0d1a160812045c0071bc9005e0038016803b153c00e807780d601a424f8082801701dc005405d802a16ca02dc01500b214f402d805d02ea0f1c0d3805f0ba9022602a804717f5004e00989b8810f004c4d9403b80d2014c0374011807a014c03a803a801b0034008400f801a003a000c0ff0001021600683d480b7003402d407780ee0002041c00d0689020600688b480ff00344e54079801a25d2038c00d1e9901be006847680db00343f1406b801a0a22034c00d0b49019e006916880cb00348084061a16a000202fd06500010176006905880b3088400040579f72000202ac4c30001014625d8000809f18fc000404d8c520002024c6270001011e2608000808b19ac0004043801a2d12020c00d131d00fe0068b52807b00345a5403b801a2d0201cc00d064900de00681ae806b00344694033801a2352018c00d11ad00be0068a90805b00345b14029801a2d9a013c00d16c900960068b608047004c4d84021801a032c042401980320174005401fa0e6000200bc0931bc1004e0068015155e2d2c00b8bfb0026241c5cf8b06802f004c230800b0846017200ad0750001004e00a8bfb17d2000400982e5097201f4006800116962abc1108c0307fa2c1a00ac00d169606342928001001a002c1728be920e606bc4838c670b66001c2d28d9c801b005c000400b800241d4000801300420054013866b004a41cc65485f90efa334426085fb0c02002c2c080290ff2161c213834b109a02b4006880d213a056c0ba813520ca3fe403e87bd09a601a400f802d1d4632b40b84015800232a42d9801518ce374c7ba8f1b01323c8200fc023003d008601381c7005209d401087a880530c94013c01500163c840f281fd0402061476790211e21002e005852919520002011c1e900cd008605c8000803f3e9c562401b97b607a455140158002005400bc5eb22161b742534015800241d400080250002006c000801518ce031423b866b002e006432185a50512014c0038dd5072e17147af83a8802f15d41d880158002418c2d08013068a0c2c00a801701de0a248b285a5091a1e4439387310de210d4010801f152206447528a831fde0bda010c0f71ca6397c08a81170322080c57582f300c9007e0108000802f00047a68013068a007c00b8021801e006e65487e2802f004c0d78ea4802b004c1a2830b038a002c00a8f4d00361ea4838809f0042363c00b402180260d141008e9d003f062c144401b849242ac3d64017838a1ea48388ea5031a2a4200ac1c501d6025c124906b0f51004e0008d1d000203fc000823b076100465a5808902e500260008009004a129c28384ff0cca18fc31486250cce0a048378f89232a00ca004c0010cca18fc2ff8008801f163423b400988ba117c3c28c9d0012000411084a720de199c01a82b301be00ca004c0010cca191a002c025000300040148023001201ac022801100320bac1a4801280030024077803d002e00fc0108005001e0024000807d15da04bc03740018022002400086130102007c02380af06363eb400c8039006e093403e4005802e003c00880470002184c05780090036001419280f915da)) (q (ReplayFast.packedGroup 5 0x2945eb84f7002a2b2c49480f70c2a00b45328a33003201546218b6b1cad00660648e5100ca042a00bc001000a00545658929014a00b40c48073013d004e0008009002a15142c6801700260064018802f0036010400f803f1b3201cc021841900cd006600080170012163400a80211166006400785c703d202e400e40218002002400b80130b1a151400a80bb03ea00844b080bf003e003c0c48ab91b321a8c551905d08322b12010c0010b1a07a4007801d803a3be402a8066803b00040078ef9011e3a6200cc015116632cc45540178032003e000801f002e003c01080b3090e245200dc0010062007c0274019800200242c68545000e000c00d8019007a007c02f803f1f76010a00dc0010166007c02f81ad12290066004800700060064011805f0b1a151400a8d99003a006c0b44023802e031200ec001003e00746758c191f762f3a00cc58d0a8a06447318001002a007c02f80190002007c292801d0b8e01f405c851d021201ec00d8efa803b293c7dd8a3a80130014000800700060054567892b015a3144013801d003e002402f8c2117b620dc39386f11d1e2c9a00ec001015a009c4958015159e27740c48073003e3082004c001003e005c610848500b202b42438c46800f0004003848500b2005400e8023003e026468580088047005401c401d802a00e4003848500b20054686800980020014004801d002a001c2428059003e0084494892b0b1a0af445784870161008629280c7093e028a004c01d0a4a0054003809118be01dc00480211b3a149c6f1818120090026000801d0a4a00540038091090a016400f916b00110076000801f000e003c00bc4230001003e0628c19091a2492006c083163a0a841778e58800f0004002800d000e0154028800f002a011a007c001001a001c02a8051001e00f401f8025002a00bc03e850f1901003e007801500020034003808900a20062007c0010c2600340038055018601440078c190322005455c801180162ee42de8195161d003e000800700aa003400a800b001e20dc39387310e521bc421a874f00222b140c8876900f90046000800d000e015407b8e8f0232064458e400f95462f3c5cf8afe801b000400280070062014448a80b3085e24a420d88f71fc20ebc462400b88360002003c00700ae013402c803900da3782003c00500ae01346f88007001e3782003c057009a00e2000c00d006201746338001002e048c002800b00be36d400880071bbd002e01e80010016005e0028c67002a01b4007806b0076001c6f58db5008a0302000c00518ce005402d8001002e01bc035803b0106026c0038da31bd6062c03a8db4802f) (q (ReplayFast.packedGroup 3 0x4c0058925158a306462584e1085e192c2a3800c801700040098009002a00143098059090a007c003800300162b4c55c85b7001e2a8c02f807d07262582007c0050022001a005c0010026001400f8007001e2454497800b11ee00462c282090155003e0008009000a184c03080c3003e0644008819100120164242800e80270004004801500c20164242801f0166028c05380c50322003e06e807c800b002400a8001000a018400f8047125100260008005000e000c004801500262b2c49481e9002e275c00f809f001e017c00d80191a1a342c037809680370004002809f005a33ac03e8c430322037200cc001000a) (ReplayFast.packedGroup 1 0x106f0002002400f8061000e000c00a8005007a00c4017803f0052009400780430b8a02dc0338073008100160008015000a184c004801f00c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31341 : (runProg 6 (evenMask 217) (s31341,get4 s31341 0) p31341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h90 h93 h94 h99 h104 h109 h116 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u35 := (R u99 Z1765 99)
  have u103 := (R u104 (R u99 (R u71 Z2010 71) 99) 104)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s31341 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4356 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z977 20),(R Z5228 u93 93),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u104 Z1951 104),(R (R Z5778 u63 63) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2957 121),Z6919,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z268,(R Z4740 u76 76),Z268,Z268⟩,⟨(R u71 Z1174 71),(R Z5429 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u99 Z2233 99),Z6000,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3322,(R Z7354 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z535,(R Z4863 u76 76),Z535,Z535⟩,⟨(R u62 Z1509 62),(R (R Z5543 u93 93) u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2388 126),Z6368,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3609,(R Z7646 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z749 71),Z4982,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1741,(R (R Z5671 u63 63) u127 127),Z1741,Z1741⟩,⟨(R u99 Z2656 99),Z6750,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4440 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1047,Z5248,Z1047,Z1047⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z5810 u63 63) u127 127),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u57 Z3033 57),Z6973,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4776 u76 76) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),Z5462,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,Z6080,Z2256,Z2256⟩,⟨Z3376,(R Z7449 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z609,(R (R Z4885 u76 76) u117 117),Z609,Z609⟩,⟨Z1584,(R Z5575 u93 93),Z1584,Z1584⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z6456 u28 28),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3675,(R (R Z7739 u28 28) u116 116),Z3675,Z3675⟩⟩,⟨⟨Z794,(R Z5004 u109 109),Z794,Z794⟩,⟨Z1764,(R (R Z5701 u63 63) u127 127),Z1764,Z1764⟩,⟨Z2729,Z6789,Z2729,Z2729⟩,Z3898⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4564,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1098,Z5270,Z1098,Z1098⟩,⟨(R Z2131 u109 109),Z5841,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7184,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1360,Z5488,Z1360,Z1360⟩,⟨Z2282,Z6232,Z2282,Z2282⟩,⟨Z3451,Z7506,Z3451,Z3451⟩⟩,⟨⟨Z676,(R Z4929 u109 109),Z676,Z676⟩,⟨Z1640,Z5602,Z1640,Z1640⟩,⟨Z2503,(R Z6548 u28 28),Z2503,Z2503⟩,⟨Z3739,(R Z7851 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5028 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u99 Z1845 99) 104),(R (R Z5728 u109 109) u117 117),(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨(R u62 Z2792 62),Z6818,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4069⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4671 u63 63) u127 127),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5299 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,Z5902,Z2189,Z2189⟩,⟨(R u126 Z3198 126),(R Z7288 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4842 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R Z5514 u93 93),Z1393,Z1393⟩,⟨Z2318,Z6300,Z2318,Z2318⟩,⟨Z3521,(R Z7576 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4965 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R (R Z5637 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2584,(R Z6668 u116 116),Z2584,Z2584⟩,Z3789⟩,⟨⟨(R u90 Z910 90),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1885,(R (R Z5752 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u120 Z2913 120),Z6852,(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4376 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z986 20),(R Z5233 u93 93),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z1961 104),(R (R Z5788 u63 63) u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2961 121),Z6923,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z288,(R Z4744 u76 76),Z288,Z288⟩,⟨(R u20 Z1187 20),Z5433,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2244,(R Z6024 u116 116),Z2244,Z2244⟩,⟨Z3326,Z7364,Z3326,Z3326⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4868 u76 76) u109 109),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u62 Z1520 62),(R Z5552 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2394 126),Z6400,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3615,Z7661,Z3615,Z3615⟩⟩,⟨⟨Z770,Z4986,Z770,Z770⟩,⟨Z1749,Z5678,Z1749,Z1749⟩,⟨Z2668,Z6760,Z2668,Z2668⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4488,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5256,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5818 u109 109),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z3048 121),Z6983,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4782 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),Z5466,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2260,Z6172,Z2260,Z2260⟩,⟨Z3386,Z7464,Z3386,Z3386⟩⟩,⟨⟨Z623,(R (R (R Z4893 u63 63) u76 76) u127 127),Z623,Z623⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5582 u93 93) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2477 u64 64),Z6480,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3708,(R (R Z7757 u28 28) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z804,Z5010,Z804,Z804⟩,⟨(R u99 Z1805 99),(R Z5709 u109 109),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2738,Z6795,Z2738,Z2738⟩,(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4608 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,Z5278,Z1103,Z1103⟩,⟨(R Z2159 u10 10),(R Z5848 u117 117),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3124,Z7203,Z3124,Z3124⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4827 u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1372,Z5497,Z1372,Z1372⟩,⟨(R Z2291 u76 76),Z6245,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3458,Z7513,Z3458,Z3458⟩⟩,⟨⟨Z680,(R Z4933 u117 117),Z680,Z680⟩,⟨Z1651,Z5615,Z1651,Z1651⟩,⟨(R u57 Z2515 57),(R Z6568 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3754⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 (R u99 Z1851 99) 104),Z5733,(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨(R u126 Z2815 126),(R Z6827 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4096⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4692 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z5305,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,Z5950,Z2212,Z2212⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7303,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u90 Z1433 90),(R Z5519 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2351 62),Z6316,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3528,(R Z7586 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z720 7),(R Z4969 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5652 u63 63) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2605,Z6700,Z2605,Z2605⟩,Z3806⟩,⟨⟨(R u20 Z926 20),Z5211,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1895,(R (R Z5760 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6859,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4396 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5237,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1975,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1975,Z1975⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6947,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z295,(R Z4749 u76 76),Z295,Z295⟩,⟨(R u120 Z1212 120),(R (R Z5442 u63 63) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2248,Z6043,Z2248,Z2248⟩,⟨Z3351,(R Z7401 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z555,(R (R Z4872 u76 76) u117 117),Z555,Z555⟩,⟨Z1558,(R (R Z5559 u93 93) u109 109),Z1558,Z1558⟩,⟨Z2403,Z6416,Z2403,Z2403⟩,⟨Z3619,(R Z7688 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z777,Z4991,Z777,Z777⟩,⟨Z1755,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1755,Z1755⟩,⟨(R u20 Z2675 20),(R Z6769 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4512 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,Z5261,Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z5826 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3069 u127 127),(R Z6995 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4807 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5473 u109 109),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2269,Z6188,Z2269,Z2269⟩,⟨Z3425,Z7489,Z3425,Z3425⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4903 u63 63) u76 76) u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1608,Z5588,Z1608,Z1608⟩,⟨(R u104 Z2485 104),(R Z6496 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3715,(R (R Z7768 u28 28) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R Z809 u76 76),Z5015,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),Z5715,(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,⟨Z2744,Z6802,Z2744,Z2744⟩,(R (R Z4020 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4628 u109 109),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1118,(R Z5285 u109 109),Z1118,Z1118⟩,⟨(R u74 Z2166 74),(R (R Z5856 u63 63) u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u62 Z3181 62),Z7223,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z387,(R Z4831 u76 76),Z387,Z387⟩,⟨Z1376,(R Z5504 u117 117),Z1376,Z1376⟩,⟨Z2296,Z6260,Z2296,Z2296⟩,⟨Z3472,(R (R Z7529 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u74 Z689 74),Z4953,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R Z1655 u94 94),Z5619,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2542 121),Z6592,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3762⟩,⟨⟨Z864,Z5040,Z864,Z864⟩,⟨Z1859,Z5738,Z1859,Z1859⟩,⟨Z2837,(R Z6837 u116 116),Z2837,Z2837⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5312 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2219,Z5969,Z2219,Z2219⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7310 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4852 u76 76),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1455,(R (R Z5524 u93 93) u109 109),Z1455,Z1455⟩,⟨(R u62 Z2360 62),Z6336,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3572,(R Z7593 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z733 71),(R Z4973 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1715,Z5658,Z1715,Z1715⟩,⟨(R Z2611 u122 122),Z6715,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3824⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5220,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z5767 u63 63) u109 109) u127 127),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u57 Z2942 57),(R Z6879 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,Z5242,Z1038,Z1038⟩,⟨(R u104 Z2067 104),(R (R Z5801 u63 63) u127 127),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z3020 57),(R Z6961 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4772 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1224 120),Z5454,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2252,Z6056,Z2252,Z2252⟩,⟨Z3359,(R Z7421 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4881 u76 76) u109 109),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1574,(R (R Z5568 u93 93) u117 117),Z1574,Z1574⟩,⟨(R Z2427 u63 63),(R Z6443 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3658,(R Z7728 u116 116),Z3658,Z3658⟩⟩,⟨⟨Z783,Z5000,Z783,Z783⟩,⟨Z1760,(R Z5694 u117 117),Z1760,Z1760⟩,⟨(R u20 Z2682 20),Z6781,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4532,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1084,Z5266,Z1084,Z1084⟩,⟨(R u121 Z2117 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7025 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4816 u76 76) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1352,(R (R Z5480 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2274,Z6212,Z2274,Z2274⟩,⟨Z3441,Z7497,Z3441,Z3441⟩⟩,⟨⟨Z655,Z4925,Z655,Z655⟩,⟨(R (R Z1629 u28 28) u64 64),Z5596,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u104 Z2495 104),Z6524,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3733,(R Z7817 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5020 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R (R Z5724 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u62 Z2780 62),(R Z6808 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R (R Z4047 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z4647 u63 63) u109 109) u127 127),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z1128 u94 94),Z5293,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u74 Z2175 74),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u62 Z3193 62),Z7244,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4838 u76 76),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1389,(R Z5510 u93 93),Z1389,Z1389⟩,⟨Z2308,Z6284,Z2308,Z2308⟩,⟨Z3509,(R Z7562 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R Z702 u94 94),(R Z4958 u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1666 1),Z5632,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6620,Z2560,Z2560⟩,Z3778⟩,⟨⟨(R u90 Z899 90),(R Z5047 u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1874,(R Z5743 u117 117),Z1874,Z1874⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6844 u28 28),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,Z4208⟩⟩,⟨⟨⟨Z261,(R Z4736 u76 76),Z261,Z261⟩,⟨(R u71 Z1167 71),(R Z5422 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u99 Z2224 99),Z5984,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3318,(R Z7333 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z514,(R Z4859 u76 76),Z514,Z514⟩,⟨Z1469,(R Z5532 u93 93),Z1469,Z1469⟩,⟨(R u62 Z2367 62),Z6352,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3591,(R Z7628 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,Z5663,Z1729,Z1729⟩,⟨(R Z2637 u35 35),Z6723,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3835⟩,⟨⟨(R u20 Z971 20),(R Z5224 u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1934,Z5772,Z1934,Z1934⟩,⟨(R u57 Z2948 57),(R Z6907 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4340 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4367 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z980 20),(R Z5229 u93 93),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z1952 104),(R (R Z5782 u63 63) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2958 121),Z6920,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z269,(R Z4741 u76 76),Z269,Z269⟩,⟨(R u71 Z1175 71),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2238,Z6008,Z2238,Z2238⟩,⟨Z3323,(R Z7356 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z538,(R (R Z4864 u76 76) u117 117),Z538,Z538⟩,⟨(R u62 Z1510 62),(R Z5544 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2390 126),Z6380,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3610,(R Z7648 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z751 71),(R Z4983 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,(R Z5672 u109 109),Z1743,Z1743⟩,⟨(R u99 Z2658 99),Z6752,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4448,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,Z5252,Z1049,Z1049⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5812 u117 117),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z3034 57),Z6976,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4777 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5463 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2257,Z6092,Z2257,Z2257⟩,⟨Z3382,(R Z7450 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z618,(R Z4887 u76 76),Z618,Z618⟩,⟨Z1585,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1585,Z1585⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z6460,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3677,(R Z7742 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z798,Z5005,Z798,Z798⟩,⟨(R u99 Z1793 99),(R Z5703 u117 117),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2731,(R Z6791 u116 116),Z2731,Z2731⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4568,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1100,(R Z5273 u117 117),Z1100,Z1100⟩,⟨Z2136,(R (R Z5842 u63 63) u127 127),Z2136,Z2136⟩,⟨(R Z3120 u122 122),Z7185,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4824 u76 76) u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1363 u28 28),Z5489,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2285,Z6236,Z2285,Z2285⟩,⟨Z3452,Z7508,Z3452,Z3452⟩⟩,⟨⟨(R Z677 u10 10),Z4930,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1642,Z5603,Z1642,Z1642⟩,⟨Z2507,(R Z6556 u28 28),Z2507,Z2507⟩,Z3742⟩,⟨⟨(R u65 Z847 65),(R Z5030 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1846 99),(R Z5730 u109 109),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6820,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4076⟩⟩,⟨⟨⟨Z194,(R (R Z4672 u63 63) u127 127),Z194,Z194⟩,⟨(R u7 Z1139 7),Z5301,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,Z5906,Z2196,Z2196⟩,⟨(R u126 Z3201 126),Z7295,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4843 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1421 90),(R Z5515 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2319,Z6304,Z2319,Z2319⟩,⟨Z3522,(R Z7578 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z714 7),(R Z4966 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R (R Z5642 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2585,Z6672,Z2585,Z2585⟩,Z3801⟩,⟨⟨(R Z913 u84 84),(R (R Z5056 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1888,Z5754,Z1888,Z1888⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6853,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4380 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z989 20),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u104 Z1962 104),(R Z5789 u109 109),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2962 121),Z6926,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z290,(R Z4745 u76 76),Z290,Z290⟩,⟨(R u20 Z1193 20),Z5434,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2245,Z6028,Z2245,Z2245⟩,⟨Z3327,(R Z7393 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4869 u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1553,(R Z5553 u93 93),Z1553,Z1553⟩,⟨(R Z2396 u109 109),Z6404,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3616,(R Z7665 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z771,(R Z4987 u117 117),Z771,Z771⟩,⟨Z1750,(R (R Z5679 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2669,(R Z6762 u116 116),Z2669,Z2669⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4492,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5257 u63 63) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 (R Z2078 u103 103) 104),(R (R Z5819 u109 109) u117 117),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u121 Z3058 121),Z6988,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),Z5467,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,Z6176,Z2261,Z2261⟩,⟨Z3388,Z7475,Z3388,Z3388⟩⟩,⟨⟨Z625,(R (R (R Z4897 u63 63) u76 76) u127 127),Z625,Z625⟩,⟨(R Z1604 u127 127),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6484,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3710,(R Z7763 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5011 u63 63) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),Z5710,(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,⟨Z2740,(R Z6796 u28 28),Z2740,Z2740⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4619 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,Z5279,Z1105,Z1105⟩,⟨(R Z2160 u10 10),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7211,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4828 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1373,(R (R Z5498 u63 63) u127 127),Z1373,Z1373⟩,⟨(R Z2292 u76 76),Z6248,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3469,Z7518,Z3469,Z3469⟩⟩,⟨⟨(R u74 Z683 74),Z4935,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1652,(R (R Z5616 u63 63) u127 127),Z1652,Z1652⟩,⟨(R u57 Z2518 57),Z6572,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3756⟩,⟨⟨(R u65 Z854 65),Z5036,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1853 99),(R Z5734 u117 117),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u126 Z2816 126),(R Z6829 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4100⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4707 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2213 u35 35),Z5956,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7304,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4849 u76 76),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5520 u63 63) u93 93) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2354 62),Z6320,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3531,(R Z7588 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z722 7),(R Z4970 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5655 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6704 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3808⟩,⟨⟨Z943,(R Z5214 u109 109),Z943,Z943⟩,⟨Z1897,(R Z5761 u109 109),Z1897,Z1897⟩,⟨(R u57 Z2938 57),(R Z6861 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4313 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4400 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5238,Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z5796,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6950,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z296,(R (R (R Z4750 u63 63) u76 76) u127 127),Z296,Z296⟩,⟨(R u120 Z1217 120),Z5445,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2249,Z6044,Z2249,Z2249⟩,⟨Z3352,Z7407,Z3352,Z3352⟩⟩,⟨⟨Z564,(R Z4874 u76 76),Z564,Z564⟩,⟨Z1559,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1559,Z1559⟩,⟨Z2423,Z6428,Z2423,Z2423⟩,⟨Z3620,(R Z7693 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z779,Z4992,Z779,Z779⟩,⟨Z1757,Z5691,Z1757,Z1757⟩,⟨(R u20 Z2676 20),Z6775,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4516,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,Z5262,Z1079,Z1079⟩,⟨(R u57 Z2095 57),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R Z6997 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5474,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2270,Z6192,Z2270,Z2270⟩,⟨Z3427,Z7490,Z3427,Z3427⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4922,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1609,Z5589,Z1609,Z1609⟩,⟨(R u104 Z2488 104),Z6500,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3716,(R Z7774 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R Z810 u76 76),Z5016,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R Z5716 u63 63) u127 127),(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨Z2745,(R Z6804 u116 116),Z2745,Z2745⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨Z159,(R (R Z4636 u109 109) u117 117),Z159,Z159⟩,⟨(R Z1124 u94 94),(R (R Z5288 u109 109) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2167,(R Z5858 u117 117),Z2167,Z2167⟩,⟨(R u62 Z3182 62),(R Z7228 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4832 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1379,Z1379⟩,⟨Z2299,Z6264,Z2299,Z2299⟩,⟨Z3501,(R Z7537 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u74 Z691 74),Z4955,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R Z1656 u94 94),(R (R Z5624 u63 63) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2547 121),(R Z6596 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3763⟩,⟨⟨(R u20 Z877 20),(R (R Z5041 u63 63) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u104 Z1862 104),(R Z5739 u117 117),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6839 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4731 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5418 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u99 Z2220 99),Z5972,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7320,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4853 u76 76),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1458,(R Z5525 u93 93),Z1458,Z1458⟩,⟨(R u62 Z2362 62),Z6340,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3574,(R Z7594 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z736 71),(R Z4974 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,(R Z5659 u117 117),Z1723,Z1723⟩,⟨(R (R Z2612 u116 116) u122 122),Z6717,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3825⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5221 u63 63) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1924,Z5768,Z1924,Z1924⟩,⟨(R u57 Z2943 57),(R Z6883 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1041,Z5245,Z1041,Z1041⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5805,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u57 Z3021 57),(R Z6969 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4773 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1228 120),Z5457,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2253,Z6060,Z2253,Z2253⟩,⟨Z3372,Z7428,Z3372,Z3372⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R Z1577 u63 63),(R Z5570 u93 93),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2434,(R Z6444 u116 116),Z2434,Z2434⟩,⟨Z3661,(R Z7733 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z784,(R (R Z5001 u63 63) u127 127),Z784,Z784⟩,⟨Z1761,Z5696,Z1761,Z1761⟩,⟨(R u20 Z2686 20),(R Z6783 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4540 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1086,(R (R Z5267 u63 63) u127 127),Z1086,Z1086⟩,⟨(R u121 Z2119 121),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7032 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1353,(R Z5482 u109 109),Z1353,Z1353⟩,⟨Z2276,Z6220,Z2276,Z2276⟩,⟨Z3443,(R Z7499 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z656,Z4926,Z656,Z656⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5597 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u104 Z2497 104),(R Z6528 u116 116),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3735,Z7837,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z823 1),Z5022,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z5725 u109 109),Z1834,Z1834⟩,⟨(R u62 Z2781 62),Z6809,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R (R Z4648 u63 63) u109 109) u127 127),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1129,(R Z5294 u117 117),Z1129,Z1129⟩,⟨(R u74 Z2177 74),(R (R Z5868 u63 63) u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7253 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4839 u76 76),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1390,(R Z5511 u93 93),Z1390,Z1390⟩,⟨Z2310,(R Z6288 u116 116),Z2310,Z2310⟩,⟨Z3512,Z7567,Z3512,Z3512⟩⟩,⟨⟨Z705,Z4959,Z705,Z705⟩,⟨(R u1 Z1668 1),Z5633,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2576,Z6628,Z2576,Z2576⟩,Z3780⟩,⟨⟨(R u90 Z907 90),Z5049,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1876,(R (R Z5746 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z6845 u28 28),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,(R Z4223 u109 109)⟩⟩,⟨⟨⟨Z263,(R (R Z4737 u76 76) u93 93),Z263,Z263⟩,⟨(R u71 Z1169 71),(R (R Z5423 u93 93) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u99 Z2226 99),Z5988,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3319,Z7337,Z3319,Z3319⟩⟩,⟨⟨Z515,(R (R Z4860 u76 76) u109 109),Z515,Z515⟩,⟨Z1470,(R Z5537 u93 93),Z1470,Z1470⟩,⟨(R u62 Z2368 62),Z6356,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3594,(R Z7630 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z745 71),Z4979,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,Z5665,Z1734,Z1734⟩,⟨(R u99 Z2651 99),Z6725,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3841⟩,⟨⟨(R u20 Z973 20),(R Z5225 u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1945 u40 40),(R (R Z5773 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2954 121),(R Z6915 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4368 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z982 20),(R Z5230 u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 Z1953 104),(R Z5784 u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2959 121),Z6921,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z270,(R Z4742 u76 76),Z270,Z270⟩,⟨Z1177,Z5431,Z1177,Z1177⟩,⟨Z2242,Z6016,Z2242,Z2242⟩,⟨Z3324,(R Z7359 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4866 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u62 Z1515 62),(R (R Z5547 u93 93) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2391 126),Z6392,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3613,(R (R Z7650 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z754,Z4984,Z754,Z754⟩,⟨Z1744,Z5673,Z1744,Z1744⟩,⟨(R u99 Z2659 99),Z6753,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3861⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4467 u63 63) u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1050,Z5253,Z1050,Z1050⟩,⟨(R u104 Z2074 104),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z3046 121),Z6978,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4778 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5464,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2258,(R Z6096 u116 116),Z2258,Z2258⟩,⟨Z3384,(R (R Z7451 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z620,(R (R (R Z4888 u63 63) u76 76) u127 127),Z620,Z620⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5579 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2454,Z6464,Z2454,Z2454⟩,⟨Z3706,(R Z7744 u28 28),Z3706,Z3706⟩⟩,⟨⟨Z799,Z5006,Z799,Z799⟩,⟨(R u99 Z1794 99),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2732,Z6793,Z2732,Z2732⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4576 u117 117),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1101,Z5275,Z1101,Z1101⟩,⟨Z2141,(R Z5843 u117 117),Z2141,Z2141⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7192 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1364 u28 28),(R (R Z5493 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2289,Z6240,Z2289,Z2289⟩,⟨Z3454,(R Z7510 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R Z678 u10 10),Z4931,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1649,(R (R Z5607 u63 63) u127 127),Z1649,Z1649⟩,⟨(R u57 Z2509 57),(R Z6560 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3750⟩,⟨⟨(R u65 Z849 65),(R (R Z5032 u109 109) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1848 99),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6821,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z4080⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4680 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5302 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2202,Z5910,Z2202,Z2202⟩,⟨(R u126 Z3202 126),(R Z7297 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4845 u76 76) u117 117),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u90 Z1424 90),(R Z5516 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2320,Z6308,Z2320,Z2320⟩,⟨Z3524,Z7579,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z4967 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5646 u63 63) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2586,Z6692,Z2586,Z2586⟩,Z3803⟩,⟨⟨Z917,(R Z5208 u93 93),Z917,Z917⟩,⟨Z1893,Z5755,Z1893,Z1893⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6854 u116 116),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4384 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u20 Z992 20) u28 28),Z5235,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u104 Z1963 104),(R (R Z5792 u109 109) u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2963 121),Z6934,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z293,(R Z4746 u76 76),Z293,Z293⟩,⟨Z1196,Z5436,Z1196,Z1196⟩,⟨Z2246,Z6036,Z2246,Z2246⟩,⟨Z3337,Z7398,Z3337,Z3337⟩⟩,⟨⟨Z551,(R Z4870 u76 76),Z551,Z551⟩,⟨Z1554,(R Z5557 u93 93),Z1554,Z1554⟩,⟨Z2401,Z6408,Z2401,Z2401⟩,⟨Z3617,(R Z7676 u116 116),Z3617,Z3617⟩⟩,⟨⟨Z774,Z4989,Z774,Z774⟩,⟨Z1752,(R (R Z5683 u109 109) u117 117),Z1752,Z1752⟩,⟨(R u20 Z2670 20),Z6765,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4500 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5258,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2083,(R Z5821 u109 109),Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z6990 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),(R Z4803 u76 76),(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,⟨(R u90 Z1316 90),Z5468,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2262,Z6180,Z2262,Z2262⟩,⟨Z3422,(R Z7477 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4899 u76 76) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6488 u116 116),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3712,(R (R Z7764 u28 28) u116 116),Z3712,Z3712⟩⟩,⟨⟨(R Z806 u76 76),(R Z5013 u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),Z5712,(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨Z2741,Z6797,Z2741,Z2741⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4620 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,Z5283,Z1108,Z1108⟩,⟨(R Z2161 u10 10),(R (R Z5852 u63 63) u127 127),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7213 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4829 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1374,Z5501,Z1374,Z1374⟩,⟨(R Z2293 u76 76),Z6252,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3470,(R Z7520 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u74 Z685 74),(R (R Z4936 u63 63) u127 127),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R Z1653 u94 94),(R Z5617 u109 109),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2535 121),Z6580,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3758⟩,⟨⟨(R u65 Z856 65),Z5037,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1855 104),Z5736,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u126 Z2818 126),Z6830,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5308 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2214 u35 35),Z5964,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u126 Z3302 126),Z7308,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4850 u76 76),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1449,(R Z5521 u93 93),Z1449,Z1449⟩,⟨(R u62 Z2356 62),Z6328,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3534,(R Z7589 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4971 u93 93) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z5656,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6708,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3821⟩,⟨⟨Z958,Z5216,Z958,Z958⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5764 u109 109) u117 117),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u57 Z2939 57),Z6862,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4408 u93 93) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,Z5240,Z1027,Z1027⟩,⟨(R u7 Z1993 7),(R Z5798 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6955,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z297,(R (R Z4770 u76 76) u93 93),Z297,Z297⟩,⟨Z1222,Z5447,Z1222,Z1222⟩,⟨Z2250,Z6048,Z2250,Z2250⟩,⟨Z3353,(R Z7409 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R (R Z4875 u63 63) u76 76) u127 127),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1564,(R (R Z5564 u93 93) u109 109),Z1564,Z1564⟩,⟨(R Z2425 u63 63),Z6436,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3633,(R (R Z7695 u28 28) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z780,(R Z4994 u109 109),Z780,Z780⟩,⟨Z1758,(R (R Z5692 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2680,Z6779,Z2680,Z2680⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4524 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1081,Z5263,Z1081,Z1081⟩,⟨Z2105,(R Z5830 u109 109),Z2105,Z2105⟩,⟨(R Z3092 u64 64),(R (R Z6999 u28 28) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4813 u76 76) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5475,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2271,(R Z6196 u28 28),Z2271,Z2271⟩,⟨Z3437,(R Z7491 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z652,(R Z4923 u93 93),Z652,Z652⟩,⟨Z1614,Z5591,Z1614,Z1614⟩,⟨(R u104 Z2489 104),Z6512,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3719,(R Z7792 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z811,(R Z5017 u117 117),Z811,Z811⟩,⟨Z1818,Z5718,Z1818,Z1818⟩,⟨Z2772,Z6806,Z2772,Z2772⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4644 u109 109),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1126 u94 94),(R Z5290 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u74 Z2169 74),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u62 Z3183 62),Z7232,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4834 u76 76) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1384,(R (R Z5508 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2302,Z6272,Z2302,Z2302⟩,⟨Z3503,Z7540,Z3503,Z3503⟩⟩,⟨⟨Z693,Z4956,Z693,Z693⟩,⟨(R Z1658 u94 94),(R Z5625 u109 109),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2548 121),Z6600,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3775⟩,⟨⟨(R u90 Z895 90),Z5045,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1871,Z5741,Z1871,Z1871⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6840 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨Z247,(R (R Z4732 u63 63) u127 127),Z247,Z247⟩,⟨(R u71 Z1163 71),(R Z5420 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2222,Z5976,Z2222,Z2222⟩,⟨(R u126 Z3306 126),(R Z7322 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z493,(R Z4857 u76 76),Z493,Z493⟩,⟨Z1459,(R (R Z5528 u93 93) u117 117),Z1459,Z1459⟩,⟨(R u62 Z2364 62),(R Z6344 u116 116),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3579,(R (R Z7595 u28 28) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4975 u93 93) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,Z5661,Z1724,Z1724⟩,⟨Z2613,Z6719,Z2613,Z2613⟩,Z3830⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5222 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1931,Z5769,Z1931,Z1931⟩,⟨(R u57 Z2945 57),Z6903,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4428,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R (R Z5246 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R Z5806 u63 63) u127 127),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u57 Z3022 57),Z6971,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4774 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1229 u84 84),Z5458,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,(R Z6064 u28 28),Z2254,Z2254⟩,⟨Z3373,(R Z7434 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z599,(R Z4883 u76 76),Z599,Z599⟩,⟨(R Z1578 u63 63),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6448,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3663,(R Z7737 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z787,Z5002,Z787,Z787⟩,⟨Z1762,(R (R Z5697 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2722,Z6784,Z2722,Z2722⟩,Z3879⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4548,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1088,Z5268,Z1088,Z1088⟩,⟨(R u121 Z2123 121),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3107,Z7174,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4819 u76 76) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,(R Z5486 u109 109),Z1358,Z1358⟩,⟨Z2279,Z6224,Z2279,Z2279⟩,⟨Z3445,Z7501,Z3445,Z3445⟩⟩,⟨⟨Z667,Z4927,Z667,Z667⟩,⟨Z1637,Z5599,Z1637,Z1637⟩,⟨(R u104 Z2498 104),Z6532,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3737,(R Z7838 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z840 65),Z5023,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1838,(R Z5726 u109 109),Z1838,Z1838⟩,⟨(R u62 Z2789 62),Z6814,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4064⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4652,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1132 7),Z5296,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u74 Z2180 74),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u126 Z3195 126),(R Z7254 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4840 u76 76),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1391,(R Z5512 u93 93),Z1391,Z1391⟩,⟨Z2313,Z6292,Z2313,Z2313⟩,⟨Z3515,(R Z7568 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z707 7),Z4960,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5634 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2581,Z6660,Z2581,Z2581⟩,Z3782⟩,⟨⟨(R u90 Z908 90),(R (R Z5050 u63 63) u127 127),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1877,(R Z5748 u117 117),Z1877,Z1877⟩,⟨(R u120 Z2908 120),(R (R Z6846 u28 28) u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨Z266,(R Z4738 u76 76),Z266,Z266⟩,⟨(R u71 Z1171 71),(R Z5425 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u99 Z2230 99),(R Z5992 u28 28),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3320,(R Z7341 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z518,(R Z4861 u76 76),Z518,Z518⟩,⟨Z1472,(R (R Z5538 u93 93) u117 117),Z1472,Z1472⟩,⟨Z2370,Z6360,Z2370,Z2370⟩,⟨Z3595,Z7639,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z746 71),Z4980,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,(R Z5668 u117 117),Z1735,Z1735⟩,⟨Z2652,Z6727,Z2652,Z2652⟩,Z3854⟩,⟨⟨(R u20 Z974 20),(R Z5226 u93 93),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1949,Z5774,Z1949,Z1949⟩,⟨(R u121 Z2955 121),Z6917,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4369 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z983 20),(R (R Z5231 u93 93) u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u104 Z1954 104),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2960 121),(R Z6922 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z287,(R (R Z4743 u76 76) u109 109),Z287,Z287⟩,⟨Z1182,Z5432,Z1182,Z1182⟩,⟨Z2243,Z6020,Z2243,Z2243⟩,⟨Z3325,(R (R Z7360 u28 28) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R (R Z4867 u63 63) u76 76) u127 127),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u62 Z1516 62),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2393 126),(R Z6396 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3614,Z7654,Z3614,Z3614⟩⟩,⟨⟨Z758,Z4985,Z758,Z758⟩,⟨Z1746,Z5674,Z1746,Z1746⟩,⟨(R Z2661 u116 116),(R Z6754 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3862⟩⟩,⟨⟨⟨Z35,(R Z4484 u109 109),Z35,Z35⟩,⟨(R Z1072 u117 117),(R Z5254 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z5816 u63 63) u127 127),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z3047 121),(R Z6980 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4779 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5465 u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2259,Z6100,Z2259,Z2259⟩,⟨Z3385,(R Z7459 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z621,(R Z4892 u76 76),Z621,Z621⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2461,Z6472,Z2461,Z2461⟩,⟨Z3707,(R Z7745 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z800,(R Z5008 u117 117),Z800,Z800⟩,⟨(R u99 Z1799 99),(R (R Z5707 u63 63) u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2735,Z6794,Z2735,Z2735⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4587 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1102,(R (R Z5276 u63 63) u127 127),Z1102,Z1102⟩,⟨Z2157,(R (R Z5846 u63 63) u127 127),Z2157,Z2157⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7200 u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4826 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),(R Z5495 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2290 u76 76),Z6244,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3456,(R Z7512 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u74 Z679 74),Z4932,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1650,Z5610,Z1650,Z1650⟩,⟨(R u57 Z2512 57),(R (R Z6564 u28 28) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3753⟩,⟨⟨(R u65 Z851 65),(R Z5034 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u99 Z1849 99) 104),Z5732,(R u104 (R u99 Z1849 99) 104),(R u104 (R u99 Z1849 99) 104)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6825,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4691 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5303 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2208,Z5930,Z2208,Z2208⟩,⟨(R u126 Z3207 126),Z7301,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4847 u76 76),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1427,(R (R Z5517 u93 93) u117 117),Z1427,Z1427⟩,⟨Z2348,(R Z6312 u28 28),Z2348,Z2348⟩,⟨Z3525,Z7584,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z719 7),(R Z4968 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2596,(R Z6696 u116 116),Z2596,Z2596⟩,Z3805⟩,⟨⟨(R u20 Z919 20),Z5209,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1894,Z5759,Z1894,Z1894⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6857,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4392 u93 93) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u20 Z994 20) u28 28),Z5236,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u104 Z1965 104),(R Z5794 u109 109),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6940,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z294,(R (R Z4747 u76 76) u117 117),Z294,Z294⟩,⟨(R Z1206 u56 56),Z5437,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2247,Z6040,Z2247,Z2247⟩,⟨Z3339,Z7399,Z3339,Z3339⟩⟩,⟨⟨Z553,(R Z4871 u76 76),Z553,Z553⟩,⟨Z1555,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1555,Z1555⟩,⟨Z2402,(R Z6412 u28 28),Z2402,Z2402⟩,⟨Z3618,(R Z7683 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z775,(R (R Z4990 u63 63) u127 127),Z775,Z775⟩,⟨Z1754,(R Z5685 u109 109),Z1754,Z1754⟩,⟨Z2674,Z6767,Z2674,Z2674⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4511 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z5260 u109 109),Z1076,Z1076⟩,⟨(R u57 Z2086 57),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3060 121),(R Z6992 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z334,(R Z4804 u76 76),Z334,Z334⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R Z5472 u63 63) u127 127),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2265,Z6184,Z2265,Z2265⟩,⟨Z3424,(R Z7484 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1606,Z5587,Z1606,Z1606⟩,⟨(R u104 Z2482 104),Z6492,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3713,(R (R Z7766 u28 28) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R Z807 u76 76),Z5014,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5713 u117 117),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2743,Z6798,Z2743,Z2743⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4624 u109 109),Z141,Z141⟩,⟨Z1114,(R (R Z5284 u63 63) u127 127),Z1114,Z1114⟩,⟨(R Z2162 u10 10),Z5855,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4830 u76 76) u109 109),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1375,(R (R Z5502 u63 63) u127 127),Z1375,Z1375⟩,⟨(R Z2294 u76 76),(R Z6256 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3471,(R Z7522 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z687,(R Z4952 u93 93),Z687,Z687⟩,⟨(R Z1654 u94 94),Z5618,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2541 121),Z6588,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3759⟩,⟨⟨Z859,(R Z5038 u117 117),Z859,Z859⟩,⟨(R u104 Z1857 104),(R (R Z5737 u63 63) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2825,Z6835,Z2825,Z2825⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 Z2217 99),Z5968,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u126 Z3303 126),Z7309,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4851 u76 76) u109 109),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1450,(R Z5523 u93 93),Z1450,Z1450⟩,⟨(R u62 Z2358 62),Z6333,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3550,(R Z7591 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z725 7),(R Z4972 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z5657,Z1712,Z1712⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6712 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3823⟩,⟨⟨Z961,(R Z5218 u117 117),Z961,Z961⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z5766 u109 109),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u57 Z2940 57),(R Z6872 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4416 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,Z5241,Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z5800,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z6957 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z298,(R Z4771 u76 76),Z298,Z298⟩,⟨(R u120 Z1223 120),(R (R Z5453 u63 63) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2251,Z6052,Z2251,Z2251⟩,⟨Z3355,(R Z7413 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R (R Z4876 u76 76) u109 109),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1565,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1565,Z1565⟩,⟨(R Z2426 u63 63),Z6440,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3641,(R Z7703 u116 116),Z3641,Z3641⟩⟩,⟨⟨Z782,Z4995,Z782,Z782⟩,⟨Z1759,Z5693,Z1759,Z1759⟩,⟨(R u20 Z2681 20),Z6780,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3876⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4528,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1082,(R Z5264 u117 117),Z1082,Z1082⟩,⟨(R u121 Z2112 121),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7003,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4815 u76 76) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,Z5476,Z1341,Z1341⟩,⟨Z2273,Z6200,Z2273,Z2273⟩,⟨Z3439,Z7492,Z3439,Z3439⟩⟩,⟨⟨Z654,Z4924,Z654,Z654⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5594 u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u104 Z2491 104),Z6520,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3727,(R Z7806 u116 116),Z3727,Z3727⟩⟩,⟨⟨(R u1 Z814 1),Z5019,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,Z5723,Z1832,Z1832⟩,⟨(R u62 Z2777 62),Z6807,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4645 u63 63) u109 109) u127 127),Z163,Z163⟩,⟨(R Z1127 u94 94),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u74 Z2171 74),(R (R Z5862 u63 63) u127 127),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u62 Z3191 62),Z7235,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1388,(R Z5509 u93 93),Z1388,Z1388⟩,⟨Z2304,Z6280,Z2304,Z2304⟩,⟨Z3505,(R Z7544 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u74 Z696 74),Z4957,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1659,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1659,Z1659⟩,⟨(R Z2556 u117 117),Z6608,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3776⟩,⟨⟨Z897,(R (R Z5046 u63 63) u127 127),Z897,Z897⟩,⟨Z1873,(R (R Z5742 u63 63) u127 127),Z1873,Z1873⟩,⟨(R u120 Z2858 120),(R Z6842 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨Z259,(R Z4734 u76 76),Z259,Z259⟩,⟨(R u71 Z1165 71),(R Z5421 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u99 Z2223 99),Z5980,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3317,Z7332,Z3317,Z3317⟩⟩,⟨⟨Z503,(R (R (R Z4858 u63 63) u76 76) u127 127),Z503,Z503⟩,⟨Z1461,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1461,Z1461⟩,⟨(R u62 Z2365 62),Z6348,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3589,(R Z7603 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z740 71),(R Z4977 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1726,(R (R Z5662 u63 63) u127 127),Z1726,Z1726⟩,⟨(R Z2634 u35 35),Z6720,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3833⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5223 u93 93),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1933,(R Z5770 u117 117),Z1933,Z1933⟩,⟨(R u57 Z2947 57),Z6905,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4432,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,Z5247,Z1046,Z1046⟩,⟨(R u104 Z2071 104),Z5809,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3032 57),(R Z6972 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4775 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,Z5459,Z1235,Z1235⟩,⟨Z2255,Z6068,Z2255,Z2255⟩,⟨Z3375,(R Z7444 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z606,(R Z4884 u76 76),Z606,Z606⟩,⟨(R Z1579 u63 63),(R (R Z5573 u93 93) u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6452,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3666,(R Z7738 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z788,Z5003,Z788,Z788⟩,⟨Z1763,Z5700,Z1763,Z1763⟩,⟨Z2723,Z6785,Z2723,Z2723⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4560 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1090,(R Z5269 u109 109),Z1090,Z1090⟩,⟨(R u121 Z2125 121),Z5838,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7178 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4820 u76 76) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1359,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1359,Z1359⟩,⟨Z2280,(R Z6228 u116 116),Z2280,Z2280⟩,⟨Z3446,Z7503,Z3446,Z3446⟩⟩,⟨⟨(R Z675 u10 10),Z4928,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1638,Z5601,Z1638,Z1638⟩,⟨(R u104 Z2500 104),(R Z6536 u28 28),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3738,(R Z7849 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z843 65),Z5027,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1844 u40 40),(R Z5727 u109 109),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u62 Z2790 62),(R Z6816 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4660 u117 117),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5297 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2183 u122 122),Z5886,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3197 126),(R (R Z7255 u28 28) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4841 u76 76) u109 109),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1392,(R (R Z5513 u93 93) u109 109),Z1392,Z1392⟩,⟨Z2316,Z6296,Z2316,Z2316⟩,⟨Z3519,Z7572,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),(R Z4962 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z5636,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,Z6664,Z2582,Z2582⟩,Z3783⟩,⟨⟨Z909,(R Z5052 u117 117),Z909,Z909⟩,⟨Z1879,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1879,Z1879⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6848,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,Z4228⟩⟩,⟨⟨⟨Z267,(R Z4739 u76 76),Z267,Z267⟩,⟨(R u71 Z1172 71),(R (R Z5427 u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u99 Z2232 99),Z5996,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3321,(R Z7343 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z519,(R Z4862 u76 76),Z519,Z519⟩,⟨(R u62 Z1504 62),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2386 126),(R Z6364 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3596,(R Z7641 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z748 71),Z4981,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1740,Z5670,Z1740,Z1740⟩,⟨(R u99 Z2655 99),Z6748,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3858⟩,⟨⟨(R u20 Z976 20),(R (R Z5227 u93 93) u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1950 u40 40),Z5777,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u121 Z2956 121),Z6918,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31341 ok31341)
