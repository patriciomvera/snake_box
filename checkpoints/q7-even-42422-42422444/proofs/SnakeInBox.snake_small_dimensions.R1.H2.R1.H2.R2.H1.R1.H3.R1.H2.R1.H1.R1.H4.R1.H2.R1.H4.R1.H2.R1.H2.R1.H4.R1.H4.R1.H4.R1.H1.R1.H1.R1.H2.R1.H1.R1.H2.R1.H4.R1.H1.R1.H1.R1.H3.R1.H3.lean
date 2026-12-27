import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s17548 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053958868151517268) (lf 155653) (lf 155653)) (lf 136352328261814) (lf 15504023753) (lf 136350985551916)) (node (node (lf 7527046286980775231620) (lf 1130491477735243802) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 14564270277) (lf 2056371) (lf 1116978477548240924)) (node (node (lf 85772310036618) (lf 972852292208590856) (lf 85772310036618) (lf 85772310036618)) (lf 102762974726246480931749908) (lf 3162391) (lf 1026932871938015272)) (node (node (lf 126456052375714) (lf 1071950177184858148) (lf 126456052375714) (lf 126456052375714)) (lf 15101305045) (lf 3391869) (lf 123157516910682))) (node (node (node (lf 1597603) (lf 1117015860944044122) (lf 1597603) (lf 1597603)) (lf 1153027619828400288) (lf 13355929156955920744490) (lf 15705047146)) (node (node (lf 5435957261) (lf 1130525562998865952) (lf 5435957261) (lf 5435957261)) (lf 1053955576194228362) (lf 16577781943) (lf 105563585986588)) (node (node (lf 720662262378037388) (lf 6272586616372495335436) (lf 720662262378037388) (lf 720662262378037388)) (lf 14967054551) (lf 3178801) (lf 1008906383632629804)) (node (node (lf 26941055131685) (lf 972878685991010346) (lf 26941055131685) (lf 26941055131685)) (lf 123160269340878) (lf 85771235426332) (lf 1117004870659801164))) (node (node (node (lf 188423) (lf 138001058430984) (lf 188423) (lf 188423)) (lf 97926681079912863791333380) (lf 15906726061) (lf 136353133035596)) (node (node (lf 1812127763) (lf 1130511270018580522) (lf 1812127763) (lf 1812127763)) (lf 1062970472097415308) (lf 2056429) (lf 963856088204754972)) (node (node (lf 106113677910173) (lf 6125012668180596998164) (lf 106113677910173) (lf 106113677910173)) (lf 66526963769429) (lf 3473749) (lf 8412634126500250615852)) (node (lf 16040452263) (lf 6913040483) (lf 1026938369496236039) (lf 1117015865776078944))) (node (node (node (lf 1155211) (lf 1130534357749841932) (lf 1155211) (lf 1155211)) (lf 7822338331541218279556) (lf 1958125) (lf 16643981402)) (node (node (lf 14295408773) (lf 138004682096720) (lf 14295408773) (lf 14295408773)) (lf 12396644407632502259728) (lf 3195139) (lf 1026915279751708712)) (node (node (lf 12013854883) (lf 792718200034066458) (lf 12013854883) (lf 12013854883)) (lf 52232909840411) (lf 3359083) (lf 9150611975841031946284)) (node (lf 12282388627) (lf 13134604257418382426148) (lf 1490984) (lf 8412670172889455689804)))) (node (node (node (node (lf 286739) (lf 9150593983432754987092) (lf 286739) (lf 286739)) (lf 417835) (lf 1876169) (lf 1491034)) (node (node (lf 1433745) (lf 1130500273828397082) (lf 1433745) (lf 1433745)) (lf 14564270277) (lf 1126035161941164210) (lf 7822194192156302082076)) (node (node (lf 18143888236557) (lf 7969759126551875895304) (lf 18143888236557) (lf 18143888236557)) (lf 117112149942421) (lf 3178785) (lf 116554273030184)) (node (node (lf 26940786647049) (lf 118753162035236) (lf 26940786647049) (lf 26940786647049)) (lf 14832803997) (lf 3359103) (lf 1026943872557416544))) (node (node (node (lf 2483101701) (lf 9150639026026098540640) (lf 2483101701) (lf 2483101701)) (lf 13624713411) (lf 9224444023324234301610) (lf 117661166649416)) (node (node (lf 3288604689) (lf 138000520839204) (lf 3288604689) (lf 3288604689)) (lf 44535388921925) (lf 1693419988264583256) (lf 900805693421453340)) (node (node (lf 990879889489035404) (lf 6125039685380314759180) (lf 990879889489035404) (lf 990879889489035404)) (lf 14967038163) (lf 3547567) (lf 105564659728428)) (node (node (lf 90673421238059478307651620) (lf 8191327243009885143088) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1843297) (lf 112159514787880) (lf 1026937276158738516))) (node (node (node (lf 9740205138888510980100) (lf 1130522262853320712) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 125907840311491) (lf 15906676941) (lf 125358553464916)) (node (node (lf 14161191059) (lf 1130534359763107882) (lf 14161191059) (lf 14161191059)) (lf 7449747535) (lf 1941725) (lf 1026906483659063324)) (node (node (lf 123708011454621) (lf 6125039689778361270292) (lf 123708011454621) (lf 123708011454621)) (lf 119311441764553) (lf 3318163) (lf 7896161321232462676012)) (node (lf 1369121227708629008) (lf 15772459235) (lf 12215091228) (lf 1117021363334217834))) (node (node (node (lf 42334217805837) (lf 137998642053140) (lf 42334217805837) (lf 42334217805837)) (lf 14430101699) (lf 2105521) (lf 136354475212896)) (node (node (lf 1252047976952643590) (lf 5460866824533992112136) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 6107603027) (lf 3227913) (lf 12214550568)) (node (node (lf 1017911383730471075) (lf 765696604417376282) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 12765561280206010400794) (lf 3482023) (lf 123158188703840)) (node (lf 1458324) (lf 15906676933) (lf 15033172008) (lf 1026932871938129996)))) (node (node (node (node (lf 1204357) (lf 1035945568885227606) (lf 1204357) (lf 1204357)) (lf 4094009373) (lf 61030211084331) (lf 16644489336)) (node (node (lf 1695883) (lf 1130525562596212762) (lf 1695883) (lf 1695883)) (lf 58829979623499) (lf 2023543) (lf 8633850931400998748188)) (node (node (lf 88521223397525) (lf 8191327221019652587528) (lf 88521223397525) (lf 88521223397525)) (lf 121510330671253) (lf 3178789) (lf 123151745499176)) (node (node (lf 129204361732267) (lf 7453250308979743342630) (lf 129204361732267) (lf 129204361732267)) (lf 53332690034775) (lf 11543863340) (lf 954873085050912840))) (node (node (node (lf 9463472261) (lf 1130484879457419272) (lf 9463472261) (lf 9463472261)) (lf 1728707) (lf 7315742797) (lf 128656283091016)) (node (node (lf 10805715085) (lf 138004682096676) (lf 10805715085) (lf 10805715085)) (lf 100344827939109294114897932) (lf 16711884985) (lf 918820091930968092)) (node (node (lf 10671579287) (lf 972854491231846412) (lf 10671579287) (lf 10671579287)) (lf 1777753) (lf 3490121) (lf 1053947877464555564)) (node (node (lf 1062946280693907596) (lf 972885277557784644) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 12986944727638820388896) (lf 112162400985164) (lf 117660629811286))) (node (node (node (lf 109960827576452) (lf 1130488178260787212) (lf 109960827576452) (lf 109960827576452)) (lf 112713432342661) (lf 7449960551) (lf 14362034262)) (node (node (lf 12013756563) (lf 138003608961118) (lf 12013756563) (lf 12013756563)) (lf 1695947) (lf 210014640652382) (lf 8486511165991677591580)) (node (node (lf 1008911880453079196) (lf 6272640665065582018582) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 123709622493385) (lf 3490145) (lf 8486457131592242069548)) (node (lf 12953460911) (lf 15504007363) (lf 116558702215196) (lf 8265096218100487585864))) (node (node (node (lf 112710479126669) (lf 137998775910422) (lf 112710479126669) (lf 112710479126669)) (lf 126457663258818) (lf 811091) (lf 136355146301546)) (node (node (lf 118209782145171) (lf 6272523563778688778248) (lf 118209782145171) (lf 118209782145171)) (lf 14295916691) (lf 3260685) (lf 136351656640552)) (node (node (lf 1368103) (lf 765699900402073632) (lf 1368103) (lf 1368103)) (lf 6241869901) (lf 3408249) (lf 1117002670965456968)) (node (lf 135802102669463) (lf 1892579) (lf 12215222316) (lf 8634085144969901506636)))) (node (node (node (node (lf 1335435) (lf 9150593984532266614870) (lf 1335435) (lf 1335435)) (lf 141300197630113) (lf 58830516477995) (lf 14362869846)) (node (node (lf 927837191354318986) (lf 1130496975696117792) (lf 927837191354318986) (lf 927837191354318986)) (lf 113813212455107) (lf 974951) (lf 1008906382558887964)) (node (node (lf 88521223348365) (lf 6272559594774731063308) (lf 88521223348365) (lf 88521223348365)) (lf 990909030104334484) (lf 3309863) (lf 1117018059967332392)) (node (node (lf 1053937981860438154) (lf 7969876236634862157862) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 6376087639) (lf 14228217940) (lf 112163071672396))) (node (node (node (lf 13221601413) (lf 137997836386312) (lf 13221601413) (lf 13221601413)) (lf 46734412161093) (lf 7315497005) (lf 13690945612)) (node (node (lf 11879587985) (lf 137999850012710) (lf 11879587985) (lf 11879587985)) (lf 990904631520952460) (lf 892989) (lf 7896161312436369653788)) (node (node (lf 1318945) (lf 7969876222341210996748) (lf 1318945) (lf 1318945)) (lf 53332287348809) (lf 3490125) (lf 8633977040986658373676)) (node (lf 11879702695) (lf 1013431976714764448) (lf 125356540518500) (lf 128655746220122))) (node (node (node (lf 106507) (lf 1130496974353940492) (lf 106507) (lf 106507)) (lf 117111747289221) (lf 16040943847) (lf 136353804124246)) (node (node (lf 10537312403) (lf 1130522267282505802) (lf 10537312403) (lf 10537312403)) (lf 1958095) (lf 2105569) (lf 900814488306286632)) (node (node (lf 2617548835) (lf 6125039693076896153626) (lf 2617548835) (lf 2617548835)) (lf 1117015867454570696) (lf 3457381) (lf 1053936877918961708)) (node (lf 1499315) (lf 8634112179769926238370) (lf 125354795368476) (lf 1008916274136957000))) (node (node (node (lf 6346382602072256233604) (lf 1130514567211335702) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1646665) (lf 2023635) (lf 85767947091996)) (node (node (lf 50029725442067) (lf 6272586614173472079880) (lf 50029725442067) (lf 50029725442067)) (lf 48933972254741) (lf 3244303) (lf 954873077803057192)) (node (node (lf 1324114368157466630) (lf 972868784883023908) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 6510321693) (lf 3506553) (lf 1117004869988712524)) (node (lf 1107986125593821334) (lf 1892519) (lf 116559775957036) (lf 8265105231896812109908))))) (node (node (node (node (node (lf 286725) (lf 1117009263874228308) (lf 286725) (lf 286725)) (lf 499755) (lf 2040039) (lf 1573046)) (node (node (lf 1216014781417340934) (lf 137999044345882) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 1646789) (lf 1859795) (lf 819749700650762268)) (node (node (lf 86871821664394) (lf 6272640657369000624136) (lf 86871821664394) (lf 86871821664394)) (lf 102762974726248130400518164) (lf 3227927) (lf 1053954470104891432)) (node (node (lf 26940786663461) (lf 972874282441244708) (lf 26940786663461) (lf 26940786663461)) (lf 15101305037) (lf 3416479) (lf 125356540199002))) (node (node (node (lf 873787397950750852) (lf 8486529217773582450784) (lf 873787397950750852) (lf 873787397950750852)) (lf 1597507) (lf 131407411765419) (lf 16644571256)) (node (node (lf 2214731785) (lf 1130534359092019232) (lf 2214731785) (lf 2214731785)) (lf 1053954476615417994) (lf 16577650871) (lf 1008911880117026844)) (node (node (lf 990879889489084564) (lf 6493947545257412608012) (lf 990879889489084564) (lf 990879889489084564)) (lf 122610110881943) (lf 3244337) (lf 1026920782142144556)) (node (node (lf 26941055131661) (lf 8191327239711350259754) (lf 26941055131661) (lf 26941055131661)) (lf 123160269340830) (lf 100066028249116) (lf 963886881375436884))) (node (node (node (lf 319495) (lf 1130511267736879112) (lf 319495) (lf 319495)) (lf 112713432342723) (lf 1941733) (lf 117661971955796)) (node (node (lf 10134659219) (lf 1130514568553513002) (lf 10134659219) (lf 10134659219)) (lf 1695823) (lf 2056413) (lf 8265105201110486532124)) (node (node (lf 123705863954589) (lf 6272586620770541846548) (lf 123705863954589) (lf 123705863954589)) (lf 66526426865737) (lf 3490133) (lf 8486421102795223040044)) (node (lf 1071953480082866342) (lf 7181475939) (lf 128652189450330) (lf 1035953271506518116))) (node (node (node (lf 1269899) (lf 1130491477332590612) (lf 1269899) (lf 1269899)) (lf 8412634141899923931268) (lf 2105583) (lf 125359358771296)) (node (node (lf 954848892909928580) (lf 1130525566756962392) (lf 954848892909928580) (lf 954848892909928580)) (lf 12396644407632368042000) (lf 3318163) (lf 12886392872)) (node (node (lf 15235080355) (lf 6272640667264605274138) (lf 15235080355) (lf 15235080355)) (lf 12765570287955625001034) (lf 3391851) (lf 112163072426060)) (node (lf 12416606357) (lf 107598678076771388835266596) (lf 1572904) (lf 8486457149184428113996)))) (node (node (node (node (lf 548899) (lf 8486529211176512684116) (lf 548899) (lf 548899)) (lf 352283) (lf 16711983305) (lf 15033876576)) (node (node (lf 1695889) (lf 138001058578458) (lf 1695889) (lf 1695889)) (lf 13490495625) (lf 991349) (lf 774704903854850076)) (node (node (lf 33537319477275) (lf 7969786148149640167432) (lf 33537319477275) (lf 33537319477275)) (lf 121510599237829) (lf 3244321) (lf 1008922871206674472)) (node (node (lf 1400875) (lf 999917870841004068) (lf 1400875) (lf 1400875)) (lf 14832738461) (lf 3383707) (lf 1035951071812173920))) (node (node (node (lf 1409392645) (lf 9150621013826612281444) (lf 1409392645) (lf 1409392645)) (lf 14161584323) (lf 9224435015574619766954) (lf 13422510152)) (node (node (lf 5436088337) (lf 16845832228) (lf 5436088337) (lf 5436088337)) (lf 44535388921869) (lf 206716307161204) (lf 8265042150715703230492)) (node (node (lf 10805829787) (lf 6272613637970259607564) (lf 10805829787) (lf 10805829787)) (lf 14430134423) (lf 3227973) (lf 1008911881190768684)) (node (node (lf 97318390292621) (lf 8781623053369664536624) (lf 97318390292621) (lf 97318390292621)) (lf 53332689952801) (lf 9328869416) (lf 1035944475413495892))) (node (node (node (lf 79791760605864921497911300) (lf 1130525561388253192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 125908377182403) (lf 15906676909) (lf 126458065109076)) (node (node (lf 10403111059) (lf 1130514568956166192) (lf 10403111059) (lf 10403111059)) (lf 6375989323) (lf 140754267504860) (lf 1035913683048022044)) (node (node (lf 123708011454609) (lf 6272613642368306118676) (lf 123708011454609) (lf 123708011454609)) (lf 136903762043093) (lf 3408225) (lf 954857685043019820)) (node (lf 167129056116752) (lf 15369789635) (lf 12886179868) (lf 8633995070778330677320))) (node (node (node (lf 80999653353768227677749252) (lf 1130534358286712852) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 15503909059) (lf 140753462198448) (lf 126459138850916)) (node (node (lf 1252047976952643590) (lf 5682227753418909384712) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 6107619411) (lf 3293449) (lf 123157516910632)) (node (node (lf 24741763391493) (lf 972878684917268506) (lf 24741763391493) (lf 24741763391493)) (lf 1810525) (lf 3359091) (lf 125357211959396)) (node (lf 1507476) (lf 129757741859012) (lf 15301640232) (lf 1053954470105006156)))) (node (node (node (node (lf 1335429) (lf 1117010363385856086) (lf 1335429) (lf 1335429)) (lf 106115288670369) (lf 59930564976683) (lf 13423345736)) (node (node (lf 1433759) (lf 1130534358689366042) (lf 1433759) (lf 1433759)) (lf 99739700883462732043010058) (lf 991351) (lf 105565331357724)) (node (node (lf 88521223397517) (lf 8781623031379431981064) (lf 88521223397517) (lf 88521223397517)) (lf 990910679573217476) (lf 3162407) (lf 128649974726696)) (node (node (lf 129204227498147) (lf 765703201487142950) (lf 129204227498147) (lf 129204227498147)) (lf 6510338139) (lf 1491083) (lf 109964048416840))) (node (node (node (lf 10000343173) (lf 1130485978969063432) (lf 10000343173) (lf 10000343173)) (lf 1859779) (lf 7315742765) (lf 136352864600136)) (node (node (lf 11879456909) (lf 1130496976098770982) (lf 11879456909) (lf 11879456909)) (lf 121509793849541) (lf 1153058410315055288) (lf 8412634117704157593628)) (node (node (lf 14966579355) (lf 6272640659568023879692) (lf 14966579355) (lf 14966579355)) (lf 53332287348821) (lf 3195211) (lf 1116998272247857196)) (node (node (lf 129753983303820) (lf 8191327254005001420868) (lf 129753983303820) (lf 129753983303820)) (lf 123709890961569) (lf 116560447496276) (lf 1053959973434638422))) (node (node (node (lf 13422895236) (lf 1130491476795719692) (lf 13422895236) (lf 13422895236)) (lf 125908377215173) (lf 61030076833871) (lf 123159664394326)) (node (node (lf 7748434236364146507923) (lf 1130514570298343492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 14966972619) (lf 2105593) (lf 8634085118581622439964)) (node (node (lf 1008911880453079184) (lf 7969876227838769135638) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 136903762026697) (lf 3514795) (lf 8634031084182186917932)) (node (lf 12953460909) (lf 15504007331) (lf 117658213859356) (lf 9150539933640156676168))) (node (node (node (lf 112710479093893) (lf 1130494776001740822) (lf 112710479093893) (lf 112710479093893)) (lf 126458200129730) (lf 13651122103079349665842) (lf 774704900767809564)) (node (node (lf 100066162565266) (lf 5682263782215928414216) (lf 100066162565266) (lf 100066162565266)) (lf 14430134467) (lf 3293453) (lf 112163071557672)) (node (node (lf 1324080283297005574) (lf 6272640670563140157472) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 6241869853) (lf 3424633) (lf 112162400583756)) (node (lf 1107986675685277862) (lf 1958119) (lf 12886310956) (lf 9150593979034708475980)))) (node (node (node (node (lf 1597579) (lf 1026943867054456922) (lf 1597579) (lf 1597579)) (lf 140750441873584) (lf 13355938164705535475786) (lf 1572954)) (node (node (lf 1140957193) (lf 1130500274231050272) (lf 1140957193) (lf 1140957193)) (lf 129206509478091) (lf 16712130775) (lf 1053942378832674844)) (node (node (lf 121506840682645) (lf 7969660049559096819724) (lf 121506840682645) (lf 121506840682645)) (lf 990910679573102740) (lf 3195179) (lf 918834391085056044)) (node (node (lf 1053936882281627786) (lf 972868784883367974) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 6376087631) (lf 15033524320) (lf 1008918479602712652))) (node (node (node (lf 13221666949) (lf 1130494775062216712) (lf 13221666949) (lf 13221666949)) (lf 55530505183301) (lf 1941739) (lf 123158993305676)) (node (node (lf 1204243) (lf 1130525563401519142) (lf 1204243) (lf 1204243)) (lf 1062962225558880396) (lf 761917) (lf 954848888949997596)) (node (node (lf 158331889221648) (lf 8191327223218675843084) (lf 158331889221648) (lf 158331889221648)) (lf 66526963769431) (lf 3178833) (lf 7822338316140471222316)) (node (lf 16040468655) (lf 1153045214564941984) (lf 128655075401834) (lf 136352327729242))) (node (node (node (lf 221195) (lf 1130500272888872972) (lf 221195) (lf 221195)) (lf 125907840311429) (lf 16040943823) (lf 15033172058)) (node (node (lf 14295408787) (lf 1130525565817438282) (lf 14295408787) (lf 14295408787)) (lf 16040845519) (lf 2105537) (lf 918828887084204072)) (node (node (lf 2885984291) (lf 6272613645666841002010) (lf 2885984291) (lf 2885984291)) (lf 1117015867454554312) (lf 3506533) (lf 8634085127377715462188)) (node (lf 1466531) (lf 1876069) (lf 128653330300956) (lf 9150593976835685220424))) (node (node (node (lf 7526974222789667537028) (lf 137998776270870) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 44535120437257) (lf 2023603) (lf 1008892084880736284)) (node (node (lf 6107144219) (lf 7969687068957837836296) (lf 6107144219) (lf 6107144219)) (lf 102762974726248130400632900) (lf 3260687) (lf 1026930672914726952)) (node (node (lf 127005875298467) (lf 792726996127137828) (lf 127005875298467) (lf 127005875298467)) (lf 6241820749) (lf 3187075) (lf 1035944474742407252)) (node (lf 12953526455) (lf 131407143526567) (lf 11543461932) (lf 9150548947436481200212))))) (node (node (node (node (node (lf 548869) (lf 8412724220483030745172) (lf 548869) (lf 548869)) (lf 499739) (lf 1892553) (lf 13423263816)) (node (node (lf 1187979) (lf 1130494776270176282) (lf 1187979) (lf 1187979)) (lf 1777865) (lf 1859763) (lf 864785696924467228)) (node (node (lf 1286173) (lf 7969741112153366380552) (lf 1286173) (lf 1286173)) (lf 119311307530389) (lf 3277079) (lf 1117004865827602472)) (node (node (lf 22542605918217) (lf 118759604551716) (lf 22542605918217) (lf 22542605918217)) (lf 15101304989) (lf 3441021) (lf 128655075131482))) (node (node (node (lf 872488965) (lf 9150612004428334268512) (lf 872488965) (lf 872488965)) (lf 5033730115) (lf 9224444023324234498250) (lf 112163608428616)) (node (node (lf 3288473609) (lf 137999849668644) (lf 3288473609) (lf 3288473609)) (lf 1053955576127045770) (lf 1117028512710705334) (lf 1026926278626541596)) (node (node (lf 990879889489084556) (lf 7969687071156861091852) (lf 990879889489084556) (lf 990879889489084556)) (lf 16577667287) (lf 3309873) (lf 1053942379906416684)) (node (node (lf 24741897609229) (lf 972878686393663536) (lf 24741897609229) (lf 24741897609229)) (lf 123160269275294) (lf 1053928084040663068) (lf 116561118183508))) (node (node (node (lf 1122313) (lf 1130514566271811592) (lf 1122313) (lf 1122313)) (lf 117111478853827) (lf 1941709) (lf 14227816532)) (node (node (lf 10403094675) (lf 138000118448170) (lf 10403094675) (lf 10403094675)) (lf 5436465227) (lf 2105581) (lf 8412679153700431380508)) (node (node (lf 123708011454623) (lf 7969687075554907602964) (lf 123708011454623) (lf 123708011454623)) (lf 66526963769417) (lf 3359067) (lf 8633995055385167888428)) (node (lf 1450033) (lf 7181492323) (lf 1053967666459263076) (lf 1053967670016032868))) (node (node (node (lf 1400971) (lf 1130494775867523092) (lf 1400971) (lf 1400971)) (lf 8412670170696942895236) (lf 1958065) (lf 126458870415456)) (node (node (lf 1237015) (lf 1130534362850115672) (lf 1237015) (lf 1237015)) (lf 1728595) (lf 3514795) (lf 109963377180712)) (node (node (lf 12013887651) (lf 6494019610548032061466) (lf 12013887651) (lf 12013887651)) (lf 12765570287955625000986) (lf 3457387) (lf 116561118937172)) (node (lf 1507506) (lf 13134604257418382180388) (lf 14227767336) (lf 8634031101774372962380)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008923970718351446) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 499757) (lf 2040009) (lf 15302312036)) (node (node (lf 1302667) (lf 1130514567479771162) (lf 1302667) (lf 1302667)) (lf 1663051) (lf 958565) (lf 8264916049926136627228)) (node (node (lf 15944730714125) (lf 972878683709308936) (lf 15944730714125) (lf 15944730714125)) (lf 121510599237781) (lf 3277089) (lf 1026937269984591912)) (node (node (lf 7181017131) (lf 1071975465952673828) (lf 7181017131) (lf 7181017131)) (lf 1008927826794610844) (lf 3441023) (lf 1117015865104990304))) (node (node (node (lf 2483134469) (lf 137997837049864) (lf 2483134469) (lf 2483134469)) (lf 15235326147) (lf 1941613) (lf 123158724870216)) (node (node (lf 5436219409) (lf 138002265882660) (lf 5436219409) (lf 5436219409)) (lf 59928820162629) (lf 1693419988264583256) (lf 7822338307344378200092)) (node (node (lf 10805829783) (lf 7969714092754625363980) (lf 10805829783) (lf 10805829783)) (lf 14967038103) (lf 3408201) (lf 1026926279700283436)) (node (node (lf 130304007577741) (lf 972885284000301124) (lf 130304007577741) (lf 130304007577741)) (lf 12986944728738600517712) (lf 128652189450280) (lf 1053958873923010644))) (node (node (node (lf 9664798852) (lf 1130534357481406472) (lf 9664798852) (lf 9664798852)) (lf 117111747322053) (lf 15906480301) (lf 128657088397396)) (node (node (lf 12013723795) (lf 138000521101360) (lf 12013723795) (lf 12013723795)) (lf 7449731147) (lf 974943) (lf 1053928081825939484)) (node (node (lf 864779649745649808) (lf 7969714097152671875092) (lf 864779649745649808) (lf 864779649745649808)) (lf 123709622509769) (lf 3440993) (lf 8265096202707324796972)) (node (lf 167129056083984) (lf 15369789603) (lf 109961632350236) (lf 7896161336625625464904))) (node (node (node (lf 81000833945388945089052676) (lf 1130488178931875862) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 15503909071) (lf 974947) (lf 128658162139236)) (node (node (lf 152837887811590) (lf 5903588682303826657288) (lf 152837887811590) (lf 152837887811590)) (lf 14430150867) (lf 3178765) (lf 125356540198952)) (node (node (lf 55528357437477) (lf 7969876230037792391194) (lf 55528357437477) (lf 55528357437477)) (lf 6510321755) (lf 3252619) (lf 126456723587174)) (node (lf 101717107859607) (lf 1892455) (lf 15704342568) (lf 8412724216084984234060)))) (node (node (node (node (lf 1597573) (lf 8412724221582542372950) (lf 1597573) (lf 1597573)) (lf 141300197695665) (lf 61030076801099) (lf 13691781196)) (node (node (lf 1695903) (lf 137999446999072) (lf 1695903) (lf 1695903)) (lf 99740291179273090748661770) (lf 8121147495) (lf 918834390011314204)) (node (node (lf 86322065875085) (lf 666609713080860684) (lf 86322065875085) (lf 86322065875085)) (lf 990910679573217428) (lf 3227943) (lf 1026943867054456872)) (node (node (lf 783720904639398026) (lf 8781415882289246978086) (lf 783720904639398026) (lf 783720904639398026)) (lf 6510338135) (lf 1572875) (lf 1008916280579457096))) (node (node (node (lf 13221568645) (lf 1130488177992351752) (lf 13221568645) (lf 13221568645)) (lf 14161633475) (lf 7315693645) (lf 116561923440716)) (node (node (lf 10805715081) (lf 1130500274633703462) (lf 10805715081) (lf 10805715081)) (lf 112713566560397) (lf 2056427) (lf 8633995046589074866204)) (node (node (lf 14966579351) (lf 7969759128750899150860) (lf 14966579351) (lf 14966579351)) (lf 48934106603593) (lf 3244363) (lf 7527172396562072010796)) (node (node (lf 129754184654988) (lf 8781623067663315697738) (lf 129754184654988) (lf 129754184654988)) (lf 141302345441441) (lf 123157517262944) (lf 123158187999322))) (node (node (node (lf 13422952585) (lf 137998104821772) (lf 13422952585) (lf 13422952585)) (lf 117111478853765) (lf 7449960527) (lf 125358687682646)) (node (node (lf 1220629) (lf 1130534361507938372) (lf 1220629) (lf 1220629)) (lf 16040714443) (lf 17249018081) (lf 100067101212712)) (node (node (lf 1008911880453062800) (lf 8781623039076013375510) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 1008925627905638600) (lf 3375461) (lf 1008900880974168108)) (node (lf 12953460881) (lf 15772442819) (lf 10469720092) (lf 8265105225299742343240))) (node (node (node (lf 112711552835717) (lf 1130496975025029142) (lf 112711552835717) (lf 112711552835717)) (lf 126458200178888) (lf 2056439) (lf 918820090991149084)) (node (node (lf 117658348609682) (lf 5903624711100845686792) (lf 117658348609682) (lf 117658348609682)) (lf 14430134419) (lf 3162383) (lf 128655746220072)) (node (node (lf 10847144904496058220550) (lf 7969876233336327274528) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 6510321749) (lf 3449251) (lf 1026932877441138764)) (node (lf 1107986675685277846) (lf 16040911015) (lf 109962706092076) (lf 8634103159368411021388)))) (node (node (node (node (lf 1335443) (lf 1035951066443415642) (lf 1335443) (lf 1335443)) (lf 140750441873568) (lf 13355938164705535475754) (lf 15033958496)) (node (node (lf 2214731789) (lf 1130514567882424352) (lf 2214731789) (lf 2214731789)) (lf 129206375243971) (lf 16712130743) (lf 918839887569453084)) (node (node (lf 121506840682637) (lf 693631310845132812) (lf 121506840682637) (lf 121506840682637)) (lf 1761367) (lf 3260715) (lf 954863188104085548)) (node (node (lf 1053937981793255562) (lf 8191327237512327004198) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 123710025162959) (lf 16643981323) (lf 1026932878112227404))) (node (node (node (lf 882786900221427845) (lf 1130496974085505032) (lf 882786900221427845) (lf 882786900221427845)) (lf 55531042054213) (lf 15906726117) (lf 125358016593996)) (node (node (lf 1543675923) (lf 1130534359494672422) (lf 1543675923) (lf 1543675923)) (lf 1062970472097464460) (lf 1711431637323710524) (lf 8265096193911231774748)) (node (node (lf 1297089471455658000) (lf 8781623033578455236620) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 66526426882121) (lf 3342673) (lf 918828888023990316)) (node (lf 11745452199) (lf 1153045214564909216) (lf 1053954472319729740) (lf 1026943873228505184))) (node (node (node (lf 352267) (lf 137998105182220) (lf 352267) (lf 352267)) (lf 125908377182341) (lf 16040943791) (lf 15301640282)) (node (node (lf 10537312389) (lf 1130534361910591562) (lf 10537312389) (lf 10537312389)) (lf 53331750395977) (lf 17248821441) (lf 954857684640038952)) (node (node (lf 2886000675) (lf 7969714100451206758426) (lf 2886000675) (lf 2886000675)) (lf 52233044189259) (lf 3539301) (lf 9150593961442522431532)) (node (lf 1466515) (lf 59930162274341) (lf 136349911810076) (lf 954875277229064268))) (node (node (node (lf 7527046280383705464964) (lf 1130525562327777302) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 48933703852041) (lf 2056419) (lf 1026906483658653724)) (node (node (lf 711654513434574986) (lf 6272613635771236352008) (lf 711654513434574986) (lf 711654513434574986)) (lf 102762974726248130400632852) (lf 3293455) (lf 954875276826345512)) (node (node (lf 100067236438178) (lf 909820588183601188) (lf 100067236438178) (lf 100067236438178)) (lf 6241820701) (lf 3219847) (lf 1117009268035223636)) (node (lf 16711622839) (lf 135805726941351) (lf 123156845821996) (lf 1008922871206723668))))) (node (node (node (node (node (lf 286731) (lf 8486511196778003169364) (lf 286731) (lf 286731)) (lf 4093992987) (lf 2040037) (lf 14228570196)) (node (node (lf 1302673) (lf 1130496975293464602) (lf 1302673) (lf 1302673)) (lf 1646729) (lf 1728691) (lf 7527046286976412385308)) (node (node (lf 18143888236565) (lf 6494019600652427411464) (lf 18143888236565) (lf 18143888236565)) (lf 121510330785941) (lf 3293463) (lf 963886874261880872)) (node (node (lf 26940786663433) (lf 972885277557686308) (lf 26940786663433) (lf 26940786663433)) (lf 14832804045) (lf 3506557) (lf 136351656640602))) (node (node (node (lf 1409359877) (lf 9150621011627589025888) (lf 1409359877) (lf 1409359877)) (lf 1614019) (lf 9224444023324234498218) (lf 116561655005256)) (node (node (lf 5435957257) (lf 138000118136868) (lf 5435957257) (lf 5435957257)) (lf 1679437) (lf 2039929) (lf 7822320292945868685340)) (node (node (lf 990878240020267148) (lf 720652908609404940) (lf 990878240020267148) (lf 990878240020267148)) (lf 14564384919) (lf 3350935) (lf 918839888643194924)) (node (node (lf 26941055082509) (lf 7969876242132420296752) (lf 26941055082509) (lf 26941055082509)) (lf 122609909481630) (lf 12214951976) (lf 1008922877649223764))) (node (node (node (lf 9740061023700435124228) (lf 137997836746760) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 117111747289283) (lf 1941677) (lf 123159530176596)) (node (node (lf 12013707411) (lf 1130525563669954602) (lf 12013707411) (lf 12013707411)) (lf 6376005711) (lf 2105565) (lf 1008892084881145884)) (node (node (lf 106113677893777) (lf 720657306655916052) (lf 106113677893777) (lf 106113677893777)) (lf 123709622509781) (lf 3391835) (lf 9150503889449974857772)) (node (lf 1369121227708629008) (lf 15504023779) (lf 94568469331996) (lf 1117019164310962278))) (node (node (node (lf 1663115) (lf 1130514567077117972) (lf 1663115) (lf 1663115)) (lf 8412670172896167501956) (lf 1941681) (lf 128657893703776)) (node (node (lf 152833659912198) (lf 1130534363252768862) (lf 152833659912198) (lf 152833659912198)) (lf 5839167571) (lf 3178761) (lf 112162400469032)) (node (node (lf 15235113123) (lf 7453250302382673575962) (lf 15235113123) (lf 15235113123)) (lf 12765570287955624935450) (lf 3285391) (lf 12886392922)) (node (lf 12349489300) (lf 15369789637) (lf 14362001448) (lf 1008918473160212556)))) (node (node (node (node (lf 1138821) (lf 1026938369496268886) (lf 1138821) (lf 1138821)) (lf 499741) (lf 136354878750920) (lf 15704965226)) (node (node (lf 1433739) (lf 137999044706330) (lf 1433739) (lf 1433739)) (lf 50032947060803) (lf 958549) (lf 8412490002516081475612)) (node (node (lf 18143888187405) (lf 7969876220142187741192) (lf 18143888187405) (lf 18143888187405)) (lf 119311307415701) (lf 3326241) (lf 1053958868151468072)) (node (node (lf 10994736873683535806474) (lf 6494019617145101828134) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 1826911) (lf 1138728) (lf 1053967669344944228))) (node (node (node (lf 4630683653) (lf 1130480481410842632) (lf 4630683653) (lf 4630683653)) (lf 1663171) (lf 7315742821) (lf 125357748158536)) (node (node (lf 9731940489) (lf 138003608223780) (lf 9731940489) (lf 9731940489)) (lf 100344827939109294114947140) (lf 206716307144792) (lf 7896125283639350624284)) (node (node (lf 14966595743) (lf 765688905285795852) (lf 14966595743) (lf 14966595743)) (lf 9076798002144061571222) (lf 3457353) (lf 1035933478955040812)) (node (node (lf 129754184655018) (lf 118759604551760) (lf 129754184655018) (lf 129754184655018)) (lf 12986944728738600517664) (lf 12886392843) (lf 1117009268706312276))) (node (node (node (lf 109960827576452) (lf 1130485979237498892) (lf 109960827576452) (lf 109960827576452)) (lf 125907840344261) (lf 1957999) (lf 136353669906516)) (node (node (lf 14161207443) (lf 1130525564072607792) (lf 14161207443) (lf 14161207443)) (lf 7449862223) (lf 909407) (lf 1116978477548650524)) (node (node (lf 1008894837821505680) (lf 7969876226739257507860) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 136904298930391) (lf 3473761) (lf 8412670155297269645356)) (node (lf 11879702701) (lf 15772475619) (lf 112160655638556) (lf 954873078205808712))) (node (node (node (lf 81000834017446539126980612) (lf 1130491477466808342) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 117661570236610) (lf 974931) (lf 136354743648356)) (node (node (lf 1252047976952643590) (lf 630578717038575624) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 14295916739) (lf 3195149) (lf 128655075131432)) (node (node (lf 10773096719422698307588) (lf 8781623041275036631066) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 6241869909) (lf 3375481) (lf 128655746842730)) (node (lf 135802102669479) (lf 1612353545167495266) (lf 16643981352) (lf 8486511192379956658252)))) (node (node (node (node (lf 1204363) (lf 8486511197877514797142) (lf 1204363) (lf 1204363)) (lf 141300197695649) (lf 61030076604459) (lf 14228652116)) (node (node (lf 1695919) (lf 1130494776672829472) (lf 1695919) (lf 1695919)) (lf 99740291233317385788735498) (lf 8121147479) (lf 100066027847708)) (node (node (lf 121506572230797) (lf 6124985642184786214924) (lf 121506572230797) (lf 121506572230797)) (lf 972894631594852500) (lf 3260711) (lf 1117015860944044072)) (node (node (lf 8633859947400709554314) (lf 7969786164642314584102) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6510338127) (lf 13691347020) (lf 1117002671636545608))) (node (node (node (lf 10000375941) (lf 1130491476527284232) (lf 10000375941) (lf 10000375941)) (lf 1613893) (lf 7315693613) (lf 117661435084876)) (node (node (lf 11879456905) (lf 1130514568285077542) (lf 11879456905) (lf 11879456905)) (lf 1062970472097464516) (lf 893021) (lf 9150503880653881835548)) (node (node (lf 999887088878043286) (lf 7969786150348663422988) (lf 999887088878043286) (lf 999887088878043286)) (lf 66526426882133) (lf 3457357) (lf 8265042159511796252716)) (node (node (lf 11879702699) (lf 999917870841004112) (lf 11879702699) (lf 11879702699)) (lf 1153045214564942040) (lf 125356540198923) (lf 125357211287642))) (node (node (node (lf 1138699) (lf 1130494775330652172) (lf 1138699) (lf 1138699)) (lf 125908377247941) (lf 7449927759) (lf 128657222615126)) (node (node (lf 10182981046450943836164) (lf 138002265931850) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1827023) (lf 17249018049) (lf 105564659351592)) (node (node (lf 1335331) (lf 720660605190799386) (lf 1335331) (lf 1335331)) (lf 1117012018962530504) (lf 3391845) (lf 1026915279752085548)) (node (lf 864788446912544912) (lf 15772442787) (lf 123155772080156) (lf 9150548940839411433544))) (node (node (node (lf 112711552966797) (lf 1130500273559961622) (lf 112711552966797) (lf 112711552966797)) (lf 126458200178882) (lf 2023651) (lf 954848888546983964)) (node (node (lf 1269787) (lf 5903651732698609958920) (lf 1269787) (lf 1269787)) (lf 51133264076869) (lf 3211535) (lf 918844280247222312)) (node (node (lf 1324114368224616454) (lf 765703198936973348) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 6510321741) (lf 3473785) (lf 1053954475205410892)) (node (lf 9076626847213796245654) (lf 2023655) (lf 112161729380396) (lf 963886874530332756)))) (node (node (node (node (lf 1597587) (lf 1053965465221333082) (lf 1597587) (lf 1597587)) (lf 140750441808032) (lf 13355938164705535279146) (lf 15302393956)) (node (node (lf 3288473613) (lf 137999447359520) (lf 3288473613) (lf 3288473613)) (lf 927853687049044106) (lf 16577781975) (lf 954868684588482588)) (node (node (lf 121506572181645) (lf 6125012663782550487052) (lf 121506572181645) (lf 121506572181645)) (lf 14564384979) (lf 3522861) (lf 100067101589548)) (node (node (lf 1417261) (lf 7969786166841337839658) (lf 1417261) (lf 1417261)) (lf 123710025162911) (lf 16644137080) (lf 1053954475876499532))) (node (node (node (lf 73735) (lf 1130500272620437512) (lf 73735) (lf 73735)) (lf 55531042086981) (lf 15906726093) (lf 128656551526476)) (node (node (lf 1812111379) (lf 1130500274902138922) (lf 1812111379) (lf 1812111379)) (lf 8707854107422429315212) (lf 2105595) (lf 8634031075386093895708)) (node (node (lf 1297089471455658000) (lf 693635708891643924) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 53332287332425) (lf 3391829) (lf 8265060173910305767468)) (node (lf 16040452267) (lf 1153045214430691488) (lf 1008922874092453972) (lf 1053965470992777312))) (node (node (node (lf 614411) (lf 1130525561656688652) (lf 614411) (lf 614411)) (lf 8412670172896167502018) (lf 1076488969238724782) (lf 15704342618)) (node (node (lf 14295474325) (lf 138003608223824) (lf 14295474325) (lf 14295474325)) (lf 12396576851988690042896) (lf 3187075) (lf 1008900880973791272)) (node (node (lf 11476983971) (lf 765696601867190298) (lf 11476983971) (lf 11476983971)) (lf 52232909905995) (lf 3457383) (lf 8634103141776224976940)) (node (lf 12282388643) (lf 13134604257418382426180) (lf 11543085096) (lf 8265096220299510841420))) (node (node (node (lf 7527046286980976582794) (lf 1130534358420930582) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1477229061658452036) (lf 2056403) (lf 1053928081825529884)) (node (node (lf 86871888846986) (lf 765686706262540296) (lf 86871888846986) (lf 86871888846986)) (lf 102762974708232082422267924) (lf 3178773) (lf 1008918473160097832)) (node (node (lf 126455515504802) (lf 972870983906312228) (lf 126455515504802) (lf 126455515504802)) (lf 6241755165) (lf 3375485) (lf 117659958722646)) (node (lf 16711688377) (lf 1892581) (lf 125355869110316) (lf 1026937269984641108))))))
set_option maxRecDepth 524288 in
private def p17548 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x159c43284f114ae01ac42b40019502228409e884f000104f602e805f14a50006540812b007e000444c80a3010616bc0958a811132028c5464001951616bc01f813d0002142209eca8b0b5e023401f813d020202ec284ca1f01cd04f608288a1007e290c54580830b5e04ac01f84f509f215ec2b685090a06039c07680bd10a60e5409e485390a6295c4314a8b82562a5a521c105025600fc04d8a43034a020c27a857b0a122a2a521c09b007e2a1403548a1950216bc0958133007e228446380a300ba290c0418a8d89ea13e42bd856d0a12140c5464a43826612d45218a7193c2236a521c095012612d4166804511cd28be00380f71116025404984b5147a22dc20b88bd144b0fcc22f4a0f804a009c42b8a5710c9283625a8a42909f0b3c27589fe8b5f032c099887d000e21cc53884eb812a024c1fac4b5008b0fd422f4007825604cc0658093007e001c437887d01462a3c022884f010613e42b6851510e205c6049808d096a28140b98a2f10e901160658007025621bc051848108ea05c40fc803f097e087c43b81870b5e2a4a003c12b008a001c27580a31476226a275c0070012061c0c288a88723024c04684b5140a05cc5178898801300fc27585490a3205cc00480031419001e0998093011a00fc25a8a9b0722001c27585490a3228140b98a2f118d13ae01f84eb0a0e28921c8ca9b0256024c01f80a30136214c52b8a8710c6226405e8a05141e039a003ca9b012a024c01f84b50722159c27d851702e605dc00383ed0106117c54ac2cf13fd0e4654e839102562a5254eca9b0196120423a817103f21ba21c8c50d0a0a023401f80e701da02ec1c88101020a04f254dc185026622bc267846511612a6626788c8952f028c053889e952b133c23288a2951b023401f80e7027602ec5464a93819604cc43e8a8f1523020c27a857b0a420732438c18510e1213e02e805910ea2a1c4274a8f896a0b2c4f08878951b04140804a8b82762252544c89304162322295c56d0a552a1e03084b503560662542ca37010504c6051809b112e04c442b40bf817e02f444280cb10e52a0e10588be950301945394a49949204ea53fc0c101cd15d6245857481ff018c26181b903ae021c05980ff14fb27ec062812894f7130425a81b5036629e60db819c94e712d4539488b94ca29e40fd888a8a4b00fc051813b01ce1494285488b83e6032c532848108ea07d20f9ca7914ca120423a81f303f607d20f9ca7914ca120423a888b03f607ca445ca6503da222a53cc4b50c4129de0c2888289e715242794a758986049c5198a4494e7057c0de819c94e3133c43f4a6f837205f2536c4ab14d712f42b885830b0129a6008803114cf04a40804a65896a183a510c08714411396272854294c712040f44575892612aa2a3c5830a8d15ce2ba8572895b122c24984ad05d20dbc2b882fd0a7f160c29f4a61896a1cc252fc4cf1121297602184b5140a05cc517888694b7052410f4a5980c612d40cd8199003a024c4fd41318256044a065c1310195295e03180c5022a040250cc0b11431295644384171119292e260846a94870b2c5214a01810e02345004457808613ec28b808308ae05e242aca4b10aa2162529c4b513c2230a528c0e710e9293e052809f105d29360c181871071292e0d381a3114d292628584e98ada13a2523c4b513c221124e5c043030e272a522c0af0099290e4f088b69483010404184e301dd28fe0568082947b12d44f04a3b8152029441b4855834221524e5c027008d15ae25a8a2688e711cc25e89cb0ad528e646f8a2985ae28a2036c109010601b451bc4f50af613b251ac061006201e2519c4c3006200cc0934a3185a60e9a517c157033928b600e819c9457044c44d4a29865a0e9a513c9e111192896023800101cd288e26084bf08d52886019804c943f138c04145258ada140a271c5030ada13e20e5c08309fa072c2718524943b016c02e8886943702b405288469433018408c8a008227044c50a4a17898206d250ac06301fd284e04381d69423030c0794a0f8a0a159c28b4a0d81ce011c505c5010af6139a4e8c06713a12826018804c8ac7160c2b144df89be2382503c5190106138c27e40cb80c6032a502c15d02e5032e06581029407071c04185210af613d226fc4b5015a071c29084df09ea020c16289fc940300dc03c49ff896a0b2c4fec9e111b927ee031810293f30b5c1d3434b849a0e1c1894163869612ca0b0c16102c61222038c38b00e11396272857893ef07640f349f585da0e2406f831493e70eb429f85830a9527c622284ca8a8b162c2a249ef8a8a162c2b749ed83aa074404c49eb88c2132a038c14700e204924f4c4a9075a15cc2ba854c93cf004400f826093cb24e40d389a693c7131c1c1821b02a1278603382d1045e0a924efc3f109112776289857b0a41276e0458095029d27661f889d787ee12224eac0910045274e168826e93a30b4c15244b189620d6a4e7c383057911de23b8483065d0e8e05a804c82ab0e0c160415182aa021c0a8428b851601421d0c3a3012a0e824e6c38b0995272e2c5857e939306fc0cc49c782be065220fc4310522107a4e2c48b09560f844e1c5710aaf160c2ab49c1889a26fe1c184ca86d30dc41488368937b0db41b245898b1616224ddc48b068a12ba4dcc2ef05e2008a254c48b0951) (ReplayFast.packedGroup 6 0x1e1d380c1000d03b6032803f010613e42b6850309ea15ec2908001096a144c04b83a7063a28a407681870b5e05c40cd45af89f215b428a803f02ae05ca076c03f01da21da289c0650002130c25f84c1096a06640da82d7074e0e9404c832101620efa283c065001a00040db84ed898612fc16b83a7074a026419080b9077d138602d800114520b5c270887489d3003409888dd0a26016c0008a2905ae21fc270c3a701820c74520445789f215b428a88c900ca29cc45e803f116206140ac8172826312d416d8131008b0704022413180020b6c2328a29026e22cc45f813110e90a3e16d83a7063a016c514813701f221d209bc4b5037e289207cc0c11481003625a89e108ae003405388de804b06dc543400d88ae236c22b800d150215aa006c4570ad6115c45d813711ce0b3402d803f0106003446781871521003603284f70afa138427a857b09da115c02d803f096a06dc5438199033a217c0cf8157004a13a4035828f01f20032275c22901660b0222bc4b513c2115a274c02500dd115e09b8361099e23720e4c03f14e622ec0e488ae87eb029404d885a85bf15ec29d82de826f0fd402d84b50416231c0328a73037e115c0ce88bb11b6055c457818511be00fc25a80a7058a04dc1f682d908bd0fd61b0805b096a082c283806514e606fc0ce815707ea115e03284b5037e067401082d505490fd601f84b511ae22dc45682d9014e0b1c0c2845f07da04da0e4c083030a00a427c84e90095001e18e80e880030724003812f0002029c024c8e1099e237a003ca970003001c04a8093096a00044f083f509d500061058000800b001402440018392001c2d781351502115c00045af8392001c5408549841613f228ec4cf11b514661058a8107ea115a289c2c511c1115e52982cd1191000600080071502287401f808309f215b428184568a2312d44fe450794a60d8446344fd839a2322278c30f06b513ae0038a810002137e4458a5511250a5e20b829688af29fc43a439184920faa0e6c4cf118d0726275800682df12d41658a26828712d451240e588ca2222003c095096a024c512800701ca0004049808d007e12d40a188bd1126239c4ff805b010613d42bd8511039223240ce819902ae067c4588185005205ba0e4c0010416224a0a1c00701ca000426788bb1122050c2b54177859a29c20a1c0011122016c04a8093011a00fc25a819d0042055c15288af11b6061401482cd028505c60cf81c88287020c09b84f507da15ec273851c800f001c0968a96827b09dc1388285065d04de5038174800f001c072887d151e21cc09b800110da016c04a8093007e12d409e887f08be0fb40a181750a32152427e8083014e21ea0a1c18708ca21da09ec00701ca133c43e40e5800e04d4439887101c904de049808d096a055c0ae819d10e9039601f8007026a00044368873025e21bc051805b012a024c04684b502e214642a484fd0106082c43a819d00420a9443c82c510f5001e240847501ca001c09e81f90286073422b839101ca000409b84df01820254049808d007e12d410580ef02ee05cc1f6815708be067454c40ef8a32152428380ef072a0e643b381450f01137e000813711a2233c10984f10ecd115e003813d01ca120423a81f90286073401f80a508ae137c1c8851311cd0e460a183910399144e02d85130ad7082c4634513812a024c04684b5033a0664010819f054a280c16688da89bf00fc0a180a508ae073402d80010126023426784b509be2a240cf819888af025404984b508be0fb42918176839b0004049808d038e2974289857b0a42133c4498465111202940e64143800206144418185112a06140c3812f08ae22a445582130ece03ec1c9869302861da2292c095012612d422f83ed02ea148e4ee81cc8a3b09c413c804a89e7037c18c44f180b6024c046803f096a082c07d88c7033a06645438157033e217c0b9809b004a01ac279851888af06144574391807e04bc53f85050ace145c1c881851129071e448812f110104f60038897025e22ec506809301ca120423a81f90002221402d8095011a00fc25a813d116606740cc8021033e0a9445b83610ece074c45a80a5039504f6000820b1109001e0e3813d0146024c04684b500120614003819908ae082c4534457800212d4049808d0332222c444888708ca224c20b856a800f071c09c84bf000e114e0e9821e838f00040518093110a0304229852510ae041408388651402071c10588b2838f067c01f8a87116a22940c48029038e011c274852288a70004442805b0146024c04684b5021204ec286820b0ace22cc2788199033e009403540bf844e09ba003c001000e220c05181850011001e09e8007014600fc53f85010af6139c05f885b115200940c28046827b028c098c187001102fe01f8a7f0a0a159c280857b09da001c051820b0012028c0438093007e06140eb819f017e016c049808d096a055c001819d10b2042403540bf80b6145c04a8093096a05e41f6845f08ae22c2003c0a3010e024c01f800700b629fc282856709f6145c28e80bf030e06144548a8703ae067c453815d08ca063c041817908a622c205fc0a30011001e051800914ee000604a8093011a12d409580070b5e000444b8a2f116629640ce819f003a008408082a5020a22dc02f8a0f026204ec292850d017e)) (q (ReplayFast.packedGroup 6 0x2ee23280450126023425a8549033a026c05d4131808a04d423280bb010e0a1c02a40f9810e0004504883c81db130c26082bd024a082c462889910b20aac084869481d70004105883c80df0aac050806c808b011400080eb1069011602d8465008a12d403281b70332067c01280eb000201bc42240eb808a019425a81b701af026c0ce406f80022134166883b008601ba04dc0b7013502ee000884d0157133c425409b80260132037c001108e20e4417802d0556028402eca8500dd011623284df0416119426f8045118621d446482cd039a0b5c1d3831d01da0b5c1d38321074a000441e80b7098612fc26088c5077e028442c803100ba0a2c15b405d8062018405b807b023229d2025c4cd0406082406b4045808a119410584de8093000441b80ab108d01162328a2909f900360188a4480070b144474001896a2784000800d1445000616c8045001a0b6400180630196000404d8103018a050c0df80bb007e012c1d3831d01d622cc43988b700ba03a428085050af6159c27384fb0092020a075c2d90002012c1d3831d074a003400180630196285404d8103028606fc05d84c3097e1304075818706420efc08981490362215436b40eb919621dc02f8a41058a2332024c00d058a0122025c00d05b2000c03180cb0002040c00f83f308ea11fc09e400380060004444888d110a02940c3804b074e0cb4004886c8097000c09b888700be2224052889102de012a06bc35f06ba11ca04dc0010146029451583f4809305cc45c886913962332006c4650002130c26084b5001a026c54081b90262012403382a1054a13ac283409b896a2784232800d0006222c000803f02ee018c0658a15020604c4082801f017603140db80f9074e0c74149809b082e22dc43c886702ba0c8401388d901d61404282857b0ace13fc28b80d702f20be41f6817111a5026e04d88c2852700041d3803f10d6232445e802702ba0c8414988e50a0214142bd856709fe145c06b817905f20fb446a8171850609c207cc1b702e203e404dc0630002040c05d80cb0006222c01f805f059a105c43a80e70a0a159c27d80830146026c44c811310b105c60318001020602ec065803f1192239c149805d152a14142b384fb02e2020a0bbc0030002224c0248065036e13b452f41718146026c0bb4131898605c2024c00309bd00360988049012e0244001888b000212d400682d3111e235c0818417003a0674462404988ca04c40244297820600740e4c3f902fd03e626780f88263119405380970122000425a81c90196040c00e80bb033a27841618003111600fc098805d010613e42b685030526105c0738878852700fc073887e82630b0c04b8091007e04c402f808309c629420e4c0a70586025c0488003111600fc25a889313c2295444680250332017c4418851033e020c01482ab146e01ba0bbc8a3022621820b8c063142a040c0628171013105ce00180010146026c053889f10ba044c4474171816602e409441318006000425a888d118628b4081400581060b7c27a400389d2082c001800481f312d453840038006002c52982cb0262231a005c2c3026d000e001800b041616ba005c00b000b0014511404b807e020c27c856d0a2a061c502400b8416002c00184b51172231403281bf0332067c025400b80060014466400380060b24162800b0a22082c0984003800a12fc260800308d5012e02d803f030e280a001c003000f0b6402240038416001c16c813700060fcc13c827b04e2089c4604007800a0b6409b8a828007016c01f808309f215b428a84f50af6139c45981870096000c0b94005800a06e400382c30a31001e003800500b600fc04184f90ada140c07c8a81000215ac1d3820b063a00fc196817110e903e602d803f01061194267884e800f0014540846500b600fc041884f099e082c16b88c6800b00140038001090211d425a80f902ee119451481f911c211543c24177896a119454a817711cd03e60e4800505ae00041d3831d071e03b407c41c9800a11940244005800a0b2416284650a2100160028001098612fc0e483a7074a0c8410583bf09c202e403281b70131088e03382a083930b5c002c005001712d416382c514e100160e4846510a612d44f0805b007e020c002800b04160a4a005c27900b600fc04184f90ada1454111800b0d2609c2002c005041612d44f0829389ee15f4299800700b60a4c22b41c98586001c02d803f096a0b6404184f70afa14cc4f0884f03920a4c14b851c8527133c46d88c705260094155885e839300fc16c82c300b6020c427800110a6072413e827909f215b428a82230016082c193831d04e61a4e1f68178864f0b0c04b8091096a03b4267887d118e238c0ce83270d25214e45d84cf1179072625a89e109ee15f42998005109e0b0c048800700b6133c0e488db052e231a002c4f50af6139c002484f8416115a002c03f00091a4e00e80f48b5f2a044624521896a144e03382a4800f001c274c0a50136029c466820b09d1141e0dc809889d3217401288c4800f082c0034045896a01120b8c0c101d103e651c887a81db016c07c400d85b62382003ca3d09d2001c16482cd11ad001e006805b000200fc04184f90ada140c0768a8114520b5c003887481db00342708507001a016c01f808309f215b428180ed000200fc51482d710e6) (ReplayFast.packedGroup 6 0x123c17d428f891a0f92143c48d07bd082624683e082e7160c0b942038a52147a0f9c5530aa107362a985428397154c29c41c78aa614c20cec5690ac9066e2b4855e833315a429b41978ad214ba0cac5690ab1063e2c5856082f3149c29e41778b0e12f20b9c5810979039e2bf84bc8147161425e4083814600fc04140c18182010407341638936058a0b7c067053d0206030808080fb018403e415d80ce0a8a0adc4b5084d055e032819c828701940ca413d80ca065a09dc065033104de03289c6826b01940cd4131896a10aa03dc06100f501e6030807880ff018403f4113896a10a2088c4b5084903f603180fc8203018c0804103851a000a02dc06500b500060008a4681ff08bc4e940f980022132077c001109503b6000884881d7000442340e980022112072c0011085035e000883e8197000441e40bd800220ea05dc001107102ae000883681530004417409f800220d204ec0011059020e524804680db04b4508406b87aa008a027c4dd137d012e09680f2808b11340d7402b889a0ada005c3b3076a132a003c4410361000e003800300c60004005812b020600441d1884500be04ac50a8111020a044c0658001107e20cc527882f10620104015804500d613bc2be84f70262211a022c001033e068c52c883c8017000c000804f000e002c54084bf043e000c022805f0196000441f8a3b106620dc020804b106202f4036813310960b2c284406d8002032c419804100be2854082813b0a1614342b685670a0613ec0748083063a0b0c16583a71095012e000883d107e20b42608a57018a20bc0d889fb03462984394813308261064025884a809f0114422400b8006032c240847503f212fc003821f00160116036804f098601345228087008901b60628a2113f5002e000883b107e29343714007800e06e40018063001604ac14b400b800e2a0400180cb090211d425f84c1001608740fa80ff14ca29bc0d9806d0139002e0038003001629945378013003a27ec043804d013b001c5408001108a20f423284171099002e04e80b70016000a04ec007000600044228465109a0004540883d082e0b3406588330082017c024808309ee15f428d81fb01fe067c0c7815b1071016e25a8a78800f000c00380cb090211d40fc80630256040c0088a150222044c532848100b6079a04dc0011081016e05c8213009a1d9c00084c30982211414882bd0ec5013e0198063098629a2022c1291429001e00180cb090211d40fc8007016e002e03184c3009a2824008803314cd001e5328063000212d44228465109a105c41e81b7033a00744fd81330155000e0018a810016001c26f40258902013401981e88017002c51180070005002e001800b0372026c0e4400b950203aa001c02500162234001809d009e137c00080451069013e444888f110a010c02f805b0262223c05682c5025e000441a84f50af614ec027405b825e0b6c1d28889111e02b41628001106a02d4021805f0292220c0c18001106a280c02d819f146a214204ec00b111a017c01288851112010c448816f000220d4441818300b6003442840038016223401288891102288c442800300be02a402184b50396067c04e888700ca272204ec18d03e501b60098a44809f02d40a6815314660ea4027827905c1011605a8065096a0114026405b834e027c5014045802600c453d819a801712fc0128a4b00b6130401284b5008a01940df8199033a06d400580b102ae120423a8095025a117c0fc83ed013a035c097812d000220ec4258a4d1066010c0ba80c101dd016e2608025096a011403281bf033206d400580b105b20262005c045037e12d40328199033e009402d806d116e232c456889d0086060c054800b140501b601284b5008a01940df819d02ae004c0368087012a117c04e80ed000220ec51d8a4d0086149204ec013000203b441f406d898212d403281bf033206740da8013033e016c000800b00da0b6c04c80af013a20fa036c4bf043e016c0368a45013b000441d8a3b149a010c501406d898612fc44d88cf06c20eec04e88cc808b039425a8045012a024c22f806d025e02ec10580870002035c41e40bb804a02ea036c04500da082c07c40d7806203b2036c48108ea011406b813500d903b62028050808b0114072c20b1185035e25f8025043e03ac00684c3024a082c42c8899118e04241b086a0808b0094075804501ca035c0764131858a28fa076c20b117e2164462809f058a0a3a072c0bb01af00c41d140bb8986130415e820b098206c445f8859118e23141b082ab10aa1cf2022c02501d6130c25f821f008a02bc01880bb05b60e941d383bf069a013a05dc20b097e130c1dd8899118e23141b0809d87561ed2022c4bf004a087c261848108ea130415e804505b60e941d383bf064601b60fc80ec808b082c25f84c30776216444c88c7118a0aac1d5879a804b12d4022808d012601b4446888500be010c05d84df112600940cc82cd110621440cf802d01ae017404e84cf038d035e155888e81770714072406d808a024c0468001096a01b4422820b01ae230a036c465008a024c04684c3090211d425a813103f202ec0978137004a0674092809b00b6000425a883b109a20dc41c882f00860b340168109013a1a6c03682910d2d04de02280bb090211d409881f901d604bc0438a0901d9))) (q (q (ReplayFast.packedGroup 6 0x54c0eb857d870a1364133457b807201e22b6c435050d15ae1c383188ad30ffc132456786de0ba41494565821e041c492456188f2121c0fc455f871209822aec4830631139626c83ba8207139414b40e9820603a2150c36f0541142625485090add15661e1842f0411154e4c481851335150e24984d08a7b113403b82c089e70e24279453b8a7623d4474810911e514ee29d88ed021a23da29dc10f020e23aa101c4370405060e0c18185121514d6225817589ea07920acc483090e05a2028c15902e900c601880508a5714ac29a453785b209c2299c0950116054a28fc08b0112117a057c16102f901460578050884f0bb420cc4a309110e8e21a83a2806700cc029441587860a1a1e2c38507750e8e11d8286869f0494091803700f9072e0e5855a865b077406d81e8859b0db41c98362855700e4040422b87061374115420382da0a3a0e6c4670435071624381e683630d3c29b406f892e01ba0d4c1cd052506361c582bc801f003c048859082ef0184032844b036505ae1a883128123018403281d3036101c603080630712037c093406f866e106202bc381068e1332020c94702122452007c1ff0b3e14cc030806500c601c40bb818d012201042d0800f078a150c1c385ab0b5203ec0348920801f168400782130746157c15540418082023c00c817d033e0214007806512ee015c4bd8187035223fa02bc06300ca257c047851f0ab10106047801902fa067c033806100ae01940b581c504060cb44a88903132224cc0208189131e119428f899512e6264c166806e865b023c0308065030a154c478851f11fa04242d14203810a0cb20e2c085001e01940318963030a23e40d4c40900a102460c6817703fe167c03884270b72163c21b806500ce132408984c7041a018c0b6895f12fa260404884150412157410181a9038a11aa213c18d03fe167c03885a7084e05b42dc4427801e0194031895f0b46119429d83a3084d06360bb84c900ce01940c6853d0b761194089453d841614f20bbc1ff0b3e003c0bb82130746158429e82ab811e00640be806500c6258c4b282ab11f1158600783a3042601c4047801902fa019410584270ac2154c4818189131d15862d0855f81f616aa2a9c1850306241a213c08f003205f4032897712f623fc155c1870b4d05de0ff859f00e2109c0bb82ab09b6132c22185b90aa6156629d85a28aa705b42c742ab8556063404842ab89b613ea0bbc2ab031a05dc29ec5530a7905de0308063042a132c222843b088616f42d285ad02ee1712155c06700c20194031892112ce257c0d38965042a132c2228969055616c22a9c06100c606940d089228a93019c03082bc878b01941e28549021204344a54549878a01840328919020e24aa29dc06100ca24bc0848970884f019c001417780d205b448e40918a761692038c06100c601c41c28149024901c6047820d01220234033806100c6109c2cb838b00e2049c10b80d501be000c265842d0b6616d41ba8176884f083424584390a92109c1c485990b6a0d042a8c0a30ae60a5a213c549087208340308063024e035406f85990b3605de245834102ee028c0e684268a930184031836b06f60ddc09380df0b7d0a8617482a08a87005c00780e28a7b01840328063123a257c0d189608363111c0d843c580c20194031892112b6043c4a140e7878a10cc0c680e7083914ee07d85c28a730e4c1b24537893612ca299c017011a03ca298c48b083114be086892c8a5306f40af817e8a4f00e403e45258e1a1bf411d86f882cb05940b3848882e3089c0b8451f8172084c0eb451d817204bc04c451b935a09ec4d74519836e04f421d81108a2f270c14f429587860a5228ac43f02b5144606889fa8a1b0f44285c4a1091113e61f584490896020213ac2d704e9115616884f8835b06b4059807c87370e6c22a84d08a131624268450787820822282c4d70995140e1c084ca8a030e0418944ff83a6088227ec475099513ee21d84ca89f308bc1384267888e132a12fc25f002a099a269c4d3099513de01c82b50452098227ac48507d513be1c9836d075d13b62b8857489d714fc2ab828708e20a4a274c4430995139e25181f489c70bb418b44e189ba0eda26fc4d9077d13361768314897b095c1f544af89b2132a255c3c9022111ce26e81490439115e1c98366885715c4254442989b6132a213c573054211bc254418f879a0f2c01140e7831e039a212c0df03d1106653584a8882f1374265441380c202c404c4071871601c404c806102490fd601c807a87cb088c289822902a90f8e1c28128877b113415f43b9877a131c1dc40fd81a203f2145c0b7006a0a2a035c3d700d50f861c484ca87bf08cc1188488876b0e0c15b42198432132a1d5c21509950d860ec81e486bf136c10e435d88d2132a17ec43b05f90cb6007804c864f0db405143238126053218ec38709950c0e07180c703c90c061a482ed06950bfe060826485fb0f2409842fb887604c217cc0b102990b86113826085bf0084131422d85b2089c1384083810603ca115c43f0995020e06681e6804f041c0138082818308b41158488808f011c50580c080bb016402e42cb8716278a023c03f008d0a5624683e280bf017c14a4175808605d2162c48f05fd0a9624783028547123c18042a1891e0bf214fc48b09550a5e24584ae8527) (ReplayFast.packedGroup 6 0xa601887bb007200a4059807d056a03a422184691399157e25185b883e304c422e814283db036401140298072018401487d509ed00a642c855f07ce1eec01c806108861f540f8838b0492221c23584d9005221b408ac1db03ba008a014c039006201840ec83610f2a0d6c40980d9022a008c0b481ed0051149e397850883e3149c043851f08d613640f887fc8fab092c3ea47fd93ce27ec100835b1026220a0f8c5270006147c01883610f2a045406f84f110261de40f8802883bf077c3fe488788c6011e00184ca80531cbc4c689ab122625bc4aa8029014a06240234885812a09c2441c96b04162682397c72f0e6121662af87bb0276025c0b8455f87ce1eec22184b5095604c4231845d139a157a409c5f50b75157e0a180210072157a3fec1e1004507060e0817e8c5b189c1a0862c8f771eec3fcc24b007201843eac0df0edd1eee01c807705c11e361ca88128b7b16f43c6476f865a07a40ed80228edb14243b784510ed9066621881988f43037c0f5455f8abe132a30cc6190c451e5e25182f503c21222257c385095d1dc615787710f811e560f581e903b208023c8c07703190b163d882c4867f1e443cb87af067e1f023c8c79106860d043ca47718ee21e823b2c765052e15c429f85670ecd1e363fc83990ff9194e42c865b0732194a2d0c5a10fa91de601d877904c11df608e84ca8ef3076406047718f760e4c3e045418f0e1de43be87710a821e32063c0c7019212221dec38b077922064fd81208f431e843dd87af0a821e5a43fc2dd04720cfc4d8458d8b1a150a43ec385082d186630b83370c3121ee32283370ca121e624985168c9b193419b8656866b0cd432742998532273a43bc2bd05330f9414c89d08beb17e41a185f48c6319341a186308c870d0c32143358c660cd432c442183160a342104875844e09ca20dc3c308351ec617482e70f6121ce4f2898690e326ac49e81a7131921be1b8863490db08040f2486b83fe0872434c08b074d219e11d820290cb0dbc40d486387120c52430c33b0ca9217e1a086488fe30dc43f8483b893e12242c3c3d10b0d1e16222824d056d155641d80228a1f091c18c417982f2143a2a2c3c3085e1e121b3c33b0ca10a5614a82910aaa15141b3485d8692133242bc38b10ad216e1ba882c90b30e4c1ca865090af1114269472f88a21cba20ec3c3083921561ba836d0ffd1c3637c870c874b0cbc16b83a48fab1f543134803900618b2429c2d30445211e179848890330a3411b82b690070cd432947d58672190a3b1c0dd03d1150611c82dd067e27cc2b34123824600e409340f781ee211a157c7630fa906661748291067e08e416e8293055e06642a047778eee10e421887248eef1ddc219871a8fbf08e42b347538fbe10e421887528fbf1f94219873a8247048c09380b100f90da617483688fb7004c01082608f271e4c11c87988fab1f541bb836d0fb91f563ef83710ff9142e1e3850a8a730ba429c475b8eb610c4219873e8eb71fc421c875a8b4f0d041a1862c80e70e2c22480730b4d040e08182c48fa70dd41b788208f231e9c1a287908fa30dd41b787b48b7719a4319833f0c9d0cce3e883330b761f4a2d8c3750b611f463e887d50fb51fee1b688028fa31fe4404833d0fa11f5619b83430fa91f6e3ed833510311f4e3fd83390fa5214619d83450c51213e316833d0ca521360a981249097275404683a490930e642a148478272048a422c22902b9210e01b807890830ddc1b687ea907f0de41b686cc8d630e4c358483d86ee0db43f4483b89420f4c2444839806e02cc03c483787320e4c40c483585ba0eb23cdc8350f360dc43da483586da0ddc3cc48338fda0dc440d46a38d420db4351481587322052418c48b0aa120be24f84888ebf10bc3af482d8e960db43a645a9888e16a235ec82d06da0dcc35e482d8ffa0de435d4517885e145c20a4817886e05ca0d4c1a90ab513461be84d08feb0dbc1bd87e88fcf1bdc11147d7879a0faa268c36f06ea1b1a24cc451093213423e6c23f09d51e160b689c48ec70dbc1bd83750fcd1d7e219872c8e8b0e0c1db432381720c8c0eb429f892a0a7a3a0c44f08d51be621786f88def025c04586f68e1b1c3421b84350e891c363af84390fe91be621984310e811bde0eb82d48dc70fac204826085ab0b5423546b1872a203a349c01d003e055c04b85128b57024c04a85aa8ba3093c29e45c585e6008a2e1c46d095116fe16a81bf0b57055c01085128b1b16ac2c645bd87260e543fb45bb86760d143e645b385d20b3424985b28b730bd424445b58732205a28dc51b121916ce4f7829e8b630d0415245af8126054a2d6c25b07d516ae2b985748b53074c2c245a784b60b022d2c17309d9168e0af81bd02ad0cce19f834106661f5a2d0c33f066618a222bc36d08ad05ae1c0816a8b0304cc2c0453d871614f227fc4db09fd0a56217829489ab040400f84b5142a02542898002895710f425541b189aa06c209bc1bd026d167e0df80988b370d441db459982920f12283c16d086e141a2bfc2130afd15961b7837d06f61ac2297c5650a5e25722cbc3810629164632283730ba1163e25184a104e508f611f823d0ded028619489f880bb0284164805c8b171224060858787a6008a284c4930a11161626d846a8b070fcc29b458185a60e922bfc0b9029a)) (q (ReplayFast.packedGroup 6 0x38a0dbc06100ce0afa0c6c0f101820cba073c0f103ed03160ef855e810b0ff4244404782920f8a014c029008e110c1ff84550319011e014804702ee06dc04281cf04ba1f52042c029008e06dc22181b5018a0e2423283e701ce040c25580850f290b8641b878d104109861118002839f06dc22181b300ca06d41f3846901ce29ec26541bb879a039a0dbc443036606d41f581cf079a0f240ab41a78946211a0ccc51f08d5040e0d981b5039e055a023c3ff008d018e0ec850c808f018c19881030886011c06f831508fe12bc0cc404780c60cc408180290886011c0d384d9095e12d443b83b6808f040c0628443034e136425784b5008d069e03180c5067d068e22e81b708d5018e221806309b2031401481a302aa273c12486f70a4227320d1c1a30886018c26c8103018a011e3f3844309b2011a0d1c063088612d4257406380c60ffc0ccc10301be04ac0148129018a14cc138412b84960bbc18c412788b2056a046c49f0b71018e08180290886023416080c500c61dc2046c08d00c6031439981270492040c062802908860af4289809702360d6c09d81a0824f00a4062810300c6023439989e707ce039c09a812706b60682093c1d713f61442046c06308860f241ff83eb020600a4300812708aa0232093c12704c208a42a041278332110c25a84cb007615040f5812708c6160425882e081cf110c27b408d88860af2042c44307d600ec0d34073825627ea031c073020600a422182bd018a110c031848503b20fac11b876480c7110c06283ff020601cc26781bb00521d8c1ad81e903ca080400181a307d60f2c0738063010a023442641a381aa08dc3bc84a3052e15c429f82af03460e8415285bd06b901ce29384430aa212140ed81dd07d601cc17345518a4e133c06281030052110c0f480d9058208a428980950a6627ec0924527899e110c3c344cf87fe133a173c06705cd133e0818443096a132c231845509550b861ae84cf10e1069e22187690dc5068e14b85710a7e149c1708728834306844cf8937034a260a0d0c1a30342069c49a41a39262068c4bf435d931624ec0d389a885c3159c1c9874c8377040c062802908860b8408d81bb00060d72288c12502a702e40a941bb888611a4265852104460924160411b812e046a0dbc1b70376056a170c103033312d4221835c824306dc0a1410387fe031426383850242066422181030a6611ac28f85af08bd06661c28103018a02e40eb815282430e2c1c484c7018a193c1e484430a820b541f54035806a014a081c12107120314014844307fe1cbc0818389070a0cfa081c38507160e241b58199098e0e141c5838906d60a5c2b8853f020607640f480d508d6113c284855107261e943c985b082070e14081876c83af024c509412187120e2c221812102ea07ac01d82e0824300a4062851103ae021404381208a2300a40478093024304840f180dd0712110c1c580e707960b841f540e78886039c3714121824214440f4464f8792110c1f584650956056c11481b702de046e04581d6818b00a422184db02360e140a480c4823700a4327811a8e6f074c50b464f89b6110c1c484cb018a051c02a800100050316265847d018a0faa20cc9e10005066633486710cc2193c31981990c810cce22183c908ca056a08dc4db0052110c08f811b099612d423e83eb018a051c1ad805501da02a405d8813034e069406b80cb03a204ea062c1250252018c17280c50076000c173c2290045046e22184db06d60e2c39b814102360d6c0f481eb090e11ec24281dd03b2084c1f5804b046e0e9419982e7083219a2173c2970ae214fc235844f0a1216f4149856705ce1dfa2a8c75b0aa10b5611482d502dd1cde1c5844300521cdc0ba81eb07ce037411386e28e6f110c08f872f09b607ec3b3835b08860e2c3c3836b023e0ffc39b85bb1026122c2ba86310ae210cc10681728e6f1ddc3ad855110521fcc4138821052211444da455189160a5c2a885710a7e08343a6873f0e6e1f7c3aa477788320a5c2b8854709161ddc2a8820d040a1c7438f871b06d21c923c3c15d07961da611483ea8e5f0e2c22183c90a820fac11489e70dc605bc06e872e8a831504255476788ca087a397c0951101150622183c903e213de00980210dc510663c383930a81047e0e981b4805300a426d811f08860e2406f8a630995047e014841908860e2c08f81e9090a0fac01c82e088a7136c22944198886136c265847d07d613dc00142e5804200744fd8095058b148400141ef846a05ba000c28d000107b6043886881830b5c1384029818200a4030844307d61214073c3cd0ec6039a0b4c1d90831040e3b383930ed1039e0f681e8818300a422183cb07d500a61ff802880fb12840ef8488805300a40cf80390062110c06080b308d201f415a80e91399030622187f909ee03041c284d9110e11aa060c7f9005213dc42782fd01821f043d787c70f92123c1ba820d08a2039a060c33f09ee0bf41f38039046e00c403085750ae214fc3ca835b01aa036439780ed0402078c060802302d207bc0b082e50206185a060c48b033e08dc12480c109461e6c162820d0ea61542428c2270229213e27b83e70052067c01c8443109e0084130838b110e12ac09d809704e1213e221813503e212aa3fec851109d1eee06784888e5f26944c281a11341) (ReplayFast.packedGroup 6 0x206e42f866288bb10d422e46a9841e1aa240ac815103522161bd8804910704ec08946ff86ea0dec37f46bb86e21aea440c48909860c522a1c5bd0a8521de00981e9006e170a2f3c33d0bcd1af60708876891f1af405186ba84c7123c13145b18b620c523d5c49306da0e4c4f4426384c61eaa273c4b509cd21de06d802290e30cdc324486b86fa0dbc364486986ee0dd43f042f385e620ea1dbc381076d216e1a387aa876f0d1c1db4859896a099a426c4d91099213e21a85a4909b0e0c1df4803841a0afa3e7c4dd14b51a9e0a488028c97192c353837d06e61f3a423c1d508d520a6176883a835b022c04a814c825304a401c81ac8adb0e24414446f910a2842066c0cd03f111b637d81e885bf113428241a986f608fc16f846d08de06a42b6442b8c4e10aa325c36f0c9521062268077036520fe035848882ab11140aa4837818603d2066c0cd01e920d6224804e905f136c399482b81aa1eb2408c81103d116be06f8425090e16ba414c0df084a121c18a4827888a10a22cbc59703d1208e07181e88b2f121c2cb4811890e0c62086c0df02191fee03b844d03690b7e21a82de838b037c0e285ae8b370e042cd46c787020eda26fc373097906260c4890486370e0426f4131822204c40df8532821b0e2418d4041821a0102087c6c707321b0a086c10d021e041c48e41ef85a207ba3ecc4d908d507b60f683b88fab0d441c0831a818b069c06246b785d61e92357c44d02a901be35686b70d5e159403742db85b60e9a3e6c3bf025e0eda23bc48b14d9075e0608476825b04b41af81d683030fe40c046338ffa18ca2bdc2bd0af60ada355c6ab06e61f623d6c3410541139e0ef802307ae109a069c0f101a5023e04784e68f570bb4280476987e205c23a2c7ab08a21eb2080c47b0902121c3b440d181a20402399c38713e1189e21a87cc8a1f0e1c28743b5888a0ed2293c1d30a4d047e223811e8b7304643ea448f85da16e2037c48f00dd07c621d81f08b87111c081436786ce19820d1c43b03450cd631383348b3f0ea442d453986de14e216cc11102620b642cf43f581620fd22a6c4d90e89152e26b881085bf0ddc11f834105bd0e8e1a287fb0a9615342ab85730b860e8a1b1c363051a1cca410c44707c1207e227858c900713741c283be8f9b0dec3e645a5891616923c9c4d907060eea398c4db0f25190e21784370e6118a620480288c4f189c19e86428c4f189c19b86288b4316844018646902f0f1c417481383fa0d82408c1ff03ca11ec25944cd85da1334189803b1017089c131462d887a18b2404c9ed04311fee1bb88348ff3136c27d41678172059a3f9c4d710d51aa610686848a4b0b4c354423d847a149438047f187be09ba37dc013003a038a292c525047a08e437d458781ba03642c347e780760bfa11ec23d0a491f7e058807e8b8b144c15c455581921712031c0630aa91f560588791806e01ea27ac4c90f2213d40f447d389b213ea3abc439086a1d5a3e4c44509b226fa27dc4b509f51f1e08a81e88f8308fc2b6425984b215aa160c4c705811aa611485128c970df4354452b8a56192a3ddc4c504351ebe408839510391ea631a863b068219023cdc1c102b51e4e0e9821a8f23092c12e83110edd157e126855e8f1b112c1f5478581c207a23bfc7d30ff620223bcc44d0f211dde15a88448ee3131c094476d93c20ae20b0c16102fd18b61e483ea87f7089c316408587f602123b4c16502ad033606687ba80fb0f3c03e423585a608d2316c2830b0516ee2dd85a78c5a169c1a286468ecf17fc3b2c4390c791d8e21a85f6864b1ef41a087a8863f0c9418f84888eb7143430044e783be139a3a6c4a3065d1cce1c582b68e5f04cc50a46f782fe07e2297c2ed105d095e22482568a07136428141098a5e042226fc35109bd095e1c38257036d001e0308065000d1b8e22689cc8083010449f410d924e255c08689468da7043449442fb80ce019417d455d870e095c2ae82ba8d7b10c41bf81728d471a8c1bc83730f69199642087f1103d0bf6032806705f9193e0d980b300f5156641f86d306e6207a158c21106f205ca147c23f067d072e21a82b103960a3a1b2c20506c914ae1a08664894312840fc44eb82da156211ac2350a250b7e275842a8483004c16f40c5818a008a112c3930a85017e112805f0a5609022dfc2c50452000a2dcc05707020d1c2d8c03b0625049e1e781268b5f0e2418c45ad821e041c48f4599837e055a2afc38706351546247837d02e515062a089168213246c4a28109129915064a0810912910a561b882948a6705940a143ad8022007c13141bd82be06f40be42cf9046202c1a0882a84ef0b44117827685930b3c16483ac895710f42554527888e06ba290c38109b2166a288c48708f60cba286c5fd068217e227bc3870581134622d815a899f07ec4fb44bd841e05ca258c48b041e0dfc2d242c783f60d820cec0ad058e280a0c5c19d0315086626d821e82cf053c0a68383043104ee09d814302ce0442255c3c902b511761bb8172883b0a34088418b883a062c0d7442389120c140f441278876049a1dec0770779106e217841a883b10bc20e4415870e1e121fec4dd0b310f9e26886bc87c711342d6435d884616fa19fc42f08290aee22484bc85730aec26482b8857f123440b40a386e2028a0e7c03b13ce)))) (q (q (q (ReplayFast.packedGroup 6 0x136c1c084fb102203840f188330102134c2688503017603940548135019606943a3823b0ec1134e24984db070213ec386808109a2140c26a809f017602a409a80cb034a1a1c103853089a3103c26088928673110c1f5848507960ce2020c041030a1502255c67f0e0512960c481ff00d60d6418584168733121c177c2ef06731af40f44189902a06220b7c4d102dd06260c4833909ba086a19cc06b031207941c0848108ce105a16ac4dd0c1e0efa110c4451039073632c83990cc1062603581e503d612040e68311031210a20e6c2c7039a152c30280b50a35073603581eb03ca120426d8359061a073428240b5816a18ca0adc5e70bdd02d63fe833880d701ac058c4db00aa075405a821e80d702c426d84fb087612d4163846d02b6088426981ff0956116420784a5079218b4063806b03e20acc16a44d389b6086a110c15b08da02c421d81d304261194269854b0441056e23682c709b602c40c3815b03fe0d5c19a85df030617822efc0b108da056c0ff81d308ca0886090839082b7136c21d84ff04420794232812102b512ae21d85848723049c255840e82b712140ad435f887611642c2406b87220fd442f406782b6044c033806a81fb07fc26b8220816302c4018811f08da2054019805503fe07a404381d5016a0d5c19a80fd026a2272058c35f10d611b416381350f76152c19a889f042606040c1833501da177c0d080b10fbe01e43e4801513b609ba44fc7bb0a960cd435682c70a3618123ddc35f06ae07fc269818988ce1eea0c3ca6f043d060e0c481831202061c4c14189932e06244bc40c78076031a1afc4db043e0d7c0ff846706ae0cd407683ab06d60b1c43585c884f7154c0c2827b130d227608481a10b8d223601d826490d711b429385990b51183e137888d13b517c64ed814f08bd1726308860f0b9221ac2f844d386ae0d541d981e50902134a435c21110d5226e482899904f6266a348c6911061226632b83990cbd225e00f801501c5225613d89b6829f0224049814e91270fdc3f8c3df13aa1fc2448c03b03d5003e0fd800e911f00cc01a8810911b0b5c270488b87020fa4125825d082e1dbc18780ec84b30c3c1238258867319a419c86588edf07ec007876e902b00cc0f546b5806600d40f48487062d19fe107867e8a6b14d4356c81503d512ee1da851313a206b43c9448f8976123c35a86ac90ab0e0c26c854d076a1f3451842f987061364426881d0f9a0be2050c3810a02136429087cd0141195619e86548d0f1a1c1bf83710d151a1e34383730e791a7642a879906e61a7240cc67906de19da34fc69f06e61e9220dc5570ac60cfc40c841a903b0a642a647738da20dcc40e47118cf60dcc38846958ee61a541b8869684ef09dc15b47818d320dcc3c048898aae14fc143847105452216032806103650e4622681e9110a12141c8488582ee07a43e3848507c51f2e1be87ca85770f0c15d851690d710cc418448f8862123a432c4310f3921561bf83710d4101be25b806e8f471e8c42a8864825704ac408825d0edd0a2e018828b03691f2e1b786a08f631f2c15c46b78f621ada12cc25903cd21a6253840906691c1e2a2870690c310cc21885f6901b0cc42b646c38d860dcc406461d8c2e0d0430e45cd8bae0d142e6483d8bae0cec2e946258c6e0cf43124713885e20f2381c70301461c4a2e8c5d10051211e1e3852e822b092c08a483d886218f2173c53d05ce1de23e1c4050f8520ce07f83b48abb0de44184101820207a2131c34704c50aee11b83bc856310cc15842578576095c0dc855c84b3121c12c41d7878e075a210c445108d06a61a081a8845712d4115405b898206d402d81b286c70db41b143bd908210841de481580760c0a403c20f041a1a22348c20d0d21201610786828d23083c34845cb841e172a3ffc33d0cad1fde13581148a1f121c0f1850e8ccb199419f883d10651fd619e86550a2e195a3f6c0710fcb16bc44484248d731ae41b987f68a1f143c12cc1db0d7a096408a47a390aa201235bc6b70f451a3e106820f0d1d1f7610685fe8d4b083c352470b90c2198a37fc3890fd91bf633183790bb11b4e43586488d771bfc38583770df9094e12985ae8d671acc1bf88068c0f182c1a0860680df1594037837f0d6b0dcc3ee46b18d621afc1bd86b48d630df41bf87e480df12ec2b286bb00dd138e1a484e28b5b1ac440a428185020cba2a0c5410b5a1b4c4ac4141843608740a089ec8f5f1fd43f083710ffd16d63d783930b691fb606f885c8f1721a444287ec8ef71e2c1a0877a9047007c00a8822911309541228114910f08342f9480983ca07ac06e81148f1f021c0458147101116fe2df84e88e4b1e3c391842f0e491e3e21984370f1d1d7e321875f0f8911b60ed846c8f97005403c4675910e0df433a473984ba092c01147358f961cd421887388f9710cc21c87ca905b0e7c1db477386fe0dcc3b9426384d6098a359c6c906e21aca403c3730fd119ce107820d0ce51d561c083588b3f167c416836f0ea905fe294817e818f031c07147ef85ea06321bac3750fde0dec40348878dfa0dfc33b467586f619d242fc44b036906e61e5885e82ff05fc0dc81ae910306b41dd479b8a521e6a0c6c4a3031921c625182ed1101217e1e686bc83af0f2c0eb47e390e21952396c20d0e590dd61ba83770fc5) (ReplayFast.packedGroup 6 0x49c3fb826d13da01043e487330b761722020c40f024e0dac03f870d007a097c416830b01a2032c025806900820232025c109009602942a9404b8ce6012a065c53b011a02d202ac00903fe074c2078031093e085400781e300aa1ccc23687e71046032c2aa803704da1714090812680ab00240ff81e308ce10a420780310426003c02a83f1063d01560f1805501960e3419483b88197127c4ef405583c60cb40708054816b23ec1058908814f0f2421e82d8811b17342ee406b811a0bcc011404b90621a0201fc4b5079e14ba004c009007e012c11584191069012e01f8009009600c4221806b03d212141f583fb0b0901ae2218347039e0fac1e585830b09012e01f800909ba07ec01883ff0886020403583ea807f00240ff803f0f9202d4511403f807e11b4004804b025607a424084dd001e07fc018840f06be032c0a581450766099c1f983f904da029a095c1e3009600fc2368009001e07fc018840f06be04ac0a581450b720ecc08f8823026a0574001841708c209b404c83f9038504ae004804b019707fc01884dd016a11ac26480b786420eea025c03f08da002426e800f03f600c402584c9088e10ec23084e10f9a0efc1ce814b0302029e09a81c30131012e025800880e317d410685a4809707fc20784dd009500fe00484dd00620edc1c0885b09f6149401f80030f9100fe004803103fe098c2074009801200fc26d844903fe095c1ad81fb00620ffc040807107d5020624283cb03ae11bc0f44071888a01ae1fd846a807f136c01f4059803e099201fc1ff0012111402c4009801e07fc0fd803f03d2121c240800906620d6c0538605043204e410b806b046e0fd4185811f099613ec3868071010202dc16e8641137615c42ab866510621a4419f868e816f19a431d84b10bad0206198827f0a5a065c04085570a9e19941d84071823e01c205ac3f3081d029e27a812a814b173c16e85d6810314b42ab80810c822094433875c8103065c2bb857480e319cc216860506621bbc038833f0ab606540e3857704fe020416e82970e09020638885a50e2d01c633e87190aba1c52035c31909920166207804b87e611aa004c03f03d2076c0ee81ff03f600c402c85bb0012086410b814f13b6012c05a8511030604bc209885f0286068436a40098b76097c26d80b5043e060c025823d121e26c44a98999014e002202cc1fb006200fc0f4847b03ba121c18a84c7043e012c288812f074900fe00781ff0062078c26d803f06b613c418680e101020cb4207882909f6106201fc4db043e16e40fd814f03fe01ac2dd846d039e02d40c1803f10be18b409e81a10dba1b7c36d887f0db100fe0c1823d121e24e443989b1134e00fc02c819d0dca1b9c37586f107461bb2035c4db043e276c007803105da0cb4070806b031e01c418885be80e30c4c26483ea80d70384196803103c6003c0ff8055081d01a62f783450bd1015641484c30999011e22183ea8073103c2748311010100c601c8069006601540188147016e1dc410f403980d601a4052803903fe011c2398354808f07fc3d0403980d20d5c1ac80df008e00a401c880b01be01c4123876f04b102960358069019602920adc3890716097a065c4db03fe12cc203847508f6215c0f380df04bd029603480a50ada01a4014806b09b60cd412f80ed13e10296035806907120e2c014825e80d701a403580a503fe100c0e2827507fa0d52052c0690b5e0d5a035c4db00d601a42d782c70a960cd401480ed0996119c22280518c0a103c1f683f90306226c11e8987121e269c02880a50a4501ae0348389070a0d54163806907120e142d086050ca60e844d98895122101a6035818903fe01a435a8755111d02d60c3814f02f901a6034818903f61812040c1a5067101a6035832d09b6062400781ff03f602040658331016a056c1c0859701c2078c184806903a6149c13380d7037a293405e406989b602d41c084fb02b60cc40e584e900d2103a0e5c003045221144e8854c80d308dc399858b055612443fa86010cde1774320816d06fe01a4477827d0395032e040823700d6062426d800f03fe032c1ac830f0616222c0f484fb0902143c2528267085a0b5432085ef0c0219bc0e686710bba19840b680fb05290b5624984a90ae215cc2ab82d507ee1a1c2d286910a2e1a3a1fbc2030d661a3c2d242d5891619cc2d284ab0a2e1aca065c08109b6062403580ed0e660b54065830783a6047c1fa821e85ab136c3998013004209043b7831109d1032e040806b065a0624007873900d60624007839901020cb406585b1044e008a065c18903fe01ac26d80ed0e6602041558381062207a4068822704de276c08486530bae173c2ec83a30bb902060c481ff00d6020401080cb066202d41c082d48197136c03581890102004c010876f01960c3427d81ff06b220cc183815d00050c1e040806b0312032c0ff81db034a103c1e983f70845032e04080cb034b110c3eb40cb8102004c03584db01da0624010876f03b607fc06583070852119c307821e8197103c1e980ed13ad02060c4800f03fe01ac1cc80810662140405a4081831207fc035800f0672103c1cc832d0102047c0658359070220cc40885b908a502060c481ff00d6003c19c840f07320cb4040835901970c5c07680e103c6224a040c18903fe01ac0078339065a)) (q (ReplayFast.packedGroup 6 0xe842b8853f054a16f44c5899d122206142f140d1806207a409383ff0896034443b860301e6008437d83cd034a1024019884501c203f43fe80e9084d03f60f48033061e03b4213827281e702242e140e181d2140a068c03103d218b420480d1039d037607487c8811301b43c8808902ad0346316803b089605dc12b80f301b90106198818d066900c601884a70c5100c61ff8409006100d63a285088063052c16386a902de00c431680350c6217d421985a50082192a01ac4a70062011c1e584830c5a05bc0a582c7006a034425d835b031a058c07180370ed903460188047079609ca01ac14b058e05bc35480310c5a129c14b85710a7e124c07081090e6a1d4c11c813b01aa0a8439e84330fd500c601a814b058e00c40b784a701fa092412d816301c603240c680d106b503f625380fc821304243a985670e7a10c43ac403582960b1c3548031094e00d411b816f06ae0cd4076811102c6035437d81350f920a5c2b785890ae214fc1d083e70b4a0a942de8543134610443104111894e0b1c07ec1cf0f29034626c838304b6110c06880fd057900c60b7814b03b2129c25a83c9087a048419a85a7034e13640b381a30fb604440184121894e00d40a0816f02960b1c3ca843d079212d409e86fb09461e6c090835703050506204816f02960b1c0a0862d0d52051c31885f5086604542d2414782de052c16381410c5a1aa40a381151061051e1638146828305bc0a582c702e2110c0a0817d06620be42d3417d822a1aa424981470a61050616386a90cea05020b8c3c9087a02020b3c43d096a0cc42d384d9109a0e0c2a687cd02ce0e3c40f87d882df052c16386a904ae05bc34e85a482df052c163825702dd05060a085a482df185421c85f282c7052c094c2c7094e1e5202ac14b0252058c24980550d2a11da0b1c4930d1e1acc23b872308721dd20adc4930aea11dc2b8815b057e10d436d412182420cca0adc6e108721c020a7c4b5107d052e0938602828f1b5c21986f480c301842e1414190c217b209ec3c9018e18b2042c085038104ee26787948273115429b81128257151c2b1817302560da2098c3410bc904b6283875a8257081c20f40cb9062032c23b4129841a2012093c4090011048e1008534822f1cf4215874a822b20641b9837d0e1104460dd814282131d4c21c84330ace1faa07ec51313a22202018c16f006103ce0c9806c8187008c2aa80c3065d0386245853109521ac42b285710ae6123a06ec24b0d79034603c80b301610316062837d06e61d2a065c4950ef50316344836f0d1503062fd82a10bf102de2fe83790b8d02d616483970a1102c628f87d8815f1d5c3f4407f870201fa052c435086e1c9a04cc445011b093427b408380ee090c357408188aa08b4088407f8f9a05341df407386de0df4360407184ba0452035c06b086a10dc39d406d8c9e06ba035c74f08721f82034c7cb0d3d015621b84350e3500f621b8764806310ec0f88110801f0bec062400981620b1c2c9800f001200c440484db04d20502007c009001e00e624081e4801f0b1c01c84dd0012086c01c84dd0062164c02a814513da0e74004800f0362079428883b304da00f202ac0090072137410e4051868e0e041df40398012026c02a803900121cc4018882709ae058c03486ad00a20b2c07e405188060754028827113c21ec2034c0310936079424284870806111422a813080ab0b1c00484db043601542c98039088a00240f2848500d20fac207405583a6164c0e884db00aa0024018849f04da27b4096806b03ce121c10e835b0a3a0cba035c00903a600e441c803104d609b424f81d30b2607440f2848700d214cc09385c480ab20bc01c405193b61fca01cc2c7007201541c6805080ab136c004805513b6087202ac00900aa07aa034c89110a1015601c800903a607440ea8593013204b401884db043a147402a851103c90156186805188ce10a201ec4e9081d00e626d80090435003e03680828013012c004800f004f0e2c413400f801207fc014805104260024007815b04be0eac06f8128801f0144004800f0062009c01c83fc804f01440fd81ff0062002402a835b0b7607440e98213001e01a40f48605090e11ec05785331136103c23383ab0fee00f408b80b504f608f44ba896d004e253a034c1e3006200240ff8051001e074c0e880dd01b2103c23384650b0e20ec03581ef07f204ec0ac4051801201440ff802880a30024028815b04be0eb406f84db04ce048c039821e80a3002402881ff006201541ad84dd02920e1405b405585da13ca028c1ff006200244fa86a70b7607ec02840098012012e51e800280830d0c2c8807080730e7c1ce89ec801307fc0fd8009008200e40f481db009601541f483ab06d60cc40e9846502420e442e44055890a011a025c00903f600e40f48041006207741ff804b044e05c4060809501e6144201cc0410012085400781ff03f600c40f1803908da0154224883507560d6c2dd83ff03a6119402580810566146408983e70b910156004803103fe003c10a804103c600e402a81cf03f6074c274836b0c5a0cc42e44055808200c40ff800f001208540f18039039e07ec025c3ff08ce02041f54039908e00e2020c009042a084c00781ff03f600c4207849f03a60744233842903aa0dac02a81e9090e076c0908605015e) (ReplayFast.packedGroup 6 0x49c20383ff081209d400584d900a20e7422184af07fe10243ca889704e102ce03f808110a6000a03fc4070c52002c3c983830102110c26c83ff099613f423f847d090200b40998525016500e621985a48017101c0748039042602e422184d90f2a18a40d6814d064604bc03f83b3001600b409d407f8102110c26c854d0d8e06ec044403981d202e422184d9024e1e540f28175112218a41818481007201fa074c40900121364221846b07fe1024040844300520402040c3c907fe110c1f58409010102ce22282bd0af602cc0cc40c783f6133c27f8119036902a62068008809300243094039890a11ec18780c680630124054819f06d60b1c07480390efe009401887a2807307fc01c850481d3111415740a980920b1c02483e7055e167c09f80a90efe00943d140a98b3e0abc02483e706d60b7c03b873680bb03f43fd402d896a05042d1848108fa11d423f82a70896067c099824f04920a2c05d80bd0086051c05480e9005a0d74075805d01f1051e0d587410b0603e20a0c47d07c612d40a0844b036613e43bb80028283101c2e8413f8ba204f62058008827713ec13084ca826b12d422084ae821b0bb4086874c82670fac260848882630fac1e5858282030404058814c825b0e143e94129898a0b02091c0df025203b2090c46313d5047e1a8855e80b3004402c40f3872603ca073c4a301cd04461c183510b3602443e68111074d034e0f080d2823b08dc1b14117891a1172049c09301e9039e0f080e6822310fc045829b0af5043607884e680db0594036410986f20db419d86c080931f44024407d896a01f2069c2f501a5041603a82510d5d036606c82e68203024c04a845e81fb11a437140ed804a180a024c7a506da1e9a012c05f020a136c0128385029213ec1fe802f00120ea413c82a7088a1f2414c800d01d602ac024813f02f20b8a012c00900be1fb4303805f005e00241c588270b261e3c012828501d903ee126810c81a30a2429e40c181f614e202fc05f0c0502461c1824d0b360d440b587d5077e08d450c82b880bf037404880c10aea15dc22681d300bd030604880c101ba034400485a9080a17c422940d189ba29944e04091818215d42b8848d07b6024406881010e4a12f2068c0dd0182024400484450aea15c42ab8493091a013c10780d109be12f42a886e901fa03160628107849a028207ec5450406200411b80a081a310bc53240918aea15c4048810110061a0a048c0c101ba11141c180d1089e02444f0857a81a315d42b880dd08361a6a060c0dd045603f42ba856f0b1203042d4844f041e1a641128696818303f406e84b5087e136c18e8009080a08ac25c85750ade16242b885470a7e129c0838211021217f4068848503d21d6c06a80c081a303441748806821315d406e822b01fa12d421f84db063a12e40048405020e08442fd41078ade16242b885470aae041c0848225089e16140e88111059a0a34441411188e20ba4104868902da19da084c68d0cf6141c36841078d1619e428386ca81a3089406882cc82031e041bc836d0d2d03f607e84b50aea15c406e882706d60afc08085a9089e15d42b785890c12089430541018aea15c429f85470af207cc06e84b5104e0e1c34187210e3a1c7c1a087ad0a72041c27740fd84560372079c3950d8102861a880a081bb00bc01980dd0c3d0226044810281bb037401785ca81c308fc15140dd81ba00bc30a40dd805e1a7442740cb81aa2222053c2fd014d02d600f87ee8123136c210405f8b52113c0c5402f805e017a01ac6670676195a017c02f088e136c0e9803508d6047c29381bf08a616e40804035805e032c25a84db104200d4293819301220e64004811f032202d40e984470aea15dc0cd84930b0a113c22c858d08a616e418b83490b6a0f041f740cb823e149c0c880b50ff2114c08e838c816b16a422d8453028a104a057c7410449017e163805e80e316cc3d582a90acd01ae26d8447023e12d43be845280bf00cc306402f858e00ba02ac4a70f5100be0048405005e00242c987e500a900be0388493005e17a4098805f0d7615d42b888030db610ac36e405f80661aec0ad820d0dc100be2ba85710aae01c401984a7005e206c096852a805f01c42ba8571005e017c2ab806b0ea20dd4401406b8a0e1c7202fc5750ae2189c2ab805f06ea200c3a1405f8a0e1c6a017c07100661e2c017806b0e9e0834065402f80e200cc3c58493005e032c1068722805f15d42bc81f30ae214fc004827900661be406e80af054200bc02f878880e3164c02a8385029213943e781d500e204cc4f682d30006119c43e405f896e02d43d585b3055a017a01ec767007a1d8a06ec4a90ae214fc0358567015e10dc08b40d1889e1072044c0370111032621c85a480e305241c2834e808318d419b8636806b136c1834033894e18a4007c4a7001e07640188177090a1e3403884090012048a007c03103d2049c1ff84a701a2095c204800f10ee180c44b80e30192010401881e9001e21dc0688257024e180c07180c908da170c1ff84090066225c25380350f1a11f43e4835b031a09ca01ac5750ae214fc064860301aa129c11b82b501ba13c41f3818d054a16f401a400f81a2102412b803103d2049c06a83ff0896129c25a83c90c5a1f241f1823709e221b423685a7006605fc007829707ce))) (q (q (ReplayFast.packedGroup 6 0x3441104005815a0012037c2e9072604742b3406d826e1582032c8650f8901862ff84330cd9016630b836f0e51015e30b87cb0d6e0a4a025c38510b1011e1b98172807729f4092402581e6043a00fc1af0b32004c03d81b4803b001c076401b83b2015c1774005804a001200cc0251405001e00d822703b2163c0038019003a00ec030401d803a089c025858f03b2002400f87f0803b089c2c781d9003a02fc04b81c903f10076113858f03b2007401dc09704da1bda00ec22700961e5c13883c7065a016200cc01b044e163c0ec8019003a03c406780ff0006122200ec0650656012c0b44019803600641f888748033006c00380f10ed2089c004801f13a9001e00d82270b1e07640098019003a00ec23e83d3031e09cc22a827105fe0904212808b000e0e1c222857a80770074113858f03b200ec0238065065610642444065817e025407a4047844e0194162804680cb004c113858f03b20b4400181f903ea05ec0fe8273005a109c0198264808f007400c8013044e163c0ec827104de05ec41481f704ca07f401fc033005900ee009822703b200ec138826f007e15a201dc0190116025416880a705b210fc120401f8076204c3ca401b80ca007c119801503b2006c11780030462018c1ef849d008e103a032c58f03b2019407f826f04e6000c04a83f907e20332032c36103fa0024030826d081e00cc311406184e20b140ec89d906560fe4250405782f6064c0ac402d8c460b1c30840258b2a049c01682c7004a16da016c5950152167200bc073002e00b425380df0f2900b621b8493033e1aa43518476802f08342498031086e11da008c4db1041001e03686ff00da005c1a4830103b2001c1768057062616c41228065084e00b400883d300c101964228002805b001c180802d03b2128c1768427088e019202bc06d002e0c0400384a305da13242618056802f0d24180802d03b2001c25182ed10ba005c271887110c61324261825500a62214414806480db07640f4844703b201b4213806f110a00b440986bd07a6103a037c1d900da109c016881307a2103a036c00708310046176801100c5015e02b8088805b07640f481d9005a109c2258885037100b6001802d0896001c3c3406587b2015e009806c802f09142714007888212d425182ed03b21e140b4803f07ae0f5400b8057000e01bc07880d30b0207e425a8529010a044a00bc4b505da05a41ea83d70882221435e4007896a0bb40b483d503b200fc3c284410946001c00b80f1021a0d2409c852903f1001e17681d90f0a1104251814f00ca001c232806680df212c0a7405381e20bd400880d309461cbc14040118506007c00880db11190046008805305ea03c40f0801f094601bc04780e70136205c0b0406f80220bd40f0801f002e0074251806f018602d416b82c50a1501be0fe800b09e10126012881a80831f0423880e0806b00340da400f806a003c019870a801f002c03780350082003c05085a50caa01240838712814300d40208331014215b435240a1806a19540248041014205140a4868f0a420b6c2d440a18caa0c6c024406f806a00cc33640358082003c03780350ffe012405085a5086a041c31f40a180de197c00784b901420bac44c80b881431ecc039c2c701d901be020806f0ffa1fb4037842f001e1694107883c80df010443c8331046e028442a804904761892020c8690fc603b425382c70c31003e020880d001d010643d8371008201bc1b584a70fc60cd4224824f080209da037c64d00de0bdc43c406f80de21bc43d406f801e03ec198806f00ee0882037c06f0e92124c383406f81f60cc424b8517046e2152007c0fb0662003c07e8073066e125c0808517046e129c42a806e820320041b986be81fb003c07d833101fa125c08085db0a2e08dc42a80dc82030dcc19e80dd020e18aa007c1010212003c362410986e6003c407407380e61ae2080c0fb067a04041b9887b0212003c083862e82130dcc1bf86388203003c2ec40fb82021ff408483310062196c1b880fb0c750426253836d06cd040632981090d860cf4355858d0ab211442028772819710d41bd823f019607a2017c02f085e00cc2ba856f0b12187c004865d080a0e4c24c866a805f13b42b184930236040408882bb005e13b42b1811b0aae124c080811105760f0c14382370b5e18540d486168223046c27680ed09160b1c08885cb02e504461bc8110820313b408d80ed02020b1c2f9411b89da0404253811b0bfe18a42768101023617fc24583a9016e05cc09386a88237046c2768547091600cc31e837702e61974148820508ad046e276848b075200cc08d85d90dfa12f208dc0330c3e074c3fd411186da1752080c48b086608340b9836d033e04041d48433094e122c106817300620db431481230cb904062ea82b10bf503f632883730ba503e607c85ef01fa17ac07682c70bc503e620680f881fb102407cc0090bc503861bd80e0809b013425a851f080a014a074c42f057500b625f802c817315d42b8854706ca1692059c24d06020d440888129108628640f6408181de209a03fc7ed01b901462038628801702cc1ff840900a201fc00580810886136405c83c501d21bec44b800904e2022408d40e98812101c0048794817302e422187d8817310241ff8443045a04c2059c05100160e0427240518166) (ReplayFast.packedGroup 6 0x1421d80030aea15c400384b5091612bc018803c8007000c003c0dd000a12d43e480390002001c00984090c92000400380130812206c007861e800b00cc0038011001a0014005800100261c3435985a48023001400580010d1d0036002800b00021a3c005800d00021b4c2d2400d800a0032007c4cf01aa00fa002c0010cda111c00885750ade1624249800b000200241cd800f03a6001c13c87d9080a113c058858d1092007c01a838f054e1f241c1810509c20134075834d0b820012008c02f0002198a005c029058e002c008857d000200242ba85710916001c03d80670f5e005430b87c50f3a04ac22887c2802b000403240118002002439680110ebe001c00980430c2d00462ba85730002122c38680670146010c3f0400b8022002c044800f8002187a005c603001e01243018001052e15bc2c4800b0f11004600387ed001a15d42b88001091600c43ee8172801b0184000c001001a01fc003400f80320042001c7ed000d00060768001001a00940ec81e90006035400485750ae214fc2ab800d001e010430b400f8aea15c429f8055054218d2001c0dd088e12bc26c80030096214c0ae83c50042046402d400d81da0004003800d002a008400981d903d2036444b400d81da00042ba85710aae00342b1842f07860cfc11b83bd000e004c00b82c713c20ed401885cb0b490036003803b0706000400980ed002e007400d846d006e01d4011844d001a0adc4e885130d260e0c1638045035a11a41dd400d800e15d42b8853f046e003400782c700ad00ee00b8007002603b42ba85710a7e0764004802503d21efc4158616806f001c0098001089a03b400b801d003611b40814025810a000200dc809007607ec03b88410ff6017400d80030b56054a00ec001089a221200bc007001212d43e4801301da15d42b8853f094e0b1c30b861d012a0a82006c05301c61f1a000c0730002018c1d480170d0a000403183a9000e15d42b8854700d2004c30b80c1001100060008037003a13b4443848b0c8601640b94001806e00742768557110e005c0128017086e1f240048001067e080c021870e8003005c11b8155076a0034000403780be011c01b8008808f019c00b403787b6007438685750ae6221c2458025008d0076096801d01da13b444381d9084a005c01b81170bed00760968017087613b42a3853f003a004c39583db010601b6004806f0c2d01a644380170e5615d439381170ae100961c284d9000e13ec301857503b215c42ab80250c2e032c379872709d61e7a033c025000d018e031800700ce004c06e4067910e0f6c004806906e6019c3af85a480d315d42b8888700d20afc3424067896a002444383730b4a1f240524063802e1caa01ec03d02e5017e0098006809f10140034047864e028c39f404386de169201bc1d90c8e032c39f402586a215b200cc4c103a606d400684c103a606bc54087fb033e035c05e8043149a12d4001822314360b0c00c401b8986130425a810305ca0492003c0070071004e20684090132003418080370742004c01280ed070e1dac00d8080804b00dc1c3830107420b843118099004a209a01bc037098a113421f8090806f09340b5848708fe004c027886c80570db44de80f7075d006e00d82e0804b0034077401b81da16b2009c013089a0934180838704ee004c226808d00ea00341c3824d036e00ac29e83010802029c408801b06a6009200dc31300362782012c3a101b60764004830500c6295c04d80e5013e027407781fb02a20b842d68025017602ac2ba83dd0216011c2b840138026278420a40138026093421f808d00da15ac01b805f01b6019a036c0130906145402fc387096a0482009c07d0fda0e1c126831905e210fc15b81b7011a0a7404783010026050c049806c802711e4009815f00f2021c02f407d849a0e1c21f82b7036e023414e8037012e01f40454097887e023401b824d070e0adc0db829d011e0c0423c89b902be1fb4500805f80be07e2047c48703be00dc2b5408b849a0e1c180827680bf20dc07a82f1063100fe2568008807300cc014c0ed0c19002e26d81d3088e02bc004c61b001210340458603005a124c01f80970016151407c400b807e025c016805f0072023c005802904a600c204bc097007e00b42ba85710ac6155c249805f0066001c32e80e90fda18e41478644812f022c394403f811600fc394802d00be0284314808f087612d404b40a181161ee204bc4af002d023e04587b6807f022c01f87b7011e00b4091805e812b03543ca408f807e017c016808b0f6e1ee430b84b50afa1ed40d4805d0f31022e01680730cba014402fc05f081a022a026c5a903a6013406b405f80be00b2045c0090c35017e0508007081202842ba8571000e037404b808b012a1edc2fd8017057e023c02f8114812b0b1c050405f896e037404b849300be15d40038571012a005c2a2808f015a08ac03440ad81161b342a88800814f001c226854906a20d2c126801b13c200aa050c0330141025e01980970143017c3c14097810a186a04ac0b7018a1a1a047c0b3023d022e107808b0d421b2404786cf058e017a047c8130d2d022e019820f0d4204f43674039841a00e2044c1d3088e031a042c1fb0e61020e40d80170a1900ee03b844d070a020c404877907ca025c04a803b0ff615fc03dc077096a)) (q (ReplayFast.packedGroup 3 0x60168033000a0ea400080031036002c00482970af207cc2b885470a7e001400684c7000e1eb41c982e901aa00aa005c0010c9100160068001000a136c3de4005800a002c09a8006801b0004003800b000a012c00687bd001a001c00580050882002425a86e300960f84000800f0ae214fc3ce8617064a01c2007c007001600140258441096a0f840278001094e0a7c1678296801b0014005806b000d002e00680330016001c00284b5000208343b587f9004e0dac0648774801b00cc00580010e45002e0038051000600040038005087612d4257881b00160e2c3fc85750ae2151c29f806d0f79002e00082c70e5a) (ReplayFast.packedGroup 0 0x202a400088130c05)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17548 : (runProg 6 (evenMask 217) (s17548,get4 s17548 0) p17548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h29 h31 h63 h64 h76 h82 h84 h90 h93 h94 h99 h104 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17548 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5764 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1445 u76 76) u84 84),(R u116 Z2695 116),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z298,Z6236,Z298,Z298⟩,(R u99 Z1846 99),(R u121 Z2960 121),(R Z4919 u84 84)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z6802 u82 82),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,Z2161,Z3422,(R Z5142 u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7511 u82 82),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u126 Z2386 126),Z3874,(R (R Z5481 u27 27) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5821 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1658 u94 94),(R Z2744 u61 61),(R (R (R Z4834 u12 12) u32 32) u76 76)⟩,⟨⟨(R u7 Z338 7),Z6340,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1921 u109 109),(R u121 Z3059 121),(R (R Z4983 u32 32) u109 109)⟩,⟨⟨(R Z699 u94 94),Z6920,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u99 Z2220 99),Z3545,(R Z5215 u27 27)⟩,⟨⟨Z1077,(R Z7648 u28 28),Z1077,Z1077⟩,(R (R Z2448 u109 109) u127 127),(R Z4052 u84 84),(R Z5606 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5992 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1735,(R u126 Z2807 126),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R u1 Z398 1),Z6464,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1976 u104 104),(R u126 Z3197 126),(R Z5021 u109 109)⟩,⟨⟨Z787,Z7055,Z787,Z787⟩,Z2254,Z3712,Z5262⟩,⟨(R u71 Z1174 71),(R u57 Z2509 57),Z4597,(R Z5636 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6100,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1760,(R u120 (R u116 Z2905 116) 120),(R (R (R Z4881 u12 12) u76 76) u109 109)⟩,⟨⟨(R u90 Z486 90),(R Z6688 u104 104),(R u90 Z486 90),(R u90 Z486 90)⟩,(R Z2055 u56 56),Z3319,(R Z5067 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z7309 u82 82),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2310,Z3801,Z5301⟩,⟨(R u121 Z1277 121),(R Z2582 u52 52),(R (R (R (R Z4753 u12 12) u27 27) u76 76) u84 84),Z5711⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5772,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u31 (R u29 Z1458 29) 31),(R u120 (R u116 Z2704 116) 120),(R (R (R (R Z4805 u12 12) u27 27) u76 76) u109 109)⟩,⟨⟨(R u71 Z321 71),Z6252,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u116 Z1858 116),(R (R u121 Z2964 121) u122 122),Z4927⟩,⟨⟨Z654,Z6825,Z654,Z654⟩,Z2171,Z3469,(R (R Z5149 u84 84) u109 109)⟩,⟨⟨Z982,(R (R Z7557 u82 82) u104 104),Z982,Z982⟩,(R u126 Z2393 126),Z3880,(R Z5488 u27 27)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5848,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z1692 65),Z2769,(R (R Z4840 u12 12) u76 76)⟩,⟨⟨(R u7 Z342 7),(R Z6360 u82 82),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1925,(R (R Z3092 u52 52) u64 64),(R Z4994 u109 109)⟩,⟨⟨(R Z704 u94 94),Z6933,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u99 Z2226 99),Z3620,(R (R Z5239 u32 32) u109 109)⟩,⟨⟨Z1098,Z7727,Z1098,Z1098⟩,Z2454,(R Z4148 u84 84),(R Z5611 u32 32)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6016,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1744,(R u126 Z2815 126),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u65 Z422 65),Z6492,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1987 7),(R u126 Z3207 126),(R Z5030 u109 109)⟩,⟨⟨Z800,Z7069,Z800,Z800⟩,Z2270,Z3756,Z5268⟩,⟨(R (R Z1205 u23 23) u56 56),(R u121 Z2538 121),(R (R (R Z4736 u12 12) u27 27) u76 76),(R Z5648 u32 32)⟩⟩,⟨⟨⟨Z267,(R Z6152 u104 104),Z267,Z267⟩,(R u99 Z1802 99),(R u120 (R u116 Z2922 116) 120),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z6713,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,(R u57 Z2089 57),Z3353,(R (R (R Z5094 u27 27) u84 84) u109 109)⟩,⟨⟨(R Z859 u82 82),(R Z7338 u104 104),(R Z859 u82 82),(R Z859 u82 82)⟩,(R Z2320 u61 61),Z3830,(R (R Z5436 u27 27) u32 32)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R u116 Z2598 116),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z5726 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5791 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u62 Z1520 62),Z2723,(R (R (R Z4811 u12 12) u27 27) u76 76)⟩,⟨⟨(R u71 Z326 71),Z6284,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1879,Z3018,Z4933⟩,⟨⟨Z679,Z6878,Z679,Z679⟩,Z2180,Z3488,(R (R Z5165 u84 84) u109 109)⟩,⟨⟨Z1053,Z7572,Z1053,Z1053⟩,Z2402,(R (R Z3984 u12 12) u76 76),(R Z5588 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5960,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u99 (R u65 Z1700 65) 99),(R u62 Z2780 62),(R (R Z4845 u12 12) u76 76)⟩,⟨⟨(R u71 Z362 71),(R Z6400 u82 82),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1950,(R u116 Z3117 116),(R Z5004 u109 109)⟩,⟨⟨(R u71 Z742 71),(R Z6955 u82 82),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2242,Z3658,(R Z5243 u32 32)⟩,⟨⟨(R Z1126 u94 94),(R Z7808 u104 104),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2480 u64 64),(R Z4328 u27 27),(R (R Z5617 u32 32) u109 109)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6040,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,Z1751,(R u63 Z2836 63),(R (R (R Z4868 u12 12) u76 76) u109 109)⟩,⟨⟨(R u65 Z430 65),(R Z6560 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u99 (R u71 Z2016 71) 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5037⟩,⟨⟨(R Z807 u76 76),Z7215,(R Z807 u76 76),(R Z807 u76 76)⟩,Z2279,Z3762,Z5272⟩,⟨(R u120 Z1217 120),(R u121 Z2547 121),(R (R Z4741 u12 12) u76 76),Z5665⟩⟩,⟨⟨⟨Z288,(R Z6180 u82 82),Z288,Z288⟩,(R u99 (R Z1814 u67 67) 99),(R u57 Z2945 57),(R (R Z4899 u12 12) u76 76)⟩,⟨⟨Z535,Z6719,Z535,Z535⟩,(R u121 Z2119 121),Z3376,(R (R Z5100 u27 27) u84 84)⟩,⟨⟨Z917,(R Z7399 u82 82),Z917,Z917⟩,(R u62 Z2356 62),Z3859,(R Z5452 u27 27)⟩,⟨Z1377,(R u116 (R u99 Z2642 99) 116),(R (R (R Z4769 u12 12) u27 27) u76 76),Z5734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5800,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1652,Z2738,(R (R (R Z4829 u12 12) u32 32) u76 76)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z6304,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,Z1898,(R u63 (R u57 Z3029 57) 63),(R Z4959 u27 27)⟩,⟨⟨Z689,Z6889,Z689,Z689⟩,(R Z2187 u122 122),Z3505,(R Z5181 u84 84)⟩,⟨⟨(R Z1073 u93 93),Z7608,(R Z1073 u93 93),(R Z1073 u93 93)⟩,(R u63 Z2413 63),(R (R Z4012 u12 12) u76 76),(R (R Z5600 u32 32) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5976 u82 82),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1723,(R u62 Z2792 62),(R (R (R Z4851 u12 12) u76 76) u109 109)⟩,⟨⟨(R u71 Z368 71),(R Z6432 u104 104),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1972 u104 104),(R u62 Z3192 62),Z5012⟩,⟨⟨Z758,Z7012,Z758,Z758⟩,Z2247,Z3677,Z5254⟩,⟨(R u71 Z1161 71),(R Z2502 u104 104),(R Z4348 u27 27),(R (R Z5628 u32 32) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6056,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1756,(R u120 Z2852 120),(R (R Z4874 u12 12) u76 76)⟩,⟨⟨(R u90 Z472 90),Z6660,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u99 (R u71 Z2022 71) 99),(R u126 (R u120 Z3304 120) 126),(R Z5061 u84 84)⟩,⟨⟨(R u1 Z814 1),Z7294,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2293 u76 76),Z3780,(R Z5288 u109 109)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2556,(R (R Z4745 u12 12) u76 76),(R Z5680 u109 109)⟩⟩,⟨⟨⟨Z294,Z6212,Z294,Z294⟩,Z1818,(R u121 Z2956 121),(R (R Z4913 u84 84) u109 109)⟩,⟨⟨Z606,Z6767,Z606,Z606⟩,Z2151,Z3385,(R Z5128 u84 84)⟩,⟨⟨(R (R Z943 u23 23) u27 27),(R Z7497 u82 82),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,(R u62 Z2364 62),Z3863,(R Z5462 u27 27)⟩,⟨(R Z1393 u95 95),(R u116 (R u99 Z2649 99) 116),(R (R Z4774 u12 12) u76 76),Z5754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5766 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u31 (R u29 Z1449 29) 31),(R u120 (R u116 Z2697 116) 120),(R (R (R (R Z4800 u12 12) u27 27) u32 32) u76 76)⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),(R Z6240 u82 82),(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,(R u116 (R u99 Z1847 99) 116),(R u121 Z2961 121),(R Z4922 u27 27)⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z6806,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,Z2162,Z3425,(R Z5144 u84 84)⟩,⟨⟨Z971,(R Z7518 u82 82),Z971,Z971⟩,(R u126 Z2388 126),Z3875,(R (R Z5482 u27 27) u109 109)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5838,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,Z1659,Z2761,(R (R (R Z4836 u12 12) u32 32) u76 76)⟩,⟨⟨(R u7 Z339 7),Z6348,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1922 u109 109),(R u121 Z3060 121),(R Z4984 u32 32)⟩,⟨⟨(R Z701 u94 94),Z6921,(R Z701 u94 94),(R Z701 u94 94)⟩,Z2222,Z3547,(R Z5216 u27 27)⟩,⟨⟨Z1079,Z7682,Z1079,Z1079⟩,(R (R Z2450 u109 109) u127 127),(R Z4064 u27 27),(R Z5608 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6000,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1739,(R u126 (R u120 Z2809 120) 126),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨(R u65 Z415 65),Z6472,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1977,(R u126 Z3198 126),Z5022⟩,⟨⟨Z788,Z7056,Z788,Z788⟩,Z2256,Z3713,Z5263⟩,⟨(R Z1177 u95 95),(R u57 Z2512 57),(R Z4636 u109 109),(R Z5638 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6112,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1761,(R u120 (R u116 Z2909 116) 120),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),Z6692,(R Z488 u76 76),(R Z488 u76 76)⟩,(R Z2056 u56 56),Z3326,(R (R (R Z5089 u27 27) u32 32) u84 84)⟩,⟨⟨(R u65 Z853 65),Z7320,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2316 u61 61),Z3803,(R (R Z5432 u27 27) u32 32)⟩,⟨(R u90 Z1317 90),Z2585,(R (R (R (R Z4755 u12 12) u32 32) u76 76) u84 84),Z5712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5774,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u31 (R u29 Z1461 29) 31),(R u116 Z2706 116),(R (R (R Z4806 u12 12) u27 27) u76 76)⟩,⟨⟨(R u71 Z322 71),(R Z6256 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u116 Z1860 116),(R u62 (R u57 Z2966 57) 62),(R Z4929 u109 109)⟩,⟨⟨Z655,Z6835,Z655,Z655⟩,Z2173,Z3471,(R Z5150 u84 84)⟩,⟨⟨Z1023,(R Z7561 u82 82),Z1023,Z1023⟩,(R u126 Z2394 126),Z3881,(R Z5489 u27 27)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5855,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z1694 65),Z2770,(R (R (R Z4841 u12 12) u76 76) u109 109)⟩,⟨⟨(R u7 Z343 7),(R (R Z6364 u28 28) u82 82),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1928,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4995⟩,⟨⟨(R u71 Z733 71),Z6934,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u99 Z2230 99),Z3635,(R Z5240 u32 32)⟩,⟨⟨Z1105,Z7729,Z1105,Z1105⟩,Z2463,(R (R Z4160 u84 84) u109 109),(R Z5612 u32 32)⟩⟩,⟨⟨⟨Z164,Z6020,Z164,Z164⟩,Z1746,(R u126 Z2816 126),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R u65 Z424 65),Z6512,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1992 7),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z5031 u109 109)⟩,⟨⟨Z804,Z7070,Z804,Z804⟩,Z2271,Z3759,(R Z5269 u109 109)⟩,⟨(R (R (R Z1206 u23 23) u32 32) u56 56),(R u121 Z2541 121),(R (R (R Z4738 u12 12) u32 32) u76 76),Z5659⟩⟩,⟨⟨⟨Z268,Z6168,Z268,Z268⟩,(R u99 Z1805 99),(R u120 (R Z2928 u104 104) 120),(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z6715,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,(R u57 Z2095 57),Z3357,(R (R Z5095 u27 27) u84 84)⟩,⟨⟨Z876,(R Z7358 u28 28),Z876,Z876⟩,Z2348,Z3833,(R (R Z5437 u27 27) u32 32)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z2611 u82 82) u122 122),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z5728 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5794 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1649,Z2729,(R (R (R Z4826 u12 12) u32 32) u76 76)⟩,⟨⟨(R u71 Z330 71),Z6292,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1893,(R u63 (R u57 Z3019 57) 63),(R (R Z4953 u27 27) u32 32)⟩,⟨⟨Z680,Z6880,Z680,Z680⟩,(R Z2183 u122 122),Z3498,(R (R Z5168 u84 84) u109 109)⟩,⟨⟨Z1056,(R Z7573 u104 104),Z1056,Z1056⟩,(R u63 Z2404 63),(R (R (R Z3992 u12 12) u27 27) u76 76),(R (R Z5590 u32 32) u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5964,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u99 (R u65 Z1701 65) 99),(R u62 Z2781 62),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R u71 Z363 71),Z6404,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1955,(R Z3120 u122 122),Z5006⟩,⟨⟨(R u71 Z746 71),Z6959,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2243,Z3663,(R Z5245 u32 32)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z7812,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,Z2493,(R Z4332 u27 27),(R Z5621 u32 32)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z6044,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,Z1752,Z2837,(R (R Z4869 u12 12) u76 76)⟩,⟨⟨Z436,Z6608,Z436,Z436⟩,(R u71 Z2018 71),(R u126 (R u120 Z3301 120) 126),Z5038⟩,⟨⟨(R Z809 u76 76),Z7268,(R Z809 u76 76),(R Z809 u76 76)⟩,Z2282,Z3763,Z5273⟩,⟨(R u120 Z1223 120),(R u121 Z2548 121),(R (R Z4742 u12 12) u76 76),Z5670⟩⟩,⟨⟨⟨Z291,Z6184,Z291,Z291⟩,(R u99 (R Z1815 u67 67) 99),(R (R u57 Z2948 57) u61 61),(R Z4904 u84 84)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z6732,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,(R u121 Z2123 121),Z3378,(R (R Z5116 u32 32) u84 84)⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z7411,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,(R u62 Z2358 62),Z3860,(R (R Z5456 u27 27) u109 109)⟩,⟨(R Z1389 u95 95),(R u116 (R u99 Z2645 99) 116),(R (R (R Z4771 u12 12) u32 32) u76 76),Z5736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5817 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1654 u94 94) u95 95),(R Z2740 u61 61),(R (R (R (R Z4830 u12 12) u32 32) u76 76) u109 109)⟩,⟨⟨(R u7 Z335 7),Z6308,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1900,(R u121 Z3047 121),(R Z4962 u27 27)⟩,⟨⟨Z691,Z6897,Z691,Z691⟩,(R Z2188 u122 122),Z3519,(R Z5211 u27 27)⟩,⟨⟨(R Z1074 u93 93),(R Z7623 u104 104),(R Z1074 u93 93),(R Z1074 u93 93)⟩,(R u63 Z2415 63),(R (R Z4024 u12 12) u76 76),(R Z5601 u32 32)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5980,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1724,(R u126 (R u120 Z2800 120) 126),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨Z387,Z6440,Z387,Z387⟩,(R Z1973 u104 104),(R u62 Z3193 62),(R Z5013 u109 109)⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),Z7031,(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,Z2248,Z3689,Z5258⟩,⟨(R u71 Z1165 71),(R Z2504 u104 104),(R Z4356 u27 27),(R (R Z5630 u32 32) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6060,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1757,(R u120 Z2854 120),(R (R (R Z4876 u12 12) u76 76) u109 109)⟩,⟨⟨(R u90 Z476 90),Z6664,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u71 Z2023 71),(R u126 (R u120 Z3305 120) 126),(R Z5062 u84 84)⟩,⟨⟨(R u1 Z817 1),Z7295,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2294 u76 76),Z3782,Z5294⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2560,(R (R Z4747 u12 12) u76 76),Z5691⟩⟩,⟨⟨⟨Z295,(R Z6216 u104 104),Z295,Z295⟩,Z1831,(R u121 Z2957 121),(R Z4914 u84 84)⟩,⟨⟨(R u29 Z609 29),Z6775,(R u29 Z609 29),(R u29 Z609 29)⟩,Z2157,Z3386,(R Z5132 u84 84)⟩,⟨⟨Z958,(R Z7501 u82 82),Z958,Z958⟩,(R u62 Z2365 62),Z3866,(R Z5468 u27 27)⟩,⟨(R u90 Z1421 90),Z2652,(R (R (R Z4776 u12 12) u76 76) u109 109),Z5759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5768,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u31 (R u29 Z1450 29) 31),(R u120 (R u116 Z2698 116) 120),(R (R (R Z4801 u12 12) u27 27) u76 76)⟩,⟨⟨(R u71 Z318 71),Z6244,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u116 (R u99 Z1852 99) 116),(R u121 Z2962 121),(R Z4924 u32 32)⟩,⟨⟨Z652,Z6814,Z652,Z652⟩,Z2166,Z3427,(R Z5146 u84 84)⟩,⟨⟨Z973,(R (R Z7527 u28 28) u82 82),Z973,Z973⟩,(R u126 Z2390 126),Z3876,(R (R Z5484 u27 27) u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5841,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z1666 1),Z2766,(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u7 Z340 7),(R Z6352 u82 82),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1923 u109 109),(R Z3069 u127 127),(R Z4985 u32 32)⟩,⟨⟨(R Z702 u94 94),Z6928,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u99 Z2223 99),Z3550,(R Z5218 u27 27)⟩,⟨⟨Z1082,(R Z7693 u28 28),Z1082,Z1082⟩,(R (R Z2451 u109 109) u127 127),Z4108,(R (R Z5609 u32 32) u109 109)⟩⟩,⟨⟨⟨Z141,Z6008,Z141,Z141⟩,Z1740,(R u126 (R u120 Z2812 120) 126),(R (R (R Z4860 u12 12) u76 76) u109 109)⟩,⟨⟨(R u65 Z418 65),(R Z6476 u104 104),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1981 7),(R u126 Z3201 126),Z5023⟩,⟨⟨Z794,Z7064,Z794,Z794⟩,Z2259,Z3733,Z5264⟩,⟨Z1182,(R u57 Z2518 57),Z4680,(R Z5639 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6120,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1762,(R u120 (R u116 Z2911 116) 120),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨Z493,Z6700,Z493,Z493⟩,Z2083,Z3337,(R (R Z5090 u27 27) u84 84)⟩,⟨⟨(R u65 Z854 65),Z7332,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2318 u61 61),Z3806,(R (R Z5433 u27 27) u32 32)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z2586 u52 52),(R (R (R Z4758 u12 12) u76 76) u84 84),Z5713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5789 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u62 (R u29 Z1509 29) 62),(R u120 (R u116 Z2709 116) 120),(R (R (R Z4807 u12 12) u27 27) u76 76)⟩,⟨⟨(R u71 Z324 71),Z6272,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1871,(R u62 (R u57 Z2970 57) 62),Z4930⟩,⟨⟨Z657,(R Z6844 u28 28),Z657,Z657⟩,Z2175,Z3472,(R Z5151 u84 84)⟩,⟨⟨(R u29 Z1032 29),(R Z7563 u82 82),(R u29 Z1032 29),(R u29 Z1032 29)⟩,(R Z2396 u109 109),Z3883,(R Z5492 u27 27)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5874,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z1695 65),Z2772,(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R u7 Z344 7),(R Z6380 u82 82),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1936,(R (R Z3094 u28 28) u64 64),Z5002⟩,⟨⟨(R u71 Z736 71),Z6942,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u99 Z2233 99),Z3653,(R Z5241 u32 32)⟩,⟨⟨Z1118,(R Z7744 u28 28),Z1118,Z1118⟩,(R Z2475 u64 64),(R Z4176 u84 84),(R Z5613 u32 32)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z6028,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,Z1749,(R u126 Z2818 126),(R (R Z4864 u12 12) u76 76)⟩,⟨⟨(R u65 Z427 65),(R Z6516 u104 104),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1993 7),(R u63 (R u31 Z3230 31) 63),(R Z5032 u109 109)⟩,⟨⟨(R Z805 u76 76),Z7078,(R Z805 u76 76),(R Z805 u76 76)⟩,Z2273,Z3760,Z5270⟩,⟨(R (R (R Z1207 u23 23) u32 32) u56 56),(R u121 Z2542 121),(R (R Z4739 u12 12) u76 76),Z5663⟩⟩,⟨⟨⟨Z269,Z6172,Z269,Z269⟩,(R u99 Z1808 99),(R u57 Z2939 57),(R (R Z4890 u12 12) u76 76)⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u27 27),Z6716,(R (R (R Z518 u12 12) u15 15) u27 27),(R (R (R Z518 u12 12) u15 15) u27 27)⟩,(R u121 Z2112 121),Z3372,(R (R Z5096 u27 27) u84 84)⟩,⟨⟨Z877,Z7373,Z877,Z877⟩,(R u62 Z2351 62),Z3854,(R (R Z5438 u27 27) u32 32)⟩,⟨Z1375,Z2613,(R (R (R Z4764 u12 12) u76 76) u84 84),Z5732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5796,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1650,Z2731,(R (R (R Z4827 u12 12) u32 32) u76 76)⟩,⟨⟨(R u71 Z331 71),(R Z6296 u82 82),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1894,(R u57 Z3020 57),(R Z4955 u27 27)⟩,⟨⟨Z683,(R Z6887 u82 82),Z683,Z683⟩,(R Z2185 u122 122),Z3501,(R Z5172 u84 84)⟩,⟨⟨(R Z1070 u93 93),Z7577,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u63 Z2407 63),(R (R (R Z3999 u12 12) u32 32) u76 76),(R Z5591 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5968,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z1703 65),(R u62 Z2789 62),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R u71 Z365 71),Z6408,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1957,(R u126 (R u121 Z3155 121) 126),Z5008⟩,⟨⟨(R u71 Z749 71),Z6978,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2244,Z3665,Z5247⟩,⟨⟨(R (R Z1128 u82 82) u94 94),Z7839,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,Z2499,(R Z4344 u27 27),(R (R Z5625 u32 32) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z6048 u82 82),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,Z1753,(R u63 Z2839 63),(R (R Z4870 u12 12) u76 76)⟩,⟨⟨Z440,Z6628,Z440,Z440⟩,(R u71 Z2019 71),(R u126 Z3302 126),(R (R Z5058 u27 27) u84 84)⟩,⟨⟨(R Z810 u76 76),Z7289,(R Z810 u76 76),(R Z810 u76 76)⟩,(R Z2290 u76 76),Z3775,(R Z5285 u109 109)⟩,⟨(R u120 Z1228 120),(R u121 Z2550 121),(R (R (R Z4743 u12 12) u76 76) u109 109),Z5673⟩⟩,⟨⟨⟨Z292,Z6188,Z292,Z292⟩,(R u99 (R Z1816 u67 67) 99),(R u121 Z2954 121),(R Z4910 u84 84)⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z6733,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,(R u121 Z2125 121),Z3382,(R (R Z5123 u32 32) u84 84)⟩,⟨⟨(R Z940 u23 23),Z7464,(R Z940 u23 23),(R Z940 u23 23)⟩,(R u62 Z2360 62),Z3861,(R Z5458 u27 27)⟩,⟨(R Z1390 u95 95),(R u116 Z2646 116),(R (R Z4772 u12 12) u76 76),Z5739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5818 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1655 u94 94) u95 95),(R Z2741 u61 61),(R (R (R Z4831 u12 12) u32 32) u76 76)⟩,⟨⟨(R u7 Z336 7),Z6328,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1903,(R u121 Z3048 121),(R Z4980 u32 32)⟩,⟨⟨Z693,(R Z6918 u82 82),Z693,Z693⟩,Z2189,Z3522,(R Z5212 u27 27)⟩,⟨⟨(R Z1075 u93 93),Z7627,(R Z1075 u93 93),(R Z1075 u93 93)⟩,Z2432,(R (R Z4043 u12 12) u76 76),(R Z5602 u32 32)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5984,(R Z87 u82 82),(R Z87 u82 82)⟩,Z1726,(R u126 Z2803 126),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R u1 Z389 1),Z6448,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1974 u104 104),(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5014⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z7033,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,Z2250,Z3696,(R Z5260 u109 109)⟩,⟨(R u71 Z1167 71),(R Z2505 u104 104),Z4540,(R Z5632 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6084 u104 104),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1758,(R u120 Z2855 120),(R (R (R Z4877 u12 12) u76 76) u109 109)⟩,⟨⟨(R u90 Z483 90),Z6672,(R u90 Z483 90),(R u90 Z483 90)⟩,Z2041,(R u126 Z3306 126),(R Z5063 u84 84)⟩,⟨⟨(R u1 Z823 1),Z7303,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2297,Z3783,Z5296⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2579,(R (R Z4749 u12 12) u76 76),(R Z5709 u109 109)⟩⟩,⟨⟨⟨Z296,Z6224,Z296,Z296⟩,Z1836,(R u121 Z2958 121),(R Z4915 u84 84)⟩,⟨⟨(R Z646 u93 93),Z6781,(R Z646 u93 93),(R Z646 u93 93)⟩,Z2159,Z3388,(R Z5138 u84 84)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7506 u82 82),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u62 Z2367 62),Z3868,(R Z5471 u27 27)⟩,⟨(R u90 Z1424 90),Z2657,(R (R Z4777 u12 12) u76 76),(R Z5761 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5769,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u29 Z1455 29),(R u120 (R u116 Z2703 116) 120),(R (R (R Z4803 u12 12) u27 27) u76 76)⟩,⟨⟨(R u71 Z320 71),Z6248,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u116 (R u99 Z1854 99) 116),(R u121 Z2963 121),Z4926⟩,⟨⟨Z653,Z6818,Z653,Z653⟩,Z2169,Z3428,(R Z5148 u84 84)⟩,⟨⟨Z976,(R Z7542 u82 82),Z976,Z976⟩,(R u126 Z2391 126),Z3878,(R (R Z5486 u27 27) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5845,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u99 (R u65 Z1689 65) 99),Z2767,(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R u7 Z341 7),(R Z6356 u82 82),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1924,Z3071,Z4992⟩,⟨⟨(R Z703 u94 94),(R Z6932 u82 82),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u99 Z2224 99),Z3613,(R Z5236 u32 32)⟩,⟨⟨Z1088,Z7708,Z1088,Z1088⟩,(R (R Z2453 u109 109) u127 127),(R (R Z4132 u27 27) u84 84),(R Z5610 u32 32)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z6012 u104 104),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1743,(R u126 (R u120 Z2813 120) 126),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R u65 Z421 65),Z6484,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1986 7),(R u126 Z3202 126),(R Z5029 u109 109)⟩,⟨⟨Z798,(R Z7068 u82 82),Z798,Z798⟩,Z2269,Z3735,Z5266⟩,⟨(R (R Z1203 u23 23) u32 32),(R u121 Z2535 121),(R (R Z4734 u12 12) u76 76),(R Z5645 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6148,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1764,(R u120 (R u116 Z2917 116) 120),(R (R Z4885 u12 12) u76 76)⟩,⟨⟨(R (R (R Z514 u12 12) u15 15) u27 27),Z6708,(R (R (R Z514 u12 12) u15 15) u27 27),(R (R (R Z514 u12 12) u15 15) u27 27)⟩,(R u57 Z2086 57),Z3351,(R (R Z5091 u27 27) u84 84)⟩,⟨⟨(R u65 Z856 65),Z7337,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2319 u61 61),Z3823,(R (R (R Z5435 u27 27) u32 32) u109 109)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R u116 Z2589 116),(R (R (R Z4759 u12 12) u76 76) u84 84),(R Z5725 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5790 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u62 (R u29 Z1510 29) 62),(R u116 (R Z2716 u84 84) 116),(R (R (R Z4809 u12 12) u27 27) u76 76)⟩,⟨⟨(R u71 Z325 71),(R Z6276 u104 104),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1876,(R u62 (R u57 Z2971 57) 62),Z4931⟩,⟨⟨Z663,Z6859,Z663,Z663⟩,Z2177,Z3475,(R Z5153 u84 84)⟩,⟨⟨(R Z1046 u23 23),Z7567,(R Z1046 u23 23),(R Z1046 u23 23)⟩,Z2401,(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z5495 u27 27)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5956,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u99 (R u65 Z1698 65) 99),(R u62 Z2777 62),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R u71 Z361 71),(R Z6392 u82 82),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1945,(R (R (R Z3097 u28 28) u52 52) u64 64),Z5003⟩,⟨⟨(R u71 Z740 71),(R Z6947 u82 82),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2238,Z3656,(R Z5242 u32 32)⟩,⟨⟨(R (R Z1124 u82 82) u94 94),(R (R Z7759 u28 28) u104 104),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,(R Z2477 u64 64),(R (R Z4319 u27 27) u32 32),(R Z5615 u32 32)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z6036,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1750,Z2825,(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u65 Z428 65),Z6524,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1997 7),(R u63 (R u31 Z3231 31) 63),(R Z5034 u109 109)⟩,⟨⟨(R Z806 u76 76),Z7148,(R Z806 u76 76),(R Z806 u76 76)⟩,Z2274,Z3761,Z5271⟩,⟨(R u120 Z1212 120),(R u121 Z2544 121),(R (R Z4740 u12 12) u76 76),(R Z5664 u109 109)⟩⟩,⟨⟨⟨Z270,Z6176,Z270,Z270⟩,(R u99 (R Z1813 u67 67) 99),(R u57 Z2940 57),(R (R Z4892 u12 12) u76 76)⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z6717 u82 82),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,(R u121 Z2117 121),Z3373,(R (R Z5098 u27 27) u84 84)⟩,⟨⟨(R Z885 u26 26),Z7394,(R Z885 u26 26),(R Z885 u26 26)⟩,(R u62 Z2354 62),Z3858,(R (R Z5439 u27 27) u32 32)⟩,⟨Z1376,(R (R Z2634 u35 35) u52 52),(R (R (R Z4766 u12 12) u76 76) u84 84),Z5733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5797,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1651,Z2735,(R (R (R Z4828 u12 12) u32 32) u76 76)⟩,⟨⟨(R u71 Z332 71),Z6300,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1897,(R u57 Z3021 57),(R (R Z4958 u27 27) u109 109)⟩,⟨⟨Z687,Z6888,Z687,Z687⟩,(R Z2186 u122 122),Z3503,(R Z5176 u84 84)⟩,⟨⟨Z1072,Z7584,Z1072,Z1072⟩,(R u63 Z2409 63),(R (R Z4008 u12 12) u76 76),(R Z5596 u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5972,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1712,(R u62 Z2790 62),(R (R Z4850 u12 12) u76 76)⟩,⟨⟨(R u71 Z366 71),Z6428,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1971 u104 104),(R u62 Z3191 62),Z5010⟩,⟨⟨(R Z754 u95 95),Z6988,(R Z754 u95 95),(R Z754 u95 95)⟩,Z2245,Z3675,Z5251⟩,⟨⟨(R u71 Z1158 71),(R Z7843 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2501 u104 104),(R Z4347 u27 27),(R (R Z5626 u32 32) u109 109)⟩⟩,⟨⟨⟨Z194,Z6052,Z194,Z194⟩,Z1755,(R u63 Z2842 63),(R (R Z4872 u12 12) u76 76)⟩,⟨⟨(R Z462 u12 12),(R Z6656 u104 104),(R Z462 u12 12),(R Z462 u12 12)⟩,(R u99 (R u71 Z2021 71) 99),(R u126 Z3303 126),(R (R Z5060 u32 32) u84 84)⟩,⟨⟨Z811,(R Z7293 u82 82),Z811,Z811⟩,(R Z2292 u76 76),Z3776,(R Z5286 u109 109)⟩,⟨(R Z1229 u84 84),(R u121 Z2551 121),(R (R Z4744 u12 12) u76 76),Z5678⟩⟩,⟨⟨⟨Z293,Z6192,Z293,Z293⟩,(R u99 (R Z1817 u67 67) 99),(R u121 Z2955 121),(R Z4911 u84 84)⟩,⟨⟨Z599,Z6764,Z599,Z599⟩,Z2147,Z3384,(R Z5127 u84 84)⟩,⟨⟨(R (R Z942 u23 23) u27 27),(R Z7489 u82 82),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,(R u62 Z2362 62),Z3862,(R Z5460 u27 27)⟩,⟨Z1391,(R u116 (R u99 Z2647 99) 116),(R (R Z4773 u12 12) u76 76),(R Z5753 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5819 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1656 u94 94) u95 95),(R Z2743 u61 61),(R (R (R Z4832 u12 12) u32 32) u76 76)⟩,⟨⟨(R u7 Z337 7),(R Z6332 u104 104),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1919 u109 109),(R u121 Z3058 121),(R Z4981 u32 32)⟩,⟨⟨Z696,Z6919,Z696,Z696⟩,(R u99 Z2217 99),Z3534,(R (R Z5214 u27 27) u109 109)⟩,⟨⟨Z1076,Z7639,Z1076,Z1076⟩,Z2434,(R (R Z4044 u12 12) u76 76),(R Z5604 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5988,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1729,(R u126 Z2806 126),(R (R Z4855 u12 12) u76 76)⟩,⟨⟨(R u1 Z392 1),Z6452,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1975,(R u126 Z3195 126),Z5017⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z7054 u82 82),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,Z2253,Z3708,Z5261⟩,⟨(R u71 Z1171 71),(R Z2506 u104 104),Z4564,(R Z5634 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6092,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1759,(R Z2877 u127 127),(R (R (R Z4879 u12 12) u76 76) u109 109)⟩,⟨⟨(R u90 Z485 90),(R Z6680 u104 104),(R u90 Z485 90),(R u90 Z485 90)⟩,(R Z2053 u56 56),Z3318,(R Z5066 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z7308 u82 82),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2306,Z3789,Z5299⟩,⟨(R u121 Z1276 121),(R Z2581 u52 52),(R (R (R Z4751 u12 12) u76 76) u84 84),Z5710⟩⟩,⟨⟨⟨Z297,Z6232,Z297,Z297⟩,(R (R Z1839 u35 35) u52 52),(R u121 Z2959 121),(R Z4917 u84 84)⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z6794 u82 82),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,Z2160,Z3412,(R Z5141 u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7508 u82 82),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u62 Z2368 62),Z3873,(R (R Z5473 u27 27) u109 109)⟩,⟨(R u90 Z1433 90),(R u120 (R u116 Z2693 116) 120),(R (R Z4778 u12 12) u76 76),(R Z5762 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17548 ok17548)
