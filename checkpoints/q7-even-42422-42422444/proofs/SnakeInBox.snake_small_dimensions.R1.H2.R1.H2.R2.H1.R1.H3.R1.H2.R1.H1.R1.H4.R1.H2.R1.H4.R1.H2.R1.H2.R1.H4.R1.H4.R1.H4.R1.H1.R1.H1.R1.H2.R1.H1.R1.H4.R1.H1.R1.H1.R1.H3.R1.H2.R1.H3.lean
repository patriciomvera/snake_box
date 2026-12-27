import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s23714 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128649974579240) (lf 155653) (lf 155653)) (node (lf 3288719403) (lf 8855491123045232099428) (lf 3288719403) (lf 3288719403)) (node (lf 1558297154224275530) (lf 7674737328758622568468) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260681)) (node (node (lf 1155085) (lf 8634085127377715462188) (lf 1155085) (lf 1155085)) (node (lf 1564846) (lf 1130525563669954602) (lf 1564846) (lf 1564846)) (node (lf 15504007363) (lf 855780697229885476) (lf 15504007363) (lf 15504007363)) (lf 3391821)) (node (node (lf 14429642899) (lf 123151745351738) (lf 14429642899) (lf 14429642899)) (node (lf 1663051) (lf 693629111553441800) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 936857586895552582) (lf 7315693613) (lf 7315693613)) (lf 3441021)) (node (node (lf 8338730055520019054755) (lf 1080989262411497536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698586323) (lf 7674521151578461880332) (lf 14698586323) (lf 14698586323)) (lf 2056439) (lf 128651921014856))) (node (node (node (lf 1597575) (lf 1080990361923141672) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715651750) (lf 1130525561388253192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832853205) (lf 882809990636142614) (lf 14832853205) (lf 14832853205)) (lf 3375389)) (node (node (lf 1695889) (lf 116553870213174) (lf 1695889) (lf 1695889)) (node (lf 13356277955) (lf 138003206357080) (lf 13356277955) (lf 13356277955)) (node (lf 1062977070778040484) (lf 1044953871812329508) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3391835)) (node (node (lf 120407194820755) (lf 1080983764853276730) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033730061) (lf 7969732104954111623176) (lf 5033730061) (lf 5033730061)) (node (lf 110620845065368920025317422) (lf 8191291225207982391364) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 117656804573224)) (node (node (lf 30239321546787) (lf 1080983764853276744) (lf 30239321546787) (lf 30239321546787)) (node (lf 119311307415701) (lf 7674593209172499939340) (lf 119311307415701) (lf 119311307415701)) (lf 8121147479) (lf 1008926172627337306))) (node (node (node (lf 11074084997) (lf 94566053527596) (lf 11074084997) (lf 11074084997)) (node (lf 131953275027600) (lf 1130494776001740822) (lf 131953275027600) (lf 131953275027600)) (node (lf 1008928926708973726) (lf 936853186433122330) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3326251)) (node (node (lf 3288604689) (lf 116556286296118) (lf 3288604689) (lf 3288604689)) (node (lf 125358554259650) (lf 138004280361054) (lf 125358554259650) (lf 125358554259650)) (node (lf 9076843046387410583718) (lf 8191246172719034187814) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424615)) (node (node (lf 1279055281669701644) (lf 117653516124224) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 7449731143) (lf 882809989696618504) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792527724592) (lf 8781650087062056714310) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 1053936877918584839)) (node (node (lf 1400875) (lf 1026937271326900308) (lf 1400875) (lf 1400875)) (node (lf 103367511405016791359471638) (lf 8191291194421656813580) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 958573) (lf 126452897874022))) (node (node (node (lf 1630343) (lf 94566053642284) (lf 1630343) (lf 1630343)) (node (lf 1396180759362289686) (lf 138001461313572) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 123709890961617) (lf 108864402407456) (lf 123709890961617) (lf 123709890961617)) (lf 3408193)) (node (node (lf 12013756563) (lf 126451891093558) (lf 12013756563) (lf 12013756563)) (node (lf 127008023109831) (lf 855765302187819016) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407411962027) (lf 7969876242132420296752) (lf 131407411962027) (lf 131407411962027)) (lf 3473779)) (node (node (lf 4362346513) (lf 1008923970718318656) (lf 4362346513) (lf 4362346513)) (node (lf 7584096337) (lf 8781541966586139164680) (lf 7584096337) (lf 7584096337)) (lf 9445818464107210014928) (lf 128652189450298)) (node (node (lf 59926672416811) (lf 8855464095949909688410) (lf 59926672416811) (lf 59926672416811)) (node (lf 48934106603593) (lf 7674584206371291693076) (lf 48934106603593) (lf 48934106603593)) (lf 3162371) (lf 8053506088)))) (node (node (node (node (lf 548875) (lf 116556286296104) (lf 548875) (lf 548875)) (node (lf 7449468971) (lf 1080990362460094566) (lf 7449468971) (lf 7449468971)) (node (lf 12765570287405265141786) (lf 8781541973183208931348) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244303)) (node (node (lf 774698310208405636) (lf 8855464070661142249516) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819218590) (lf 1130512369932877872) (lf 12819218590) (lf 12819218590)) (node (lf 1876069) (lf 1044931881579446308) (lf 1876069) (lf 1876069)) (lf 3244369)) (node (node (lf 1237129) (lf 8053653562) (lf 1237129) (lf 1237129)) (node (lf 99740291233317385788735498) (lf 7674539163777948139528) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726061) (lf 1071965575716913222) (lf 15906726061) (lf 15906726061)) (lf 3359103)) (node (node (lf 10773096719422698307588) (lf 1080992560946430016) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14430134467) (lf 855768600991186956) (lf 14430134467) (lf 14430134467)) (lf 2056419) (lf 8053653515))) (node (node (node (lf 1597587) (lf 131949449314344) (lf 1597587) (lf 1597587)) (node (lf 35737416605737) (lf 76973665943564) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510338139) (lf 7969885235038023893014) (lf 6510338139) (lf 6510338139)) (lf 3178789)) (node (node (lf 1302663) (lf 116553870278710) (lf 1302663) (lf 1302663)) (node (lf 13624729795) (lf 138004682752110) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 7453277330577507614758) (lf 61029808136231) (lf 61029808136231)) (lf 3277151)) (node (node (lf 981871590588432522) (lf 1080987063388209210) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1495254455284219916) (lf 7305658325498614562824) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 132507192058063) (lf 7674755370644922777670) (lf 132507192058063) (lf 132507192058063)) (lf 128649974317067)) (node (node (lf 88859811084653856798556166) (lf 1080989262411497544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972894631594852500) (lf 7231916387398939181068) (lf 972894631594852500) (lf 972894631594852500)) (lf 974903) (lf 119854821228555))) (node (node (node (lf 13221601413) (lf 981879282807078956) (lf 13221601413) (lf 13221601413)) (node (lf 3691405331) (lf 1130496975293464602) (lf 3691405331) (lf 3691405331)) (node (lf 1843297) (lf 7674737332057157451802) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 11879456909) (lf 1053959967663112246) (lf 11879456909) (lf 11879456909)) (node (lf 1026937276495052932) (lf 5682227753418909384712) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131957033582820) (lf 1044946175365038118) (lf 131957033582820) (lf 131957033582820)) (lf 3457387)) (node (node (lf 6375612447) (lf 128649974579264) (lf 6375612447) (lf 6375612447)) (node (lf 14966989007) (lf 127556100620296) (lf 14966989007) (lf 14966989007)) (node (lf 132507192074449) (lf 1044953874765119568) (lf 132507192074449) (lf 132507192074449)) (lf 94566053412875)) (node (node (lf 90068884478223274941366282) (lf 8634058128869695373398) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804653068487) (lf 7674521155976508391444) (lf 135804653068487) (lf 135804653068487)) (lf 2056429) (lf 94561624227880))) (node (node (node (lf 9740205138888510980100) (lf 8855392013067104190508) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32439015923739) (lf 1130500274633703462) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564942032) (lf 909835981346619424) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522881)) (node (node (lf 1243039678052057092) (lf 4832362554) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1035945575865442438) (lf 7969660047360073564168) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9224444023324234301610) (lf 8191246178216592326704) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375481)) (node (node (lf 2617548835) (lf 1080981565829988416) (lf 2617548835) (lf 2617548835)) (node (lf 132506252353681) (lf 8191291192222633558024) (lf 132506252353681) (lf 132506252353681)) (lf 9445818464106941382832) (lf 119856096297024)) (node (node (lf 90673421238059478307651620) (lf 1035947769116541018) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 66526426882121) (lf 7674593213570546450452) (lf 66526426882121) (lf 66526426882121)) (lf 3260675) (lf 126450682773544)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053962166686400552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819243183) (lf 1130485978969063432) (lf 12819243183) (lf 12819243183)) (node (lf 122610245066955) (lf 8191327227616722354196) (lf 122610245066955) (lf 122610245066955)) (lf 3195157)) (node (node (lf 385055) (lf 1053936878858616876) (lf 385055) (lf 385055)) (node (lf 1441187618913386528) (lf 138004279984176) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 107598678076771388835266596) (lf 7674728330355460833316) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424597)) (node (node (lf 1777801) (lf 116556286296122) (lf 1777801) (lf 1777801)) (node (lf 981897982089117834) (lf 882780298318970888) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 127557845893208) (lf 1957999) (lf 1957999)) (lf 3473791)) (node (node (lf 11611185315) (lf 1026937269984591944) (lf 11611185315) (lf 11611185315)) (node (lf 8043744303020015894674) (lf 104463000141836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1859763) (lf 1008922873824018516))) (node (node (node (lf 1409359877) (lf 1080958476085542956) (lf 1409359877) (lf 1409359877)) (node (lf 35737416572945) (lf 1130496974353940492) (lf 35737416572945) (lf 35737416572945)) (node (lf 6376087639) (lf 738675003700281370) (lf 6376087639) (lf 6376087639)) (lf 3227943)) (node (node (lf 1695903) (lf 125351037042742) (lf 1695903) (lf 1695903)) (node (lf 15235375299) (lf 1130525565549002822) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 972881984257458214) (lf 135805726957799) (lf 135805726957799)) (lf 3490145)) (node (node (lf 4093861909) (lf 125352379449402) (lf 4093861909) (lf 4093861909)) (node (lf 5436465227) (lf 7305676339897124077576) (lf 5436465227) (lf 5436465227)) (node (lf 8855513644349823500462) (lf 7969930297422576746566) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 8053391371)) (node (node (lf 126455515504774) (lf 131949449314376) (lf 126455515504774) (lf 126455515504774)) (node (lf 48934106587159) (lf 909831587729326092) (lf 48934106587159) (lf 48934106587159)) (lf 16577781975) (lf 1035951068658057312))) (node (node (node (lf 1105927) (lf 1053936877918748716) (lf 1105927) (lf 1105927)) (node (lf 1466533) (lf 1130534358689366042) (lf 1466533) (lf 1466533)) (node (lf 53332287299617) (lf 936838887815544864) (lf 53332287299617) (lf 53332287299617)) (lf 3522871)) (node (node (lf 14027202705) (lf 1053962166686400566) (lf 14027202705) (lf 14027202705)) (node (lf 56629748359235) (lf 7453115184498247565320) (lf 56629748359235) (lf 56629748359235)) (node (lf 1925227) (lf 855780697632538666) (lf 1925227) (lf 1925227)) (lf 3309935)) (node (node (lf 10671579287) (lf 981901273039798336) (lf 10671579287) (lf 10671579287)) (node (lf 16040714443) (lf 8191237149027105013768) (lf 16040714443) (lf 16040714443)) (lf 132507191877809) (lf 125353654517814)) (node (node (lf 783720904639398026) (lf 1026938370838528086) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9076798002144061571270) (lf 7305604288900155785236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1941725) (lf 954857684640038952))) (node (node (node (lf 106507) (lf 8855401020266358947884) (lf 106507) (lf 106507)) (node (lf 11584825526706189451290) (lf 1130517866820010022) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6913040483) (lf 127557308121120) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 1220741) (lf 123151745286202) (lf 1220741) (lf 1220741)) (node (lf 48933703852103) (lf 6051207670890045292552) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584194667) (lf 7969930285327948841008) (lf 7584194667) (lf 7584194667)) (lf 3473785)) (node (node (lf 11476967587) (lf 1053962166686400576) (lf 11476967587) (lf 11476967587)) (node (lf 1080987069898670224) (lf 1044953869933281288) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 958515) (lf 9329115200)) (node (node (lf 97318390292645) (lf 8634103170363527299168) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769417) (lf 882809990501924884) (lf 66526963769417) (lf 66526963769417)) (lf 3449251) (lf 116553870213160)))) (node (node (node (node (lf 1335429) (lf 123153356161064) (lf 1335429) (lf 1335429)) (node (lf 16040452267) (lf 891787500862357512) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675162) (lf 936831191234117654) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227927)) (node (node (lf 1187979) (lf 123151745237046) (lf 1187979) (lf 1187979)) (node (lf 5033746499) (lf 138002266832970) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 7969885242734605287460) (lf 125909316706469) (lf 125909316706469)) (lf 3359063)) (node (node (lf 6107127827) (lf 1008926169741606970) (lf 6107127827) (lf 6107127827)) (node (lf 8634058124478159274122) (lf 127552475889672) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 8191246189211708604484) (lf 7584210991) (lf 7584210991)) (lf 123154362793995)) (node (node (lf 15369347237) (lf 117655797940296) (lf 15369347237) (lf 15369347237)) (node (lf 12544308434414017740820) (lf 7674584201973245181964) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 958565) (lf 981902375571374166))) (node (node (node (lf 2483200005) (lf 954857684640153644) (lf 2483200005) (lf 2483200005)) (node (lf 132503030833297) (lf 999876090942701580) (lf 132503030833297) (lf 132503030833297)) (node (lf 123710025195735) (lf 7305649328194964455450) (lf 123710025195735) (lf 123710025195735)) (lf 3195179)) (node (node (lf 2214731789) (lf 1008922871206674486) (lf 2214731789) (lf 2214731789)) (node (lf 55531042054213) (lf 1130522267282505802) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 7969876236634862157862) (lf 131407143297191) (lf 131407143297191)) (lf 3424613)) (node (node (lf 4093911053) (lf 1080992560946430010) (lf 4093911053) (lf 4093911053)) (node (lf 5302214727) (lf 7305703361494888349704) (lf 5302214727) (lf 5302214727)) (node (lf 62129856946225) (lf 8191327255104513048646) (lf 62129856946225) (lf 62129856946225)) (lf 94567328645164)) (node (node (lf 26940786663433) (lf 8412724220483030745172) (lf 26940786663433) (lf 26940786663433)) (node (lf 65427317907527) (lf 7674728317161321299980) (lf 65427317907527) (lf 65427317907527)) (lf 1693419988264583256) (lf 123154631426144))) (node (node (node (lf 581639) (lf 1008900880974020652) (lf 581639) (lf 581639)) (node (lf 30239992635415) (lf 138000520839200) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025212121) (lf 882802288551657504) (lf 123710025212121) (lf 123710025212121)) (lf 3506491)) (node (node (lf 10403094675) (lf 123153356161078) (lf 10403094675) (lf 10403094675)) (node (lf 98531217785703672605851654) (lf 5682263782215928414216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 127556100948016) (lf 61030076604459) (lf 61030076604459)) (lf 3482023)) (node (node (lf 14966579351) (lf 1053958868151468096) (lf 14966579351) (lf 14966579351)) (node (lf 8781650092566125297862) (lf 7674737322161552801800) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303419314385) (lf 116553870163979)) (node (node (lf 1053937981793255562) (lf 8634085152666482901082) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9076798002144061472918) (lf 891794094777696276) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 25636552814) (lf 94566053412904))) (node (node (node (lf 1155211) (lf 8486484153190006341676) (lf 1155211) (lf 1155211)) (node (lf 4362575917) (lf 138001461362730) (lf 4362575917) (lf 4362575917)) (node (lf 15772459235) (lf 7969741127546529169444) (lf 15772459235) (lf 15772459235)) (lf 3408201)) (node (node (lf 1237015) (lf 131948912050234) (lf 1237015) (lf 1237015)) (node (lf 44535120437257) (lf 7305586267904576503816) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194661) (lf 936856487383924804) (lf 7584194661) (lf 7584194661)) (lf 3219847)) (node (node (lf 12013854883) (lf 1053965465221333056) (lf 12013854883) (lf 12013854883)) (node (lf 5839167571) (lf 6124985642184786214924) (lf 5839167571) (lf 5839167571)) (lf 811091) (lf 125351037042695)) (node (node (lf 1062946280693907596) (lf 1053965466160939104) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101272277) (lf 7674728321559367811092) (lf 15101272277) (lf 15101272277)) (lf 3383707) (lf 131948912050216))))) (node (node (node (node (node (lf 548869) (lf 8053653544) (lf 548869) (lf 548869)) (node (lf 3288719399) (lf 1053967665184194660) (lf 3288719399) (lf 3288719399)) (node (lf 1558297154224275482) (lf 7969885233938512265236) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326217)) (node (node (lf 368653) (lf 8855446056262632734764) (lf 368653) (lf 368653)) (node (lf 1564830) (lf 138004279935018) (lf 1564830) (lf 1564830)) (node (lf 15504007331) (lf 7305703376888051138596) (lf 15504007331) (lf 15504007331)) (lf 3457357)) (node (node (lf 14429708439) (lf 125351037042746) (lf 14429708439) (lf 14429708439)) (node (lf 6107521091) (lf 855768600722751496) (lf 6107521091) (lf 6107521091)) (node (lf 892973) (lf 972886383914582086) (lf 892973) (lf 892973)) (lf 3473789)) (node (node (lf 1351717) (lf 125352379449408) (lf 1351717) (lf 1351717)) (node (lf 14295916739) (lf 6051225687487578062860) (lf 14295916739) (lf 14295916739)) (lf 2023651) (lf 131950455947336))) (node (node (node (lf 1335435) (lf 126451891093544) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 1130534357481406472) (lf 1450033) (lf 1450033)) (node (lf 15101305045) (lf 7674728322658879438870) (lf 15101305045) (lf 15101305045)) (lf 3391773)) (node (node (lf 1302667) (lf 125351036977206) (lf 1302667) (lf 1302667)) (node (lf 13624713411) (lf 138003609010270) (lf 13624713411) (lf 13624713411)) (node (lf 1062975421309026468) (lf 8781415882289246978086) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3473755)) (node (node (lf 86871821664394) (lf 119854821228602) (lf 86871821664394) (lf 86871821664394)) (node (lf 7315480589) (lf 1044925282630533128) (lf 7315480589) (lf 7315480589)) (node (lf 132507192090855) (lf 1044949475913236548) (lf 132507192090855) (lf 132507192090855)) (lf 123154362794024)) (node (node (lf 30239724216359) (lf 119854821228616) (lf 30239724216359) (lf 30239724216359)) (node (lf 121510330671253) (lf 855777397084340236) (lf 121510330671253) (lf 121510330671253)) (lf 8121147447) (lf 1035947770123173978))) (node (node (node (lf 13221568645) (lf 94562832351276) (lf 13221568645) (lf 13221568645)) (node (lf 131953275011216) (lf 1130496975025029142) (lf 131953275011216) (lf 131953275011216)) (node (lf 1008928926708908190) (lf 127556100767770) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391789)) (node (node (lf 5436088337) (lf 981902372551442486) (lf 5436088337) (lf 5436088337)) (node (lf 116561454579844) (lf 1130534363252768862) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870068535266164902) (lf 1044943976341749798) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457383)) (node (node (lf 1302559) (lf 119852807815232) (lf 1302559) (lf 1302559)) (node (lf 7449862223) (lf 891817188951375880) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107241) (lf 8191291228506517274698) (lf 132507192107241) (lf 132507192107241)) (lf 1053936877918584843)) (node (node (lf 58827831877675) (lf 1035944470581657684) (lf 58827831877675) (lf 58827831877675)) (node (lf 122610110881991) (lf 1044949472155140108) (lf 122610110881991) (lf 122610110881991)) (lf 892989) (lf 128650914381831))) (node (node (node (lf 1122313) (lf 8265096202707324796972) (lf 1122313) (lf 1122313)) (node (lf 11437512780695877238806) (lf 1130512369127571492) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 141302345441489) (lf 891820483057057824) (lf 141302345441489) (lf 141302345441489)) (lf 3440961)) (node (node (lf 7748434236364146507923) (lf 1080992560946430006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 963883583311200390) (lf 7231790284410349322248) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407411765419) (lf 7453376415266868084784) (lf 131407411765419) (lf 131407411765419)) (lf 3506547)) (node (node (lf 6510092321) (lf 1026938369496236096) (lf 6510092321) (lf 6510092321)) (node (lf 62128917192777) (lf 7674755336560062316552) (lf 62128917192777) (lf 62128917192777)) (lf 9445818464107210014896) (lf 8053538827)) (node (node (lf 24741897609229) (lf 1026940569861783642) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882133) (lf 855775198597922836) (lf 66526426882133) (lf 66526426882133)) (lf 3187075) (lf 4295442472)))) (node (node (node (node (lf 286739) (lf 981902372551442472) (lf 286739) (lf 286739)) (node (lf 7449468967) (lf 1080992561483350122) (lf 7449468967) (lf 7449468967)) (node (lf 122610379350219) (lf 7969930269934786052116) (lf 122610379350219) (lf 122610379350219)) (lf 3260687)) (node (node (lf 94567664820362) (lf 1026915281094344748) (lf 94567664820362) (lf 94567664820362)) (node (lf 35738221944865) (lf 1130514568956166192) (lf 35738221944865) (lf 35738221944865)) (node (lf 59930162520133) (lf 882809991575666724) (lf 59930162520133) (lf 59930162520133)) (lf 3342673)) (node (node (lf 1777815) (lf 1008922871206674490) (lf 1777815) (lf 1777815)) (node (lf 129207314800843) (lf 738665108095631368) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177957) (lf 936859785918808138) (lf 16175177957) (lf 16175177957)) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 128650914381888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430134419) (lf 7305604284502109274124) (lf 14430134419) (lf 14430134419)) (lf 2056403) (lf 9329115208))) (node (node (node (lf 1597603) (lf 94562295398444) (lf 1597603) (lf 1597603)) (node (lf 62125695672361) (lf 137998104789004) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510338135) (lf 8781541974282720559126) (lf 6510338135) (lf 6510338135)) (lf 3195173)) (node (node (lf 1433735) (lf 117653516124214) (lf 1433735) (lf 1433735)) (node (lf 14161600707) (lf 1130517868833275972) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 7674638259462424887334) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3318163)) (node (node (lf 2214813717) (lf 123153356161082) (lf 2214813717) (lf 2214813717)) (node (lf 1495254454881517580) (lf 7674593206973476683784) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 131407411994799) (lf 8191264204709729747014) (lf 131407411994799) (lf 131407411994799)) (lf 131950455947304)) (node (node (lf 95668720124038) (lf 125352379449416) (lf 95668720124038) (lf 95668720124038)) (node (lf 990909030104334484) (lf 7305703363693911605260) (lf 990909030104334484) (lf 990909030104334484)) (lf 7986798679) (lf 119856096542810))) (node (node (node (lf 11074183301) (lf 1008900880973955116) (lf 11074183301) (lf 11074183301)) (node (lf 3959840787) (lf 138001461231642) (lf 3959840787) (lf 3959840787)) (node (lf 53332690018385) (lf 8781541976481743814682) (lf 53332690018385) (lf 53332690018385)) (lf 3359031)) (node (node (lf 14026940557) (lf 117655797940278) (lf 14026940557) (lf 14026940557)) (node (lf 125358554259588) (lf 630578716770140168) (lf 125358554259588) (lf 125358554259588)) (node (lf 15638249700) (lf 7969930279830390702118) (lf 15638249700) (lf 15638249700)) (lf 3506539)) (node (node (lf 2080595991) (lf 131948912115776) (lf 2080595991) (lf 2080595991)) (node (lf 16040730831) (lf 7305793433487435923464) (lf 16040730831) (lf 16040730831)) (node (lf 132507192074417) (lf 1044957173836922968) (lf 132507192074417) (lf 132507192074417)) (lf 94567329103916)) (node (node (lf 90068884532267569981440010) (lf 981902374564741206) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 122609976533143) (lf 6051225691885624573972) (lf 122609976533143) (lf 122609976533143)) (lf 2056413) (lf 94561892663336))) (node (node (node (lf 79791760605864921497911300) (lf 954857687056285740) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1414163272303001642) (lf 138001461329958) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1153045214564909264) (lf 936857579513495584) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3547567)) (node (node (lf 1220755) (lf 116553870213178) (lf 1220755) (lf 1220755)) (node (lf 44535120453701) (lf 1044916486537379848) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224435015574619766954) (lf 1044943977012838448) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3408249)) (node (node (lf 2886000675) (lf 117655797940288) (lf 2886000675) (lf 2886000675)) (node (lf 131956429430990) (lf 1044949471886704648) (lf 131956429430990) (lf 131956429430990)) (lf 9445818463007429755056) (lf 125351036977163)) (node (node (lf 90673421238059478307651596) (lf 8855491117547673960538) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53332287332425) (lf 8781397857995132813332) (lf 53332287332425) (lf 53332287332425)) (lf 3285391) (lf 128649974464552)))) (node (node (node (node (lf 1106053) (lf 1080983764853276712) (lf 1106053) (lf 1106053)) (node (lf 16040468655) (lf 1130488177992351752) (lf 16040468655) (lf 16040468655)) (node (lf 122610245001371) (lf 1044953870738587668) (lf 122610245001371) (lf 122610245001371)) (lf 3277077)) (node (node (lf 647199) (lf 1080958476622889004) (lf 647199) (lf 647199)) (node (lf 1597507) (lf 138001864179780) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382180388) (lf 7969876235535350530084) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3473749)) (node (node (lf 118757323341960) (lf 1026938369496236090) (lf 118757323341960) (lf 118757323341960)) (node (lf 1053955576127045770) (lf 891787497707929608) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856929895) (lf 7453376426261984362564) (lf 62129856929895) (lf 62129856929895)) (lf 3506559)) (node (node (lf 125905692565667) (lf 116556286296136) (lf 125905692565667) (lf 125905692565667)) (node (lf 1744981) (lf 891789696731185164) (lf 1744981) (lf 1744981)) (lf 1728691) (lf 1026937272333533268))) (node (node (node (lf 2483101701) (lf 94566053494828) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446953) (lf 792710508083281932) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376087631) (lf 747682203089240090) (lf 6376087631) (lf 6376087631)) (lf 3260711)) (node (node (lf 1695919) (lf 128649974579254) (lf 1695919) (lf 1695919)) (node (lf 1613893) (lf 138004280164422) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 127556100866086) (lf 131407277777095) (lf 131407277777095)) (lf 3514795)) (node (node (lf 4093861901) (lf 1053968763756265530) (lf 4093861901) (lf 4093861901)) (node (lf 5436465223) (lf 7674611221371986198536) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317913600174) (lf 8191291226307494019142) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 9329115176)) (node (node (lf 1035923583015338118) (lf 8412679184486756958292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232775721031) (lf 936853185493598220) (lf 52232775721031) (lf 52232775721031)) (lf 16577773782) (lf 1080987064931844192))) (node (node (node (lf 73735) (lf 1080958476085624876) (lf 73735) (lf 73735)) (node (lf 1466517) (lf 137999849668640) (lf 1466517) (lf 1466517)) (node (lf 1585320401457315920) (lf 792724797103849504) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359035)) (node (node (lf 936845489248239752) (lf 119854821228598) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 47834058006599) (lf 7674476113383164837896) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030211084331) (lf 7305703380186586021930) (lf 61030211084331) (lf 61030211084331)) (lf 3342703)) (node (node (lf 12819095707) (lf 1008922871206674496) (lf 12819095707) (lf 12819095707)) (node (lf 14966972615) (lf 1044942874816839688) (lf 14966972615) (lf 14966972615)) (lf 132507057856721) (lf 128649974431755)) (node (node (lf 8633859947400709554314) (lf 1035945570093285462) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8191327264458147414166) (lf 738671705165398036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140754267504860) (lf 1008900880973791272))) (node (node (node (lf 221195) (lf 963864886311043116) (lf 221195) (lf 221195)) (node (lf 4362575931) (lf 1130522264866586662) (lf 4362575931) (lf 4362575931)) (node (lf 7181475939) (lf 855775199671664676) (lf 7181475939) (lf 7181475939)) (lf 3260743)) (node (node (lf 14295408773) (lf 125351036977210) (lf 14295408773) (lf 14295408773)) (node (lf 44535120453641) (lf 6124994647185017716744) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742821) (lf 1044949474571059248) (lf 7315742821) (lf 7315742821)) (lf 3506553)) (node (node (lf 12013838499) (lf 1080983764853276736) (lf 12013838499) (lf 12013838499)) (node (lf 1080987069898670224) (lf 8781623031379431981064) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 974947) (lf 116557292929096)) (node (node (lf 97318390292621) (lf 8855464099248444571744) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709622509781) (lf 972881983049498644) (lf 123709622509781) (lf 123709622509781)) (lf 3482023) (lf 117653516058664)))) (node (node (node (node (lf 1597573) (lf 1035953265466703912) (lf 1597573) (lf 1597573)) (node (lf 12819226791) (lf 1130512367248523272) (lf 12819226791) (lf 12819226791)) (node (lf 9224362949183415074970) (lf 7674584207470803320854) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277079)) (node (node (lf 1187975) (lf 125351036928054) (lf 1187975) (lf 1187975)) (node (lf 5570617411) (lf 114361960931408) (lf 5570617411) (lf 5570617411)) (node (lf 130307766132901) (lf 8191246171619522560036) (lf 130307766132901) (lf 130307766132901)) (lf 3408215)) (node (node (lf 6107389979) (lf 1026940568519524410) (lf 6107389979) (lf 6107389979)) (node (lf 5436432453) (lf 855774098280972296) (lf 5436432453) (lf 5436432453)) (node (lf 7449960551) (lf 1044943978355015748) (lf 7449960551) (lf 7449960551)) (lf 126452897726475)) (node (node (lf 125905692565637) (lf 1008926169741606984) (lf 125905692565637) (lf 125905692565637)) (node (lf 12544308436063486509076) (lf 6494001588452941152268) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 958549) (lf 1008923973335646294))) (node (node (node (lf 4630683653) (lf 1008900880973905964) (lf 4630683653) (lf 4630683653)) (node (lf 97318457409680) (lf 1130488178797658132) (lf 97318457409680) (lf 97318457409680)) (node (lf 123710025162959) (lf 7305703371390492999706) (lf 123710025162959) (lf 123710025162959)) (lf 3244331)) (node (node (lf 2214731785) (lf 1026937269984591926) (lf 2214731785) (lf 2214731785)) (node (lf 6778691653) (lf 1130525565817438282) (lf 6778691653) (lf 6778691653)) (node (lf 9076870068535266394310) (lf 7453376409769309945894) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457381)) (node (node (lf 4093812749) (lf 128650914381882) (lf 4093812749) (lf 4093812749)) (node (lf 6375989323) (lf 7674638242969750470664) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 1044953874094030918) (lf 62129856716849) (lf 62129856716849)) (lf 94567060275244)) (node (node (lf 26940786647049) (lf 8634085149367948017748) (lf 26940786647049) (lf 26940786647049)) (node (lf 52232641372183) (lf 1044942875085275148) (lf 52232641372183) (lf 52232641372183)) (lf 206716307144792) (lf 1053967666459263076))) (node (node (node (lf 1122439) (lf 1026915279751938092) (lf 1122439) (lf 1122439)) (node (lf 65424633159703) (lf 16845881376) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025212113) (lf 891809487940616224) (lf 123710025212113) (lf 123710025212113)) (lf 3522875)) (node (node (lf 12013707411) (lf 1053967664244621366) (lf 12013707411) (lf 12013707411)) (node (lf 98531217821735768226848774) (lf 666607513789169672) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 58830516477995) (lf 1071961176730878000) (lf 58830516477995) (lf 58830516477995)) (lf 3359091)) (node (node (lf 14966841503) (lf 1080980466318344256) (lf 14966841503) (lf 14966841503)) (node (lf 1712209) (lf 7969885227341442498568) (lf 1712209) (lf 1712209)) (lf 141303419314353) (lf 117653516009483)) (node (node (lf 1417261) (lf 8855446081551400173658) (lf 1417261) (lf 1417261)) (node (lf 9076798001593970114710) (lf 936830091722489876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 25636552798) (lf 4295409704))) (node (node (node (lf 1269899) (lf 8855419034664868462636) (lf 1269899) (lf 1269899)) (node (lf 532541) (lf 1130512369530224682) (lf 532541) (lf 532541)) (node (lf 15369789635) (lf 1044926384021225508) (lf 15369789635) (lf 15369789635)) (lf 3457353)) (node (node (lf 10256632915856606773254) (lf 8053588026) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 48933166948361) (lf 7674521149379438624776) (lf 48933166948361) (lf 48933166948361)) (node (lf 925805) (lf 972885284402954308) (lf 925805) (lf 925805)) (lf 3375485)) (node (node (lf 15235080355) (lf 123153356161088) (lf 15235080355) (lf 15235080355)) (node (lf 6107603027) (lf 855765302456254476) (lf 6107603027) (lf 6107603027)) (lf 811059) (lf 125353386082376)) (node (node (lf 1062944631225090188) (lf 1080987063925211232) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123159866687700) (lf 7969876226739257507860) (lf 123159866687700) (lf 123159866687700)) (lf 3178761) (lf 8053588008))))) (node (node (node (node (node (lf 155659) (lf 963886874261880872) (lf 155659) (lf 155659)) (node (lf 7449485359) (lf 1080989262948466788) (lf 7449485359) (lf 7449485359)) (node (lf 1558297154224209946) (lf 8191246162823429537812) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162383)) (node (node (lf 774698310208405636) (lf 1008900882584829996) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819218590) (lf 104465416757296) (lf 12819218590) (lf 12819218590)) (node (lf 15772442819) (lf 7674638258362913259556) (lf 15772442819) (lf 15772442819)) (lf 3490125)) (node (node (lf 963857191810515078) (lf 128649974579258) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7181393995) (lf 7231817306008113594376) (lf 7181393995) (lf 7181393995)) (node (lf 16175177963) (lf 999907981678854214) (lf 16175177963) (lf 16175177963)) (lf 3506557)) (node (node (lf 24741763391493) (lf 1053968763756265536) (lf 24741763391493) (lf 24741763391493)) (node (lf 14295916691) (lf 6125012663782550487052) (lf 14295916691) (lf 14295916691)) (lf 2023635) (lf 8053653511))) (node (node (node (lf 1597579) (lf 1080992560946429992) (lf 1597579) (lf 1597579)) (node (lf 35737416622125) (lf 1130484879725854732) (lf 35737416622125) (lf 35737416622125)) (node (lf 123160135155924) (lf 1044942875756363798) (lf 123160135155924) (lf 123160135155924)) (lf 3522845)) (node (node (lf 1433739) (lf 128649974513718) (lf 1433739) (lf 1433739)) (node (lf 14161584323) (lf 16846225598) (lf 14161584323) (lf 14161584323)) (node (lf 1062977070777794724) (lf 855780697364103206) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3490139)) (node (node (lf 119857371897994) (lf 1026943867054456890) (lf 119857371897994) (lf 119857371897994)) (node (lf 5436383245) (lf 855775197792616456) (lf 5436383245) (lf 5436383245)) (node (lf 132507192090831) (lf 8191327254005001420868) (lf 132507192090831) (lf 132507192090831)) (lf 126452897726504)) (node (node (lf 56628003282983) (lf 1026943867054456904) (lf 56628003282983) (lf 56628003282983)) (node (lf 990910679573217476) (lf 7453250294686092181516) (lf 990910679573217476) (lf 990910679573217476)) (lf 974951) (lf 1035947770391609434))) (node (node (node (lf 10000375941) (lf 954857684640202796) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 138001461198870) (lf 1466419) (lf 1466419)) (node (lf 1008928926440472734) (lf 7305793443383040573466) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3457325)) (node (node (lf 5436219409) (lf 1008923970718318646) (lf 5436219409) (lf 5436219409)) (node (lf 125357547602052) (lf 138004683096174) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870067985174806694) (lf 8781541983078813581350) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391851)) (node (node (lf 2214846491) (lf 123151745351744) (lf 2214846491) (lf 2214846491)) (node (lf 14027448523) (lf 936853185225162760) (lf 14027448523) (lf 14027448523)) (node (lf 132507192107185) (lf 1071984268219891786) (lf 132507192107185) (lf 132507192107185)) (lf 1053936880133685292)) (node (node (lf 58827831894059) (lf 1053958869091172436) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804653084887) (lf 7231799298206673846292) (lf 135804653084887) (lf 135804653084887)) (lf 208914994790460) (lf 128652189565034))) (node (node (node (lf 40134926016521) (lf 8412670155297269645356) (lf 40134926016521) (lf 40134926016521)) (node (lf 1396180759362191382) (lf 1130514568150859812) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1013431976714764496) (lf 936856480001851424) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473729)) (node (node (lf 1220629) (lf 128650914381878) (lf 1220629) (lf 1220629)) (node (lf 1035941177349128326) (lf 7305577260705321746440) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9224444023324234498250) (lf 7674737344151785357360) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3539315)) (node (node (lf 10625756967207516225552) (lf 1035945568885194816) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 101553901350691461298454544) (lf 7969903241739952013320) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8892402629997261095088) (lf 9329115194)) (node (node (lf 26941055082509) (lf 8634112174264247173210) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348809) (lf 7231871355800711905300) (lf 53332287348809) (lf 53332287348809)) (lf 3195139) (lf 4832313384)))) (node (node (node (node (lf 548883) (lf 1008923970718318632) (lf 548883) (lf 548883)) (node (lf 11879702699) (lf 16845881461) (lf 11879702699) (lf 11879702699)) (node (lf 121510733439179) (lf 8191291198819703324692) (lf 121510733439179) (lf 121510733439179)) (lf 3293455)) (node (node (lf 94567463469188) (lf 1035922480349102124) (lf 94567463469188) (lf 94567463469188)) (node (lf 175926223011888) (lf 936845487368699952) (lf 175926223011888) (lf 175926223011888)) (node (lf 13134604257418382426180) (lf 972881984123240484) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375445)) (node (node (lf 1220745) (lf 1053958868151468090) (lf 1220745) (lf 1220745)) (node (lf 129207314768067) (lf 747672307484590088) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177901) (lf 972891881472720976) (lf 16175177901) (lf 16175177901)) (lf 3408255)) (node (node (lf 10773348921001831055364) (lf 131949449314368) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698569923) (lf 738667307118886924) (lf 14698569923) (lf 14698569923)) (lf 2056371) (lf 963886877550231636))) (node (node (node (lf 7158066364012550996100) (lf 1026915279751790636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416605713) (lf 1130493675819008012) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510338127) (lf 7969930271034297679894) (lf 6510338127) (lf 6510338127)) (lf 3162407)) (node (node (lf 1695879) (lf 119852807815222) (lf 1695879) (lf 1695879)) (node (lf 15235342531) (lf 1130514570432561222) (lf 15235342531) (lf 15235342531)) (node (lf 13208400238163494748198) (lf 7969786164642314584102) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408225)) (node (node (lf 2214813709) (lf 1053967664244621370) (lf 2214813709) (lf 2214813709)) (node (lf 1495254455284170764) (lf 7969741112153366380552) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 1080995317913796814) (lf 1044946177512521798) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 8053391367)) (node (node (lf 1035923583015338118) (lf 126451891093576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990910679573102740) (lf 7674638245168773726220) (lf 990910679573102740) (lf 990910679573102740)) (lf 7986798647) (lf 1026943867054456839))) (node (node (node (lf 13221666949) (lf 1026915279751872556) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 1130514567479771162) (lf 1466531) (lf 1466531)) (node (lf 53332690018337) (lf 747687700647411744) (lf 53332690018337) (lf 53332690018337)) (lf 3408183)) (node (node (lf 11879456905) (lf 1008926169741606966) (lf 11879456905) (lf 11879456905)) (node (lf 1630279) (lf 7231754255613330292744) (lf 1630279) (lf 1630279)) (node (lf 16108036326) (lf 1044949473899970598) (lf 16108036326) (lf 16108036326)) (lf 3162479)) (node (node (lf 6375596059) (lf 8053653568) (lf 6375596059) (lf 6375596059)) (node (lf 13893198023) (lf 7674728314962298044424) (lf 13893198023) (lf 13893198023)) (lf 141303419363537) (lf 9060286518)) (node (node (lf 129204361732267) (lf 8412724221582542372950) (lf 129204361732267) (lf 129204361732267)) (node (lf 135804653068439) (lf 6125012668180596998164) (lf 135804653068439) (lf 135804653068439)) (lf 2105581) (lf 94562295316520))) (node (node (node (lf 9740205152083120300038) (lf 8412679162496524402732) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1414163272303001626) (lf 1130512369261789222) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1153045214430691536) (lf 972886377069330464) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3162439)) (node (node (lf 14295408787) (lf 117653516058682) (lf 14295408787) (lf 14295408787)) (node (lf 48933166964805) (lf 8781316786604770230280) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444022773874507946) (lf 8781541988576371720240) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3424633)) (node (node (lf 3422904355) (lf 1008926169741606976) (lf 3422904355) (lf 3422904355)) (node (lf 123159329751184) (lf 8781587002582412951560) (lf 123159329751184) (lf 123159329751184)) (lf 974965) (lf 128652189450304)) (node (node (lf 90673421238057828838834188) (lf 1053962167626055770) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 66526963769429) (lf 7231916391796985692180) (lf 66526963769429) (lf 66526963769429)) (lf 3318163) (lf 8053538856)))) (node (node (node (node (lf 1138821) (lf 119854821228584) (lf 1138821) (lf 1138821)) (node (lf 11745452199) (lf 1130496974085505032) (lf 11745452199) (lf 11745452199)) (node (lf 120410684874907) (lf 1044957169273520148) (lf 120410684874907) (lf 120410684874907)) (lf 3162391)) (node (node (lf 647215) (lf 4295442486) (lf 647215) (lf 647215)) (node (lf 4765294659) (lf 108864402792518) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425541) (lf 7453376408669798318116) (lf 128108474425541) (lf 128108474425541)) (lf 3490133)) (node (node (lf 1269787) (lf 1053959967663112250) (lf 1269787) (lf 1269787)) (node (lf 1053962173398212746) (lf 936823494652723208) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7584211051) (lf 7674737355146901635140) (lf 7584211051) (lf 7584211051)) (lf 3539327)) (node (node (lf 15369281699) (lf 1026938369496236104) (lf 15369281699) (lf 15369281699)) (node (lf 12544308436063486623812) (lf 936825693675978764) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1126035161941164210) (lf 116557293224020))) (node (node (node (lf 4630585349) (lf 94562295431212) (lf 4630585349) (lf 4630585349)) (node (lf 91882494582086001678942224) (lf 104463000838156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6376087583) (lf 104463939665946) (lf 6376087583) (lf 6376087583)) (lf 3309863)) (node (node (lf 7600842271574581133446) (lf 131948912115766) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 5704851525) (lf 1130534361642156102) (lf 5704851525) (lf 5704851525)) (node (lf 131407277777063) (lf 7305793449980110340134) (lf 131407277777063) (lf 131407277777063)) (lf 3375461)) (node (node (lf 2214764557) (lf 1080990361923141690) (lf 2214764557) (lf 2214764557)) (node (lf 6376005711) (lf 8781415865796572561416) (lf 6376005711) (lf 6376005711)) (node (lf 1076488969238724782) (lf 1044949476047454278) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 94561892663307)) (node (node (lf 26940786663461) (lf 963886876543598676) (lf 26940786663461) (lf 26940786663461)) (node (lf 52232775720983) (lf 127556100653068) (lf 52232775720983) (lf 52232775720983)) (lf 1693419988264583256) (lf 123154362990688))) (node (node (node (lf 188423) (lf 94566053576748) (lf 188423) (lf 188423)) (node (lf 1351829) (lf 138000118136864) (lf 1351829) (lf 1351829)) (node (lf 1585320401457315872) (lf 882796790993436704) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391803)) (node (node (lf 1543675923) (lf 1026943867054456886) (lf 1543675923) (lf 1543675923)) (node (lf 56630687899719) (lf 1044912088490803208) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930564976683) (lf 7453376411968333201450) (lf 59930564976683) (lf 59930564976683)) (lf 3408241)) (node (node (lf 14966579355) (lf 1026937269984591936) (lf 14966579355) (lf 14966579355)) (node (lf 16040714439) (lf 8781532959386884407304) (lf 16040714439) (lf 16040714439)) (lf 132507057856689) (lf 9328656442)) (node (node (lf 1053937981860438154) (lf 1053959968602800214) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 9076798002144061571222) (lf 747678904554356756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7986864223) (lf 1026915279751708712))) (node (node (node (lf 352267) (lf 8265123224305089069100) (lf 352267) (lf 352267)) (node (lf 4094124077) (lf 1130525563401519142) (lf 4094124077) (lf 4094124077)) (node (lf 7181492323) (lf 7305658340891777351716) (lf 7181492323) (lf 7181492323)) (lf 3293511)) (node (node (lf 1745045) (lf 126450682822714) (lf 1745045) (lf 1745045)) (node (lf 48933166964745) (lf 6493929528659879837704) (lf 48933166964745) (lf 48933166964745)) (node (lf 893035) (lf 8191327243009885143088) (lf 893035) (lf 893035)) (lf 3539321)) (node (node (lf 15235063971) (lf 119854821228608) (lf 15235063971) (lf 15235063971)) (node (lf 131956429430928) (lf 1044957168468213768) (lf 131956429430928) (lf 131956429430928)) (lf 974931) (lf 117656804573256)) (node (node (lf 97318390243469) (lf 1026943868396666976) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564384981) (lf 127556100718612) (lf 14564384981) (lf 14564384981)) (lf 3514795) (lf 125351036977192)))) (node (node (node (node (lf 1204359) (lf 1080989262411497512) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 1130514566271811592) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956382669815962) (lf 7674593214670058078230) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293463)) (node (node (lf 1302673) (lf 8053538870) (lf 1302673) (lf 1302673)) (node (lf 5570650179) (lf 138002669486160) (lf 5570650179) (lf 5570650179)) (node (lf 128108474179749) (lf 8781541981979301953572) (lf 128108474179749) (lf 128108474179749)) (lf 3490135)) (node (node (lf 50031738740763) (lf 1035947767908483130) (lf 50031738740763) (lf 50031738740763)) (node (lf 7315529803) (lf 7305649318299359805448) (lf 7315529803) (lf 7315529803)) (node (lf 7449960527) (lf 8781541999571487998020) (lf 7449960527) (lf 7449960527)) (lf 3892641803)) (node (node (lf 15369281669) (lf 1026940568519524424) (lf 15369281669) (lf 15369281669)) (node (lf 117112149942421) (lf 7231871351402665394188) (lf 117112149942421) (lf 117112149942421)) (lf 991351) (lf 117656804851798))) (node (node (node (lf 9463472261) (lf 1026915279751823404) (lf 9463472261) (lf 9463472261)) (node (lf 131953275027628) (lf 137998641659924) (lf 131953275027628) (lf 131953275027628)) (node (lf 123710025162911) (lf 882809990904578074) (lf 123710025162911) (lf 123710025162911)) (lf 3260715)) (node (node (lf 3288473609) (lf 1035944469373550646) (lf 3288473609) (lf 3288473609)) (node (lf 125908377182403) (lf 1130534361910591562) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 7674737338654227218470) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506533)) (node (node (lf 1279055281669750796) (lf 131949449314362) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 7449731147) (lf 7969786148149640167432) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792662171728) (lf 8781623065464292442182) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1026915279751708683)) (node (node (lf 1333091880732508196) (lf 1008922872817385556) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 65427317907479) (lf 7674737324360576057356) (lf 65427317907479) (lf 65427317907479)) (lf 2056427) (lf 125353386246244))) (node (node (node (lf 1237127) (lf 1053936877918814252) (lf 1237127) (lf 1237127)) (node (lf 1396146124410372118) (lf 138003608223776) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 123710025179345) (lf 936845484885409824) (lf 123710025179345) (lf 123710025179345)) (lf 3350935)) (node (node (lf 14161191059) (lf 1080989262411497526) (lf 14161191059) (lf 14161191059)) (node (lf 98531217821735768159698950) (lf 6124985639985762959368) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355938164705535475786) (lf 7305793455477668479024) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3391859)) (node (node (lf 999903581552459926) (lf 116556286296128) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 6510223433) (lf 8191246156226359771144) (lf 6510223433) (lf 6510223433)) (lf 132506789224625) (lf 119852807700491)) (node (node (lf 26941055131685) (lf 1008926171352268890) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777753) (lf 855774099086278676) (lf 1777753) (lf 1777753)) (lf 25636487262) (lf 125351036895272))) (node (node (node (lf 1400971) (lf 981879284820557868) (lf 1400971) (lf 1400971)) (node (lf 499757) (lf 1130514568553513002) (lf 499757) (lf 499757)) (node (lf 15369789603) (lf 855777398694952996) (lf 15369789603) (lf 15369789603)) (lf 3195211)) (node (node (lf 10256777031044682629126) (lf 116553870278714) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 48933703852041) (lf 7969669054559328321544) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584194605) (lf 1071964476205285444) (lf 7584194605) (lf 7584194605)) (lf 3391869)) (node (node (lf 12013887651) (lf 1035953265466703936) (lf 12013887651) (lf 12013887651)) (node (lf 6107619411) (lf 7231790286609372577804) (lf 6107619411) (lf 6107619411)) (lf 679987) (lf 125351037042699)) (node (node (lf 1062946280693858444) (lf 8855473108646722584676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794139) (lf 8191237155624174780436) (lf 1794139) (lf 1794139)) (lf 3211529) (lf 117653516124200))))) (node (node (node (node (node (lf 286731) (lf 1008922871206674472) (lf 286731) (lf 286731)) (node (lf 3154468903) (lf 1053968764695822438) (lf 3154468903) (lf 3154468903)) (node (lf 1558295504352788506) (lf 1044943975133790228) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211535)) (node (node (lf 79174300680324) (lf 8634103141776224976940) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819218590) (lf 138001461411888) (lf 12819218590) (lf 12819218590)) (node (lf 15772442787) (lf 7969786163542802956324) (lf 15772442787) (lf 15772442787)) (lf 3178833)) (node (node (lf 1237141) (lf 131948912115770) (lf 1237141) (lf 1237141)) (node (lf 58829979639883) (lf 7305604282303086018568) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726117) (lf 127556637933638) (lf 15906726117) (lf 15906726117)) (lf 3539325)) (node (node (lf 55528357437477) (lf 126451891093568) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698602707) (lf 6272586616372495335436) (lf 14698602707) (lf 14698602707)) (lf 2023603) (lf 9060679752))) (node (node (node (lf 1335443) (lf 128650914381864) (lf 1335443) (lf 1335443)) (node (lf 35737416622121) (lf 1130488178260787212) (lf 35737416622121) (lf 35737416622121)) (node (lf 1826911) (lf 7674737329858134196246) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 1695883) (lf 8053588022) (lf 1695883) (lf 1695883)) (node (lf 15235326147) (lf 130854635348078) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 7305703377987562766374) (lf 1892455) (lf 1892455)) (lf 3539291)) (node (node (lf 119857170497674) (lf 1053965465221333050) (lf 119857170497674) (lf 119857170497674)) (node (lf 1495254455284219972) (lf 7231871349203642138632) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 132507192090799) (lf 1044953873959813188) (lf 132507192090799) (lf 132507192090799)) (lf 128649974317063)) (node (node (lf 56628540153895) (lf 123153356161096) (lf 56628540153895) (lf 56628540153895)) (node (lf 990910679573217428) (lf 855780695619272716) (lf 990910679573217428) (lf 990910679573217428)) (lf 974935) (lf 1053962168901124186))) (node (node (node (lf 11074117765) (lf 963864884029161516) (lf 11074117765) (lf 11074117765)) (node (lf 3959873587) (lf 137999044313114) (lf 3959873587) (lf 3959873587)) (node (lf 1004422578034032798) (lf 7674728324857902694426) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3522861)) (node (node (lf 9731940489) (lf 1026938369496236086) (lf 9731940489) (lf 9731940489)) (node (lf 1026937276495052932) (lf 5460866824533992112136) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789404901) (lf 7969903258232626429990) (lf 132506789404901) (lf 132506789404901)) (lf 3441003)) (node (node (lf 2214846487) (lf 125351037042752) (lf 2214846487) (lf 2214846487)) (node (lf 14027448519) (lf 972881982244192264) (lf 14027448519) (lf 14027448519)) (node (lf 141303419363561) (lf 8191327260602071187536) (lf 141303419363561) (lf 141303419363561)) (lf 94566053412871)) (node (node (lf 90067113590792198824411146) (lf 1080980466855444564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311441649815) (lf 7305586274501646270484) (lf 119311441649815) (lf 119311441649815)) (lf 2105595) (lf 131949449314315))) (node (node (node (lf 9740061023700435124228) (lf 8634031084182186917932) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33539064422427) (lf 1130496976098770982) (lf 33539064422427) (lf 33539064422427)) (node (lf 1153045214564942040) (lf 127556502716448) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3506497)) (node (node (lf 5704425491) (lf 131949449314358) (lf 5704425491) (lf 5704425491)) (node (lf 1035945575395639430) (lf 7674512142180183867400) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234498218) (lf 7969885249331675054128) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3252619)) (node (node (lf 1335331) (lf 1053959967663112256) (lf 1335331) (lf 1335331)) (node (lf 132506252353743) (lf 7969930263337716285448) (lf 132506252353743) (lf 132506252353743)) (lf 9445818464107209818288) (lf 9060286528)) (node (node (lf 90671650296583557193433100) (lf 8855473103149164445786) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 66526963769431) (lf 7305658332095684329492) (lf 66526963769431) (lf 66526963769431)) (lf 3252619) (lf 123151745237032)))) (node (node (node (node (lf 548899) (lf 117655797940264) (lf 548899) (lf 548899)) (node (lf 11879702695) (lf 1130480481410842632) (lf 11879702695) (lf 11879702695)) (node (lf 121510733373595) (lf 1044949472692011028) (lf 121510733373595) (lf 121510733373595)) (lf 3326223)) (node (node (lf 253969) (lf 8855491092258906521644) (lf 253969) (lf 253969)) (node (lf 175926223011872) (lf 1130517867491098672) (lf 175926223011872) (lf 175926223011872)) (node (lf 13134604257418382426148) (lf 127556100849700) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391829)) (node (node (lf 1777813) (lf 1080980466318344250) (lf 1777813) (lf 1777813)) (node (lf 1053962173398212802) (lf 792708304429383688) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906676909) (lf 127557309022288) (lf 15906676909) (lf 15906676909)) (lf 3441023)) (node (node (lf 10773348923200854310916) (lf 1008922871206674504) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698569875) (lf 747674506507845644) (lf 14698569875) (lf 14698569875)) (lf 1859795) (lf 981901276059746388))) (node (node (node (lf 872488965) (lf 1053936877918666796) (lf 872488965) (lf 872488965)) (node (lf 62126769446957) (lf 1130494775330652172) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510338079) (lf 1044949472826228758) (lf 6510338079) (lf 6510338079)) (lf 3211559)) (node (node (lf 1433759) (lf 123151745351734) (lf 1433759) (lf 1433759)) (node (lf 14161633475) (lf 1130517868967493702) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643239) (lf 1044931881713664038) (lf 128108608643239) (lf 128108608643239)) (lf 3440993)) (node (node (lf 1812111373) (lf 1080989262411497530) (lf 1812111373) (lf 1812111373)) (node (lf 1695823) (lf 1044926382142177288) (lf 1695823) (lf 1695823)) (node (lf 1080995317913796782) (lf 8781560015069509140550) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 9060679720)) (node (node (lf 126455045701766) (lf 128650914381896) (lf 126455045701766) (lf 126455045701766)) (node (lf 1761367) (lf 8781442889593360089100) (lf 1761367) (lf 1761367)) (lf 7986667575) (lf 1026943869403299936))) (node (node (node (lf 13221798021) (lf 1035922479140831276) (lf 13221798021) (lf 13221798021)) (node (lf 1466515) (lf 1130517866014703642) (lf 1466515) (lf 1466515)) (node (lf 53332689952801) (lf 792723697592205344) (lf 53332689952801) (lf 53332689952801)) (lf 3424567)) (node (node (lf 14026940553) (lf 1026940568519524406) (lf 14026940553) (lf 14026940553)) (node (lf 47833655337027) (lf 7305541231908302716936) (lf 47833655337027) (lf 47833655337027)) (node (lf 16108036324) (lf 1044953871946547238) (lf 16108036324) (lf 16108036324)) (lf 3285391)) (node (node (lf 6375596055) (lf 963886874261880896) (lf 6375596055) (lf 6375596055)) (node (lf 14966972619) (lf 7969876220142187741192) (lf 14966972619) (lf 14966972619)) (lf 141303419363505) (lf 117656804573238)) (node (node (lf 129204227498147) (lf 1008923972329013334) (lf 129204227498147) (lf 129204227498147)) (node (lf 135804116066455) (lf 855768601528057876) (lf 135804116066455) (lf 135804116066455)) (lf 2105565) (lf 94562832187432))) (node (node (node (lf 79174032212100) (lf 8634040091381441675308) (lf 79174032212100) (lf 79174032212100)) (node (lf 1414163272302936090) (lf 1130514568285077542) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1859683) (lf 1071965570347876384) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 14295408787) (lf 119852807749690) (lf 14295408787) (lf 14295408787)) (node (lf 40136939708425) (lf 675614713043927048) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 7969903263730184568880) (lf 1941613) (lf 1941613)) (lf 3449251)) (node (node (lf 11208532131) (lf 1026940568519524416) (lf 11208532131) (lf 11208532131)) (node (lf 131955422773392) (lf 8191327221019652587528) (lf 131955422773392) (lf 131955422773392)) (lf 958563) (lf 8053587979)) (node (node (lf 90673421238059478307602444) (lf 1080983765390327898) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 66526426865737) (lf 7305703368091958116372) (lf 66526426865737) (lf 66526426865737)) (lf 3350935) (lf 4832362536)))) (node (node (node (node (lf 1204357) (lf 1026943867054456872) (lf 1204357) (lf 1204357)) (node (lf 12819226795) (lf 138001461084168) (lf 12819226795) (lf 12819226795)) (node (lf 9224371956933029675210) (lf 891795194289324054) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211543)) (node (node (lf 81605370723245044590002182) (lf 4832313398) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 5033730115) (lf 138001998397510) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425509) (lf 7674737337554715590692) (lf 128108474425509) (lf 128108474425509)) (lf 3539285)) (node (node (lf 6107160603) (lf 117655797940282) (lf 6107160603) (lf 6107160603)) (node (lf 1053962173196812426) (lf 972852292208558088) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211047) (lf 7969885260326791331908) (lf 7584211047) (lf 7584211047)) (lf 9060024331)) (node (node (lf 11611185285) (lf 1035945568885194824) (lf 11611185285) (lf 11611185285)) (node (lf 12544308436063486623764) (lf 855774098549407756) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 991349) (lf 116556286296075))) (node (node (node (lf 2483134469) (lf 94562832302124) (lf 2483134469) (lf 2483134469)) (node (lf 132503030849709) (lf 138001461116940) (lf 132503030849709) (lf 132503030849709)) (node (lf 105784551419033653416149022) (lf 891797393312579610) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3457321)) (node (node (lf 1140957193) (lf 8053653558) (lf 1140957193) (lf 1140957193)) (node (lf 6778593349) (lf 1130517869235929162) (lf 6778593349) (lf 6778593349)) (node (lf 128108608413863) (lf 7674728331454972461094) (lf 128108608413863) (lf 128108608413863)) (lf 3391845)) (node (node (lf 4093911061) (lf 126451891093562) (lf 4093911061) (lf 4093911061)) (node (lf 7449747535) (lf 7231916385199915925512) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 8781587036667273412678) (lf 1974385) (lf 1974385)) (lf 94562295316491)) (node (node (lf 22542605918217) (lf 981901275053113428) (lf 22542605918217) (lf 22542605918217)) (node (lf 52232641470535) (lf 7305793435686459179020) (lf 52232641470535) (lf 52232641470535)) (lf 206716307161204) (lf 123153356161035))) (node (node (node (lf 319495) (lf 963864884029227052) (lf 319495) (lf 319495)) (node (lf 11946721428) (lf 96764875374624) (lf 11946721428) (lf 11946721428)) (node (lf 1585320401054597152) (lf 936839987327189024) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440955)) (node (node (lf 1812127763) (lf 1053965465221333046) (lf 1812127763) (lf 1812127763)) (node (lf 98530627489893313900199942) (lf 5534689829625983565832) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076801067) (lf 8781541985277836836906) (lf 61030076801067) (lf 61030076801067)) (lf 3457393)) (node (node (lf 12819095703) (lf 1035944469373550656) (lf 12819095703) (lf 12819095703)) (node (lf 16040845519) (lf 7453376393276635529224) (lf 16040845519) (lf 16040845519)) (lf 132507057660081) (lf 9060286522)) (node (node (lf 1053936882281627786) (lf 1080981566367072342) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 9076770979996205891734) (lf 104463537012756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 210014640652382) (lf 1080958476085461032))) (node (node (node (lf 614411) (lf 8412697176895033917484) (lf 614411) (lf 614411)) (node (lf 499771) (lf 1130500274902138922) (lf 499771) (lf 499771)) (node (lf 15504023779) (lf 7674593222366639472676) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 14295408773) (lf 128649974513722) (lf 14295408773) (lf 14295408773)) (node (lf 48933703852101) (lf 7231799291609604079624) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742765) (lf 891820491110137924) (lf 7315742765) (lf 7315742765)) (lf 3187075)) (node (node (lf 11476983971) (lf 1026943867054456896) (lf 11476983971) (lf 11476983971)) (node (lf 1728595) (lf 6051198665889813790732) (lf 1728595) (lf 1728595)) (lf 974899) (lf 123154362794056)) (node (node (lf 1062946280693907620) (lf 1035951067651424352) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101272279) (lf 7305793440084505690132) (lf 15101272279) (lf 15101272279)) (lf 3547567) (lf 128649974513704)))) (node (node (node (node (lf 1335431) (lf 125352379449384) (lf 1335431) (lf 1335431)) (node (lf 16040583343) (lf 1130517864806744072) (lf 16040583343) (lf 16040583343)) (node (lf 15101305051) (lf 7305703369191469744150) (lf 15101305051) (lf 15101305051)) (lf 3195163)) (node (node (lf 1433745) (lf 4832362550) (lf 1433745) (lf 1433745)) (node (lf 6644392003) (lf 118760007442520) (lf 6644392003) (lf 6644392003)) (node (lf 1062977070778040516) (lf 7969930278730879074340) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3359067)) (node (node (lf 85232590957989897410068490) (lf 1053962166686400570) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5436432397) (lf 7674584199774221926408) (lf 5436432397) (lf 5436432397)) (node (lf 7449927759) (lf 7969930296323065118788) (lf 7449927759) (lf 7449927759)) (lf 9060286504)) (node (node (lf 1026915284114751620) (lf 1053962166686400584) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510599237829) (lf 7453232280287582666764) (lf 121510599237829) (lf 121510599237829)) (lf 8121147495) (lf 117655797940235))) (node (node (node (lf 10000343173) (lf 1080958476085575724) (lf 10000343173) (lf 10000343173)) (node (lf 1080961229026328720) (lf 138001461182484) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1008928926708973774) (lf 891817190159335450) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3309867)) (node (node (lf 5435957257) (lf 1053958868151468086) (lf 5435957257) (lf 5435957257)) (node (lf 125908377182341) (lf 138004280246352) (lf 125908377182341) (lf 125908377182341)) (node (lf 8781695141208057757862) (lf 7969885243834116915238) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359079)) (node (node (lf 1279055281267048460) (lf 116553870278720) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 6375989319) (lf 1044931879700398088) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792662171696) (lf 1044957172628963398) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1026915282369413164)) (node (node (lf 1333091880732491784) (lf 8634103163766457532500) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 103367511432038939215151174) (lf 1044946173620207628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056411) (lf 125352379449355))) (node (node (node (lf 1368199) (lf 1080958476085690412) (lf 1368199) (lf 1368199)) (node (lf 1396180759362289702) (lf 1130494776941264932) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 141302345490641) (lf 107764890763296) (lf 141302345490641) (lf 141302345490641)) (lf 3375425)) (node (node (lf 10403111059) (lf 125352379449398) (lf 10403111059) (lf 10403111059)) (node (lf 127008023044291) (lf 6493920521460625080328) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411962059) (lf 7674728336952530599984) (lf 131407411962059) (lf 131407411962059)) (lf 3424627)) (node (node (lf 4362346527) (lf 981902372551442496) (lf 4362346527) (lf 4362346527)) (node (lf 7583965257) (lf 1044943974328483848) (lf 7583965257) (lf 7583965257)) (lf 141303419117745) (lf 125351036928011)) (node (node (lf 26941055131661) (lf 8634103167064992415834) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287348821) (lf 7305649324896429572116) (lf 53332287348821) (lf 53332287348821)) (lf 17248952545) (lf 128649974431784))) (node (node (node (lf 1663115) (lf 8412724198492798189612) (lf 1663115) (lf 1663115)) (node (lf 12819218590) (lf 1130517867088445482) (lf 12819218590) (lf 12819218590)) (node (lf 15772475619) (lf 8781415881189735350308) (lf 15772475619) (lf 15772475619)) (lf 3244363)) (node (node (lf 84023517546408279781031942) (lf 117653516124218) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12101460473106039095364) (lf 1044917586049024008) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 893029) (lf 909835989131280454) (lf 893029) (lf 893029)) (lf 3416479)) (node (node (lf 15235113123) (lf 1053967664244621376) (lf 15235113123) (lf 15235113123)) (node (lf 14430150867) (lf 7305577262904345001996) (lf 14430150867) (lf 14430150867)) (lf 13651122103079349665842) (lf 126452897726536)) (node (node (lf 1433647) (lf 1035953266674679908) (lf 1433647) (lf 1433647)) (node (lf 52232909840411) (lf 1044942875622146068) (lf 52232909840411) (lf 52232909840411)) (lf 3227913) (lf 125351037042728))))))
set_option maxRecDepth 524288 in
private def p23714 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x372603c80c903ea38226dfc7290cc5360e0bb821503b1245610781aa919316dc3fbc5c50dd61bfc37e46378db218da3f5c017024d1d4e2a885328beb17d434a4653836a298207fc5bf0b7a03fc48f858b05021c9c50680f912761a84374870b0e1236f42138431085224546c183f7124d03fe2de80ff0ca62292350c59d0b6d194e07f82810e4e03e450685a90b7a262c32984271b7a1fac38446538b7e16f44b885810b162a8c218842912ce37244bc45b98e1a092e37f86a081ff09cc1408727141a03e407f824704da194c32d870b0cd61ba438a824b0b711bb6119828c8b7336dc2de85bf13da16042c58427086210a44ea8dc913f1092e2d185b681ff16f42df88d10ea603fc140872701f2283413985810b1623942ce87f704da09bc0b6824b1b7e198c33486ef0cd61bb438a85b91b7a0f74213843107aa23226dfc055051a0a3c1148227028e072407d863b9bda18ea3fbc59d0502283432987eb8e161ba42db47df9b0a194c3858dbe8e531bbc376460d8c1a025a393ca4b0d1f04a452243bd8dfe1a3a07fc2810b7a03fc11187f70b7a1fac13983bd0b7a1fac13985f881ff296c5258a0d0b7a1fac54387f7051603fc0ed8e1f14f207843ef86530e161bec6eb40ff950e0a2c0608a4b025229140a385bf0b7a20443948e2b14f2080470c8a3f01aa1f7c32d87270cd61c5407f47df8b7a1fac1decd850fbd03fe2ec85dd0b520ef421980fe9c5716f43f581c104de196c33587150e4e17642d487de8e4f196c33587150d4e194c38586fb0b7e16f4408872706860cf42ed857508111c9e10285bd141a1fac39487271ba214e46eb4e2986322a62713c1d914f117e614685f90ca538962d3842b0bb5388e70a8a989c432a6419e8aa89c3f01ec2de81d703aa009c0578dc29c3b059c0eb412982a204a270cc07b0b7e386270dc07b0b7e00c451f8e1981b2049a6c2c24704d9295638587091b79292652484d91499291e020806e947b36145094a3b8402080c5334a25947a28ec512812b144d28ee09a812d147528f651e8a47025e28aa521c14314aa05140a38a490252290a6eec1c9012e377431c45ff8dce17fa708c0570372384207fc055012e37ac07f4e178e16194a70ac5bf0b7a384e03f83149c2300c40334e0f94de12a45564dd19ba208d26bac57f0b8a35d436d4e0d8bb6382e2e28d750e11382602380848c5f01d402b816b1c02072431786f90c7137e61a98df89c0f01240444dff80f200f40424de98b7a14544994a15868a37fa33bc33d06822ab22f7c677012e17bc30745e78c12025a062c0c5040a16fc50f8a4914f629fc50a83410a76279c49a811d0bc7025c30286090bc6179c2fd86711bd201aa702c6e70ce1380e02b805914d938060b581a89bff01e46fec5bf0b7a0c526fdc29907760b726fcc5bf1bef0f2c223412980f604a26facdab156137ce06b85ea9be301046c74def80fe0d1405a45eb8bd6025a6f6c6e70c3137ae30c86e70c1117ae2f5860a9bd3000c16c4a1f80e601d452440c5818a02f450f4de78dee18526f2c055006602ec6f1c0671b9f025c6e785fa9bc3017c0d545eb8bd6186c07d4ddf8dee18b26eec6f90c0d376e2df812580f604926ecc09d0475184637c86109baf09cc2e24dd58dfe1b122f6c635012e17b430641298b7e04a26e9c07b0253037c0944dd1812e19246e7c6f70c0937362df85bd067e0cec6e5cab51b562af26e4c3f707a9371e04e809f05111b5e02f821b02de06b22f9c5f30dad35862ce85d91ac216d26e2c0431af9370e2df8d6380f604a2141c59d1ac50a0614180af050137062de821f0a6a194605882848bef17dc328417982f205ec2ca45f58bea1bca6dfc65f051d36f62ce85da8be31bb42f88663051936ee2d582d5077d199e35885f50cce0a3a6dcc173005917e62fc865e9b6f16a42ed4db58cbe192e385864a8dbf1b7c2bf46918dde1a4232cc6a50d6619626d9c68d0d3f1c2c34f46af877e1a3434cc70b0d31150e2a185d286eb114c37686ef0d5d0dae1b580a106e936c62d4825e9b5f166c1f08379072936b600b8029058536261548d889b5701fc1a682a9063136a604e80a10885369e1788b5e9b4b018417285b105c5368e3398da18d9e186a6cfc0a7015a00b26cec599092605d62e286b90dde1c020b9c17302ea16521e9c5b107a601841a682e49b3701841a682e29b3315842b582131b2f0d5c05a4d958b06163c1ea4d9380b63646066806e9b1f016c0374d8d8cda362e37b86869b1301fc1a683109b0716041ea8d8287b30f642c283d29b0f117c22d85d29b0b28741ff8a209b0716f448a4d8187aa0f4c2d88d7e9af701fc1518d7a9aff0d1c220c06105420b9221fc441016210fa6bec05b019e01ba6bdc345062135e62e2828d0dfa1bfc3304d77833a06540164d758e161bea6b9c21903a935c60bb81d09adf165c2db848f1adb1bac35bc6ff0d6d35ae2e286450db21c0a6b4c43308120cf42eb4d67860a101a6b2c5970b3a13142888d638b6e17646b0c6e91abf1c2c3844d5d8b2e168c2dc4d5b84f609dc47c4d5987060e140164d5789fa08bc2a04d55848e354e139826a836705dc10a81b29aa335441f383e9128935464a083f112c123166a888ab07e223126a8c3e707d222ba6a7c96b12f60f944a64d4d845e13f40f441bd834e06f22dac5970b69) (q (ReplayFast.packedGroup 6 0x14ec6e84a2b840a082c53440c580a6018c53b8a67037212a4062402f805e17be71a828114f100be2f183571b160d3c19780b300e606ac0298e6f063e00bc71b8a67041629fc52185ee805f00bc0a28a2a945f0a1453c402f8bc60d5c6c5834f065e28c4517820b005d39fe02f820f0169297e2c485810b7a297a532c21d14ca14ca25bc21d096d2ace2de821d096e14d425a8ab29ce7083c2de84b70a66152c5594e7180a6129c2f681b915212afe2de85330aa2152c55f4ab985ea0bcc55c845d156d29ce224836494cb14d425a856a8d8b1b1437f8a638e1a175a52fc2130a6614d42a584c0831301fc0c4431580fe16fc2de8189869e0c5208cc07300a6025c30486e70ce206ac2df8299023229a40c480b3088e110c1d782d705ea0bcc516ca7308ba29c20c4c07d0c0a1bdc31485bd03aa07640ed816702e2297c01981bb0311046614c807d00a6025c30486e70ce206ac2df85bd09520b6416e83af088e02cc1a481d9151e059c738402f80fa01cc02980970bc606ac2de820d1c6638dc0ec801f02ce00bc181811915590c0e2e585bf0b8e0d4c2238443016a0f0c068846c8233181c37c85e500e6014c5318033060500be0398053012e181c37c85e5005e00cc5168a6f05320462516c053095206dc2f6402f8c0e1be42f2807300a629945168299005e046253fc1ab00a616fc14c84a905ba0b641d78a7f14fb0d242234a7b94fa2ab453d83311b062aba53ec2cd06720ccc53e8d83156d39b610c8a749c93171c2e485bd043214cc29a84b31cc215aa71fc5c70b9216f41ad853b0ace146c49c4e37841a38da2f1c5e305022a8a6fec1ab1c610c0e1818119823200422f1c5e3016e02fc1408e488bc7178c6fe8e731b16082403f8e3f029a01cc02985bf0b7a025c30486e70ce20a0472a8e6d153a39f61a283149cf70a1454b4e7983560a145354e6780fe16fc2de8e669cef0a2454e4e67868a034473383189cdb014c179807f0b7e16f421882d705260c5a2f1c1ab0bc638d453c821b84360a222f1cdfd1b1639cc03f8e3f029a01cc2df85bd1cda39dc05981ff042e083418c8e5514d62a1c15184a9017a06e42f18a929cef39b473985bf0b7a01fc73b4e6d94f239b4739807f0b7e16f405983149cef076401583169ce70ffc7354e6986a238526fecdfd1cd239ca16cc33100a60a6416c4e7580a60b6617982d89ce737f45518e6d83560a22703c1db1c0d37f6736821f016602941ff8dfc9cbb397404b45e385de178a738c1b90bd939b61ff85bf0b7a39b470981ab1cdf0a1454c4e6d86a239ae1408a989cc316f403e81d9003e17242de807d03aa076405a81711cc139a610f8aa29ccf008405a4e659c262a62731c21f0511398606581fc9cbf01f42de821903b200ac2df83510631360e1a585890b0216f403e8d83043214cc29a85490981397630485ff00d5396e2de8533096e2a242a88aae9c932a8c54e8a3707fe392272ccdab1c41395e3078096955339341048a97096e2aa26e5c5bf0b7a372a72ac5bf0b7a2a5c5518dab07fe2a62729ca7904122aa2721c3191c860a8c5494a5180a603f2524c0ff14922942728c4d90611390e30486e70ce20a4c015805305de390c16c4d8b85022aa2562c44f1b1529765628a5c896f16f425b4e4f9c2a2ab22f1c0530bc519de33b8ab506722af26e7cdcf1545393671a8a789c97181404b4e49942a2a62723c68f14f139166e88a7903ba2982548ca9109662a22720c5bf0b7a0cec19f8a991c5336ac54b4df59552082c5354abb9bea2aea713c12d146d386e03983430b7e16f45358a81141a2a641ff8e1989b2247c0e4830904ce09a42ea8e188bdb17b40d44e198a060a7414f8d749b9f05645224dcd89b229e2562c15b14b506ae0d5828114b51b7637f86dd0afd2b0e18f8a98958315741204ab180a606dc019806683570a040d54a839b9e01b2540c0af014616f40b3816b1c4d06ae0d58a4b013a028c095812d147e28dc022808694eb129c29a468f84022a1a25cc0b1015e16f419c833d15622b0c25bc4b90a6906ae25b81551c3629d471a8a81022a03fc05880af0152028c2df85bd03562b040158e4106322b0c26c8aba896f386c0a98a6b016202bc05185bf0b7a12dc19d8343067e373429a84b9062a2ab225bce350d1e054c25b86710ce61b9c36786090c3629e470c82091552390455244b7896e054c05880af0152028c2df85bd035600ac71444b79c6a1a3c08a80ff015e02a40298ac509b206c454184a7096e37ec53d4ac58d1e02bc05480530362129c6fd8e45156a12dc5624e45897239045594e43894e06b2720c0b1015e16f425a85349c7f0d0c6e64e1b822a03fc0a9868f1c3606e40db8a8714c22a947198a790162027405780a30b7e16f4120854b1552136471ec31515311a3e0a9868e9c37054c05780a300a616fc2de8e1b14b602ec03385fb0dee181430a8e19040e29e471dc1d9004e049a70cc15314b602ec0aa8aa30286014c2df85bd1c3228fc06a80fd07762a5c6d58a9900ee0cec04b4dfd9bfa2a6231fc6ab0c7d38e610985349c6705c47194e3780f216f40f981d49b17025c1b28d8b0c0938d603e8d829c6716f403e81f103ad38c610882848d43165c350429184f208a41484e2f845208ac4c44e2d84e60a32715c20d03b1360e2de8d829c3f1c346ebc6ff0ca9) (ReplayFast.packedGroup 6 0x18e433e85e3001a003c14e829f023e09dc1838a7904d213640e485d50a0635d231ec31f146d178e7288a79060f0c7c71b8a36800716f42df8dab1532014c1498003052e01ac54981b7154a298424e804f058907fe011807300a616fc2c485810b7a0b3419982f303fe297c6fa84c5154629ac6c5814d0952025c4f286050c12145437b86e70d0e19c41b2842b04370b3416b82db05260a645338e0f157907fe1798333059a008c03980530b7e16242c085bd154629ac0a681ff1b1637d426284a9012e279430286090a2a1bdc37386870ce20d9421582da83ff02cc199807300a616f41a88a99018a0b64253852f0233152c55240c58ce21b9c3048097063e081c017ca371c6e29e2011c1ab004602ec05e8a5b1c622962011c1ab0232086c06281191c6a008c01785bf0b7a2a5c6d584b71c8e38843f440c58502088c0178023023203141078e5b1c2a38840ff4119850204620e5c0d714a1046608c8511004616fc2de8a971cb2208208ccd8b023219d46c541198bc600bc2df81ab088e110c08c8023075e01cc2de8a6b152e2a1c52d8dab1bf2392451d81451532291453c87e9060e035c0b58a510c361b3c31e811b039504662e585c70b7a297c10983c30a66154423640c5804600bc06281191b160cdc49a8281150e08143f44935835603141078289005e008c06281191b160cdc0ffcaa90fd104660d5821d096e39ea062c35b004616fc2f181ab005e110c22385cb0b8e07fc6c58337104238c4062835b0b8e17242b385890b0216f45368a89098a06e429d8118904337d43f4c0230bc616fc0d5802f088e0ebc03980530d132a5c6fc8a4501ae052c307c0971bd603f20ffc35b004600bc2f185c70b9216f428c860f03fe14cc29a856b09662a441018a6c8c1f178c0178519004616fc2de8675152e183c6d58331153119d60d58e628c1f008c2f185bf035600bc223807300a629ac54b8a87037237e41e18a451542052c17e8a828a330d6c2df81ab0886111c2e585c714be03161e1846c8047178c2df81ab005e111c1d7844300e6014c01180c50a3219d46c5828106822a1c3078a5b040a0bd40a280970c0a182437b86e70bf619c4034800305ad19d60d585bd043a14d425a8e63154914660628023059a00bc2f1807300a616242c085191b1613141a08821145619c43738609012e051408e8a5914a612a40dc87e88a3300bc1668023018a19d428c83390b7e16f434480a5043e38f2344c2cd035616242c085bd0a6614d426085491ced19d62c485810b7a07fc2998535098215245388203151d146606285e30b7e06ac01784430a320bd4731860f953a11745504519818a008c16685e30b7e06ac0178447075e01cc0298519012e181430486f70dce17ec33882d70526000c14c8a6700d62a2c0dc8a6e8a33051408e8a590a32087c52d45198b1216042de85330a6a13042a487e5037229c2062c0230b7e178c0d5802f0886112422383af00e6014c19982f3018a38d41878d8b050229e454382090a760d94344868b0dce1974338860f05b6025c08e8e3e861f087449a40c585e60ccc01185bf0bc606ac01784430892111c1d7807300a6045c6c58a2b0a32047404b80c5061d14662c082cd0b1213145188a42822f0bcc1998053126a07fc10f821914f229ac543816b0372045c16b82930532299c54c41178b7a19b433a86f70d561a1c31a8365035214dc253852c80470b342df85e3035600bc221844700e6014c08b8e15041e14645168d8b0cee28bc1048a69012e008c7374a69828a0a2452d40238532083c02f83af0356014c2e585c70c121b9c33882d705ba0bbc25381ad0032008c0158e7f01a211b455583f3058528be71a8a2e945b083c55f4519822e083c0d5802f1c2a39bc029802f0bc616fc0d58447075e110c2248117041e0bcc49a8d8b066601cc2de829905ae19b433886f70dce1a1c3048365060a146404b811d120924d619985bd0a6614d429b85ef894e24d208bc2cd005e297c6c5834100e606ac2f78a2d00a6178c41086710dce182408b809690430d0416685bf0356111c1d7844300a62084149829914ce383c55c82da94cf16fc2de831980fe0c62516c1ff050a37d2410c3410b7e06ac22383af0886014c16b82dd05ea12a451645ef859a00bc52f8d8b068216fc2f181ab088e0ebc039805305e617bc18788210952299c1048097028a294a410c053005e178c2df81ab088e0ebc2218449059a297c6c582f30bde0c3c1a085810b12131403988211485299e16685bf0b7a383c254807f0632299c0158e2a94870d046f4893585b636341b2430f86820b342df85bd0c121b9c33882d705b60a4c1878e0e8bdf0bcc166802f14be362c1a085810b1213142df85e30356110c2248447075e01cc029829905ae19b433886f70dce1a1c30483650bde208608e809703fe082c73c45ef8a6e145c49a41199042146c412402f835602cc2f183531cf606ac05985e3069200bc73b40c58c121b9c33886050dee1a1c17980530b7e0a6416c82d709520ebc534843f0a7629ca017c5e3069e39ac08d85e306ae362c01782f30b7a1364482402f8bde178c1ab83490b8e1724017856705e6362c1a78353065e02cc05381150b1216042de84c5018a07540ed8119023a24d4518c4a91c7e29a249acde912690466515807300a604645458a6f0372))) (q (ReplayFast.packedGroup 6 0x362c22384430a76045c1d784490bdd002e036829b1c6a394c011800306b6171c2e4856700162a1a14dc35b0006171c2e4806d0ace0b3401185890b0213146c58a87022f14ec18e406d820a0bcc1ad8003004616fc2e385c90b7a1444036821f0a6614d42b584c7133a268c2cc828280db000c1ad8105038a06ac2df806d078e111c22183af0892045a0e2c5c70b9216f4532406d85e6000c0398053038a1a3c04b86050dee17ec08f8a6b037201b20e2c11f038a080c53541c5820a01cc02985bd012e29e472f821914ea0b6208fc003150d04161ad8003004616fc2e385c90b7a041471a81c50502159c543811f078e362c53c834f0a76071e54c84d913d5047e0118003020a38d40e2828106b6171c2e48567150e394c005c2f300e6014c2df85bd012e181430386090dee1be437385fb0c3e18e43388a79001609a41338d8b141a14ec4f584d709a6146c73a82db0b4e0a6c6ba400b804601cc02985bf023e2484000800b00d608ac0e341c5816606ac1ab830f016606ac142835106ae02cc179800300e6014c2de81c50d1e025c30282d90dee129c343852f0a6e0d9455186090dce19c4179805315320a6421582d6838b3934082c2cd06b6000c01185890b02171c2e481050ace13146c5831d0a760714543431d8b7e16f44f5851b13cd041605981ab06ae0414187c285078d041605981ab051204120e2c1ab01660a22082c0b3014e0bcc001807300a616f40828a7903b205c45358a8714c2080c0dc80331cb904161a880a10166029c001807300a616f4347809705b2129c297853714d62a64543831f063606e46e88a371c0e2a4a001c023035616fc2de82230006017c1078105065e071418e8e5b1b160cf418780d1016a14743d3431d838a0cbc10782cd06720c3c73383070ced0c3e70a8ab6838b0cbc19983370662372c25b8e4e820b000c10781ab14d2000c10781ab051207140828003041e017c111802303560c0c72d8a9d1b160344733830f01690c0e54e8347152d0a761a58355155d0716001820f03560a240828003041e38d401180730356014c0e28abf053907160828003041e38d401180730356014c0e2829d9ca6025c30386f90cfa29e454e8d8b1cce0a7c54c41c586962a72082c003041e06ac5348003041e06ac14481050006083c02f8023035616fc2de81c5053a2acc6c58aa3152e36ac181830f8a322a6214ec07300a60414001820f038a2aa404b86070df219f471a80230b7e16f41878a0d14f2362c54b8dab053a2a62187c1051ce6000a0e2c105000638d4011807300a607141878e53012e181c37c867d14f2362c14f8e22861f000c55182f30356014c2df844708860ebc224830e838b0414001820f1c6a017c011807300a616fc2de81c51ca6025c30386f90cfa29e46c5829f153201fc72141c585e60414001820f1c6a008c03980530b7a14cc29b81c514b50b8e5618a36838b109c0e28ac4820b000c10781ab0512041214fc2991ca10416082829f078e0d4c54b429f820a000c71a82e31ca6008c03980530b7e16f404b86070df219f45068a79152e362c6d5835315322a8c14ec4d90bc6247c14e829f04d2099c2ea831d1ae904161718003004601cc0d5805305e619b40a583c71b1629141a78a990532178c33f86e70ce20412336c0031c6a0b8c729802300e6014c04b866d0c0e1be433e8aa31b160d3c54c82990bc519b617982e30006008c03981ab00a6025c30486e70ce2362c0828427059a16fc2c085bd0b160f6c52283bb1392146c16d4105841e017c48a81b1004e129c08283af05b50b8e1ab8355078e0b8c54b43c7829a2a8a0e2c35b0b96171c227846903890b8e1a8835705c6296a08cc11904810b8e1ad80031c6a008c03980530b96171c23482e3012e07142278aa2838b16fc2de891913b2071453c42e38006083c02f82d9094e06c216cc6090dce19c416c8a98800706ac71880028397165c1414003804606ac2df85bd00062a7406881cb065e0c1c71083c71c51072e0018a9d01a2008c03981ab00a616fc1718aa314b60d240a28307088e37d41e383af012e2a5c3048df90dce291430c81ca85c7000c54e80d1141a29ac01180730356014c2df85bd029a0b8c1838df51b16025c30386f90c7219f41e38a9700c236ac54c8519016a083453c816b1c3114662df85bd00fa37343d343c79b1629ac2df85890b0216f416684a9098a1e8c3d289e5123a02d428a820d13ce29e411b81c310f10c1e2de82130ea50b8e0018a9d14d6008c2df85890b0216f41a3834b152e13146c584a913ca14544f382938aba2a920ffc5bf065e16f470986768007000c0ff832f06660cdc19885191b9507fe5358003004601cc0d580530b7e0a4c22384430a320ebc2248df51b161a242df85890b0216f416682f303fe12a4262866d13ca1bdc28a868706c90a4e011807306a60d5c1a78a971b162a64254829905b2178c10dc66f0df219f20ffc05305e6086a001c02300e6014c2df85bd03fe0c1c4108aa314d62a5c0a680611b562a6449a8df51b16025c30286070c121bdc37c86e70bf619f430c85e30526003400182fd05c62a841d783c701fa291249ac5bd0426046429948218b7e16f419a833115751fa611c80b4860f07fc011807300a616fc2de832f1546283454b814d1b560d5454c8df51b16025c30386f90c3e) (q (ReplayFast.packedGroup 6 0x29e408e811f053629e40018a17019e16fc2e485bd124227ac0e180f910f5047e10180570b7a14dc119852d094e380208eca790006285c06785bf0b9216f447789710386212407ccdf103ed02e652d814500e62a1c060805704062a8c19d80970c161b3c35483ff0a22171c50685cb0b7e2a7423481ab089e25b448c84370516169c2ec87090e1a1c2c37f86fb0caa02e46aa88cc817313542e24089888611240b2406b83b60222017c60b012d007e221844707ee11b2007ca4b001e00bc00f403785c62a72017c09d02cd007e039800f028602c47018a5f0cee37d454c8a6b1b162a5c54082990952007c52280d700d6136453c802f1c66298401b80110bca1be4303866f012e37ec05c8a5c80d7160453580b114be362c54b84a90b1213142de811e803f02c452f8d8b01f2373c52d83ff00d61364096802e801f003c2de807d041a07640018a17019a007c00c806e80db03441a480b4801f16242c085bd001e01b4524814b078e2a645358a791b1629146fc84d9098a2a5c03584a9023a24ca036ca4b02960f1c5228df900d9003e001800f00c2285c066811682cf000c50b8061022f01bc01f803d1449003e53c800f149216042c485bd098a059c54c40c5807a01ba007ca4b0426003c2de80c506aa14d42598aa4818b002c2c08a1f0b7e162c7018a5f00da0cbc1ed8a9914d62a5c5518a45153a0a641dd83ff1186202c0d382dd02320312007c00f1492025452d81171c4d06ae5518a5b0b9616fc2e385bd08d22a7422789d882cf29ac54b8d8b0952136408fc06b023624ca04ac003142d003e005821300ba000c08f8a13149e033404a800f0169047e04a8a5f1bf2047c00181091441047e6fc82cd1caa002c2e385cb1bf211a4109805d000616fc50b8a9d14b6033422787a10169046654e80c314b5045e01e80cd00ba01ba082ca79040e29aa04ac0a104260462049c6cf0c2501b61ab8a5e80070a040014065865e0ce425b8a9680470ee41db8d748007000c0d58ddb1495003e03d807900fe289c18f8a4c80170d2c1834003800602ec05e8a591bfa003c0118003016e02fc0058a9d0b7e16f451b8d8b142a2a6426c8811001e002c6c58023000602dc05f8a9d146e285454c84d90b7e16f4032899e80d729ac6c585bf0b1216042de84c5152e12a44f2400f800602f45438003016e00ba005c003017a002c1a58307150d002e00180bf1539000e140800b000616fc2de800e8007002c1978003096e39a454b83391531000e08b811f0006002c0498095065e06ac02985bf00d639045358aa3152e06e422383cb075e291406b8a510c2a186c37b86cf0bf618cc0338e01006a129c0b3406b80160cbc2df85bd06723992001c00b0b7e16f4001800f9b160cf408281fe8007002c00181ab14f20cbc72f8e4914f5002e140806d0016000c011807300a616fc2de82db00d638d472380970c0e1be431c867d038e0a5c16c8a9d1b162a5c6d58a990a321364728800f0392076c0ef8a370196022a16cc297038e002c16d807300a6000c0358e351c8e025c30386f90cfa008c2df85bd153a362c14f8a99053b01fc73e42979c9a01aa0e3c00b00d616f410e8a9d069614d425a8aa480d7002c16d806d004601cc02985bf0b7a071c6fa80970c0e182437c86e70cfa18c414e806b153a2a5c5358d8b1b5606e454c8e011ca2129c14b81679afe2a4a035c29d00160b6c0398053038e37d404b860b0d9e1aa430286f70bf601b4001802303562a7454b830314d629e40308e610372027c0b38d7f152600d403582fb05d22a841b683af0786112421b8aa282cf01f42de84a70bda059c0eb81db1ba214dc1b7429d85b601cc02981c71bea025c30486e70c6201b414e8a6b1b1606e42548e00853b16040e38589059a13146fa82db00da008c03980530b7e16f45358a791b1606e403e84a913ca17b40b3851503ae076c6e841c780160b6c00180730b7a071c14e830f0d1e045c535816b1ce20b62187c00b05b6071c14e800303562a5c7248a7885b7051452d41c7838e045c001868f00da01cc029809714d6182437386310696014c2de81b91c02129c16cc52d0537152455241c7859a045c6c18a78822f002c54e406d8502047a005c5bf0b7a002c19983370662372c33a806d020b36ac54c406d86660cc441083151559002e140835b0006171c2e4806d0ace002c011811f05b60b6408f835b0006171c2e4806d0ace002c01181ab0b7e041408b814b05360f1a08bc06d1bea047c1ad80030b8e17242b3800b004601cc02985bd1b1629ac0e3853b022e06e403e84a71ba217b40ed8e1c85b3047c1ad80030b8e172403685670016008c16c82db9c6a071e2df85bd1b162a5c53c853b1b56071a16cc11f06b6000c2e385c900da159c0058023020a0d4c1e385bd0b7e008c005806d06b6000c2e385c90ace047c0828dab1bea02cc053807300a6362c5358a990a7606e44f58dd109b2076c16bc1d514f104162c48581156a131408b406d8356398c005835b0006041403681c4820b002c0d585bf00da04140a583c7152e0a6e6fb8a44820b002c08f806d000601cc0d580530b7a2a5c5358e490372080c53c816b1ce214d429680a5013e14dc6e881db03be077451b8e0914c101b61aa8a9680170a041ad80030b8e17240368567020a0bcc01181ab00a616fc543800b078e) (ReplayFast.packedGroup 6 0x2b021b2c609033d0c46301831106c918be2ad85d28c5b11e424f455f842608ea2abc55f0aae174a315c0b306d9189e00980868c4b0114043406d8422056c036461d82b61872311c47f038d187e29280b48c3b087c6cb43cb86a60f2c094461b88f2071a30cc2510b2918562ac85530ba5184e06580868c17385c171460980560b12220c3550881181e0ba82dc8c0b127416345ef8d3e10022f6c0cb010917a617484d5051d0a9615382a50b291796173841b08a5178e02b85ec8bc3051c6f243d387a60f522eacd511a9d171e0a38a508b8b081c31745bb800628f2248c2fd1b4d019e029806680d3014c03442dd8b3212420e4c0750391016602c82dc8353015c0d440fd80aa03f207dc05501f50e6e2cd839a8733166c1cc43978b360e5a184c077061116de2cb85b68aff165c2dd43958b360e52299c2791a99124e2cc8492891b1664246448f8b32123a28ec6ef0dbd146637786c089db1bbc32744eb8dde1ae2172c6ff05c913a637f868089cf1bfc32144e58dfe188a26dc6f71c950a2e37b828a89af1bdc36644d58cd619a225cc66b0cb512de3358646883b19ac312441b8d661ac220cc6b30d49105e359869c878f1acc34a43c38d661a121dcc6d90d910ede36c86c287631b64341431d8db219ea18bc6d90d750a5e3858296862b1c2c35f43138cba1b4a188c65d0d150c3e35586d0860f1b3c35442938df20a4a181c6f90c550ba638385c485cf1c142e242e58dfa1712171c6fb0b890b6e38185c485b31c042e242d78dca15fa14fc6e30afd0a6e370857e852f1b6c2bf40118bd20042149c5e500210a2e2f0801084d301fc188408d80f20232133c07f0625096e03f8316846b16f427341af80be06ba0d6c05f035906c602f81b083b301f40ec41d180fa07420e9c07d03a5075603e81d4844301f46b841d780fa075a0ffc5bf0831071e2de84ea838b16fc20d41b38b7e105a0d5c06105c9021e03c8086810b01e4042408b80f2022a0b3c5bd09d105962de84ec82bb16f4272412380f6048a093c07b024d05162df841c82870184173412980c20ba208fc301001d019603e8064823b0aa46cd41198082364a08bc0cf1be1041602f81b281ff000c51140f980062882063c003143903160018a1a8173000c50840978006283a044c485005901be36c864480d702f4708403d807a031c6c7403780f201aa011c49d0589003e140800b8016003c08a8003004638d47238727142e2a6452d8a8700aa051c0868077018228fc06a8111154202240aa8aa300de00da044cddb001d01be19d84b88047002c0078129022a000c0118727142e2a645358a5b150e051c08680770182080c51f80d502222a846ed81551546390401bc3b50c1d002e005800f0006285c01b805f1b2101962de8e2a8017003c54c807b0b7e16f4005820d1c75002e03b8a5b022a1c9c0a38a6b0252008c07f810514f2136426a84db1b16002c54e81190662025c30486e70c32051c0018a17141a04340888a3f1542035407d80fd04b2096c1d881371ae900de03d85bf0fd5008e02a80571481003e525800f00be000c50b8023019e045a011ca99001e38d453c8a1f006e008c6c584d9150e171c2df85c90b7a159c54e853b1272046c4f540238b7a0874011834b053614ca011c06514b6051454380c11c6a391c0378a9700b2025c30586cf0d5229e450685c70b9616fc54e81c506ae11a455183ff089e06ac48c843709aa136c1338269004500de0078003142e00dc1498088806f003c0018a17019a017c062803681130334107824080df0d5425b400f801e292a00fc07d1ae5003e0078a9900e6296c0a280891c4202e45438a5b018229ac02b8203012e181c37c86391b16000c50b805b003e033c07c806f14f2005408e40f98406000c50b816b09b207240ed81df0285007e5438a5b018229ac02b82031b16171c2e485bd0ace2a7429d80f900fa007c0ea81d903b605c43298dd0803f02bc059801e81f3030402b8203012e181c37c86390b7a29e40b584d9039238bc41240b99b162a640018a1715460ffc28c80b901f20476067805b0b9216f46f8806f003200f40fe81d681f3000c50b8a9915460ffc05c80cf06b6362c28c8a5b028a01cc54380c114d6015c1018e21012e181c37c867d0c72016c53c8221053e386c18180b481732a8c6c58a5b150e172c2df85c70b92159c54e8469089e14ec4ed4089950e296c0608a6b0406015c0018a170b7a02e41ab80f9019e04746f88a6102d2022419c8a97023e14dc0ae80a3015e14d425381a90c5a1bdc324823503b6077416b40898006285c0678df114c205a408e835701820514101805700e616f42f68e6d0111057606081450006285c2df84471bf20ebc52280d701fa185437b8649046a04b40ed81439bfe28da08fc357028a015c2df85bd0a6614b405784a7088e37e40d483af148a18d406b86ab0c3a03f2044ca790006285c06780c1028a080c02b8073012e0224060820300ae000c50b805b023a291c722411d8006285c02d81b500de010453040898c121b9c31886050dee189c1ab80c1028a16fc2de8537023e14cc057808881f30d5c0018a1700b62a7400f809d018a18f200fc5cb0b7e171c00f40b994b605140018a1700e62a8c19d83ff01720d2c07c82191cc204240ae40f986962a1c06080570406025c30486e70c62)))) (q (q (ReplayFast.packedGroup 6 0x1174089400d80b602ac054828915c1002657482f115cd001602e805b15ae051c056809b06e6017c56e806115ca01442ae8a1315be2bb437780c1068212a400280590012003430740058ce638146d085e7000a03f21bac44906e92aa623984f3091d2a8623b84a0949b163c2c183d694772934597437586ea29641ae80ab0152016c51d4a9d899e133423b84a2898702ac04d8555099e143c11f43758986043c1ae8aa105ea0dd454e4aa588e2123254ecaa105ea130c1ae80ad0136017c54e83731996095464f81b70e5d2a7655082f5153a130c1ae805f04aa1cbc551caa3036e06ec665855d19592a8e63c8c9f037215746434aa189862a841f883eb01ea1e52550ca9d06ba02b404d806100be34c465f83730aba339c0dc8a98953b0d7454e80ad013601841b68d34953b0bd4261810f015a026c1ae836d1a91130e1ae80ad01362a741b68c0e897f130c2c184be953b0d74056809b00c22a741b68c00953b0d74010801305de0bd452c8bf9058a017c5f4849d17c206dc54cc72f06eb0dd42bf418d80660632302c0210026181254bca97186e04bc5c94a97826a04ac5c5418d82d206dc55885fd06060632549c59d0bad2a461d78444951f104c2214a8b87ea1112544c0210026142c1624a878042004c1614a838842174a540ca7f15b62b1c0968ad894ff29fc565812f160129fe09a812b159129be2228a6e94f7017402d8afe94f3142c24f4a7786f236ea53ac0ad01521112539c14709b529c60308a7105e60be45fb4a7180c2016c57282eb15c529be030805b1a7e0bcc5ba4a6d8a1e174a535c379072929a663a81bb194d2996030805f00b60bc417e8b2894c3017c02d8b2b18ee06ec65547778eee0f7c1f587748eef1ddc1f0879a94bf06d40db8b3c94bb018402d8b7309522d6a52dcd4b0c0633d252cc0ad14ab026c1b64a539b6e29461468a4f89aa1c52526c1b5167d29260f8823a948f066411d4a13815a026c5094a45815a0084207826886ab0d540d54a438142027c29a4a41854609a251fc1791bc128f602a814f0c1915a615885948acb15942e6856894770a245a244df86a2137c15882668d470ee43514a3780ba016c0894a2f89fe28ba518c473091928be15b848c8d8b1b1426e4a2d84fa28b2354c4a1093e013c35441cd88f2073411a4a2d8a06020c515c2db07620cb2077c24f01de095a513c50104f2061c11481ee944b0fe434a4a2380920232311c07f00fa188a510c51b0955287e1b08540943b0acc1d446698b2e0fc43344a1b8b5a11d46ba4a1786be14f250ac4710b3235d2509c54906e5284637585b6941f0aec246429f853e28361e3839493d7142c2e949e7823636124f2c5110bb1276e291856293b30b944e4c6eb0afd1d1603f807d09fe13d439f861b0e89245603c807d0a1e24524cfc5a30b6d25b621183f30d0124d65e9812d16ed078e0f181dd174d077e5cb81df190123262cb88c8926711cc247492186f60e5a48ec2db062e123248cc1f9014a02641204915833207ea466ce0b0bb11fae2c882568fd31fa43f5487981460294083828910f120962d1882490f301e443c87e98fd22f5c0978b909187375c326487980f201ec3f5c7eb1869209613085b5104317dc37a460b8236182c1364811870e0712405c69d07291fde2cb86688fd72f3c09a8b888fd304ac0968b7a8f4f083c14c47a589ee146c172870d0ea51e8e27b81c305c6385c135417d82fa05fc2ca430980ea0804306429982de06b210dc3390532016410d830886e303441b8428b80ae05a41454451889a11445b441f386360c945d84085819207cc04247a182a6048a3a9c5a50bb11c9e1aa81288e1708340f8870982e20742383ca550dd11c166b685b68e070e241e482ad0b29099602e82648e0311cc16e46ff85760ad43bd46fd84f208bc6bc46fb8a7e1be62f986f08def1a4436345b98b72100a132c06107b1097612e857704c91bbe101820517d5190618986408dcf106c17346e580fa085c05a4293852617f2307c0550c1d1b8e027802c8d7f0d4c0944419869a1afa121c4190e261a8c1dc851509ba15cc2eb423d8486027c11e46758cea3572370c27b11d51b7e238848e8db7106c38946d98846174a369c42307491b461c381fe8d9f036409146cd8a2a1762345c4ff0d151b261c083a48d8709cc13746c18a0a174a35fc2a903551aee2cd82da8d731a741cd42cb8a1615aa160c2c100360b2a359c2db0d6317cc2a046ab80921aa615182c28d4b1644251469d878e0b9a34ac42107020e9a347c6eb0d4115e61de86b7091a15e41ca468b85760caa204c43108111a261c083aa8d0f066412b468589d21ab2341c37f07511a061bf83a68cff1ca42db467d88f2057233dc3c70de616d233bc59d0b6a19d63748d5f0bb519c637585b48cdf11f423d802c8cdb08dc3f4466b9b7e0a3a334c7f70b6904f6039807104f6058c09e465d86920da405a465b86f6101a003c5e7000e06a214dc4ab076e0a6a32ac049010d194e23f815c8c9f154467382fb19b9154617782f519c114c61098551069614c2324c15101be048a235c46b0b9e1192323c0e10245191606686438086363a31ec387083e10e40d9461b8a0e186a31cc4630ba5022624380888c6b18d419a833f1a5118d66a183331a550aae15682ab0b2918ce15282c28c630d1c0d5460381a2) (q (ReplayFast.packedGroup 6 0x112c1798c0f07f20db2225c05b0042004c16183a115d50f5e004802100260b0c1d082c5066a0034056809b00ba016c24e83f907ea0db42258ad715b60f5c573444b80be01741798bc917d22f841dd844a86eb130c3178792866b0034030837508ca300419a844f17b10cd6030805b15ca301c26d833500ba2f1c02f8be70042004c5ec82c51516127438c8bdf036e178226dc05f00c22f9c101820b17de30242a5879288cb043c0044451838635521cfc5170ea50dd60048a5908c2018402d80c5156a18e2141c021002609961cf82c280130a0c006842704ca002420f842308a211941ba84310f1d0dd6006842704ca0a0c004841f0846008400982c308a20dd4232825500be016c1bc8397078e1bcc26d872f056a2d3c65c81b71925136e2d085b488cb1e343cc879d0e9e0dec6ae82b50bea0e52228c7950f1a0fbc3ce400994b200221bac06100b62ba460182ef17f50026141800d084e0994030800908d611441ba8a6508ca34c4636844f0ddd1196030805d0eee0bec17e8d15184e0e8c1da878c88a3109c235826500b611443bb82f505e20ecc176878d07462d32228c42704ca017c02e845105e6332c61682550776327c225c1b70e410a0e006805b0506286400484db157a112c213826500b60bc41d984650aaa1e6a225c06100b6109c132805d16b22d6c57c844b076a11943cd44db884e0994030805d09b6299433982fd184e33941da8a5a8ce70184532842700ba34c46738c29066a06e410182550ce61194636844f0e32178226dc42704ca017c02e82f505e6332c6168a8919e1000605e81b90406136c30785fb0002019a544c3bb14b706e43904a1994b200342138a190bbe119a004c0610012296c60182fd1801296e17a82f318150026030805b00122b922aac44d16290a0e006806100b615543d787930ab60a0c0c68b5e8507016c07c828305e22daa3d7c11f0156026c2ab82408f23346c17d8d3a8bc70bbc17a8d268aab047c21380610ba6119c52c8793151215542f1818d06e9178e2f180f985ea03e22f1cabb08a3109c132805d00b62c5c5b38afd07af113c1dd879a86eb109c132806100ba016c5898b5b08a22be41da879a8507016c5b840f985e63522006c00d06ea1e4407c83d705e60bbc17a82831546349422d8d1e850703e41eb83750f220a0a22fc16b0bc50a0e141846d05ea0bbc00180ad0136174c55a87af1a4d0f5e00683750f2203e4141806108be296c17d82fd07ae345252dc0611a620be41eb8d1688bf1e44030845f14b634ea22fc0f905f60dd4006879108be116c141800300c2296c68d85d3156b02b404d8a8906dd296e07c8375001a1e4422f845b1432000c30a4a19815a026c1b7479587d20f843ca472b8382355229dc0030ba5117e00180ad0136018469c82fb05fa346469f8d3315461eba141c0ab00c2177c141853b0e56117c67486031a7d1cae030879319ca0bf4673453b8bbe02ac17982f50a76117c3c98cf08a77296c6a342838bbe02b404d828305e60bd429d836f1a8d14ee05580a908be0a1c686428380c2017c1418cc108be2992141c1b9156903e63c88375001a018402d80f9156e2d6c5328b5905ee2d2c12a8b1d07ae177c3c98b39036a016c030879316722864395872f0a760a0a55bcab700b62af605580a9050e2d1a55bc05b00be0bc41768b2b169a095458f83d70bbe1e4c59d81b5156b1cbc383c7070d410f5e551846c81f30dd4006879101f22ad404d80ad06de2adc1eb809b015a0dbc5448d86956f2adc55dc06100b62ae65af82ed16a52ade22d83d70c292ad604d80ad06de0f5c22d805b0c2a2dc22f6c0130bda2abe28685d287af02b4054806100ba162c2c085bf07ae111a07cc06100b62dbc5ae82ed16a203e4551c02100260e8c16140f980b601845ae8b6f16ea0bc45b480f914bb02b404d87ae8f2702ac04d8240823f02b402d802114ce047c06346ff8dfe0adc3c94a13815a026c2a9c55306dd1ed663182f318c91ebe30a836e8f23043c00645518a2235821bac00d021e2adc55183750f6a02b404d805f00b61e441f78551165a2a1c5a782eb05722d9c5b887af06e6284c2638a5d0f6115461ba87b50f220fbc551802100260b0c17782f3015a026c02f8d271a3e32e41b9855d155e1542559c25515392a8e1ba800d15462adc1ad87b500c2016c3c883ef021e2acc5324aa386ea1ed40068ab70f220fbc08780ad01362ad41b9806100b62d6c69d805f04aa2a8c3914ab781ea003255ac06100be016c65e8b59021e1bba559cb5b0ddf0954377867294cb018402f8cbf14ca32f2339cc9905fa325a0c6cd3505fa34ea006c37500c2017c02d8021002600345f38ae5031a30045388c070ce60b1424e86ef17bd19ce006806100b62b940c6867318012a2e030805b15ca19ce17e8c03155a29c20c6c05b00c20034602805d0ce60dd4006818d00b60184572805f17ce02b404d83730aba2abc5f7418d80c2301a006c0ad0136003417982f5031a304c6078c1508ba0db20c6c00d05e60dd40c68a5915163032557c1b90e452a2e17782f505e62fe460580ad01522abc5f08a8b0c092abe02f8be90ddf06dc391418d801a0bbc17a82f300be00840098aaf0dde2fa45fc8c0b17b602ec1fc8605058e2f84244818c955f30445fe8aad8042004c555c3f905851bbe02d805d0ce7) (ReplayFast.packedGroup 6 0x3092035c05900ba016c00180b908ca189c55a83a080b311940018aad004701742ac82ef05e6308a008c2eb16d1002607e86170c2203a2003c37b0729000e003802100261bbc55586ef000e000c1fa8a868007000423286ef0006001c0048011015a02a4010801306ba1e6c16a83bb0f620d7c16287b3098e29ba00ec6e708ad0046011801100b62c54141801d16760dd45b5401d80b62d8c19c807700be2cac06a820300760ebc1dd8b69155a29d2004c00700061bbc00080ad0136016c010801300460b0c162826707f20fd400e8009010e2b4a00ec46500c2017c1ae835f0f361ecc16a87b1098e003629184be801304d458a400780061bbc0008465015a026c0038009003a00341b6405187b60fea006c00d00a200840568a6701aa11741fc80590b76189a02cc14700be016c5938b3716a2080c06083bb067e183a028c05b1632284c01080ad14ce026c313836c8077051c060860e803b1bbc0018009015a026c1b6801108c2118c1fc85d3015a026c02d836f0b7618545a94011815602a4144800a801b02b402d802100ee003453380c6801b0034056809b06690036039807700e202b404d805b012e2b245688a4515aa1854509863906e5002602d800308ca18bc00080a9003a0024175812b02462c12004c62f00b62d1402d801d02561e84584400780061bbc232800100b6002431785ed098600340038a9d03ea04d42aa400d8006003405580a900b609fc5a0400d88ca016c00180010dde00242f6854b00d60d0400684a9023e088c06a82eb052a0dd401d84c700a200441dd853b1b460162008c46505d6000c37783dd00b62da422c801115321c8a028c05b002601d40388b33010a2b4a008c00108ca000c0288011056e1ef2035cb6d05d62d5201dc465000600043778009001a18bc0a3805b0446035402883410952082c38d87250f8200445a680c306ba183c3d883bb08b22d42008c0d5052a00ec35086f10c6e06fc0b480111b421d4a006c05f00b617845934009815a026c00487ae800f02ac04d823e8007001c001846505de1bbc02f800d00463152006c0070006119417786ef01560034011860318cd003600186ef001a008e056809b0042004c339400d800e1194177800101aa316403581b90bf6379c3a9872e801311841b640078006119417780010dde0144004800714b202ac010801307f2003416181351776180c5d440098006119417786ef14b20fe4006800100be2a1c09a8b9c8007119400086ef00120994011800d0005001e0a380bb01aa01ac0dc82030bf617fc6f38ddf0b8e0b54169800680070bbc17980310006035402f8091026a2ee45d08bc309b6024c300837500d62eb2048c0d5026a02ec17980ad0152017c5d08b99156217ec6f3853b0b8e2a445e0402385de0bcc01880d500c2017c02887b518ae31c40068b9500e202dc0118c5102d2024455882cf0525008e0108013004502460b481b700e202dc55885fb1bce377c14580fd05a202440d4426588ca1bbc17780610042004c16382650f690b1e377828308ca0bbc17980010136004c04381351771002617982ef01520074163841f0012358c632812b188d0b1e1fc82ef05e6000c38b82c7150e0dd469142c78062026c02f8021002631746798cdf195602ec1638605091232140db8ab102d217f409a8303175a00dc0c5471787f20bcc17787170446017c0dc8ccd14c2181465b471787f20bcc1778717150e348a38bc0bd0062019c2fe86110bf60fdc1fc82f305de035402f80510f1e136c38b8721196e3194169820314e51e3e05e803100ce17ec6ef8de701aa017c54382f305de32dc6328c910406171c0b482d503511dde1c885948ea714ec383474f884e1c1a38cc28f0cc61bfe39486a08ddf00040728a368ce72aac1b6462788c611842e9453b829e0eec07e44db8c0a0e4c07440fb829e03ea19ac33506d911960008061015200740068123152d112e105820719ad0f5e0db8c82866b118426d400d8136189a004c0210026108c161400596960c94567400180c2016c00680090002112c19a8005021e2b92002c00500b60f5a002c05d00b6043c56b8adb0776001219ac3350002119429d462f80c2016c5888b1505d62c4a2f6c06100b62d7c5a982eb16d517861758b2a8aab2b4c1758acc8897000419a8009001a018402d855508962b945af806100b617840628a5d00b601845678b4b064a2d622f0c05b00c2031421384db08d217342ef8ab289b7118c056809b0bda0dba225c00d084e002419a80010aaa136c02d846508962baa2ddc0ad01360dbc28586fe8aab11842aa455980ba016c57b82eb15f5136e19a80010012003426d85d308c61556087853b80b629c457344db884e02b4054806100ba016c010801d0b1616042df80b914ce370c1ed83bb0b761e62225c5cd0ba2284c23443d7821e2baa1d0c05d00b602e457b82eb15f62bfc23084631426174a000c00907ae00041d0846308c214ea1d0c0ad14aa00061d082f900020024030810f18010f5e1d082f9000211940308c011426301a1d0c001066a0024030810f17ed00060068009066a0bbc17983a1021e01745e283bb067e000c056809b00be01740288bf9178a2f9452c836f0ab2053c230855d0bda2fb45be807100010e8617783350012043c5ff4335801202b404d802100260cd416183a107ae))) (q (ReplayFast.packedGroup 6 0x128a579c019005617f2578c0b303a1299e19d86349153299c00542af855e09a23d7c7af07e222a20f3c27903cd2bbe13c87b295db0d7415a832c95d705640894a75813a29d2544c5a71511087e10f853486a70d4c0d54ae984e60a3a0b8c4790a160a0c0e3817115952b9e1398d8495c709d46c2430d861a0a0a56fcb3b19be0bbc6724add939e0712377ca730dde26da56dc5bb1c2522a645488af07da22da1a5c56b0696158a56cc80306ba206256bc92b0856245a56ac50303dd1e962cd87a495a70a845644ad18a16075c565828283cf08a40f34acd87e223f2565c1c70a4e0742564c24d049e00b24ecc59713b112362cb848c86970d2c1b64ac799b22d240dc8cb2958b08740d64ac39b82002a560c35d08ad2afe21589ca957b03bc12b824d00592ace6db8ab30bb52aee1398338956f10ac3834ab5884e118a4a2c19903f909be13982c704dd1ed63da88c08f631ec44a6895d07d625ea3d8c7b107de0fb44a24ab38b4a2382558c5b30b292ab64ba842912f50376276870e81b7036c06e859494f7167453d4aab900620241f0880e9547091c54ec1a71b612a661af8a98951b20640d389f68d672a343594a9989f61aca549c21304812a4627d88c888c7118c5494a8f927e0fa44a742b9857205d225ec5b109792a2e2398a2e8e77000439d4a898b4a274a543c2a10285257e1bd837912bd0f0635b83c0946f28dc1714a7b8b4e16a446545d7949e17622dcc5a708620df42dc85d694eb02842234a7386f60df44da471b84f21c6a351c6a31acd29c61f389b2890316c42ca8091890202421b2c04f06c929be2be8402941b09e4506493389e624ca14bc2970d6929a6273866094cb140427988909433286435a49338b6a35b449945ef8bde1ad233ac5150ce900be0178307086d298e2d3837d086216e42ed4a618452201a29fc2330a7d05d60ba8a3094a329442a04a5d845e355c528828c895711d42d68513034e12aa52dc65b14b31a8c26e4a5580560e42307c4f50c1d1c0615d870094a70d7c1934a3f843a28fa528c5f30cc929161598a9c946f1a7c2014a198d3e2202509c19d04ad08b6117853e844b08b4112802e941b08a45294a0185ca298a4e7c34f04cd273615a8dae939305c40e948bd8a16171a447c50b0949221e15a800687430c141d0488186f6359a405c01900560b0a3e0c4f50a0622023dec5a30b3e22f23dac8d907d622da3d8c7b112a51ece114828c8f630fc449f47af91720fbc45747a186f219ca0e9c20d03a51e7615182668f1f13d43c7479b80aa37ca3ccc4f50a0622423caca510bb11bee37d86a08f27145426e85730bb11e46158849e8f1f13ec281888e8ecf0a8c12d47539a4234cc1778b688e8b083c2b1472f886210a44e7472586ba114a391c04d05891c862858477098e127a347c4f30d1d1b1e1478a4f1b6d1466363851909551c6e1148d788be317c42db470589e61c1451847178a020b92380ca310d7b283435e46ef86f2272a373c4ff057619ca370c2bb0af11a3e27b884c8cfb0d442b0429786f20a5a33aca51095d105e71c856a8777106c20b83c70b4e0de421583ba8ce7166c40546398b3e16da317c047011915a615785688c2f04540ff461387c60fb44e6461188ea146c26e460f89fe140c44346059ad607b2301c08305ce18061e1832a8bfb0b0c25145fb808e021a2f6c1630bd1178e11181f68bc315e44e445c788ee131c25045bb868a0d442b34559868a099a2aac2bb14d50d362d884ba85530aa41a682668aa7343468182eb19f514f60ba848e8a5f087c2b3452d8b4e10c470644db80021d9a138c65904e1130e10681d8895f16a42ec44918b620f42246c4750b3e1b74508448385620a8c24f446582fe05c425044638dfe1c3a204c58f0b060f421edc5171ac105460a88dd28283058c0a043d78d3a0e621e0c6d50a790efe068824087770e541df82eb08a50e2e1c5859487430dec32d8db307290dd64fc842913d90dce2ef8468867f058c19cc66b1ab90cd602781fc86330b94347430382c60072169c3eb07da26aa168c59d11910b3e0b1898c858f387c2ec41e38b5219d20efc1e303bd03a62d080e8852b178c3c8424389e2090a149c37d081101660aa8058839b14240e6428b89e61c02144c5bf024e00a42de812501620c640a9800a8507141c33e4021895e008213fc5030e890996022861284430854110423f858a0e920fac16f1bc106a60c385010dbd063610781b0831711e428384a0828f032c045411f84ee1b8207cc4fb09ea13fc50040e987c60de41e040c788460e9a05cc0d108d502de05b8b6b09222dc205bc0f9031902b615d89c2812f0e040ff409382aa1b3a048c48300590216259835480d729a40dc83d680b30d3c54740378476143412040318bbe2aba011c52d016614ba010c5830b12163c0bc820f0359004e27f848c800713fc6b740018dde017402d800308ca01640008aef00ba02b404d82f306da3062000c05900061194000806b01760bcc018805d015a026c02f802100260db40118c1d185e0b14244849d183606dc0b48ab10bfa0c0c09a818b006e2e02035c05b0006017402c80b908ca29640118afb050629ec1ae837515ea29ec02d805d00be2bcc0108013058a127457881b50e450166001846500b201ac177846108c6017402d80b9015a026c2e98ab50aa6) (q (ReplayFast.packedGroup 6 0xf045184c4d80ea377231ec3f3087218f43ce846a8d47142c25044dd860a1a8c26e4c479b6a097a602c507180930d612386dc93cb11bc2b989e5046916ae1ef85548a8b153c2a285d285af11c42d582d6857313cc15c4bad896a2eb2618cdbd0e1a29be6eb824b14de09b2425c27d04f6212a617c27d04ee2102569c06115a51ae62cd86b89023048c093815503650c9619283211a15024e0498810985b19bc0cc8c128557066455e41438556050a614c199182b174460a86a58d4a095a613c5df0c3d22a656488a90b2921de28184ff10ed3096281887c961f0d445204b0b9616309458781b718a530960dd81b516192c2e6278b0b03723132360c2770fed187e2de86c08a4f149c30f4c238576004a509c5931425307627d82d898372b1411a45198c2211d428c4b5b85920be45ad4243860a090c20242a78a0a0a0c153815c888b081c2224c1987ea1a0260ac2bd057e0e8c55e460384fa140c301460584fa140c04186049827143c2514c118a22098a3d9c51509e2285a33fc2790f6619fc3314c0d8386091c13a826a9817065c07b8256980f03046034c0980922bd222fc25108bd08361068a489527152c5494c07840a179a602c47909452d9e1508084969f14240fe4413869e104c13446e387fa36222fcc2730bf119062e8856a80cf02f4033445f854a1b8a104c20903921904290444580ea117a164c2c9169e0bcc68f42c985d60bbc5b3417b805605ec22282c8980702b44ff406981aa01a2181c27b060507b628181ec9773141410985270ac516e608d85b896fb13fc5be4ba58d520b023ddc40b17711d5626a8e2c8e731d5439c47a384e6091c3d1476d89fe13d43dd476986c2115a3b0c37907c60e5a3aac76d0ed21d540e18760970f142c52c476180fe01e403e807b01062e945c3830502361d8252cc5df0db1100618284f514b21002500c59b14012f4e2df841f0ba512ee2c3859109751bf627e86fc9797020c1964935926a2f2a5c6cb8d186204bc5e94c018c4e15aa3b2c1c30ec9028e05280a305092e3e0978b8e96ff245411d4a97952e2dfa0efc07900fa077a5ffc025002a0b125fec38702891bee28a86fa97f713d41724bf980fa01fc30d4bf783f603240434bed89e21fda2ebc5d715d12fae13e82e497d30aec5184be788e2247201ac0bf006905d6279817497cb168c33542d3934a0b4c4c84be189fe28aa5efc5a904ee23325edc50917b311fc11a45e384e6355414681c10bc52f5e1398d788ce3102c2e94093812606ca2bcc5790ce12c7e58f82f5192d182600c86089543143c0cc8aa09647143c250454186be1502410c5a31646208435045e1856a13fc2f04bd585fe19e40034b23834e2e2251dcbd514762c8a5eacbd5037206dc6444bd598f606ec6574a838b7e2a0a5e8c41f1ac517be1bd84730576004c18285ee979f25b421183f3074b01341d246af94d60de43574bcd848e09aa579c47f15e52f262918652970b04d40958b848adf13c45e483b909ba1e4c2b78e0a97931c4416d856d0bb12f1e1a381288bf317e46aa4bc58b360b925e0ccc91a5a12a46a24b7f978a2dfa5bccbc116f12f165ec812d17a12f065e6812d17a91be637c854080cf00cc03340fd81ae03f25ddc17d03a12ee61a78a40854f0a9c1624b9587f2119a033c1bb00cd1e761a2879c842b005c01482c482ef05dc10a8de0804300843d384a284c7141c5ca405580aa015c1314bb18b9a07da5d6c21d03610ac62c781ff038a0ac44e74ba984f60a3a5d1c5930b0e0f522ddc5bb0a4a05725d0c3b70e212e7613b82e49733165c13b83188cb3013c57a44038cb2100a5c0c3e3170215fa0eac4ff140505e60bc81ae82ff07540e8817f02b92e5e0658345010e006c1344b9588f208d204bc421012d19e61de86789727293c5744b91860205725c5cdd704d51be637c85b69713091c12f4b818dd62d8e1de8a6a8df708ac27e86fa8b3f167c2db86e91abe0e7a599c17d03b1299e2138a6695e714145794a3189e628c238bc41f16651b262878b628bd71084364406980aa17aa01ac2f9006a01a236dc5990e2d114e22986db0bb52df62cc82e496f703d45ba4b77809a0b0a5bac3f9018d19ae33585b6882f105c2b04b7189ea13ec5054529885236da110c235044213121a6c29516e10b8617085290699038e2c2858701c52dce23d82bd093d2dbe25284a108f60b0a5b5c59d15112da61bd83988f6b109c23347af8f5e1ed25b2c25b00152d8e23e819309412afe3978abf13b92d56709800a96a711f42224b3f99422dc40db8cce846f07ec0fe823703b1179621585e4967b149c1098566951f2a3c1f183ef12812cce21c86d083bb07741464aff857a0e0c1d54af38a4608d21c5c5b1071511162858af2803b140c1ae801c83cb142c251804d0889077e0ef8cd11746079463e4af580fe2bfa222c50b15ea17f21a4c349088908ee04c80a5047512fe04d80ab047512f625f84bd02392c460598b108427083410982348b8f11e428585c70a461c2c11a4b2f841a074258cc59d0bb12c5e027849e93b7142c26389da962b02bc6ec455f9486157a588c0a104752c2604f80b306da159a0a9c1531ac52c164e5830513a92c066638b65037233ba57fc2a300592bf628881ca95f70a8c2dd8268959b2b3448083ef12152b361f68acc95ef096c23d8af58546) (ReplayFast.packedGroup 6 0x2cfc3b988b1116a13e422283dd01ea165c34a88ad186210a4614896d115d111622288b4920f2cfc481890709f2339444b44bd82ee12f23b9cc51167e1dcc4c989ab136222dc48484f905d212e45e681c117be144428b8515135a26bc23f816517b60aec180860310c1111627c89d883c7091c2ce8d611aba0ce437586e90dea078c0a48dd70c9613541a18bcd04be38b406084448dff1bfc32b4755845e1d525fac4f905a1267608d899c8ee72cfc35086eb18a21dcc1724bb597ea04d40958bb5188600f43248112985322b429688aa982b331c3294271838609c248ec599123909c6182837d023609c42034c0981ea1a0a5c5c4bf13350eae59f8947134a058c5644191875601741c28383032e06440164b3f84f609dc4744b3b973a23a257ac0c904812b264d5894717ca22c2025c0c901150006000804a871b00041c643a980020ea2079c00101e50aae00082aa958f00046144abd800230b2048c0010121120600084809553000460a48a9800222a2293c0010a4d29560008dee949b0004604445f8002117a32cc0010cb119be000866e9437000457a49a980022b224cfc00115791b9600086e48cdb0004336465d8002197230ec0010c3901b6000806c8f0f00046cc4783800235da05ac001016900b6000802c8f0300046ac46bd84f609f4421457997161baa245c5a106f21fdc2da86eb077a30d42458a6a8aeb19cc2ba87f680270aec2bc85730aea1af4009422188fe08823bfc2471435009e0138a548ef7385c657477389f61d5e27f89a88e9b023451180450755011e0468a23008e301239dc0f5075519c633882828e3f1334354468993260aec4d5408980020222333c3f50d29136e0e08c10897f03d434a44038cce115a143c2ef196d08360d3825e80bb017412b41dd836a2cea0dec277146d068e13b84028157091c0d1825e8153095c2c980c68137107c613406188421a2202fc3fd04d101762c983aa80b709e40ee8d54806f13d4464400180021e1c000874d09b602ac04d85a30f0602a425f8037050e02a425f80ab013600dc00087830e9a168c2db86eb0de21adc31b805b0ef6017411180010e3e026c0c1820d037a2aa43bf8af30f010176000874d0b46136c05484bf0b6e1bd426a86eb1bae02ac04d80370ead016e000871f00c2017c02e805b033212842c88687021e03d459f8a4d0ee502a6000874d0152000438f84db0e7608a413c85f18b4617c2054c0010e3e1e0c3a685a309b6143405482878b6e1bac37a86b71bae135414387578bc61d5a143c00109b6060c0cc877b09962aa43c08af30e561d5a054c0ab0152017c02d8287158d1e0e000878309b600043a6871f133e08cc37a84d51c5a1d5a672c5a31191338613d82d08f1b16d437086ea8af313fc2bc477589fe2f9a3b9c77307de0fa43c647738eea0f8c3b94b2d87c629aa51fc1bb1659289607a8a24898313bc5dd860e897716442c3858d0b26130451f84ba977705740e3821917752e3628189d8942f13ec50b404b81b60e740254b8387ee11aa49ac935171a04d40958b8299bf278c21489f481bb03746db479b951e25ac1f0895c882301cc3cd42af88220d3c157426f823609ba531c11b14c515be28a856e99b329d42354cd7862a12b2667c2290466224a5f0c5990b3627024a8c2bb17c10ea607983a88b9b0df44a8438f83f21734236438d8b7e16541c7838d005920361f183ed10190cde13d85e886670ccc19b83311a5d333641487d9045e1fea665c357088d33261b48566890f142424381cf046932166428d94998f0474262420180ea08042f34cbf89fe140c4454a6594ca222c27b8a0289bb0df408d84dc9973152c131467987c236bc33c82fe995f13ec1714a2f88e228ba655c1cf0301311e623828e9943166427c8b9c992f3614461c8c3154505d62cc8174877f084c1df4c9389fe228a297c4291861084614282110a5d324627f892e991307045794c8586a62932295c52b0ca5100e08d837b08063612618c11b18611b4e1bf86d299070dfc6c086d28d73058c5d443eb978a1ab42cd82b506ba0fac35c8457026a28aa63ec16315d10f4e1c383d28393134c0e44c7b82c6175a62ccc590afd0f4e1e981b2859f0b3c4fd43d3870e1b4432483d29667161c2c685931665204640881c498ef03840934c7588561c925e7c41b0e4903ce07680f3005908b627e822c8dc313fc3704a218b4a28821ddc3e1077516ee28285ba942703dc509462d8a0e18b25e4c50517912d6e1bf8bce8197032c32a429f8b360a7a559cdbd15652b2e2828aca846f143411b4a5d84f22972380c4f30e011e4e27887928bfb142c2fe4b4d84e609b259ec5051679012e0258db881fb052c07e42c996b60b2417a82f105da2d325adcb5b18ea0bec17b8b5898eb345417e8b4a96b72d6c68b41438b0616442c481428af30aec1f6857898db03d460c4c678b2e13fc17244538856114a632c4ed04bd317621587108f4f06b43d3847d0941315e2158e0c8e23058c62b46b19b6e08cc3588710949f169c7168a4f0bb528de08d8a368a7314e4146488787de221a305c2470c1531666df8ae898af36dc5278ba88bc30fbc2f04b5b96b634c262acc551412146c5054c558a2a145c5034c5389e614044284a2188ea28820f7c27d010635ac0f74c518b32166c4c84c4f8a062faa1e0c4f90a2a))))) (q (q (q (ReplayFast.packedGroup 6 0xde41ddc4f3023e23221d6c95f0b9904ce01b83f901ea108c1d383ad144a168c15983770b2e16dc38286eb12de092c2748bfb09ea0c140998d66806f35442d185970b6a1bac37886e90de60edc34c8669118a00dc56683bb119213dc37f884510862e0407482b30e4222b21ddc99110960eec35e40378b4635442da86690de20edc01b89a113662fb44b449b3833222f44b28a210fe51b0615989b2806f19a42d188c5006e06646a885b50dd60ef451b86870b22047c3608c12946f35442da86eb077a03943b0811e935316443434977927e255c5c287f0918b03d427a88c50db6258651b891503322b243438aff057e26a2334c5a312ee35444b0894112c613cc5f0866892ef35444bb84f5118925de2da86f308362f844bb8c75128d2f862da86eb0d6e2a2c59f4a1d88e61adc36e8a3106ee2872476cc0d11d92b761c08add012d2ed61228900972b12ac4b240318b7e107c01849bf89fe26fa261c1fb098607f25c7cd5b13b128860d38a2097170af44d44b8588ea069c16a84ac9667143404f8239166607da5bcc28d0446201259dc98f11911bfe27b84f110a51a3e37f868f178915d615a857481d30de42d180e8933713d4672425993362512074c475091a0b54256825901d12b3642384f717d52b2607789b31826164460542ab922a143c5b986c9094a0afc155477388ee1dca563c273192d004e1f68012957b177c664417b87e6320a0b7c16f02f517262cb8be080cb17240fe806503f529c60298de28a33146c28c47a7841e1e9a16bc59905ad024e1c3809282f700640bd4a37922a2b1a4d9c9151579268613d89929073264413c82731071267613e882a933709f4423489584ee22524cac27711e1264e13b88ec932309f4422498f84f609f4428478d8f1a047a367c27b04ee23da262c5b10b2213144d4434f81b2099c05886cf069d0e762ca82a5073a2dda462c7f719ca2312262c2df098925165e2894e8b9b17344a7494384ee09ec479490786fa10c451b413382660caa305c2770c1516862d085a3118d240607a825691fb375c26a85e291d303ac12b469196f22e145c78c328c27184c34846ff84f61bfa45ac27b04fa213a154c3870da206cc32482a907b1055e0ad815707b10e8608d83a0916321144758c0d12b11a3e629868f12fd22be080877283f307e40fb48ad930a13dc4274897884631b2426c50309ea217241ac0f3183109d613a827304f220fa13ac85304ea23e2412c27d04f61f32408c24704e10fa61f483ef136520362818852900b143c4a243e7901a0f9a155c0f305551ed625284a116de164402686868f13140c4224785820a306a292c52514811d160d68ac50e8907e62fd81f88ee711ec642474f86f21b9a339c2b50a0619ca37fc84d04ea23ca36dc27b04ee09f441a434f812e0d3c06c416782fe059a06cc3810842204406c81c48da716fc1c085948d8f09ec5fd46c1856629aa348ca7113710f9e40283e7100d19de32181128c8326541f189908c7f177c2e884610ac10e961d283a68173177c05c83690c82119a31dc5d10b9e158a2aac0d9024d07be28181ee8a5f08a471644818d9a25fa19bc27b1789078e1c4848083c3015448489ab129a078c4d382730b3207820f1c0551356078c2ef84ff129a24241398599116e16a419b83dd0c16268c20f848b8f6a383219bc055135613fc4a6890904e6166445b87850f12182c19b89a30d8e264a19bc44904e616642d4860b066e35e45ef82d91c1a057c0b0820506861a442aa802e8613108c184433987e61b4a184c3f308cd072613b852e80ab078c59f805503920ce4245863b0612035c4a3430987ba1c640b18309084e30c45c543098e32058c18481150236025c4cd463b967e165c48188e903c22402245cb3f0afe18fc37586e90dea375c22284d51b0a046c4a18c7d13350ce619c84230bbe0f743a78466867319dc07ec42701f90b4e2118b9483932cfc2cb88b1112e227c0e488af03c313fc2f641c983920f742ce85970bbe108c233842709fe38320e4c67718b2109c0b188af01fb0fe42ef842308cd015602a80fd03922b3416984ff1731072659f81c901ae26441f1899503c20c2637f8d8483c3045438b899c83932cfc06b890281fb2cfc45880d789fe0b4202acb3f0ee6168c18485b50dd61ba437a8dd7077a192c26a86771ac20d0c31f82471b0a2f34412805504be01cc0a580d702d6081c0f080fd06720a3463e812b00761d844c740fd8b4616d43758597127e1b0436d848b039218ec07e463f967e23a419f890086131dcc2d18b3f0afe19dc6b086eb0dd21bd41a18dd70c96135445682471b0a2f34412805504be052c0b5820703c222d419c828d02c20c2436086db0c7e072245ac1150b2e24fc08d894309161c5c4a041e18afe1bd426a86771ac20d0c3758991128e2f1419c828d09a607840b08c4c915b2cfc48188fd09fe2f123b9c8b1112e167427f86c083c71dcc0f189ab136222dc484859909f209dc30589a30d8f0b8c222cd5f1c2e36dc21383ab1b090f6e36387df084e0eae08a809683c7111459f87730502078c1ee83db17ea252c1d58be487b70a043b98ac9075703d42678bb483c711142d18907167e1dcc2da86eb0dea375c26a8d85022a0eac33b8427012e078c08d89a083c7165c27c83db16761bb40f143ab875628944ce4445920e) (q (ReplayFast.packedGroup 6 0xe7c4ff46cf8eca1d2a1b0c35f06c11b1e602850714362eea33ec1ff028a17442ac867d04cd1b060448523156114f66868b4705e6340a0d5c5990a79059e0d58355083202cc0b346a58a0a2b2c0ae42ef968e0bbc681416582522bc40b2469989f613fc28188888d2313f42808a048c73142c25145198b52069c28c46238b7e16f45aa44bb8c4618e216fc2df09751a3e3c18b730ba22bfa33dc68703321644591466996ee095a328c27d0c83020c56a45cd8b9a2a021c5c5ad034e0e2a31ec2a9104d0d361508da4852b0a541a642eb8c7a0bac17782f91a0118f667c8b4105e633da31cc5bd08fe078a1c5c3050a31078e1c581e30059002606a80088c370be41798cdc8beb1f3c28185f480bb2aa402e436193620d844d344bd8a462f2425e8af28443148c11045f58f9e200c13e82d08b9b24d40db86908b73061c0f742eb96860bac5a24165823a05922c5c177175a098a2bfc5b9134513ce6028a1b0c3505963938164891b0474259828280232d440088b5c8903120452f8b210372321a240ccad147e31e21f4cb21193e0bcc64c43ad893a0b221cbc39716560bc4594439785ea0bf465e4287850e0e5a1b8c277120d07c60f889c8868f0d1c1b8439796562c9c1758b28850f0a1c17c82f319690a1e1438cbc87072cdc1758b38852b0a5455c42a9860a205212cc1c310d507160598650826716bc62b41318c7a0ce2017c38115ba0a8c0e2401d826600bc00e8131114a09ec2ce86a111921bac277850309f60ef441788e30776066401888bf11a20964459401d805e04c445288d70266058c154882f04f6165c45983f100390aa61dd88bf07da15fc379841b158222ca099c02f0262229446d84ff19c104c601784f50b3a2324054c27b112900de13d899c805f00bc2818130805f04cc1c1803701520aa44c783ad0b4616dc37a84d50dd2357c37583bd08921d0c3a08867072e0ebc2578db717520a341a1820502c221741f782b5000e057c01743ad8b4616dc3948597075a1e3c16c43ad81ea2dd42c58b86872f219c43789cd10b90e0e0548037131e168c15485b70dea135467287c102c60a3a154c0a9006e263c2d188510323140c46441338152183c098c0370152168c59d40f980fa01e448c40a9806e168c09885b70dd60ef405480f91bae143c37a84d50332178c09984fb0322243449c8031120a247c12cc3ef070906462db86f308362434493816307da2b0448240f9806e04c40548191137e03e42d185b70dd6375c27f82a913e200c44ef825912590aa627f816307da2aec496419199c204c2054c5a30b6e1ca42cb83bb04f60644054876d05b106461dd81330b4616dc37a84d509fe1ae44f84131806e168c0c8850f070606641dd89590262259c1fb82a912e20e5c27d8989117a25244c283ef0c7217d41c243978d9e2322098c5a307c619ec0984383832200dc2d1897903320eec4ac83ed0b6a1bac1de83970d0e1b3c2c8824d091a304c27d89891666195411b4197826a0cb20c8c03712fe13fc2d18597075a16da054c3f9084603d40c88b7501520e0c0cb82c4875b1bac5ce88f6872f039407880eb0d820e6a1c2c921000e039415986a4806f0eb42d1839713360fa401b838507ee168c27982a9023e2cfc1f785b50dd61bc41de85f30f661202279c4f303320e142d180310b6e22f42e186eb1baa09dc47788f5060a184227bcba304ad0aa620f8439055113ce1f485a314221adc08f8be9128512064ad894b110e25ca1f4c385112e00da1c2c38507d21b6c24083f10f823392240c84d19c90fa64cd8385006e09ec2d187b107ba03d434182b307761c144a143ad8db6266a1c2c5a307d209ec2d184810b460fa41d685a30b6a1bac379841b0de217cc1de84e909e60e142e18995171e2cfc3b482b5026e0e6a1c2c3bb070913ce1dd819916a6170c2798995046e2cfc0408aec89e70eec08f448d8b2e0b92240c6db07d10eb62d183e9006e250c2d185b50dd624cc0c1878d07ea0eb21f4c4f50fed0e5e2db83970dd50eee07a8960875b165c07a8bb514390e5e2cb86c684b3046c5734131833204c2099c27b19c904c61dd8a6a80bb2bfc02e82bf133d00de01b827b133503a601e864503f9031e1f48640806f168c01b813101d2031c2db86eb077a04cc37f8259072e2f144e686bc872f256c42286fb0fe104ce54785a30b6e0664287813308ee128c1598397170225a44d08bec872f16dc37885f3070b256c3d9893e82671bc41db848112d22e543f940c787f2289421180f512c2031c57f838514261ce43c1899e81d3168c099803702622a3c2da86eb1bae03a439088bd056606644588b6311da211a074c5a3151e16d4375839701d2211c27b825881d3168c2da86e90d321bc41db8977075a1fdc35e80e911690eb627b88ad01d2210a1cbc5a3151e16d437583bd00620eb4240894f12ca0e5c24680e5048a1a1a240c1990de20edc37583bd0b4625dc59683bb8ec20acc07289a9182504ce098850b006e0fe407a80c70b162962098c3bb12c604cc4aa85a307c616d437583bd0ec21ba46af80370b2e1a3c09889810b461202098c03112de092c5fd813111010eee2d1847309e635bc0c185b70dd604cc2cb83bb04ae091436e85cd0cd10eee2d184f30b6e1bac09983bb0cd3264c4a243bb8b4604cc07285b70dd60ef43b083ba8b9b) (ReplayFast.packedGroup 6 0x1724140823d09f216ac3a78c811af2061c42a40d984c60a0c0e880b31481016e1b68b3c804f140c27d883e804716cc013825701b2008c02d860f0db61cac14f801d083e06a414b405b84ae16cc01380d90046016c14d8270852f208c3f683770fc109c614b809b197e1b6c2e4827085371b6c2ce80e50136184c464405b8db6016a07bcca318fe06dc59a40238b66009c12b80d9050203dc00e802316a603c41c640f78b66009c12b85bf08f20e7460240d98b7e03dc369808901b109c628e881104520f7a02dc05b0d32172418c4023847a008c3a78c5519b5031e419885505f62102013c27104ae16cc48080c701e2009c00e872b0c1e0c5416b40278b7a022401340c784ae132434c82810db6043c688805b0c2e031a138c2570b661b6c07a83a1003a0a6c42384510a162d4c57b81af04e10e862de8764862b1bbc228831507410e461148cd0804f16541c880270ad21a92009c4fb00251d3e3a78ccc8ecb141c23c87648353183c2e482db062e06a4446877510d50b2614a854905910fb61f68864871b19bc1c642b18b9e0ac2456cbf90f0630121f1c3e30b5d22961fa86829103020c3ec486d80d62ca40da8b388f4709ec2f643df8b9235e41ef47a189fe324c0d3897c8e9f333c4c68ccf0e9d16ae3ec880910521e843fd41e984f207a45348aee895703ac078802c87cf262c1828974853f007414f85c90f4630bc3cc84ab05ce0b8c44083c70c962a8c2d5429f87ce1fb43f0881f101e2024413824705760a7a417c4fb105d214627d850310d11f7e13987de8f43166c37e41d589ea07523bfc4ff09f620723bdc5af11f617b4495476189fe27f2009c929125e004c487474f84562152155c199099a0aaa382c50310611b9e0da825e87bf25744c1897b12d60de41ef86e68e03203c3d088088bdf27d446f89e302361d844c1451d87ce1d3a289c48d099d13760c381aa8957245c49d8931125624441bc83df0e010c5618a889d11a6046c50c8be8862b11cc2cd8a890b5e12ac12383150a3a195c42844ab857611cc49b89171246069c55287010bde1ad41d98cd6862b166c23a8c350c9a2a8a14dc01d16e22a242d7886d0dde166c25583a10a2611d414d88cb113a239c26e88d2853716bc18a82470535144e2d7877b14110a6e2d781a708ea0a6c28e85130cae1c1218ac315126d12ae00e882710461f843bf87ec862b24f418a84aa910323043ba88e08ef71dec428486d910225723bac2bb0ee91d860b187de8dc32fe43d98c04852f17244c187fb052e2572309c6ff0b6a13fc30945b58b6a1bac1de87610a061b8443648959082061c49845ad89f6140c3eb43a1803a23941d0898a851727d40b189828353061c14581a9180511466178450852f0a5c42a445188a21f6214bc8a7130e25ac47d82470b5a11c414b81a890231b6c42a85ed1109051e02581470acd0f9e1f38819101e0f7c404474f903e203c3a7880881a303441b646298e122d4c0e84451902a209c40787e110221fb21d0c8a5127509c63148229110222541d08247114a11444618270874322dc46588d311ca0ad41f083a0914b27b44378a06912b24dc44e89231276069c18280831952012c5cf4629912a1f6226bc4d70c512256419888d108221bc43e48898f022dd2440c9b71182270c404891110df046c563461b8a0613ec44945af84f609dc47d429f8b5e0de4239829e87072b7c30d838285af0b5c4ae47658eca128a382c93d11ce279c4f746898e0a1a22433c0b10249181e2cc860684e309c449b485d91e6058c49245ab93a6270c2d589f690a324dc4f489e711c11e8e4c18a031262237c3d1888a909b0b744e689d5109a232a1a7c34f11bd21364398451122d09c64e989e904e222321a7ca031262114444540d9869e15a406c484b810621aa16bc8c1136e26d44e189c112220b74539824709720b5a16ec8c1138a21ac228891085170b741458471140d073e0e78738908f30bc42a88a712d623ec4ba88111315137628984dc898b131425d482f89fe27ca3bbc2bd01e51d9615287768e871d943a14315862a0b8a3dec5730355185e2cb82d9119213ac2b98a0f0f790dde12385a90b320ba47068a150972109c1bb86171b091fde27f82e88eab290c55e472b8b9200745328a0313fe237c4c1888b0a3616b413c88cc8dbf26bc28d89ac8dbb16645f342c7803a262c45387f30a2a16a416344f3935e0c144d1418188f2060427942fb95d2175c33085111bae1cac131405b85f628142cc805a85f7016c2cc86dd1262222c4c187550e29016e61782fb09f21fdc17282d905d2198438684eb09720e7c449898d11ce24f402d86de8fef261c50486fd111913e627c888a8fe700744c588a710aa303447d47c1883211040ae469186be297227cca050dfa260a242c27b13150bee348889309f2222a0b3c41902ce00ae015848485df1f0417d82ee8f8333dc5a082f519f51ece15f8b8a85f70bec1768b428aa7154c3d98cf905e233da3d9c2ed05ee34023c6c9c50a36270a12cc9c504b224423b6c4fb09fe2812271c5731199121624286a483af138c0eb470f8b521764632870e8ed31da417882fd16c11da65b682f51a6d1d9665f83ef0dff13fc37f474389fe140c42d47418a2a271a1f1c11f07c6268239ccbf703ed1c1615b82b513811bfe28188648df710e41e946dd940a))) (q (ReplayFast.packedGroup 6 0x77a03dc0390152250c1684013857202a400980390112225c2e186a101261c64374816310ba086c0b28816802700e405482b90b8601ec28180eb00261c640b1885d102e059446a40eb8b8602a401c81cd05360cfc416407b857213bc2e186a10dea135403d83f701121c1c0e5828d084e1444111846b169e09945cb815d04ad022613f802280f71bac27284ef0b8600e438b8439083e01ec08a83f70392039407580f1027e0224040846708d6177c1df8b4f0d31072632484f6812702a401c88d511360724467850907ea0dfc21086950bd6024c1d280ed039e286a15cc01d015200e44a180390152228c0fec8f30fea2e6427d81651301011602284c282d310c4120411f8106289a054c0d704f6035c13b80d7003a02a415c86db0a12168c2db86eb09d2170c01c811f11f205a402a411f81ae007405482c7023e1b6c28485a30b6e1bcc20d86f1063a1bac27486b70b7a296447881fd167d0b1e2f08b3e857309dc3f142a581ea229214fc1c11aa50a6e281887e852f020c1828bbe84e308ac2dc402f884200ba127c59b12a1093623b88ae8297052c20842458b4e114a120c37d080105762c8815c84430ad40d0421b9abe170c41784fb1922237422288dd0a522782009c6a10dd6375c2e1801309f61dfc46e8bcd039620840e0851117b61d820ffc7bd119107f627f8a2f07e21c941ae82b7151610a4215832704360bfa0e8c2bb0925033e067834a839b0fb443f41af8caa032c66c41a987de15d20d0ca1714a614445c84045808a06a20c7c37f07ea0ea20c0c4790a0e071c292826282f301ac4368b1c82ef2a1c3b3835882d30d7c37c822303fa07dc040803d02ee0cb45228a3a8123177c2ae846c807302442878915030222f40d085930b0e164460987b3003a1f0401c801d07ba1a840e587070dea144421384d505060f443558a8f07c62de201cc1a1012224542c88c130f66060400e803903ca15441414039812206842c68181122a16445918c130f6600740e88a6d0a1e22f43e084d10502164c2c381790a6e076c24481af084a07340288bf31962323468181cb02d2082c01c83410952063c26b852080a3042c02841cd884e102c0e641d18a1e151c2ad82830d5607f20d7c0910302068448a859118261ecc0188c77035d07362318511050506be140801d03961fa428886ab0505068600e80910302095c45e850f122a16f423c8c0503420e740f2804d0f8236b42c28283020e043c28886c1156a0f620d4c7390c4a027c0ec41a1980a01342878915039e1dda0c0c091122a0604609859108f611f425582568303024400e818b08f206042c581a104a616f4075804d1646245465584ab14360a94258828283430244591801d0b161a1c2c38281030224546b284b315a6073402488050482027432387e8830302442668b22828f177c5e9408b8116290c0a340ef81de19ba091c5491af60a0a048c023004f2fe400e40238046009c0c086db09fe1a8437a84d50d320074048812302cb1a84374864b0dd6375c0e58707068614dc2ce84d11042091c5e6825f0342140c104412399260476577882c8123140c41e40278db6167446484ff0239008e0118091004e007436d859d0b6e072c38386eb0a22109c6eb8263024607045e682d1025713ec3824027803a1b6c0e587070a22109c091802705a1048e1318c0508f22d4c31480d91b5a027c05780b3070e048c38b81ff06da173c59e4091804603d45548c6c80b71414110402380b602440b2812b004505fe20f81fe82570a0461785c9197e0ba425c824505821a240e8817f04a62fc444a826d0256317a0b2c09100b6008c1228593197e29ec61780f516ea05942cc88df1262260c2f7828b07b505961748e0d0ef612e42138abf075609b2063cb2f1971024602d816514f6008c127824d0b22161c2c68593018e0a042c880910a16128c51181af117a29ec61782e905ce233425c83c703521fcc42686de8353164428584a3049a09140d441af8b36212c51a41a9985e0ba446684b90a22098c06c81c1013609ac3bd417f901e202440183e10e0102461408c2f047a1d3c0488a851af2011c163898c818f0a0427785c10f32186c25084a30d8e1a9445e858b056603c4021830102fe031c5f18ae1036e2f72063c7990a0620cc44688551082031c0958ac682ff180c3ec4165804616442c987b30946174439d411d8a061f5202dc05b004609342c885870b1a164c36d801d02ca0b442778699098204741104165803a16740d781650db60b442db86f509aa132c140817f191e32cc0da828d0f4105fe2658d07196616dc0e584a90dd6319c40d405b804605fc127824d0b22161c2c68593003a30140c585070b162eec02d8afd1829016e00e85070e3e00740e587070a22109c13180d90c520c2c04f80af024607fc2e7841f00b505fe370801c812308f43a7861b150a35e45d3808310a9008e474802304ae240413880f1012205fc65f8c2f035232fc2e48281185e0ba425c8107021e043465f8a7b0b92383416081e10d120bbc6108cfb023a1e6c1da8bc9069e0b7415c89d482ff0a0461788bd02fe08f43a7861b150a0ba425c8d790fe509c64808257004603c4048801d01ca03c40bf859d03021bfc3a185b483031b6c168417f8b7a3014283818b0b16202c1ce8181143612c4295817e83a30b043448c8a8353) (q (ReplayFast.packedGroup 6 0x132a1a2c51b104d028e3fd85d70fd901f65fc80a300f90b2e35086f509aa170c29c81ca8387198437640d7937a254c0e18863068a0b2c06b434581c626e20e1c953038626e42cc85030e36201a0e1ca611172242c13c85a90f2a17e428881c10386098c4dd407b88e201ea165c27312150aae13c82290f290a260aa84130a4e0a0a104c3fd1af507ae16581190d4505b626a86ec824b0f8453b409d813a24da056c3050add027604e866102da22340568125141105b604e865f1abe1984273816d1046261c13981870452140c04189ff173a07ac2b681c1038617646088a06815b02b404ec823130e09cc29786ed18fa2234504809d13ed05b6411898704e605b4446852f04521984273864082db261c144809d13ee31f4056c65f1abe02b42138ab2815b261c0ed8537013a27dc0b6811504e631f433082ab13d2058c07989d30da2173c056416d98fa197c6af86611bae2d3436185710aee05b43d18c7b0bb6134c2168208855710a408d8a6e8513208c4c3827314121bb43308125824a32844ff4125930e09cc4118a090dda198415589c309f62f12056c987015a09cc49b40ad8a1a02b454189c3013a166c4fb898702c617b427a84ff140e27fc47085a905f624da056c09d13ee261c4f48429126e09cc08d8c7d14de198204ec2810bbe02744e18423126e00c4557828913d102761c989ad068a143401889e9015a27fc0cc82ff0a9615241a08805013a1d5401e8125180a24dc220811b187e31041798b0285ff06643da40ad872616644c3827b068a144405684ff09c62472144c28905fd0d162ef850d05fa158c55e834189962014312865504fd0bf649b8987044600c44f4853703b60bf219fc61f16aa174a17ece2d0cbe357c330824b1bae09cc08d86c3169a15c42be857702da2fec3ca8d69041109c62cc827085af127416042b1850207d629e81f505ad0a6625182c908f60212133c4b5043a0a6211ac9b7056a268a0fac2fd05ea340204ac01b03ea0a0404a41f59b1e02846e386228337009416f81e28327064c4d88ce11295064e3ab89b101c6140c42f40fb8862038206ec5a901ba097a079cb931c49038e0cc803881c303843fe89971156266441088fe81c3038428881cb133103863fe894101c2215c13c8229128222ac2f8899881c326644a086a10dd6375c455801d17b607046aa88fe812f0fa458f82fd05e22c7203fc87b0452204a02cc4f50c2100be4338268801b142c0068483005e096c134862d031602cc0508351030229242b2402f8a160034017856509be128453c804f09060d44133852300fe01640708381012e0654454878301e616cc1e680e281c3142c241800d005e159426f850b094229e402782c280b30484006802f0596173c2b2850b09060d4413385230b7e137c2508a79082a03842d986a900b20fd41e940ef8336064c01640d581aa03ea017c50b090603bc38585bf005e103c2a2826304ce066458841739332269c4a689090856293a077c50b00fe1a8c2528173057e03ba0b9c50b0d46120c2c88669094900be2858173094200bc0b9c50b0906163c23c89cf056219f2017c02f0a9e142c54186a8805f142c53c870b04c600bc3544121801a142c2ef856106a2137c53c81471481003603f850b068a0abc23c862d031608d452082a3001a177c1b48ba51772025c52a81210f05003628582af03160a6c0fa850b055e18b415183450b7a11e40c58a41174a0e0411a809701c2369400681730b650c966758b5f0372330a0b9c50b055e062c0ca850b055e11e4316834514822e94151842100fe20d2070c59502e6038432c42af8ab21e743c842358c5a062c027834500fe0a8c23c8325067e0d241578235078a22a219fc5df1772197211ac3450c5a29042858479174a1a54316850b08f22e942de87bb067e18b403f84790a1608d42328776864b18b43dd85bd064a0cfe2a689ea864b02bc0c584790a1608d418ec1990e11045e2858117094637143228566822f045c08c856681b3151c2a1401f803e03620f9c32503e62eca18cc3550c62158218ac57b053e2792185c50305c90bfe08d8a4a85bb12cc393422b85ba08cc115884485bb21a4114895a85af2d0c1788b4483d308a40f442c78ad209a404d8266857306345d685668537027c315427f8d0e06642c88c1284cb0d741af888280fb08ec03e87330ee21d2c1c886cf0f8905a6411882708ea05a210dc80910461f643d2882683fb2aac0fe420783be21820fec8031012203c3ec83790ce5077e11481ee83af298c498416b82d6081c62640118ea6004417982f91a310736287847d0326128a0aec17302b906b627d880c82df2c54588844682d3203c40a8169104d008628587a7004205bc0d641c988ea100200fc01f09c2075c568417d8e12098a0b2c36113f60d744d8415d82fa1ce2075c0af016214d2054c47f0979024e0b9802c8113167437c407b8a02137202ac489002613fc0c186a10dd61adc24982b700a9004e009807a80470c040e081c6802713ec009808901d6008c01c80a90b42024c27785c30b6e1c6437586f511fa2172075c0a90072008c27785a10b6e1c1c37586f51bae135407585e3125e244c0188431123503ae46388dd086200c44674093918e2adc46a4089807202a4649801d0b8607f2009c01d002601ea011c281007202a4011873f0476) (ReplayFast.packedGroup 6 0x5600d80150032067425587eb0941008628585df0002119c21180b916de008424f8dad010e0954140830c8043007c2ef800108ce108c2858b6f08f611f423b831909320a5420480e108de005c23582af0e8a007404e8803134626bc1828bc10a2214c41208b0107660c9200fc0010a16177c00f80210942223c2c485910b06010c16986328043007c28585df023201042b583691b1d007e00b850b098e007c6f881190ea9007e2ef801f0a9235f408b803f0fd5007e0638001802e06242ef8085009a056c005800108b229b2000c01f009a005c0c4815b0016131c075850b0bbe034c00f804d010a131c00b80eb02b2055405780010d7e01b40c484270bbe157409382fd08da05a4017842300421bbc01582d518de34dc6628c4b18560ccc06181a5034e052a026c001003e131c35f808500da109c00b850b0bbe29d46658a7d0132049c17e802f012e108c22c86ef00560b5469b8d3d009a0bdc3218d1c812f000404284470166177c00b8189050a002c536402b813a26bc0e489a2803f0004015850b0bbe007c04280170a16177c0588097016a2a8420b40b5802e06240ad800b02ed025e04280170a16177c2b18aa101d5021600b80850f320004036850b0bbe05bc6178097098e02742d2809902b603ac2b3845d08b62a9c2454099999629f42b34097800229d40b7802b0a16177c2b1856b06ae187422d833e810b01b455a401f94ea29f43c34001803e005c01580990bbe02d4036843d0876142c0c48001082e022c2af8127010a025c00b85df01e22d4c0e9855f0f3230bc04e81c7084e086c07b82590b4a280204bc189093a38c40f98cfc810b177c0428116803f142c00b8189005600043aa801f1be2190c251808587ee04243b9401f8bbe02d42858567002e06240158099000210ec29a821d1586087c07884170116007c01c8c2f043606bc042845901b102162858481053211040bc8097072e0bd417881dc803f10ec00b81890056026400085df016a142c2b38417011612740c181891586087c00e801f05d602141288702816b005c0c4850b001e361a000c5b10e4211dc45e84c70a16003c05a896d16e6000205ac04f08ee0b0c405819a813310ec21e80170a16177c336809906d21d54263856a813310ec21e866d0a16177c05a81f90242086422d85668057245400b8189002a02646c7806d0a16177c11d80cd005603fc069c5630ace116c30a40cd80f2131c00e80d280db01b428880170312142c2ef8b7f0ac6159c22d800f0c2901b62888123024e01b42ef850b03021584263809d084e005c36f80cd0d7e1694017810d08b227aa086c09d0dbe0b54236814308461e3409283e10d5e1a6c11a83bd070903362ef80cd01e3108c1f9846c819b177c285856101e203346f8810d0fd6045a078c43d1c620fdc26380f107960ac2078c3f70ee6044c078825304aa17f438181f4838f083c0104181824601b422d855682ef116c2ef8a6d1629050e08c83ac80db005c0c4850b0bbe002c036815b0421049e00b801c8247144428585df0ace116c28585df0ace0d9c140833e82430cfc37281f8805f00bc4ea40d38e961f1414b87aa813718c46bf809a814b2bdc1ac81770286128a04dc2ad094501363b48d3c805f11d42d28b0509ea146c362402b814a029c29a40178056067400b401f838e200a00bc01f005e177c4ed84790b7604a401580390032142c3c284a30086026c024804d0036005c5fc80d302420a241b9841f024d026e23c850b0946128404d8122824317341a58a968057007c0158d7d1b1e031c04d8a74818f0444235402b805e031c01581810b7a177c4ed85f508f216ec10b854904c6007c0948047020a09bc01c828304a20482137c09d10c22534041822917562ebc2548b9a842f00bc01581810a16177c2fa801f01c2169c35e80470ace144410b803910c225340418503045228cc46642178306177c017850b0ace14440158181008e072c0e342078a060b620e3c861129a020c1148a33040d06be01c880310c225340418229174d060601580c70bbe00bc4ed818106d20d020c0c1990bbe00bc28585670a22007c0708039121200c42bf402b805e177c4ed801f08f216ec094850b0056309c20f842308c2159c28881af0072128c5a9809d03021e140e081c702f2203c40a8a630fd9071e16a8b6b139625ac1378916835f177c017802b184e1184063801f13b611e42dd8129093a0a04175402b8bbe187c01785df13b6007c23c85bb0252142c20f802b04c60a0c57d82ef042e11e4285831d094504862d982c68057108c20f802f0bbe276c00f84790b7604a41648b0f035e00aa063c02f0a16177c2b5836908f2127c613841f0846195457d802b80560b0a048cb4905ea341a015c805005500be09081c70122006400b801b115a293402680c7006200bc5208269838a1fa2048c1c70a96098c285812108f21c2c25182a30586108c1fc8090838f04842858479093e16f42ef86d91749048623c850b038e0a0c2a5870b0315007e00f81990c5e11e42ef8171050204840ca80c70b76095404d826900520c3609387e8803f0fdc23c850b0946128400f85490246107c18686fa803f11e42ef834f0a16128c3e08039013a16f404d8a5903022d4c00f80e90562268c4a68909116e21bc401434f8b8e276a1a5c09d101e0b5440143498b62)))) (q (q (ReplayFast.packedGroup 6 0x63c2e88334812f195445240958a2a36dc473408f8ff6058c40c408d8ff61e8c40c408b89fe06aa044c9d103ae278a043c0fb1345021613985e880db0f942f2400d85060a04006404d84660132035c93f12b60d7c4ad884509fa1fc4115808912b900663fc88290b2e015440e803901c6060c3eb801903dd01a62d482aa80cf144c26640598b520bea029c27307b5013627d8a1e8087140c5e540418a0a059a01fc281006b16f42df809516c9000e40187ef0006200427a8ce08007200c00181830025000e01f8509006a00bc401859d0fde1a8400186eb0dd2375c6af83150fc900fe40187ef006a00bc27f87cf04f207fa01ac80301c617d2019cdd7053d00be48180330a6e1de43be87ff128e09cc4d585970b3a16dc0e587070e321bd439485110686052401784d50bbe38b457782230462089c42d860d0a1a0c3c2b184cb05b2129c27a85208067251c0c9890304e626ac16582d0805f058c4d2402b951a2362014c56d0f29009626380a8804716dc37586f109ce17cc29984db0459008630280230c05007e4c6830313f500660ed85ad03b609e4168874e802f09f4103401180221f9a00ac2330a81004647888991256168c008892501c619fc41d401180aa24aa005c4730c0d001e1198bd6800b084c57a40018a16051c00b801d00160054263809d002e0014166801f0002142c2ef801913da26bc4e282d5056a166c4ea8011090a0084045869d16d2001c1ee82f507b2054453f4021802e002c2638015013a00642428011138a166c4d782b513da0dec01083d6802300440058017002a131c04e8019138a26bc15a89ed06f6170c3cc832300420e6434686971abe107409f83ff156500460058017098e005404e8019000a26bc41388e5034e271415a89ed06f6007c28585df00221e6401083990d1a1a7c203811b127500860058017098e005404e8019000a26bc16a89d5000203941fb846b04fe066440580cb046d00462cd89af056a0dec010800700220f0c24282e680431a4c34683b10d3e0cac1938407025a0d6c17982b91619006627a8019136e20241c588c0803313d400c8235056a0c144018519116d006601280210032234a010c4f50a3611d41828020804b13d428d84750c7a2054010c05914b60084365812f0c0100861828b690dee016200cc51b14422e84257401185e20bb419340058002002c00280190aba11ac2638011002e142c1fb81290166028452380a48033004400584c70832007c28585df0ace2f1c04d8631092e0e24007862704aa044c1e786188023002c000854917060b72002c00b0002005c002832f1c2600bc2a4863514ce0cc469940058016131c093809d002a007c0008017000a152c2a4803508d6006403b84f30c7a00841c1802900220a1c012810b021e06e410181a715f201a45724029898e099c5a98ac4804312744058ac502f1006600f800b000a152c01a85df0a16005c56d8549024e131c00085370892338c5ab8d2b1a520094010804d1a2632ec24e81b904063254398803314e1001609380150016131c00080170a16177c29b8449003211a42b381c70056001401f8029011e00946958d330ece008468c403f997a32ec05f80210ece32d2014c03f005212743b38c9518d206dc01980bb0e6229c2014c449005231ac63180bf004100fe105844b1a5e07c457b40298176112401f80211a522bdc12d8e131b9200a40588bbd17a204b4624403f9a262bdc12d8e131b9200a40588bb717a204b462240058056177c28580190ace007c00b8b5716b22bdc3b38dc9000900ae2ef850b0032159c00f802b16b20c7c18d8acf1696032432a402b802e002c093863d09e6005426385df0a1600642b381c7003e00040158011198212740db8c9a8057002c00c8015098e177c2858567038e005c09384f30c7a00fc000846b07ee00ac04e403f998a34dc0db82f9193a127468e402b960a10c402140198016131c093809d002a007c000801706b60a742ae80350032014c0158ce319d233b403b84f30c7a009401f8105194e01ac0d3820b093a179c327810b1bda043c60f80d517dd00fe6768ce919a613644f689c507fe0ad433c8bd5007e30ea015c019002e0a74093800b098e00040208d2b0c7a06ec0dc802b1935010600c801f0016157401a8017053a005409384c7013a000401280411a5e013465d81b906890136029810519aa08042ff8067192a1b5c67f4041813a13cc31e81bb0372013428d89ed138a0ad4020404d993a331436b8d088087146c4f6404187fe10c458283f707b20544622849d1871006600f800b0aba005c14e835b024e031400a84c70002142c5b08b5709e6010415484d9166204140bc8627003101065ae89ed138a0ffc15a8679160e2f5401fcb0502a20f741ec4035806a2c4c0608b38806b02f405d8c5a805f00bc19d83431a5d00be695833d1a8100ae66086d71a0900960a4814d029e30dc6308c1701be054a010c03505f20c4200cc01f0002002c24e8b4b08d60da42fd8321159d00560008423002e0dcc14e850b001e2962005c50b0bbe00541fc800b0b02160c24f80191b5a043c17f8c010c4e023458a82110619002e140801507f2142c010849f1b5a006416180250942202c354800b08bd008600a858907f2142c23b80170bbe0bfc60085d30abe18fa00ac50b002a008200ccb170941) (q (ReplayFast.packedGroup 6 0x1a444ba407f847a21ec00c897300fe027c38d809b85022a12004c0990116000443e881513ba234c4ba85a9141a2bbc62e842f0cc2198c26a84ed09ce139443e8229184a020c62780730ca205042b881850012098204cc09901160b4204cc09b011602642ce8a91013f140c43d40998136026443b409b81c6015403888ce8133000435086f509aa1ca4071809910921ae443a40998b2e005a045c27b04ee23ba038c05500e2250c4798247003a168c3fa882112fa2a444c08af3038215e42db407180e2015400e85a30b2e16dc0e587070dd21bd4394864b09aa022c102834309a209ec5d481490182015c60e852080af0c4c18780b10166015c12e4071803a129c03880990446026c28285df039614442658562813701542cf8019104224ba04cc0550b4616dc37a84d50117250c146407180aa168c2db86f509aa1ae42d185b70dea1354374864b0de20edc0e5851f0e0e1eb413d8ba9051a057c0388ded102e069c54e825d0af6092429d84ac80d31c3c62380dd068614840a4830f015d019e1ae82b50b86019c1cd8693077a0ec4356832d0272115a033c35d0b8604dc09d8ac10d0a0cb2020c03905ae000c00e8199032a06740138251050200d4045806701321334020806902220bac2a4829b02f9019e00183fb00d2019c24680408117126c001809b0132123403481110c4e0baa034c2ef1afa154a017c18703bd000e59f81e1005e000c44f85a301c606444214003805e000c07180690326000435086f509aa2bbc052406980061a840b686f4805f25340178273121100be0f0802f0326253445b80030dda19846eb85a904661e542888675135e098c0e08d55121100be3c5802f10c2143403b81e0805f00bc4d18003129a22dc0f08a0d000210a44d3402f805e2184001894d116e08a40348aef0a2219846eb890903c217e460681c104c626ba017c50d0f1600c44a689a704f61ae43308b7d005e01de0288076810f0fbc05c40778d92066433d84a108f612aa006c01d03961444006405183320142032c97b0baa25ac1ae824480a3022c1dd8b5300a2151c2ad8bb1100a012432a86ab013e0a9c0ec405180020eec5a9808b014608e432a8065155e10942ae8a930446143c07484950072131c261828105061f0403b81e5081a095c2c3805107a207d404340a38a1e022c07484c7007202742d28001017a201432a80cb1b8e159c28880a3161602fc63980b7194902fe04e802b034e058c45340a3811e028a05ec105175a06c40c68bb11611022e31c847b039a2454255827e80d7022c4ae80e3002601aa045c0bd12a9004e4ae801310721e24168401392ba004c0c1808a8027004c4ae408b8116038c4aa408b817e255c04584710b86123c35a864b0185022e05f895708e2022a061c8a111d62a8c3f840bf817a255445e81830e420acc4ae80e3108a11dc28585970042007205ec05512b902ee28584a10002046406781ea81730fc406b40b783762c92038c071180d02d60388224807701c401d40b380e228f2058c0711cad02be038860c810f24244a680e102e6293c0188086814b216463e88368137132c00084cc8133078c23b819e812f2f6404e409186ca229203ccc0b0f0101de283867080eb07540008b7080e7166c174407180e21bac0524071812e024403880e300f2026407a81831bae01d412586b700e601dc00d84ff0eb6124c14982b300c21d7204cc013012101c604d8dd700ea139c04c807100f21cd4513871c80eb02640398075015d026e2738099012201c403a8039030601e439a81e70e3901e66eb80790131025e04880990b2e026c059809700721cf413c830a812f01cc27381830162375c04c8075012d02ce0398dd70132024403a80e3015d02c604c807100ea09e40f6409b89d2026c6eb809900e601d43618758815f1b0c3af40a989e20b92052c6a10121026e03b80710d15026604d80990e6d026e04880130306165c03a86048133024407180550ed5025e3618734812b16643fb4091812a1f1c3b7827b0ec602446eb81c30e6102563b780950f6e04f43108e17012d02563b780950f5200043df807500621cc43a481870a0207a204ac5df012a1a9c25c809781221d8a04ac07300ee196c20284070f2e109c1be83090f3d02463b7807980e601d4361403d84e635545c486ed0b89003e19c896d16b6006c15e800f01da00b65fc850f01de073c016400f87e6003c235800f12da041c0bd400f8846006c1f9833902621d9c0078001057a143c5ad896d06fe109c6c3803d06a60f2423b815d01b603e4016403d803a2dc401e80790b5e024404a8097153d02561728e0d0e1a16a42ee809511c9025e54d82f1152900f600e803d050207d4048c9091346064c4d7811b048501e60e28dc702ae0dbc3728e31071d006e07a801a809f0a84391401b87ea01e41bf86830d2a085404b809b1ac6006c134809880371a0c10a869506fe01e404b809b1ac609a4341837f00f225b404b809b0c122ffc084809105420b14027801b002619b41a38e3102ca02862678d0e8123124414081e109960244688409b8162040c04cc3d9069a0f5204bc6950d0625b46d4809702b219da04bc96d0d2a1a0c10a80791ac609a4221407981ea00f403c837f12da0fd433388a5012e085430480cb009236a401682a10922078426580b680370fd41bf801b074a) (ReplayFast.packedGroup 6 0x25406a80d90e2212fc07c407581be02dc04a80d502c601d4001409581be09e4000800d012a12dc08f804080eb037c13c835d0805003e00780f3001e13bc069807500ee047203ac0fb001f01d405b80dd0b36037c0078009018200c43d180d48183010406f80dd0b36036c00380b080eb03742cd80b101be09e417286610a5e0102007c0dd07fa003c07c807506f6166c0de80b080eb047407d80f309de034c03b400f801e01d430780010f1d01d606f800f016e09e406e859b05ca1984020852f0161003e05880dd0b3603640ed80df019e01d412385a904e60b941718e0d17ae02143268e17086a10cc060825f02d63552006c00d001d025e006809680cb00340324075801a01d2094c00d15ad049e006884a811f0034047408d801a0232015c00d0055007e006801e80fb003403e409d801a0272092c00d15b1048e0068880824300340fe411d801a075208cc00d07cd045e0068cce822300342d7410f801a0592086c00d0c35042e006876c821300343a04107801a1d3a082c00d059d03fe0068cbe81f700345b840f9801a0dd207bc00d155903ce006879881e3003439740ef801a1d1a076c00d0f7103ae00689d681cf003448b40e5801a23ea071c00d12f50386006898c81bf00344c540dd801a271206dc00d1415036600688e481ab00344fc40d3801a1f12067c00d0f85033600689d48197003445340c9801a2302063c00d10310316006872c8187003443540bf801a224a05ec00d110902e60068854816f003444840b3801a2362058c00d127502be00688408157003449e40a5801a2272051c00d1221024e0068832811300344734087801a1fb2040c00d10e501e6006880e80e300343ec4063801a1fea02bc00d0fc10156006880880a700344e34041801a209a01dc381001100e608a8bfd0011001628481f7000a07ea01bc0610011009e0d98008804b357c18a402389fe0742007c9830046003c66f89f50e22237a007c023004a003c49840259116008c40f8931011214bc44b86610b9232fc5ce40239262008c4e8802513ea0a2c0794025804e00dc40f888b0cc208a45278427004a0e044e08cbf066d009601b86611bae135413d817f022a2d342b88cbf05d1008e49880251116008c4fa8717022a00dc3308dd715c6237a012c931004e27d41458c7d0cc200e419b8025138100e6498802713ea31f433184ed0cc2375c40f876d03aa00e46a981c115e6027455188de8073091c46f40278062009c01bce2d103e08cc2978a050062222a013c2730cbe13543b680731382111446f400f801202244c1800f1382009c08d868905820a0461e855517e1009e08d881f14c609cc07388df0b52091c57381a30fbe195c6eb843309da1984055826100760a32012c05311bd008e4c1881f15de197c6af86611bae13544c182790892140c03982e5138215b42b885db169a109c1d58cde804308cc52886ec803b00344b5401782020f3c049400d80aa00e400e84790b7a009c01b800d093a005c012819d032a1e0407a88a50b66186200bc055006e003400e80e30006133400b859d0b6e1ca436d85971839005e0138039033a06542c58041094e038c11e84d10b3a00642db86f10dd21bd431b8d5f0c96135400b8021044e08a411888311b6e12bc5d483430a42052402b4021893a06540ce8183037e018c1c1825511120daa00bc59d0b6e1ca40718597002e214a006c0550072060c00e850708f2038c2cb862d001a0acc2ce85b70dd61ba437a8dd71abe1354038802300f20084429407995de20c4257851104c607046aa883e8047000c02a801d006e00343168027007201c4071819d032a16742db823d0eee060c03c8023046622241b5826519e501e637885f30dd613a431682b30a0e11e400181ad034101c607180390b3a16dc39481830b2e00640388079002e1f3203cc0190b3a16dc37a84d50dd2192c6af86eb1bae060c2688023073e00f43e540718fb6008c3e440418a0e123425984c4806f015400e850708f2038c00186a10dd61bc427485f3008201ac01b81ad056a06a40d08274806f000c02a80e3008201ac1f7801d0b3a009401b83ef0d421ba432586eb077a1ca42cb82b5072a15f400b87cd041a213a01bc82b006e2e32020c05500e20104006407180e21a843748d5f0dd60ef402a803904a206540ce801d0a0e11e4071800300f204ac428850309f612bc4e6851110e20a0c25d871e80f31a8437a84d50de217cc00a8aef10d209d40d440718d421bd426a86f10be61bac274805501c600e400e859d0306141c23c800300e200642d6802304421f42038c05501c6000c0008825010e276428186b90fa5015602a8081014602bc00e8071014a1d440b181cb11aa144407a8b75090e164c03c40af81461a8437a84d500e204743ee40a380e2228a040c00300e2228c45d827b0d420fbc4ec86eb09de0ef4052816311aa020446e814701450296038859d114609ec33540a3910e002204fc5410005026615b8002812f144428b809681170d7c00140818b2e1bac37486f505ca357c26a85391631002600180990012278c4ba88d3011616a440a82b70b3213fc04a8d79123a36742fb857b0dcd002600483bb001224542878099010201dc4f740818132000c27d89b70116002403fc59b06be0ad454c8a2b0446020440240098006002404c807f10fa))) (q (q (ReplayFast.packedGroup 6 0x3428780168047006c002802d00a6038413d802101560cdc330870d0b360b6c18b82e90972142418a801718460032010c02d0036001402980e104f6166c00c81171af1002628480e500fa2f32002c009005a001403580550466028c01080071c5a14442b885c90cc200cc13140058b36002400d802d0052044407282e905ca12e4386802b0046060c002802e80470444072802d003600ac2cd82e50e1a008c017c39f0139008e004859b005a0ba425c82d909d600140cc80230019001623f801b000a07045e680ca8057166c17286d5020e027a014c27b0b360024268802d066e0ba432686610e1a12e437686fd010e015c1cf85a900790026007800900360424010c06b04f600b40518055046600a40034009801e00b42cd85150012008408880a90daa14fc043402181ca0026007802d0b36044405480730d761c3425c83b9001214543668793015a17742bb85a70602109c136803900390026007811101521c3428a802d000e1b343c980ad0bba15dc2d38301084e2d3408a8009005601e200dc02f003600342e480430146039408882bb005a0b9c1e382db07620b9438686610146029428686b91af22ea42578011044614442ef80210ace2da41ad8196808700bc00d804302221724016800d008a182c064404585b60c5c1718e17023609b42bd8c22808700bc00d85c9005a0084036802f0222006c00682bb008605d40074043805e006c00680c1057600b4088807309722bcc0e0826b0af6247200dc1990036143402240218042177c0218aae805f00b402486db009600342e4802f009e02e415d800b830e01ec30180670015013e01686db0096172416d831705ca1984024800d005e013c011800d05762a940778537015e2ba47168161044e06d46118be9012615cc2bd8068809f0ba425b82e50cc214bc03f8a26805f030c017806a80971b6c024802d0002013c061806b024e035c114805102c6295c0258a28809f012401680590db6166c17484b905ca193402780ca80b3000436d859b05ca198402880af18fa02f2028c2e50cc214bc14881630021013e36d80e501722a8c6068bcd013a3224007404980aa166c016806300e209e4172870d00e613540628123010e02145eb8c7d011a057c000800d0576093c3018331016a0c1c0908057075e36dc3058436805b00b408680ff01e6000428180af017a02e405b80590125011602886c90332011433d402d805a13ec27785c3021603ec06780cd050202242d48479003206640028c0501d207045e685f90cae13b45c481b503722c6a016c4ff09ea00340078199003701440c540178332178c044400b8016003a00ac017002a006a00bc017002a03d40484017802e00540068599112e0444024801b024a0ba403a84d5017a2bbc0714017802e013c07a811100922294159802c809f225c1b5402d802a00340ba800f1832229402382090dba019200bc2a5002e005400682b30036133c1a484cb0db605d4007802d00b5012600a801b01fd00b600a804f16ce30642e880470dc6194a00bc015001a005c07a825705be030200bc3f5002e005404b4017981200541d182c5181e01245e1813518e1005607a896101ea00544b68017021e0dac083823d19e5005607a8014802f03d400b8015854a127400a805c802f03d445283f5057e142c5b980f512da1a042e7804701a6126405d802d0b620b8400b8aeb00c1005e07a896d0a162dcc34085cf008e034c2e5837f07aa0f4443c8016805b03d434085cf12da142c5b982bf008e034c24c80bb022603d44b6850b16e60afc34085cf008e034c08080a700be0344016817081a3173c20b829b01a214d431d40a7814e1a3a069c50b117a1a8c18c847d049a1dcc2048d9f02060182067c4fb01c1033627d80aa8183027427f811101321b72059caef003102c60838d78812f0dfc1d2823e80ff020c057407d8382025c5ef4027808e009a03bc03b008e0e9a033c30100cb2f2404e406187fa110a004c1450011011e21080088087107c004402b870e0022010c5bf0011005648a807c8007038c0018015001a01fc28180b6802b13fc001c0e30006004c0068599002a10ac226844f003a0adc51680b7003601ac03383ea802b004c006859901c6000c1ae82b7145a02dc00a801b00c9005607180030f6201ac0338014802700840828003005601fc36d816300860fac009404380420414015816301ea010c07b842b0cce0072021c021020a00ac03f816301ea000c1ae80430e1a36dc0654043816e020c2748beb00860ca41598061114a03dc08c843f008e28e2015c50b011e03b405980e300ee16a413d80bd15de08a4330866309ce13b417286510ae2060c12f88bd00550086047800309f602c4071827b06be008205bc163017102c603f8537047a041c00183630db614dc1b586b280ff023c00189150a1e0eec03b8105016202dc0b1806b00ce01fa05bc00306c61ec43d7844d0d6102c627d8104812b03940528711002101d61ae800280db035c3d1806a8083015c0998078806301b40014015979e0b9a007c00f00620eec00a4031801e005400d80cd001a13fc2cc80df0082036c01880d518ba0362018c015006200241b880b08083003406f8041046613fc2cc827b1af1005605b80df00ea036c117878f04f20a3433285f300060054020407580ea0f7405b800f01be) (ReplayFast.packedGroup 4 0x27a003c019000e0a04008850d000e001400a800902520252004c111001a13fc004800d0b320b6c18b80991462003c139859905d20b8c48e84b90049001e00385df000a108c1408035155e1b6c07f801514f600342cc83f9091500260058009000a00342cc8015003a13fc0058111003e038c211850d0bbe00fc2e9400b8172003427f85990db6018c13880e10132002a010c0b9017a1c44049401f80ea00c2008c36b021e0282003c019001204440858011001a166400280150a5a03ac073800700f1004600685990222042c16d85f3000a00ec00f8087015601345bd8010803f001401d8111021600342cc80f516f601dc01083dd000e043c00f40098222042c006859905d212e4070809901160f040658009001d006600c802301fe1b6c0068599000a005416d83b1004e00742d3852d01063834213809900360c04195402781fe00342cc871b0db6001400a8079001a166438d80050a5a00ec07a8b750119008e07f86db001a16640028015017202042d387a31c1a03f405e401981fe1b6c0068599003202c405c40198b320b6c037802300320382011c5990dfa09c40314019823e0062010c005002a0104063401b8076009a00bc0bd08560202002c02d0036001402980e10b3609ec01080ab066e0ba416d866109720c5c011800f17d2)) (q (ReplayFast.packedGroup 2 0xdc180874d0566020c3018503002628a2001c00b000e00240008005002a29ec2ed87150e26135420d800d00062bbc047400d800e002400086db000a005414780e30baa1152005c007001200040028015002e0082004c00b021a041c36d82e50012198407080b3017d002e11e81070135002636d82e50daa) (ReplayFast.packedGroup 0 0x1400383bb0016001407a80070012000400a8003084e03c400d80470076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23714 : (runProg 6 (evenMask 217) (s23714,get4 s23714 0) p23714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h31 h38 h52 h63 h64 h76 h80 h84 h90 h92 h93 h94 h100 h102 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u38 (R u14 Z2368 14) 38) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s23714 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5134 u84 84) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1132 7),Z5857,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7153,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3355⟩,⟨⟨Z247,Z5294,Z247,Z247⟩,⟨(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),Z6484,(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2547 121),(R Z7513 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3672⟩,⟨⟨(R u76 Z523 76),(R (R Z5525 u93 93) u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1871,(R Z6764 u80 80),Z1871,Z1871⟩,⟨(R u62 Z2790 62),(R Z7777 u31 31),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3876⟩,⟨⟨Z859,(R Z5640 u96 96),Z859,Z859⟩,⟨(R u121 Z2115 121),Z6912,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2954 121),(R Z4498 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5184 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1177,Z6020,Z1177,Z1177⟩,⟨(R u126 Z2380 126),(R Z7257 u31 31),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3451⟩,⟨⟨(R u71 Z322 71),(R (R Z5433 u91 91) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1689 65),(R Z6588 u31 31),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u122 122),(R Z7562 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3735⟩,⟨⟨Z638,(R Z5563 u93 93),Z638,Z638⟩,⟨(R u38 Z1931 38),Z6802,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2848,Z7809,Z2848,Z2848⟩,(R Z4154 u84 84)⟩,⟨⟨Z919,(R Z5684 u100 100),Z919,Z919⟩,⟨Z2177,Z6966,Z2177,Z2177⟩,(R u57 Z3021 57),Z4624⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5233 u93 93) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6184,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2450 u127 127),(R Z7365 u31 31),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3525⟩,⟨⟨(R u7 Z342 7),(R (R Z5471 u91 91) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6704 u52 52),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2663,Z7615,Z2663,Z2663⟩,Z3787⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R (R Z5589 u96 96) u100 100),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u7 Z1996 7),(R Z6848 u31 31),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7831,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z4237⟩,⟨⟨Z1023,(R Z5777 u124 124),Z1023,Z1023⟩,⟨Z2213,Z7028,Z2213,Z2213⟩,(R u62 Z3188 62),(R Z4702 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5256 u100 100) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z6368 u31 31),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2491,(R (R Z7454 u31 31) u80 80),Z2491,Z2491⟩,Z3615⟩,⟨⟨(R u65 Z430 65),(R (R Z5501 u91 91) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1808,(R Z6739 u31 31),Z1808,Z1808⟩,⟨Z2758,Z7708,Z2758,Z2758⟩,Z3839⟩,⟨⟨(R u14 Z772 14),(R Z5618 u96 96),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R u38 Z2044 38),Z6868,(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z2925,(R Z4408 u93 93)⟩,⟨⟨Z1080,Z5825,Z1080,Z1080⟩,⟨Z2244,Z7090,Z2244,Z2244⟩,Z3317,(R (R (R Z5100 u84 84) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5155 u84 84) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1145 7),(R Z5866 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2321 u61 61),Z7157,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3385⟩,⟨⟨(R Z296 u102 102),Z5300,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),Z6508,(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨Z2560,(R Z7520 u52 52),Z2560,Z2560⟩,Z3691⟩,⟨⟨(R u92 (R u76 Z580 76) 92),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,⟨Z1897,Z6774,Z1897,Z1897⟩,⟨(R u126 Z2807 126),(R Z7781 u31 31),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3880⟩,⟨⟨(R Z885 u26 26),(R Z5647 u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u121 Z2123 121),(R Z6923 u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2958 121),(R (R Z4507 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5190 u84 84) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,(R Z6041 u80 80),Z1193,Z1193⟩,⟨(R u63 Z2404 63),Z7274,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3488⟩,⟨⟨(R u71 Z327 71),(R (R Z5444 u91 91) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1698 65),(R Z6600 u31 31),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z7582,Z2632,Z2632⟩,Z3754⟩,⟨⟨(R Z651 u93 93),(R Z5569 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R u38 Z1948 38) u46 46),Z6811,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z2857,Z7818,Z2857,Z2857⟩,(R Z4175 u84 84)⟩,⟨⟨Z940,(R Z5695 u100 100),Z940,Z940⟩,⟨(R Z2186 u122 122),Z6984,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5239 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1251 57),Z6248,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2454,Z7378,Z2454,Z2454⟩,Z3545⟩,⟨⟨(R u71 Z363 71),(R Z5477 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1763 u102 102),Z6715,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2714 u84 84) u124 124),(R Z7621 u52 52),(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩,Z3806⟩,⟨⟨(R u7 Z714 7),(R (R Z5594 u96 96) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2012 71),(R (R Z6854 u31 31) u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2910,(R Z7844 u52 52),Z2910,Z2910⟩,(R Z4247 u124 124)⟩,⟨⟨Z1046,Z5792,Z1046,Z1046⟩,⟨Z2232,Z7048,Z2232,Z2232⟩,(R u126 Z3197 126),(R (R Z5058 u84 84) u91 91)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5274,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1464,Z6408,Z1464,Z1464⟩,⟨(R Z2504 u80 80),(R Z7468 u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3619⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R (R Z5509 u93 93) u96 96) u100 100),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1816 u100 100),Z6744,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2769,Z7715,Z2769,Z2769⟩,Z3858⟩,⟨⟨(R u1 Z814 1),(R Z5622 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2076,Z6875,Z2076,Z2076⟩,Z2929,(R Z4440 u96 96)⟩,⟨⟨Z1098,(R Z5830 u124 124),Z1098,Z1098⟩,⟨Z2250,Z7102,Z2250,Z2250⟩,Z3323,(R (R Z5110 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5168 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1163 71),Z5964,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2332,Z7167,Z2332,Z2332⟩,Z3413⟩,⟨⟨(R u7 Z314 7),(R Z5308 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6528 u52 52),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2585,Z7541,Z2585,Z2585⟩,Z3710⟩,⟨⟨(R u92 (R u76 Z592 76) 92),(R (R Z5549 u93 93) u124 124),(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,⟨(R Z1919 u102 102),(R Z6785 u80 80),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2825,(R (R Z7792 u31 31) u52 52),Z2825,Z2825⟩,Z3884⟩,⟨⟨(R u90 Z895 90),(R Z5666 u100 100),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2131,(R (R Z6937 u31 31) u80 80),Z2131,Z2131⟩,(R u121 Z2962 121),Z4562⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5219 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1199,Z6056,Z1199,Z1199⟩,⟨(R u63 Z2413 63),(R Z7293 u80 80),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3501⟩,⟨⟨(R u71 Z331 71),(R (R Z5448 u91 91) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1704 65),Z6644,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,(R Z7601 u31 31),Z2644,Z2644⟩,Z3762⟩,⟨⟨(R u14 Z658 14),(R (R Z5575 u93 93) u124 124),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u7 Z1981 7),Z6822,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2874,Z7823,Z2874,Z2874⟩,(R (R Z4183 u84 84) u124 124)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5705 u100 100) u124 124),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2193,(R Z7003 u31 31),Z2193,Z2193⟩,(R u121 Z3058 121),Z4654⟩⟩,⟨⟨⟨Z88,(R Z5243 u96 96),Z88,Z88⟩,⟨(R u92 (R u90 Z1316 90) 92),Z6292,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2472,(R Z7406 u80 80),Z2472,Z2472⟩,Z3579⟩,⟨⟨(R u71 Z370 71),(R Z5484 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1768,Z6725,Z1768,Z1768⟩,⟨Z2719,(R Z7634 u31 31),Z2719,Z2719⟩,Z3824⟩,⟨⟨(R u71 Z742 71),(R Z5609 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2019 71),Z6860,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2914,(R Z4348 u91 91)⟩,⟨⟨(R Z1070 u93 93),(R Z5805 u124 124),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2236,Z7061,Z2236,Z2236⟩,(R u126 Z3207 126),(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5282,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1472 u61 61),Z6432,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u57 Z2509 57),(R (R Z7481 u52 52) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z5514 u93 93) u96 96),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1823,Z6750,Z1823,Z1823⟩,⟨(R u62 Z2774 62),Z7723,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3862⟩,⟨⟨(R u65 Z843 65),(R Z5628 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2080 u102 102),(R Z6879 u52 52),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u57 Z2937 57),(R (R Z4464 u96 96) u124 124)⟩,⟨⟨Z1103,Z5839,Z1103,Z1103⟩,⟨Z2259,(R Z7137 u31 31),Z2259,Z2259⟩,Z3333,(R (R Z5117 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5176 u84 84) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1171 71),Z6001,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2344,(R Z7197 u80 80),Z2344,Z2344⟩,Z3425⟩,⟨⟨(R u71 Z318 71),(R (R Z5424 u91 91) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u1 Z1672 1),(R Z6580 u31 31),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z7548,Z2596,Z2596⟩,Z3716⟩,⟨⟨(R u14 Z606 14),(R Z5559 u93 93),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1923,(R (R Z6791 u52 52) u80 80),Z1923,Z1923⟩,⟨(R u63 Z2834 63),Z7800,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3947⟩,⟨⟨(R u90 Z908 90),(R (R Z5678 u100 100) u124 124),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z2161 u46 46),Z6954,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u62 (R u57 Z2970 57) 62),Z4590⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5225 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1224,Z6089,Z1224,Z1224⟩,⟨Z2428,Z7313,Z2428,Z2428⟩,Z3519⟩,⟨⟨(R u7 Z336 7),(R Z5466 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1726,Z6660,Z1726,Z1726⟩,⟨Z2658,Z7608,Z2658,Z2658⟩,Z3778⟩,⟨⟨(R u14 Z666 14),(R Z5581 u93 93),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u7 Z1990 7),Z6832,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2882,Z7827,Z2882,Z2882⟩,(R Z4204 u96 96)⟩,⟨⟨Z976,Z5768,Z976,Z976⟩,⟨Z2206,Z7011,Z2206,Z2206⟩,(R (R Z3094 u28 28) u64 64),(R Z4668 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5251 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1355,(R Z6308 u80 80),Z1355,Z1355⟩,⟨Z2481,(R Z7436 u80 80),Z2481,Z2481⟩,Z3595⟩,⟨⟨(R u65 Z418 65),(R (R Z5492 u91 91) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1788,Z6732,Z1788,Z1788⟩,⟨Z2735,(R (R Z7703 u31 31) u52 52),Z2735,Z2735⟩,Z3830⟩,⟨⟨(R u71 Z749 71),(R Z5613 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2024,Z6864,Z2024,Z2024⟩,Z2921,(R Z4383 u93 93)⟩,⟨⟨(R Z1075 u93 93),Z5819,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2240,(R Z7075 u80 80),Z2240,Z2240⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5287,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u62 Z1515 62),(R Z6460 u31 31),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2538 121),Z7497,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3653⟩,⟨⟨Z493,(R (R Z5518 u93 93) u96 96),Z493,Z493⟩,⟨Z1831,Z6757,Z1831,Z1831⟩,⟨(R u62 Z2783 62),(R Z7771 u31 31),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3868⟩,⟨⟨(R u65 Z851 65),(R Z5634 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2086 57),Z6888,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2945 57),(R Z4489 u100 100)⟩,⟨⟨(R Z1126 u94 94),(R Z5848 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u76 Z2281 76),Z7147,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3341,(R (R Z5124 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5136 u84 84) u100 100) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1135 7),(R Z5858 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7154,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3359⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z5295,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),(R Z6488 u52 52),(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2548 121),Z7515,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3675⟩,⟨⟨(R u76 Z526 76),(R (R Z5526 u93 93) u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u38 Z1876 38),(R Z6770 u31 31),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7778 u31 31),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3877⟩,⟨⟨Z864,(R (R Z5641 u96 96) u124 124),Z864,Z864⟩,⟨(R u121 Z2117 121),Z6918,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2955 121),(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5185 u84 84) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1182,Z6028,Z1182,Z1182⟩,⟨(R u126 Z2386 126),Z7267,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3452⟩,⟨⟨(R u71 Z324 71),(R (R Z5437 u91 91) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1692 65),(R Z6592 u31 31),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2611 u122 122),Z7577,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3738⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5564 u93 93) u124 124),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u38 Z1934 38),(R Z6804 u52 52),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2852,(R Z7810 u52 52),Z2852,Z2852⟩,(R Z4162 u84 84)⟩,⟨⟨Z922,(R (R Z5685 u100 100) u124 124),Z922,Z922⟩,⟨Z2180,(R Z6973 u31 31),Z2180,Z2180⟩,(R u57 Z3022 57),Z4630⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5235 u96 96) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1234 u84 84) u96 96),Z6188,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R Z2451 u127 127),(R (R Z7368 u31 31) u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3528⟩,⟨⟨(R u7 Z343 7),(R Z5473 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6708,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2664,(R Z7616 u52 52),Z2664,Z2664⟩,Z3789⟩,⟨⟨Z705,(R (R Z5590 u96 96) u100 100),Z705,Z705⟩,⟨(R u7 Z1997 7),(R Z6849 u31 31),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2905,Z7834,Z2905,Z2905⟩,Z4239⟩,⟨⟨Z1032,(R Z5781 u124 124),Z1032,Z1032⟩,⟨Z2220,(R Z7029 u52 52),Z2220,Z2220⟩,(R u62 Z3192 62),(R Z4713 u124 124)⟩⟩,⟨⟨⟨Z141,Z5270,Z141,Z141⟩,⟨(R Z1365 u28 28),Z6376,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2497,(R Z7461 u80 80),Z2497,Z2497⟩,Z3616⟩,⟨⟨Z436,(R Z5503 u91 91),Z436,Z436⟩,⟨(R Z1813 u100 100),Z6740,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2761,Z7712,Z2761,Z2761⟩,Z3840⟩,⟨⟨(R u14 Z774 14),(R Z5619 u96 96),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z2047,Z6869,Z2047,Z2047⟩,Z2926,(R (R Z4415 u93 93) u124 124)⟩,⟨⟨Z1082,(R Z5826 u124 124),Z1082,Z1082⟩,⟨Z2245,(R Z7098 u31 31),Z2245,Z2245⟩,Z3318,(R (R (R Z5102 u84 84) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5157 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1148 7),(R Z5869 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2323,Z7163,Z2323,Z2323⟩,Z3386⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z5301 u124 124),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1620,Z6512,Z1620,Z1620⟩,⟨Z2566,(R Z7531 u31 31),Z2566,Z2566⟩,Z3696⟩,⟨⟨(R u92 (R u76 Z582 76) 92),(R Z5544 u93 93),(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,⟨Z1911,(R Z6779 u80 80),Z1911,Z1911⟩,⟨(R u126 Z2809 126),(R Z7782 u31 31),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3881⟩,⟨⟨Z887,(R (R Z5648 u96 96) u124 124),Z887,Z887⟩,⟨(R u121 Z2125 121),Z6925,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2959 121),(R (R Z4508 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5209 u91 91) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1195,(R Z6044 u80 80),Z1195,Z1195⟩,⟨(R u63 Z2407 63),Z7277,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3489⟩,⟨⟨(R u71 Z328 71),(R (R Z5445 u91 91) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u65 Z1700 65),Z6612,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),Z7583,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3756⟩,⟨⟨(R u14 Z653 14),(R (R Z5570 u93 93) u124 124),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R u38 Z1949 38) u46 46),Z6813,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨Z2864,Z7820,Z2864,Z2864⟩,(R Z4178 u84 84)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5696 u100 100) u124 124),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z2187 u122 122),Z6985,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u57 Z3032 57),(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5240 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1254 57),(R Z6260 u31 31),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2459,Z7382,Z2459,Z2459⟩,Z3572⟩,⟨⟨(R u71 Z364 71),(R (R Z5479 u91 91) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6716 u80 80),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u124 124),Z7623,(R (R (R Z2716 u84 84) u100 100) u124 124),(R (R (R Z2716 u84 84) u100 100) u124 124)⟩,Z3808⟩,⟨⟨(R u7 Z716 7),(R (R Z5595 u96 96) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2013 71),Z6856,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2911,(R Z7849 u52 52),Z2911,Z2911⟩,(R Z4248 u124 124)⟩,⟨⟨Z1049,(R Z5794 u124 124),Z1049,Z1049⟩,⟨Z2233,Z7054,Z2233,Z2233⟩,(R u126 Z3198 126),(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨Z164,(R Z5275 u124 124),Z164,Z164⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z6416 u31 31),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2505 u80 80),(R Z7469 u80 80),(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3620⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z5511 u93 93) u96 96),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1819,(R Z6746 u52 52),Z1819,Z1819⟩,⟨Z2770,(R Z7716 u52 52),Z2770,Z2770⟩,Z3859⟩,⟨⟨(R u1 Z823 1),(R (R Z5623 u96 96) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6876 u52 52),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,Z2930,(R Z4447 u96 96)⟩,⟨⟨Z1100,Z5832,Z1100,Z1100⟩,⟨Z2253,Z7106,Z2253,Z2253⟩,Z3324,(R (R Z5111 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5169 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1165 71),Z5968,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2336,(R Z7168 u52 52),Z2336,Z2336⟩,Z3417⟩,⟨⟨(R u7 Z315 7),(R Z5310 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1659,(R Z6572 u31 31),Z1659,Z1659⟩,⟨(R Z2586 u52 52),Z7542,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3712⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5553 u93 93),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1920 u102 102),(R Z6786 u80 80),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2826,Z7797,Z2826,Z2826⟩,Z3885⟩,⟨⟨Z897,(R (R Z5670 u100 100) u124 124),Z897,Z897⟩,⟨Z2136,(R Z6939 u80 80),Z2136,Z2136⟩,(R u121 Z2963 121),Z4566⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5220 u91 91) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1200,Z6057,Z1200,Z1200⟩,⟨(R u63 Z2415 63),(R Z7294 u80 80),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3503⟩,⟨⟨(R u71 Z332 71),(R (R Z5450 u91 91) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1712,(R Z6648 u52 52),Z1712,Z1712⟩,⟨Z2645,(R (R Z7603 u31 31) u52 52),Z2645,Z2645⟩,Z3763⟩,⟨⟨(R u14 Z660 14),(R Z5577 u93 93),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u7 Z1984 7),Z6824,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2875 u127 127),Z7824,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R Z4184 u84 84) u124 124)⟩,⟨⟨(R Z969 u91 91),Z5755,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2194,(R Z7004 u31 31),Z2194,Z2194⟩,(R (R (R Z3069 u91 91) u124 124) u127 127),Z4662⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5244 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z6300 u80 80),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7412 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3589⟩,⟨⟨(R Z386 u80 80),(R (R Z5486 u91 91) u124 124),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1770,Z6726,Z1770,Z1770⟩,⟨Z2723,Z7636,Z2723,Z2723⟩,Z3825⟩,⟨⟨(R u71 Z745 71),(R Z5610 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2021 71),(R Z6861 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2916,(R Z4355 u91 91)⟩,⟨⟨Z1072,(R Z5809 u124 124),Z1072,Z1072⟩,⟨Z2237,(R Z7068 u80 80),Z2237,Z2237⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5283 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u62 Z1504 62),Z6436,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u57 Z2512 57),(R Z7492 u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩,⟨⟨(R u76 Z481 76),(R (R Z5515 u93 93) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1825,Z6751,Z1825,Z1825⟩,⟨(R u62 Z2777 62),(R Z7725 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3863⟩,⟨⟨(R u65 Z845 65),(R Z5629 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2081 u100 100),Z6880,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z2939 57),(R Z4474 u100 100)⟩,⟨⟨Z1105,Z5840,Z1105,Z1105⟩,⟨Z2269,(R Z7141 u31 31),Z2269,Z2269⟩,Z3335,(R (R Z5118 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5178 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1172 71),Z6004,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2346,Z7210,Z2346,Z2346⟩,Z3427⟩,⟨⟨(R u71 Z319 71),(R (R Z5425 u91 91) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u1 Z1674 1),(R Z6581 u31 31),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2599,Z7549,Z2599,Z2599⟩,Z3718⟩,⟨⟨(R u14 Z609 14),(R Z5560 u93 93),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u38 Z1925 38),(R Z6797 u31 31),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u63 Z2836 63),(R Z7801 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3955⟩,⟨⟨Z909,(R Z5680 u100 100),Z909,Z909⟩,⟨(R Z2162 u46 46),Z6960,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u62 (R u57 Z2971 57) 62),Z4594⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5228 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6108,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2432,Z7346,Z2432,Z2432⟩,Z3521⟩,⟨⟨(R u7 Z339 7),(R Z5467 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u38 Z1729 38),Z6664,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2660,Z7612,Z2660,Z2660⟩,Z3780⟩,⟨⟨(R u14 Z669 14),(R (R Z5582 u93 93) u124 124),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u7 Z1992 7),Z6834,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,(R Z7828 u52 52),Z2888,Z2888⟩,(R Z4206 u100 100)⟩,⟨⟨Z982,Z5770,Z982,Z982⟩,⟨Z2207,(R Z7014 u52 52),Z2207,Z2207⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z4680⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5252 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1361,(R (R Z6316 u31 31) u80 80),Z1361,Z1361⟩,⟨Z2482,(R Z7437 u80 80),Z2482,Z2482⟩,Z3596⟩,⟨⟨(R u65 Z421 65),(R Z5495 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1790,(R Z6733 u80 80),Z1790,Z1790⟩,⟨Z2738,(R Z7704 u31 31),Z2738,Z2738⟩,Z3833⟩,⟨⟨(R u71 Z751 71),(R Z5614 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2030,Z6865,Z2030,Z2030⟩,Z2922,(R Z4387 u93 93)⟩,⟨⟨Z1076,Z5820,Z1076,Z1076⟩,⟨Z2241,(R Z7077 u80 80),Z2241,Z2241⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R (R Z5089 u84 84) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5289,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u62 (R u14 Z1516 14) 62),Z6468,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R u121 Z2541 121),(R Z7499 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3656⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5519 u93 93) u96 96) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1833,Z6759,Z1833,Z1833⟩,⟨(R u62 (R u38 Z2786 38) 62),(R Z7772 u31 31),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,Z3873⟩,⟨⟨(R u65 Z853 65),(R (R Z5636 u96 96) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2089 57),(R Z6892 u31 31),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2946 57),(R Z4490 u100 100)⟩,⟨⟨(R Z1127 u94 94),(R Z5850 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7148,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3351,(R (R (R Z5125 u84 84) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5148 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1139 7),(R Z5860 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7155,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3382⟩,⟨⟨(R Z294 u78 78),(R Z5296 u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z6497 u31 31),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2550 121),Z7517,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3677⟩,⟨⟨(R Z545 u91 91),(R (R Z5528 u93 93) u100 100),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u38 Z1879 38),Z6771,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 Z2800 126),(R Z7779 u31 31),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3878⟩,⟨⟨Z876,(R Z5643 u96 96),Z876,Z876⟩,⟨(R u121 Z2119 121),Z6919,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2956 121),(R (R Z4505 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5187 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1184,Z6032,Z1184,Z1184⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z7270 u52 52),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,Z3458⟩,⟨⟨(R u71 Z325 71),(R (R Z5439 u91 91) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1694 65),(R (R Z6596 u31 31) u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u122 122),(R Z7579 u31 31),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3739⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5566 u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u38 Z1937 38),(R Z6809 u31 31),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2854,Z7812,Z2854,Z2854⟩,(R Z4170 u84 84)⟩,⟨⟨Z924,(R Z5687 u100 100),Z924,Z924⟩,⟨(R Z2183 u122 122),Z6976,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u63 (R u57 Z3029 57) 63),Z4632⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5237 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,(R Z6200 u31 31),Z1235,Z1235⟩,⟨(R Z2452 u127 127),Z7370,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3531⟩,⟨⟨(R u7 Z344 7),(R Z5474 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6712 u52 52),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2665,Z7617,Z2665,Z2665⟩,Z3803⟩,⟨⟨(R u7 Z707 7),(R (R Z5591 u96 96) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2007 71),(R Z6851 u31 31),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2908,(R Z7842 u52 52),Z2908,Z2908⟩,Z4240⟩,⟨⟨Z1038,(R Z5784 u124 124),Z1038,Z1038⟩,⟨Z2221,Z7045,Z2221,Z2221⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R Z4716 u124 124)⟩⟩,⟨⟨⟨Z160,Z5271,Z160,Z160⟩,⟨(R (R Z1366 u28 28) u31 31),Z6380,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2502 u80 80),(R Z7463 u80 80),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3617⟩,⟨⟨Z440,(R (R Z5504 u91 91) u124 124),Z440,Z440⟩,⟨(R Z1814 u100 100),Z6741,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2766,Z7713,Z2766,Z2766⟩,Z3841⟩,⟨⟨(R Z783 u12 12),(R Z5620 u96 96),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z2055,Z6870,Z2055,Z2055⟩,Z2927,(R (R Z4416 u93 93) u124 124)⟩,⟨⟨Z1088,Z5828,Z1088,Z1088⟩,⟨Z2247,Z7099,Z2247,Z2247⟩,Z3319,(R (R (R Z5103 u84 84) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5158 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1158 71),(R Z5918 u31 31),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2326,Z7164,Z2326,Z2326⟩,Z3388⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z5305 u124 124),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z6513,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2581 u52 52),(R Z7535 u31 31),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3707⟩,⟨⟨(R u92 (R u76 Z586 76) 92),(R Z5547 u93 93),(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,⟨Z1914,(R Z6780 u80 80),Z1914,Z1914⟩,⟨(R u126 Z2813 126),(R Z7787 u31 31),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3882⟩,⟨⟨(R Z888 u26 26),(R (R Z5650 u96 96) u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u121 Z2126 121),(R Z6932 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2960 121),Z4554⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5216 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1196,Z6048,Z1196,Z1196⟩,⟨(R u63 Z2409 63),Z7283,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3498⟩,⟨⟨(R u71 Z329 71),(R (R Z5446 u91 91) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1701 65),Z6632,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2637 u52 52),Z7584,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3759⟩,⟨⟨(R u14 Z654 14),(R Z5573 u93 93),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R u38 Z1950 38) u46 46),Z6814,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R Z2872 u127 127),(R Z7821 u52 52),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R (R Z4181 u84 84) u124 124)⟩,⟨⟨(R Z966 u84 84),(R (R Z5700 u100 100) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2188 u122 122),Z6987,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z3033 57),Z4649⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5241 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6272,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2461,(R Z7398 u80 80),Z2461,Z2461⟩,Z3574⟩,⟨⟨(R u71 Z366 71),(R Z5481 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1765,Z6723,Z1765,Z1765⟩,⟨(R (R (R Z2717 u84 84) u100 100) u124 124),(R Z7625 u52 52),(R (R (R Z2717 u84 84) u100 100) u124 124),(R (R (R Z2717 u84 84) u100 100) u124 124)⟩,Z3818⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5596 u96 96) u100 100) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2016 71),Z6858,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2912,(R (R Z4322 u91 91) u100 100)⟩,⟨⟨Z1053,Z5796,Z1053,Z1053⟩,⟨Z2234,Z7055,Z2234,Z2234⟩,(R u126 Z3201 126),(R (R Z5060 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5279,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1470 u31 31) u61 61),Z6424,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2506 u80 80),(R Z7470 u80 80),(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3642⟩,⟨⟨(R u76 Z470 76),(R (R Z5512 u93 93) u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1820,Z6747,Z1820,Z1820⟩,⟨Z2771,Z7717,Z2771,Z2771⟩,Z3860⟩,⟨⟨(R u1 Z828 1),(R Z5625 u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6877,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u57 Z2933 57),(R Z4456 u96 96)⟩,⟨⟨Z1101,(R Z5833 u124 124),Z1101,Z1101⟩,⟨Z2254,Z7120,Z2254,Z2254⟩,Z3326,(R (R (R Z5113 u84 84) u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5170 u84 84) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1167 71),Z5984,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2339,(R Z7170 u52 52),Z2339,Z2339⟩,Z3422⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5418 u91 91) u93 93) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u1 Z1663 1),(R Z6573 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2589,Z7546,Z2589,Z2589⟩,Z3713⟩,⟨⟨Z599,(R Z5555 u93 93),Z599,Z599⟩,⟨(R Z1921 u102 102),(R Z6788 u80 80),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u63 Z2827 63),Z7798,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3886⟩,⟨⟨(R u90 Z899 90),(R Z5674 u100 100),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z2157 u46 46),(R Z6941 u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R u121 Z2964 121) u122 122),(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5222 u93 93) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1205,(R Z6065 u31 31),Z1205,Z1205⟩,⟨(R u63 Z2417 63),(R (R Z7298 u31 31) u80 80),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3505⟩,⟨⟨(R u71 Z333 71),(R (R Z5451 u91 91) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u38 Z1723 38),Z6652,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2646,Z7605,Z2646,Z2646⟩,Z3775⟩,⟨⟨(R u14 Z663 14),(R Z5578 u93 93),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u7 Z1986 7),Z6828,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2877 u127 127),(R Z7825 u52 52),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4199 u93 93)⟩,⟨⟨Z971,(R Z5759 u124 124),Z971,Z971⟩,⟨Z2196,(R (R Z7007 u31 31) u52 52),Z2196,Z2196⟩,(R (R Z3092 u52 52) u64 64),(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5245 u96 96) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z6304 u80 80),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7415 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3591⟩,⟨⟨(R u1 Z389 1),(R Z5488 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1773,(R Z6729 u52 52),Z1773,Z1773⟩,⟨Z2729,Z7667,Z2729,Z2729⟩,Z3827⟩,⟨⟨(R u71 Z746 71),(R Z5611 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2022 71),Z6862,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2917,(R (R Z4372 u93 93) u96 96)⟩,⟨⟨(R Z1073 u93 93),(R Z5812 u124 124),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2238,(R Z7069 u80 80),Z2238,Z2238⟩,(R u63 Z3228 63),(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5285,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u62 Z1509 62),Z6440,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2518 57),Z7494,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5516 u93 93) u96 96),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1827,Z6753,Z1827,Z1827⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7727,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3864⟩,⟨⟨(R u65 Z847 65),(R (R Z5630 u96 96) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6881 u52 52),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u57 Z2940 57),(R Z4478 u100 100)⟩,⟨⟨Z1114,(R Z5841 u124 124),Z1114,Z1114⟩,⟨(R u76 Z2272 76),(R (R Z7143 u31 31) u52 52),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3337,(R (R Z5121 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5180 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1174 71),Z6008,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2347,Z7222,Z2347,Z2347⟩,Z3428⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5429 u91 91) u93 93) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u1 Z1677 1),(R Z6584 u31 31),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2602,Z7551,Z2602,Z2602⟩,Z3722⟩,⟨⟨Z615,(R Z5561 u93 93),Z615,Z615⟩,⟨(R u38 Z1927 38),Z6799,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2839 63),Z7802,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨(R u90 Z910 90),(R Z5681 u100 100),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2171,Z6963,Z2171,Z2171⟩,(R u63 (R u57 Z3019 57) 63),(R Z4614 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5229 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z6112 u80 80),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2434,(R Z7362 u31 31),Z2434,Z2434⟩,Z3522⟩,⟨⟨(R u7 Z340 7),(R Z5468 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1746,Z6672,Z1746,Z1746⟩,⟨Z2661,Z7613,Z2661,Z2661⟩,Z3782⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R (R Z5584 u93 93) u124 124),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u7 Z1993 7),Z6835,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7829,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z4231⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5772 u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2208,Z7017,Z2208,Z2208⟩,(R u126 (R u121 Z3155 121) 126),(R Z4686 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5254 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z6340 u80 80),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2485,(R Z7439 u80 80),Z2485,Z2485⟩,Z3613⟩,⟨⟨(R u65 Z422 65),(R Z5496 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1791,Z6735,Z1791,Z1791⟩,⟨(R Z2740 u61 61),Z7705,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3835⟩,⟨⟨(R Z754 u80 80),(R (R Z5615 u96 96) u124 124),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u38 Z2041 38),Z6866,(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z2923,(R Z4391 u93 93)⟩,⟨⟨Z1077,(R Z5821 u124 124),Z1077,Z1077⟩,⟨Z2242,(R Z7086 u31 31),Z2242,Z2242⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z5096 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5290 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z6472,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u121 Z2542 121),(R Z7503 u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩,⟨⟨(R Z515 u12 12),(R (R Z5522 u93 93) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1836,Z6760,Z1836,Z1836⟩,⟨(R u62 Z2787 62),(R Z7775 u31 31),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3874⟩,⟨⟨(R u65 Z854 65),(R Z5638 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2095 57),Z6893,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2947 57),(R Z4491 u100 100)⟩,⟨⟨(R Z1128 u94 94),Z5854,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2295,Z7149,Z2295,Z2295⟩,Z3352,(R (R Z5129 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5150 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1141 7),(R Z5864 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7156 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3384⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z5299,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z6500 u31 31),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u121 Z2551 121),Z7518,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3689⟩,⟨⟨(R u92 (R u76 Z575 76) 92),(R (R Z5529 u93 93) u100 100),(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,⟨Z1885,Z6772,Z1885,Z1885⟩,⟨(R u126 Z2803 126),(R (R Z7780 u31 31) u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3879⟩,⟨⟨Z877,(R (R Z5645 u96 96) u124 124),Z877,Z877⟩,⟨(R u121 Z2121 121),Z6920,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2957 121),(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5188 u84 84) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1187,Z6040,Z1187,Z1187⟩,⟨Z2401,Z7273,Z2401,Z2401⟩,Z3469⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5441 u91 91) u96 96) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1695 65),(R Z6597 u31 31),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z7581,Z2613,Z2613⟩,Z3741⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5568 u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R u38 Z1945 38) u46 46),Z6810,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z2855,(R Z7813 u52 52),Z2855,Z2855⟩,(R Z4173 u84 84)⟩,⟨⟨Z926,(R (R Z5691 u100 100) u124 124),Z926,Z926⟩,⟨(R Z2185 u122 122),(R Z6983 u31 31),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u63 (R u57 Z3030 57) 63),Z4636⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5238 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1248 57),(R Z6236 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2453 u127 127),Z7372,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3534⟩,⟨⟨(R u71 Z361 71),(R Z5475 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1762 u100 100),Z6713,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2693,Z7619,Z2693,Z2693⟩,Z3805⟩,⟨⟨(R u7 Z710 7),(R (R Z5592 u96 96) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2010 71),(R Z6852 u31 31),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2909,Z7843,Z2909,Z2909⟩,(R Z4245 u124 124)⟩,⟨⟨Z1044,(R Z5786 u124 124),Z1044,Z1044⟩,⟨Z2224,Z7046,Z2224,Z2224⟩,(R u126 Z3195 126),(R Z4723 u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5273,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1455,Z6404,Z1455,Z1455⟩,⟨(R Z2503 u80 80),(R (R Z7466 u52 52) u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3618⟩,⟨⟨(R u14 Z447 14),(R (R Z5506 u91 91) u124 124),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R Z1815 u100 100),Z6743,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2767,Z7714,Z2767,Z2767⟩,Z3854⟩,⟨⟨Z811,(R Z5621 u96 96),Z811,Z811⟩,⟨Z2064,Z6874,Z2064,Z2064⟩,Z2928,(R (R Z4422 u96 96) u100 100)⟩,⟨⟨Z1097,Z5829,Z1097,Z1097⟩,⟨Z2248,Z7100,Z2248,Z2248⟩,Z3322,(R (R Z5108 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5163 u84 84) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1161 71),Z5956,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2330,(R Z7165 u52 52),Z2330,Z2330⟩,Z3390⟩,⟨⟨(R u7 Z304 7),Z5307,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z6516,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2582 u52 52),(R (R Z7537 u31 31) u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3708⟩,⟨⟨(R u92 (R u76 Z588 76) 92),(R Z5548 u93 93),(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,⟨(R Z1918 u102 102),(R Z6782 u80 80),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u126 Z2816 126),(R (R Z7789 u31 31) u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3883⟩,⟨⟨(R Z889 u26 26),(R Z5665 u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u121 Z2128 121),(R Z6933 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2961 121),Z4558⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5218 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1197,Z6052,Z1197,Z1197⟩,⟨(R u63 Z2411 63),(R Z7285 u52 52),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3500⟩,⟨⟨(R u71 Z330 71),(R (R Z5447 u91 91) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1703 65),Z6636,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2643,(R Z7586 u52 52),Z2643,Z2643⟩,Z3760⟩,⟨⟨(R u14 Z657 14),(R Z5574 u93 93),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1977,(R Z6816 u52 52),Z1977,Z1977⟩,⟨(R Z2873 u127 127),Z7822,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5703 u100 100) u124 124),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2189,Z6991,Z2189,Z2189⟩,(R u57 Z3034 57),Z4650⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5242 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6276,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2463,(R Z7400 u80 80),Z2463,Z2463⟩,Z3575⟩,⟨⟨(R u71 Z367 71),(R Z5482 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1767,Z6724,Z1767,Z1767⟩,⟨(R (R (R Z2718 u84 84) u100 100) u124 124),(R Z7628 u52 52),(R (R (R Z2718 u84 84) u100 100) u124 124),(R (R (R Z2718 u84 84) u100 100) u124 124)⟩,Z3823⟩,⟨⟨(R u7 Z723 7),(R Z5608 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2018 71),Z6859,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2913,(R Z4334 u91 91)⟩,⟨⟨Z1056,(R Z5800 u124 124),Z1056,Z1056⟩,⟨Z2235,(R Z7059 u31 31),Z2235,Z2235⟩,(R u126 Z3202 126),(R (R Z5061 u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5281,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1471 u31 31) u61 61),Z6428,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2507,(R Z7473 u80 80),Z2507,Z2507⟩,Z3644⟩,⟨⟨(R u90 Z476 90),(R (R Z5513 u93 93) u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1822,(R Z6749 u80 80),Z1822,Z1822⟩,⟨Z2772,Z7719,Z2772,Z2772⟩,Z3861⟩,⟨⟨(R u65 Z840 65),(R Z5626 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6878,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u57 Z2935 57),(R (R Z4463 u96 96) u124 124)⟩,⟨⟨Z1102,(R Z5835 u124 124),Z1102,Z1102⟩,⟨Z2256,Z7121,Z2256,Z2256⟩,Z3328,(R (R (R Z5115 u84 84) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5172 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1169 71),(R Z5996 u31 31),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2342,(R Z7195 u80 80),Z2342,Z2342⟩,Z3424⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5419 u91 91) u93 93) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u1 Z1666 1),(R Z6576 u31 31),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2590,Z7547,Z2590,Z2590⟩,Z3715⟩,⟨⟨(R u14 Z603 14),(R (R Z5557 u93 93) u124 124),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R Z1922 u102 102),(R Z6789 u80 80),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2830 63),Z7799,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u90 Z907 90),(R Z5675 u100 100),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z2159 u46 46),(R Z6950 u31 31),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4583 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5223 u93 93) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1212,(R Z6068 u31 31),Z1212,Z1212⟩,⟨Z2423,(R Z7300 u80 80),Z2423,Z2423⟩,Z3512⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5452 u91 91) u100 100) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u38 Z1724 38),Z6656,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2649,Z7607,Z2649,Z2649⟩,Z3776⟩,⟨⟨(R u14 Z664 14),(R (R Z5579 u93 93) u124 124),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u7 Z1987 7),Z6831,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,Z7826,Z2878,Z2878⟩,(R Z4203 u96 96)⟩,⟨⟨Z973,(R Z5766 u124 124),Z973,Z973⟩,⟨Z2200,Z7009,Z2200,Z2200⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4667 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5249 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z6305 u80 80),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7418 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3593⟩,⟨⟨(R u1 Z398 1),(R Z5490 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1787,Z6731,Z1787,Z1787⟩,⟨Z2732,Z7672,Z2732,Z2732⟩,Z3829⟩,⟨⟨(R u71 Z748 71),(R Z5612 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2023 71),Z6863,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2920,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R Z1074 u93 93),(R Z5814 u124 124),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2239,(R (R Z7073 u31 31) u80 80),Z2239,Z2239⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5070 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5286,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z6452,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u121 Z2535 121),Z7496,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R u90 Z486 90),(R (R Z5517 u93 93) u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1829,Z6756,Z1829,Z1829⟩,⟨(R u62 Z2781 62),(R Z7769 u31 31),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3866⟩,⟨⟨(R u65 Z849 65),(R Z5632 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2083,Z6887,Z2083,Z2083⟩,(R u57 Z2941 57),(R Z4486 u100 100)⟩,⟨⟨(R Z1124 u94 94),(R Z5845 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u76 Z2275 76),Z7145,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3339,(R (R Z5123 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5181 u84 84) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1175 71),Z6012,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2377 126),Z7241,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3443⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5431 u91 91) u96 96) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1678 1),(R Z6585 u31 31),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2607 u122 122),Z7557,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3733⟩,⟨⟨Z625,(R Z5562 u93 93),Z625,Z625⟩,⟨(R u38 Z1928 38),Z6801,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2842 63),Z7808,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R Z913 u84 84),(R Z5683 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2173,Z6965,Z2173,Z2173⟩,(R u57 Z3020 57),(R Z4615 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5232 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1231 u84 84),(R Z6136 u31 31),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2448 u127 127),(R Z7363 u31 31),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3524⟩,⟨⟨(R u7 Z341 7),(R Z5469 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1758,(R Z6684 u52 52),Z1758,Z1758⟩,⟨Z2662,Z7614,Z2662,Z2662⟩,Z3784⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R (R Z5588 u96 96) u100 100),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u7 Z1995 7),(R Z6837 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7830 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z4232⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5775,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2210,(R Z7025 u52 52),Z2210,Z2210⟩,(R u126 (R u121 Z3156 121) 126),(R Z4687 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5255 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6352,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2488,(R (R Z7453 u31 31) u80 80),Z2488,Z2488⟩,Z3614⟩,⟨⟨(R u65 Z424 65),(R (R Z5497 u91 91) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1805,Z6737,Z1805,Z1805⟩,⟨Z2757,Z7707,Z2757,Z2757⟩,Z3837⟩,⟨⟨(R u14 Z761 14),(R Z5617 u96 96),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u38 Z2042 38),(R Z6867 u52 52),(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z2924,(R Z4399 u93 93)⟩,⟨⟨Z1079,Z5824,Z1079,Z1079⟩,⟨Z2243,Z7088,Z2243,Z2243⟩,(R u126 Z3304 126),(R (R Z5098 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5292,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),Z6476,(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,⟨(R u121 Z2544 121),Z7511,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3665⟩,⟨⟨Z519,(R (R Z5523 u93 93) u100 100),Z519,Z519⟩,⟨(R Z1839 u52 52),(R Z6762 u52 52),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7776 u31 31),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3875⟩,⟨⟨(R u65 Z856 65),(R Z5639 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2112 121),Z6894,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R u57 Z2948 57) u61 61),(R Z4494 u100 100)⟩,⟨⟨Z1129,(R Z5855 u124 124),Z1129,Z1129⟩,⟨Z2310,(R Z7150 u52 52),Z2310,Z2310⟩,Z3353,(R (R Z5132 u84 84) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23714 ok23714)
