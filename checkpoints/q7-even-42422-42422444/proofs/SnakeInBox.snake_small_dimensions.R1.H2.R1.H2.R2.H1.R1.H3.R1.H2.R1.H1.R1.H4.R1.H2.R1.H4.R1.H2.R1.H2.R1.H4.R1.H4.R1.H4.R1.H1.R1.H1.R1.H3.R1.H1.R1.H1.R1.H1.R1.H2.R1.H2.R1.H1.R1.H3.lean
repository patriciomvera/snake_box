import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s20181 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136353669906516) (lf 155653) (lf 155653)) (node (lf 11879637157) (lf 7969624018563054534664) (lf 11879637157) (lf 11879637157)) (node (lf 1663051) (lf 8781623065464292442182) (lf 1663051) (lf 1663051)) (lf 16376496316)) (node (node (lf 1155085) (lf 1026915279752052780) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 999900281473581064) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14295916739) (lf 3260747)) (node (node (lf 10182981046450943836164) (lf 8486403099391829803072) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34088820228122) (lf 720657311219318804) (lf 34088820228122) (lf 34088820228122)) (lf 15101321423) (lf 1035922481355735084)) (node (node (lf 4228112407) (lf 9150566961834990714964) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 891800694129475616) (lf 14161600707) (lf 14161600707)) (lf 61030076604459) (lf 136348502523990))) (node (node (node (lf 1335431) (lf 126459138850916) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 6272568599774962565128) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 130305886871749) (lf 3293449)) (node (node (lf 1187975) (lf 8486403092794760036404) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 8781623031379431981064) (lf 3959857203) (lf 3959857203)) (lf 1098997070630109380) (lf 12080734260)) (node (node (lf 1252047977422446598) (lf 954873077937373256) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12953559213) (lf 7453376399873705295892) (lf 12953559213) (lf 12953559213)) (lf 1859683) (lf 98965375500340)) (node (node (lf 123705863954589) (lf 1035953265466703958) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571876035) (lf 101166210678822) (lf 125907571876035) (lf 125907571876035)) (lf 16175194343) (lf 10469687324))) (node (node (node (lf 9463472261) (lf 900805693153017884) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 828750301493461000) (lf 97318390292645) (lf 97318390292645)) (lf 13893198023) (lf 3277079)) (node (node (lf 2214731789) (lf 8855419039062914973748) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447589) (lf 7305631306099873546252) (lf 103916265447589) (lf 103916265447589)) (lf 53332287332425) (lf 15301959780)) (node (node (lf 120409073868947) (lf 8412697192288196706376) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564859) (lf 882787997316579350) (lf 1564859) (lf 1564859)) (lf 57181383442468) (lf 981890281211904064)) (node (node (lf 15235063971) (lf 9150666049822886068324) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 972870984980430890) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507124990128) (lf 123157382692916))) (node (node (node (lf 1237127) (lf 8486313016404165951532) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 747672311913824264) (lf 7449468971) (lf 7449468971)) (lf 15101173905) (lf 3326247)) (node (node (lf 1812111379) (lf 900822187169611834) (lf 1812111379) (lf 1812111379)) (node (lf 104465954128038) (lf 7305793435686459179020) (lf 104465954128038) (lf 104465954128038)) (lf 51683154083914) (lf 85770967367708)) (node (node (lf 103914386186381) (lf 1080973869248757832) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557105825) (lf 891813891624452122) (lf 106115557105825) (lf 106115557105825)) (lf 61029808136231) (lf 1117002668079775816)) (node (node (lf 11611185285) (lf 1103490771094913056) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 999917876880851032) (lf 57729259987013) (lf 57729259987013)) (lf 2007253) (lf 116561655005256)))) (node (node (node (node (lf 548875) (lf 15435874390) (lf 548875) (lf 548875)) (node (lf 12416589989) (lf 6124985639985762959368) (lf 12416589989) (lf 12416589989)) (node (lf 120410282221763) (lf 1071975465952804952) (lf 120410282221763) (lf 120410282221763)) (lf 1818814)) (node (node (lf 81000834017446539126980612) (lf 9150611975841031946284) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607919) (lf 7969876220142187741192) (lf 132504104607919) (lf 132504104607919)) (lf 981901281160872082) (lf 3342703)) (node (node (lf 99516339626117) (lf 954868679890862144) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015911211163) (lf 7305676346494193844244) (lf 105015911211163) (lf 105015911211163)) (lf 1008928926708908190) (lf 1116987274916986924)) (node (node (lf 12819112095) (lf 8486529211176512684116) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 7969759141945038684196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 58830449360938) (lf 1117012563684425818))) (node (node (node (lf 1597579) (lf 136354877866086) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 7305586267904576503816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 130305886822541) (lf 3260685)) (node (node (lf 1302667) (lf 918833285802065972) (lf 1302667) (lf 1302667)) (node (lf 12148170899) (lf 828743704692031500) (lf 12148170899) (lf 12148170899)) (lf 52232775721031) (lf 13422911560)) (node (node (lf 1269787) (lf 8486457146985404858440) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 909808495569223700) (lf 12684992669) (lf 12684992669)) (lf 7181459523) (lf 900822189384204346)) (node (node (lf 123708011454609) (lf 1080990361923141718) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747322053) (lf 891803992664358950) (lf 117111747322053) (lf 117111747322053)) (lf 16040911023) (lf 136349911810076))) (node (node (node (lf 10000375941) (lf 8486403079600620503068) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 720650714149552136) (lf 103915460010125) (lf 103915460010125)) (lf 16040714439) (lf 3277083)) (node (node (lf 3288604689) (lf 1035926877456089140) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759972) (lf 738667311682322444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123709622493385) (lf 1138794)) (node (node (lf 8043618172539877081226) (lf 9150566955237920948296) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564831) (lf 891795196571336726) (lf 1564831) (lf 1564831)) (lf 130307497681061) (lf 918844284475113544)) (node (node (lf 12013887651) (lf 1103463281693196296) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 7969885249331675054128) (lf 47834058006599) (lf 47834058006599)) (lf 811091) (lf 131953475846196))) (node (node (node (lf 13490004101) (lf 7822320301741961707564) (lf 13490004101) (lf 13490004101)) (node (lf 12819243183) (lf 7969759126551875895304) (lf 12819243183) (lf 12819243183)) (lf 16174882961) (lf 3309867)) (node (node (lf 12013707411) (lf 1026922976333447226) (lf 12013707411) (lf 12013707411)) (node (lf 104465551376534) (lf 7305586274501646270484) (lf 104465551376534) (lf 104465551376534)) (lf 122610245066907) (lf 1080949681804935196)) (node (node (lf 103914386137229) (lf 954875278302806092) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305052832) (lf 972862188887408666) (lf 869299194305052832) (lf 869299194305052832)) (lf 130857387475110) (lf 981901276059746388)) (node (node (lf 15369281669) (lf 1103500669249847366) (lf 15369281669) (lf 15369281669)) (node (lf 57729259986953) (lf 891817186803892286) (lf 57729259986953) (lf 57729259986953)) (lf 7986798679) (lf 125357748158536)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125358956118106) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768164659336) (lf 7453151213295266594824) (lf 96768164659336) (lf 96768164659336)) (lf 981897982089117834) (lf 3227907)) (node (node (lf 112711552966797) (lf 7379562419573154644020) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751766673) (lf 7453376393276635529224) (lf 106114751766673) (lf 106114751766673)) (lf 48384216547396) (lf 1105931)) (node (node (lf 810733704834072708) (lf 918844280918343752) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 855787295844155546) (lf 792714905257377812) (lf 855787295844155546) (lf 855787295844155546)) (lf 53332622901280) (lf 918833289358835764)) (node (node (lf 14966579355) (lf 1117009263874359380) (lf 14966579355) (lf 14966579355)) (node (lf 46734412128323) (lf 972878685588357156) (lf 46734412128323) (lf 46734412128323)) (lf 15906676941) (lf 126452897759334))) (node (node (node (lf 7158066364012550996100) (lf 7379472334386467536924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 675614717875765256) (lf 1417261) (lf 1417261)) (lf 7449731147) (lf 3244303)) (node (node (lf 1433735) (lf 8265096207105371308084) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 666609717644263436) (lf 12550824099) (lf 12550824099)) (lf 4353854988144777773126) (lf 14228217940)) (node (node (lf 50031738707987) (lf 981894675970048072) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732417495893935505438) (lf 7305604289999667413014) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15504007363) (lf 1026922978950807610)) (node (node (lf 8265006124671624773776) (lf 9150612001129799385178) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907571875973) (lf 7969786166841337839658) (lf 125907571875973) (lf 125907571875973)) (lf 7584202856) (lf 116559775957036))) (node (node (node (lf 13221666949) (lf 7822338307344378200092) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 7453223270889304653832) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16174932173) (lf 3244321)) (node (node (lf 1187981) (lf 864793388808405050) (lf 1187981) (lf 1187981)) (node (lf 9002857885867424645268) (lf 7453250294686092181516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1117015867454554312) (lf 16644104312)) (node (node (lf 15944730714125) (lf 9150593976835685220424) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362584096) (lf 6272613645666841002010) (lf 4362584096) (lf 4362584096)) (lf 1099008066820260004) (lf 1008916277022687304)) (node (node (lf 29140078338083) (lf 1103490769484300296) (lf 29140078338083) (lf 29140078338083)) (node (lf 127007083520195) (lf 104465953521726) (lf 127007083520195) (lf 127007083520195)) (lf 2007251) (lf 123157785346106))) (node (node (node (lf 106507) (lf 8412616112101741101100) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 7305703361494888349704) (lf 16040452267) (lf 16040452267)) (lf 1080977173958426768) (lf 3309887)) (node (node (lf 14161207443) (lf 8412724206189379584058) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 7305604288900155785236) (lf 16711688377) (lf 16711688377)) (lf 122060489179290) (lf 864785695783780396)) (node (node (lf 846763051944411276) (lf 9150611993433217990732) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4765294659) (lf 7305703374689027883040) (lf 4765294659) (lf 4765294659)) (lf 57731273498697) (lf 119855827861590)) (node (node (lf 1324083581831888902) (lf 5682227753418909384712) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 57730333745161) (lf 891820485338775620) (lf 57730333745161) (lf 57730333745161)) (lf 8121139304) (lf 126457528238156)))) (node (node (node (node (lf 1335429) (lf 126458870415456) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 5682272789415183171592) (lf 1400875) (lf 1400875)) (lf 5167988748) (lf 3178761)) (node (node (lf 7527046286980976582794) (lf 900818887292551220) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686353) (lf 8781541966586139164680) (lf 16174686353) (lf 16174686353)) (lf 119311307530437) (lf 10470088732)) (node (node (lf 7822230220957683957892) (lf 8486421118188385828936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685107381) (lf 101165002719252) (lf 12685107381) (lf 12685107381)) (lf 123710025179297) (lf 981883684142137396)) (node (node (lf 1318945) (lf 1026943867054456918) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 891802893152731172) (lf 55531042054213) (lf 55531042054213)) (lf 1957999) (lf 136348770959466))) (node (node (node (lf 4630585349) (lf 7379535384781250838556) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 7453178234893030866952) (lf 26941055082509) (lf 26941055082509)) (lf 1695947) (lf 3227925)) (node (node (lf 1695919) (lf 1026919677798563892) (lf 1695919) (lf 1695919)) (node (lf 3557179428) (lf 7305604284502109274124) (lf 3557179428) (lf 3557179428)) (lf 66526426882133) (lf 14630871130)) (node (node (lf 102814874558611) (lf 109958277021768) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575583) (lf 7305676347593705472022) (lf 12953575583) (lf 12953575583)) (lf 57731139264581) (lf 1116994971498381370)) (node (node (lf 2885984291) (lf 8855473108646722584676) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 7969876238833885413418) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16175194349) (lf 136350985551916))) (node (node (node (lf 188423) (lf 9150611967044938924060) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 828753600028393480) (lf 3288719403) (lf 3288719403)) (lf 15101173961) (lf 3211559)) (node (node (lf 11879587985) (lf 8043681238323460374586) (lf 11879587985) (lf 11879587985)) (node (lf 12819308695) (lf 792710507210866700) (lf 12819308695) (lf 12819308695)) (lf 136354476007624) (lf 837755301926486044)) (node (node (lf 17594132365324) (lf 9150611991234194735176) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115691389089) (lf 7305649328194964455450) (lf 106115691389089) (lf 106115691389089)) (lf 65428391796839) (lf 1026930675532202056)) (node (node (lf 12148056227) (lf 1103489670777962516) (lf 12148056227) (lf 12148056227)) (node (lf 1035941177416278150) (lf 972886383511928902) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1728691) (lf 109964048269376))) (node (node (node (lf 1155211) (lf 9150485875051465343020) (lf 1155211) (lf 1155211)) (node (lf 62126769446957) (lf 882806691161735176) (lf 62126769446957) (lf 62126769446957)) (lf 5839167571) (lf 3260743)) (node (node (lf 1220629) (lf 7822320312737077985344) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 6272613642368306118676) (lf 34638576050203) (lf 34638576050203)) (lf 53332690034767) (lf 94567060389932)) (node (node (lf 4228128799) (lf 1008922871206690900) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 7305766425083811184672) (lf 13624713411) (lf 13624713411)) (lf 66528037642341) (lf 126452897726550)) (node (node (lf 15503515811) (lf 828739306377019400) (lf 15503515811) (lf 15503515811)) (node (lf 110514274869385) (lf 7969903275824812474438) (lf 110514274869385) (lf 110514274869385)) (lf 16712106168) (lf 123159530176596))))) (node (node (node (node (node (lf 286725) (lf 14630469718) (lf 286725) (lf 286725)) (node (lf 12416508069) (lf 630578721601978376) (lf 12416508069) (lf 12416508069)) (node (lf 58829979623499) (lf 999907975907491910) (lf 58829979623499) (lf 58829979623499)) (lf 16040845503)) (node (node (lf 42334217805837) (lf 1035922479141011500) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783085) (lf 101164197412872) (lf 106114751783085) (lf 106114751783085)) (lf 14295916691) (lf 3277151)) (node (node (lf 99516339626131) (lf 900825485704495168) (lf 99516339626131) (lf 99516339626131)) (node (lf 32438948806682) (lf 7305658332095684329492) (lf 32438948806682) (lf 32438948806682)) (lf 15101321375) (lf 1035922481624170540)) (node (node (lf 6375596055) (lf 8412724220483030745172) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 972865487422292000) (lf 15235342531) (lf 15235342531)) (lf 60480320979018) (lf 136348770959446))) (node (node (node (lf 1597575) (lf 131956697071716) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 6493929528659879837704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15906480325) (lf 3178765)) (node (node (lf 1302673) (lf 8855337974269622157364) (lf 1302673) (lf 1302673)) (node (lf 1482931) (lf 999873891047030792) (lf 1482931) (lf 1482931)) (lf 1098997070630109332) (lf 12483387450)) (node (node (lf 10256777031044682629126) (lf 8043735289215570313288) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559197) (lf 7969885233938512265236) (lf 12953559197) (lf 12953559197)) (lf 6913040483) (lf 1080962875944468532)) (node (node (lf 123708011454623) (lf 125351439925334) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747289283) (lf 7305793449980110340134) (lf 117111747289283) (lf 117111747289283)) (lf 16175194319) (lf 123155772080156))) (node (node (node (lf 10000343173) (lf 8043681221830785957916) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511147) (lf 7231844327605877866504) (lf 103915728511147) (lf 103915728511147)) (lf 14966972619) (lf 3293463)) (node (node (lf 3288473613) (lf 8412724202890844700724) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 7453205258689818394636) (lf 103916265447573) (lf 103916265447573)) (lf 66526963769429) (lf 15436144742)) (node (node (lf 6862900449933387776138) (lf 8486484168583169130568) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 7453376400973216923670) (lf 12819325103) (lf 12819325103)) (lf 55531914428452) (lf 1026926277485690944)) (node (node (lf 11476983971) (lf 1117019159479009382) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 972878686393663536) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 974947) (lf 125356405981236))) (node (node (node (lf 1368199) (lf 7379535393577343860780) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 828755799051681800) (lf 4228243495) (lf 4228243495)) (lf 16174915729) (lf 3162411)) (node (node (lf 1812127763) (lf 8855337977568157040698) (lf 1812127763) (lf 1812127763)) (node (lf 104465954128022) (lf 7969885229540465754124) (lf 104465954128022) (lf 104465954128022)) (lf 51683154083866) (lf 85771235803164)) (node (node (lf 88521223348365) (lf 1117002666804592712) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 101165405372442) (lf 106115288670369) (lf 106115288670369)) (lf 130857387704518) (lf 954875280248963148)) (node (node (lf 15369347237) (lf 134703463465030) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 118759604682840) (lf 40136939708425) (lf 40136939708425)) (lf 2007221) (lf 13422477384)))) (node (node (node (node (lf 286739) (lf 868438) (lf 286739) (lf 286739)) (node (lf 12416491657) (lf 828743704423596040) (lf 12416491657) (lf 12416491657)) (lf 8043708269824413548682) (lf 15973728446)) (node (node (lf 95118293082253) (lf 7379535397975390371892) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460909) (lf 8191237149027105013768) (lf 12953460909) (lf 12953460909)) (lf 1744981) (lf 3252619)) (node (node (lf 117108525670533) (lf 1035933474257289280) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816351084699) (lf 765693307493105684) (lf 102816351084699) (lf 102816351084699)) (lf 1843297) (lf 837768496066019380)) (node (node (lf 14966595743) (lf 9150611997831264501844) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 765702103586127908) (lf 1613893) (lf 1613893)) (lf 16175177957) (lf 1026943869403299936))) (node (node (node (lf 1335443) (lf 16107044970) (lf 1335443) (lf 1335443)) (node (lf 783720904639398026) (lf 7453160220494521352200) (lf 783720904639398026) (lf 783720904639398026)) (lf 1062962225558880396) (lf 3293453)) (node (node (lf 1433739) (lf 8486421107193269551156) (lf 1433739) (lf 1433739)) (node (lf 1532083) (lf 7305577262904345001996) (lf 1532083) (lf 1532083)) (lf 52232775720983) (lf 13691314252)) (node (node (lf 50029725442067) (lf 954873079279550536) (lf 50029725442067) (lf 50029725442067)) (node (lf 7084401006900703232156) (lf 972858890352525332) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15504023779) (lf 918836587893719098)) (node (node (lf 864779649745649808) (lf 1117019159478976598) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840344261) (lf 8781541983078813581350) (lf 125907840344261) (lf 125907840344261)) (lf 1080995317645164718) (lf 98967589650476))) (node (node (node (lf 11074117765) (lf 900805694495195164) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 6272631650169745866760) (lf 130303739076749) (lf 130303739076749)) (lf 16040845519) (lf 3293467)) (node (node (lf 9731940489) (lf 8855473082258443518004) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759956) (lf 6272640659568023879692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 136904298930389) (lf 16107233392)) (node (node (lf 1286173) (lf 8412724213885960978504) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 8781541974282720559126) (lf 1581121) (lf 1581121)) (lf 125909316706469) (lf 954873081494143048)) (node (node (lf 15235113123) (lf 1103464381204840456) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 891809490222497840) (lf 56630687899719) (lf 56630687899719)) (lf 811059) (lf 136351522422836))) (node (node (node (lf 13490069641) (lf 900814489246040108) (lf 13490069641) (lf 13490069641)) (node (lf 16040468655) (lf 765686710423339016) (lf 16040468655) (lf 16040468655)) (lf 16175079569) (lf 3178801)) (node (node (lf 14161191059) (lf 1035930175722405946) (lf 14161191059) (lf 14161191059)) (node (lf 12953526453) (lf 675621314945531924) (lf 12953526453) (lf 12953526453)) (lf 122610245001371) (lf 1116978478823964700)) (node (node (lf 720662262378037388) (lf 9150539935839179931724) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 869299194036617376) (lf 7305649331493499338784) (lf 869299194036617376) (lf 869299194036617376)) (lf 1071983720075411622) (lf 1008922873824018516)) (node (node (lf 125906229502117) (lf 134703462809670) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 7453376426261984362564) (lf 57730333745221) (lf 57730333745221)) (lf 2039929) (lf 126457259802696)))) (node (node (node (node (lf 1106053) (lf 131956025983066) (lf 1106053) (lf 1106053)) (node (lf 101166211170440) (lf 7969660047360073564168) (lf 101166211170440) (lf 101166211170440)) (lf 1679437) (lf 3252619)) (node (node (lf 6346382602072256233604) (lf 864790090273521716) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607917) (lf 7969885227341442498568) (lf 132504104607917) (lf 132504104607917)) (lf 48384216547348) (lf 94567060045835)) (node (node (lf 954848892909928580) (lf 8043699260418551283784) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 846779546229620890) (lf 855785094202769428) (lf 846779546229620890) (lf 846779546229620890)) (lf 6510329888) (lf 954862086377865268)) (node (node (lf 12819095703) (lf 9150666041026793046100) (lf 12819095703) (lf 12819095703)) (node (lf 55530505150531) (lf 101166076461092) (lf 55530505150531) (lf 55530505150531)) (lf 15906676909) (lf 126453166194790))) (node (node (node (lf 872488965) (lf 7379508363183486566428) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 8781325793804024987656) (lf 26941055131685) (lf 26941055131685)) (lf 6375989319) (lf 3260687)) (node (node (lf 1695879) (lf 8486457135990288580660) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 7305586270103599759372) (lf 12550824083) (lf 12550824083)) (lf 1777753) (lf 1106006)) (node (node (lf 85231410240267290920763402) (lf 1008916274136924232) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575611) (lf 7305631311597431685142) (lf 12953575611) (lf 12953575611)) (lf 15504007331) (lf 1035930178205564986)) (node (node (lf 1008911880453079184) (lf 9150666044325327929434) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377247941) (lf 792726999885283370) (lf 125908377247941) (lf 125908377247941)) (lf 62129789796400) (lf 11543429164))) (node (node (node (lf 13221798021) (lf 1035913683047989276) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 7969732104954111623176) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15101190345) (lf 3277089)) (node (node (lf 10805715081) (lf 7527172404258653405242) (lf 10805715081) (lf 10805715081)) (node (lf 12819308723) (lf 7969759128750899150860) (lf 12819308723) (lf 12819308723)) (lf 123159866671304) (lf 16643981323)) (node (node (lf 18143888187405) (lf 8486529204579442917448) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738289045536) (lf 7305631313796454940698) (lf 35738289045536) (lf 35738289045536)) (lf 1099004218327990436) (lf 1026930672914726919)) (node (node (lf 55528894341157) (lf 1103500665089097736) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 891820490707484740) (lf 127007486189767) (lf 127007486189767)) (lf 2007219) (lf 125356808634426))) (node (node (node (lf 221195) (lf 8486403088396713525292) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 7969786148149640167432) (lf 16040452263) (lf 16040452263)) (lf 1080987069697294480) (lf 3350935)) (node (node (lf 12013756563) (lf 8486511182484352008250) (lf 12013756563) (lf 12013756563)) (node (lf 2039993) (lf 7453178241490100633620) (lf 2039993) (lf 2039993)) (lf 120410617757850) (lf 900814492802809900)) (node (node (lf 846764701413179532) (lf 1035940071595622476) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5033730115) (lf 891813892027105312) (lf 5033730115) (lf 5033730115)) (lf 66528037642343) (lf 123154362794070)) (node (node (lf 10847144907794593103878) (lf 5903588682303826657288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 396356904081195016) (lf 8781541999571487998020) (lf 396356904081195016) (lf 396356904081195016)) (lf 8121139288) (lf 131955086458956)))) (node (node (node (node (lf 1597573) (lf 15033253984) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 5903633718300100444168) (lf 58827831877675) (lf 58827831877675)) (lf 13758980293) (lf 3211529)) (node (node (lf 7527046286980775231620) (lf 8043681235024925491252) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607889) (lf 7969903241739952013320) (lf 132504104607889) (lf 132504104607889)) (lf 119311307530389) (lf 10470121500)) (node (node (lf 954862087519248516) (lf 918844282260521032) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12685107373) (lf 7305766418486741418004) (lf 12685107373) (lf 12685107373)) (lf 15101321377) (lf 1026919680415924276)) (node (node (lf 53330676293661) (lf 1035951066443415638) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042086981) (lf 972867686445547556) (lf 55531042086981) (lf 55531042086981)) (lf 62129856929895) (lf 94568469331996))) (node (node (node (lf 1409392645) (lf 7379562406379015110684) (lf 1409392645) (lf 1409392645)) (node (lf 26391299309604) (lf 7969687068957837836296) (lf 26391299309604) (lf 26391299309604)) (lf 1695943) (lf 3162391)) (node (node (lf 7600842271574581133446) (lf 1035926877187522612) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557179412) (lf 7453178237092054122508) (lf 3557179412) (lf 3557179412)) (lf 53332287348809) (lf 15033491552)) (node (node (lf 120407060603027) (lf 1080973869248593992) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581247) (lf 101165136936982) (lf 1581247) (lf 1581247)) (lf 55531981545509) (lf 900825487919087680)) (node (node (lf 2886000675) (lf 9150621013826612281444) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 7969885246033140170794) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507192107185) (lf 109963242962996))) (node (node (node (lf 319495) (lf 9150666010240467468316) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 7231871349203642138632) (lf 3288719399) (lf 3288719399)) (lf 16174915785) (lf 3227943)) (node (node (lf 1319057) (lf 8265042167208377647162) (lf 1319057) (lf 1319057)) (node (lf 12819259559) (lf 891813890684928012) (lf 12819259559) (lf 12819259559)) (lf 1117015867454554312) (lf 864776899690758172)) (node (node (lf 88521223397525) (lf 1035937872572366920) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691323553) (lf 7305658335394219212826) (lf 106115691323553) (lf 106115691323553)) (lf 61029942616135) (lf 109960491778120)) (node (node (lf 15369281699) (lf 1103489670912180246) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 999907981276201030) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 134155586912434) (lf 126456722931776))) (node (node (node (lf 1269899) (lf 918828889097732140) (lf 1269899) (lf 1269899)) (node (lf 62125695672337) (lf 891813890416492552) (lf 62125695672337) (lf 62125695672337)) (lf 6107603027) (lf 3293511)) (node (node (lf 46732801122323) (lf 900825484362317888) (lf 46732801122323) (lf 46732801122323)) (node (lf 32439015923739) (lf 7305631310497920057364) (lf 32439015923739) (lf 32439015923739)) (lf 52232909938767) (lf 94567328825388)) (node (node (lf 6375612447) (lf 1026937269984608340) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 7305793446681575456800) (lf 14161584323) (lf 14161584323)) (lf 62129454227529) (lf 126453166162006)) (node (node (lf 1433767) (lf 7231754255613330292744) (lf 1433767) (lf 1433767)) (node (lf 14564270277) (lf 909835983359918150) (lf 14564270277) (lf 14564270277)) (lf 136905573990584) (lf 125358553464916))))) (node (node (node (node (node (lf 155659) (lf 15033172054) (lf 155659) (lf 155659)) (node (lf 11208532105) (lf 5534689829625983565832) (lf 11208532105) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 1071965570348154950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1949918)) (node (node (lf 80999653353768227677749252) (lf 8486511174787770613804) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953460911) (lf 7305766411889671651336) (lf 12953460911) (lf 12953460911)) (lf 14698569923) (lf 3318163)) (node (node (lf 117108525670547) (lf 8855337980866691924032) (lf 117108525670547) (lf 117108525670547)) (node (lf 105016045559963) (lf 747678908983590932) (lf 105016045559963) (lf 105016045559963)) (lf 14967070927) (lf 94567328989228)) (node (node (lf 10805829787) (lf 8486511196778003169364) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 7305658340891777351716) (lf 14161633475) (lf 14161633475)) (lf 60480320978986) (lf 1035947770391609434))) (node (node (node (lf 1204363) (lf 136354743648356) (lf 1204363) (lf 1204363)) (node (lf 102816082665643) (lf 828744803935240200) (lf 102816082665643) (lf 102816082665643)) (lf 13758931085) (lf 3195149)) (node (node (lf 1433745) (lf 9150485879449511854132) (lf 1433745) (lf 1433745)) (node (lf 12550840499) (lf 1071931485487693832) (lf 12550840499) (lf 12550840499)) (lf 1098995421161226388) (lf 12886040640)) (node (node (lf 10671546515) (lf 8265096218100487585864) (lf 10671546515) (lf 10671546515)) (node (lf 12685058221) (lf 8191246162823429537812) (lf 12685058221) (lf 12685058221)) (lf 7181475939) (lf 1116991672963498036)) (node (node (lf 123705863938193) (lf 1080989262411497558) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311491) (lf 7453376409769309945894) (lf 125907840311491) (lf 125907840311491)) (lf 16175194287) (lf 125354795368476))) (node (node (node (lf 11074084997) (lf 8265042150715703230492) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059277) (lf 7305631303900850290696) (lf 103915460059277) (lf 103915460059277)) (lf 16040714443) (lf 3162395)) (node (node (lf 2214731785) (lf 8486511179185817124916) (lf 2214731785) (lf 2214731785)) (node (lf 101716973625493) (lf 7969714092754625363980) (lf 101716973625493) (lf 101716973625493)) (lf 66526426865737) (lf 15436177510)) (node (node (lf 8043492070650799079562) (lf 981894677043822664) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 7969885235038023893014) (lf 12819325087) (lf 12819325087)) (lf 57181383196708) (lf 105562445267008)) (node (node (lf 12013854883) (lf 9150666050922397696102) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 101166881767472) (lf 1630279) (lf 1630279)) (lf 974931) (lf 126455917625396))) (node (node (node (lf 1630343) (lf 7379562415175108132908) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 7231889363602151653384) (lf 7449468967) (lf 7449468967)) (lf 16175079625) (lf 3195179)) (node (node (lf 10134659219) (lf 9150485882748046737466) (lf 10134659219) (lf 10134659219)) (node (lf 101167016493206) (lf 891789699013197836) (lf 101167016493206) (lf 101167016493206)) (lf 51683154018330) (lf 1026906486007955484)) (node (node (lf 103914654638229) (lf 9150666034429723279432) (lf 103914654638229) (lf 103914654638229)) (node (lf 869299194305118384) (lf 7305793443383040573466) (lf 869299194305118384) (lf 869299194305118384)) (lf 130857387704486) (lf 1026932874287022156)) (node (node (lf 12148056197) (lf 1103490773510832196) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745223) (lf 130854232637544) (lf 57730333745223) (lf 57730333745223)) (lf 8121147495) (lf 119860189937736)))) (node (node (node (node (lf 548883) (lf 16107044950) (lf 548883) (lf 548883)) (node (lf 828759099600830600) (lf 7231790284410349322248) (lf 828759099600830600) (lf 828759099600830600)) (lf 927853687049044106) (lf 15973728446)) (node (node (lf 112711552868493) (lf 837768492509249588) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 882780300735184904) (lf 11879686289) (lf 11879686289)) (lf 46734814781461) (lf 3187075)) (node (node (lf 117110136348821) (lf 105560230510656) (lf 117110136348821) (lf 117110136348821)) (node (lf 855787295844221098) (lf 828759098391920660) (lf 855787295844221098) (lf 855787295844221098)) (lf 53332690018337) (lf 864790093830291508)) (node (node (lf 10671579287) (lf 1035944469642133588) (lf 10671579287) (lf 10671579287)) (node (lf 42336097181763) (lf 7969786163542802956324) (lf 42336097181763) (lf 42336097181763)) (lf 16175177933) (lf 1035951068658057312))) (node (node (node (lf 1597587) (lf 16643981418) (lf 1597587) (lf 1597587)) (node (lf 837765199746654346) (lf 7969669054559328321544) (lf 837765199746654346) (lf 837765199746654346)) (lf 5302214727) (lf 3162383)) (node (node (lf 1695883) (lf 8855355988668131672116) (lf 1695883) (lf 1695883)) (node (lf 1466531) (lf 7453151215494289850380) (lf 1466531) (lf 1466531)) (lf 48934106488855) (lf 13691347020)) (node (node (lf 50031738724379) (lf 8855392028460266979400) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 999880488116797460) (lf 1564735) (lf 1564735)) (lf 15369789635) (lf 954865384912748602)) (node (node (lf 1008894837821505680) (lf 131948912394326) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377215173) (lf 972868785957175334) (lf 125908377215173) (lf 125908377215173)) (lf 1974385) (lf 109962706092076))) (node (node (node (lf 13221601413) (lf 8855337961075482624028) (lf 13221601413) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 828752500516749320) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 13893214409) (lf 3178785)) (node (node (lf 10805715085) (lf 9150666023434607001652) (lf 10805715085) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 7305658327697637818380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 136903762026697) (lf 16107266160)) (node (node (lf 18143888236565) (lf 8486511190180933402696) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 972859989864153110) (lf 35738356162593) (lf 35738356162593)) (lf 130307497435301) (lf 109960491614280)) (node (node (lf 8338730055520019054755) (lf 134702523547656) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 972874283515314224) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 679987) (lf 109963645616186))) (node (node (node (lf 900799099506311300) (lf 8043681230626878980140) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 828759097586614280) (lf 11745452199) (lf 11745452199)) (lf 1080987069697327304) (lf 3211569)) (node (node (lf 10403111059) (lf 1080966172667199546) (lf 10403111059) (lf 10403111059)) (node (lf 1515701) (lf 6272586620770541846548) (lf 1515701) (lf 1515701)) (lf 122060489244874) (lf 810742500255236140)) (node (node (lf 846764701413228692) (lf 1035940071327055948) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 869298094524989600) (lf 7305658338692754096160) (lf 869298094524989600) (lf 869298094524989600)) (lf 62129454243941) (lf 1026937272333533268)) (node (node (lf 125905692565637) (lf 5460866824533992112136) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 7969885260326791331908) (lf 48933166948361) (lf 48933166948361)) (lf 66528440295513) (lf 131954818023496)))) (node (node (node (node (lf 1138821) (lf 136354072559706) (lf 1138821) (lf 1138821)) (node (lf 101166882275464) (lf 8191020976244990836744) (lf 101166882275464) (lf 101166882275464)) (lf 42336231399437) (lf 3260675)) (node (node (lf 7526974222789667537028) (lf 7527172400960118521908) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953460881) (lf 8191246156226359771144) (lf 12953460881) (lf 12953460881)) (lf 46734747664404) (lf 109960491499527)) (node (node (lf 954862087519248530) (lf 8265060189303468556360) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 855786745484361882) (lf 891813891221798932) (lf 855786745484361882) (lf 855786745484361882)) (lf 6510280736) (lf 98961818288135)) (node (node (lf 14966579351) (lf 1080983764853276758) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 7969885242734605287460) (lf 46734412161093) (lf 46734412161093)) (lf 15906480301) (lf 1117019160754192486))) (node (node (node (lf 1409359877) (lf 7527082315773431414812) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 828747002958528520) (lf 26941055131661) (lf 26941055131661)) (lf 7449731143) (lf 3293455)) (node (node (lf 1433759) (lf 9150539922645040398388) (lf 1433759) (lf 1433759)) (node (lf 1482805) (lf 675616916899020812) (lf 1482805) (lf 1482805)) (lf 53332287348821) (lf 1138774)) (node (node (lf 85232590831888008332066826) (lf 1026930672914841672) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575611) (lf 720658410730946582) (lf 12953575611) (lf 12953575611)) (lf 1035953273856082082) (lf 102263910383674)) (node (node (lf 1008911880453062800) (lf 8486529217773582450784) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907840311429) (lf 101166479114282) (lf 125907840311429) (lf 125907840311429)) (lf 7584202800) (lf 123156845821996))) (node (node (node (lf 1105927) (lf 1080949679992782876) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 738665112659066888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16174932169) (lf 3195173)) (node (node (lf 11879456905) (lf 7822320309438543102010) (lf 11879456905) (lf 11879456905)) (node (lf 12416606375) (lf 765688909446594572) (lf 12416606375) (lf 12416606375)) (lf 136354476007636) (lf 16644137080)) (node (node (lf 17594132414484) (lf 1026930673317609544) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362469408) (lf 7453205266386399789082) (lf 4362469408) (lf 4362469408)) (lf 9003074083391570215076) (lf 1026930675263766600)) (node (node (lf 10773348923200854310916) (lf 134699302060040) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 927851487757353094) (lf 107764488405060) (lf 927851487757353094) (lf 927851487757353094)) (lf 1859795) (lf 131953878499386))) (node (node (node (lf 352267) (lf 900814490588217388) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 792708308187611144) (lf 16040583343) (lf 16040583343)) (lf 1080987069563076752) (lf 3211591)) (node (node (lf 14161240211) (lf 9150611983537613340730) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 7969687075554907602964) (lf 16711622837) (lf 16711622837)) (lf 1826911) (lf 918828891312324652)) (node (node (lf 2214846491) (lf 9150621000632472748108) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 972878685319921696) (lf 5033746499) (lf 5033746499)) (lf 62129454243913) (lf 125353386082390)) (node (node (lf 1324114368627269638) (lf 6051162634893771505672) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 13490512069) (lf 972885278631592004) (lf 13490512069) (lf 13490512069)) (lf 8121024600) (lf 136353133035596)))) (node (node (node (node (lf 1138823) (lf 131956428636256) (lf 1138823) (lf 1138823)) (node (lf 58827831894059) (lf 6051207670890045292552) (lf 58827831894059) (lf 58827831894059)) (lf 15906480331) (lf 3227913)) (node (node (lf 81605370723245044590002182) (lf 8265042163909842763828) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8855301943827497320592) (lf 8191327221019652587528) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 117112149942421) (lf 11543830572)) (node (node (lf 1252017190627065862) (lf 8855355999663247949896) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12685107357) (lf 855765300040679444) (lf 12685107357) (lf 12685107357)) (lf 15101272225) (lf 1035926879402246196)) (node (node (lf 10625756950164884652048) (lf 1080987063388209238) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 46734412128261) (lf 7305676356389798494246) (lf 46734412128261) (lf 46734412128261)) (lf 62129856929871) (lf 109961632350236))) (node (node (node (lf 2483134469) (lf 7527172387765978988572) (lf 2483134469) (lf 2483134469)) (node (lf 24741830492172) (lf 693629116385280008) (lf 24741830492172) (lf 24741830492172)) (lf 1827023) (lf 3211543)) (node (node (lf 1187857) (lf 1080962874132316212) (lf 1187857) (lf 1187857)) (node (lf 29140413874196) (lf 7969687071156861091852) (lf 29140413874196) (lf 29140413874196)) (lf 66526963769431) (lf 15033524320)) (node (node (lf 120409073885339) (lf 1117002666804428872) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575599) (lf 7305766419586253045782) (lf 12953575599) (lf 12953575599)) (lf 57731139018789) (lf 918839886428602432)) (node (node (lf 11476967587) (lf 1080989262411546724) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 891806191687614506) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175194289) (lf 116560312827956))) (node (node (node (lf 581639) (lf 7379508371979579588652) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 7305658325498614562824) (lf 4228259887) (lf 4228259887)) (lf 13758963857) (lf 3260711)) (node (node (lf 1450129) (lf 8412616119798322495546) (lf 1450129) (lf 1450129)) (node (lf 12819259543) (lf 972878683977744396) (lf 12819259543) (lf 12819259543)) (lf 1794139) (lf 900805696709787676)) (node (node (lf 103914654638235) (lf 8855473093253559795784) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557171377) (lf 7305676349792728727578) (lf 106115557171377) (lf 106115557171377)) (lf 61029942616103) (lf 1080973871060746312)) (node (node (lf 125905692565667) (lf 1103490770423824406) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 108864000032838) (lf 1646665) (lf 1646665)) (lf 2040053) (lf 136352327729216))) (node (node (node (lf 1400971) (lf 9150539918246993887276) (lf 1400971) (lf 1400971)) (node (lf 62126769446929) (lf 909828288926007304) (lf 62126769446929) (lf 62126769446929)) (lf 6107619411) (lf 3162443)) (node (node (lf 46732801187861) (lf 8043681241621995257920) (lf 46732801187861) (lf 46732801187861)) (node (lf 34088820293674) (lf 7453205263087864905748) (lf 34088820293674) (lf 34088820293674)) (lf 12913153249393488019486) (lf 981879286095626284)) (node (node (lf 2080595991) (lf 1035944469373567060) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 8191237162221244547104) (lf 15235326147) (lf 15235326147)) (lf 66527500738633) (lf 131950455947350)) (node (node (lf 1892519) (lf 7305541231908302716936) (lf 1892519) (lf 1892519)) (node (lf 13490495625) (lf 8191327255104513048646) (lf 13490495625) (lf 13490495625)) (lf 2007229) (lf 126458065109076))))) (node (node (node (node (node (lf 286731) (lf 15301640278) (lf 286731) (lf 286731)) (node (lf 11879637129) (lf 5682263782215928414216) (lf 11879637129) (lf 11879637129)) (node (lf 120410416455883) (lf 972888577166475338) (lf 120410416455883) (lf 120410416455883)) (lf 1949886)) (node (node (lf 81000833945388945089052676) (lf 9150593961442522431532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686383) (lf 7305793433487435923464) (lf 16174686383) (lf 16174686383)) (lf 14698569875) (lf 3285391)) (node (node (lf 117110136283283) (lf 9150485886046581620800) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916399583387) (lf 828755799856988180) (lf 103916399583387) (lf 103916399583387)) (lf 14967070879) (lf 1080958477897957420)) (node (node (lf 10805829783) (lf 9150593983432754987092) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 7453250307880231714852) (lf 15235375299) (lf 15235375299)) (lf 60480320782378) (lf 1080983766665396314))) (node (node (node (lf 1335435) (lf 131956831289446) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 7231799291609604079624) (lf 102815948431523) (lf 102815948431523)) (lf 15906480269) (lf 3244301)) (node (node (lf 1695889) (lf 7822338320538517733428) (lf 1695889) (lf 1695889)) (node (lf 12148170915) (lf 6272559594774731063308) (lf 12148170915) (lf 12148170915)) (lf 1098997070629994644) (lf 13422878792)) (node (node (lf 86871553228934) (lf 8412670170690432434248) (lf 86871553228934) (lf 86871553228934)) (node (lf 12685058205) (lf 891794097059708948) (lf 12685058205) (lf 12685058205)) (lf 7181492323) (lf 864793392365174842)) (node (node (lf 123708011454621) (lf 126450951569494) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182403) (lf 7969885243834116915238) (lf 125908377182403) (lf 125908377182403)) (lf 16040911055) (lf 131951865233436))) (node (node (node (lf 13221568645) (lf 8412616103305648078876) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511117) (lf 7969714090555602108424) (lf 103915728511117) (lf 103915728511117)) (lf 14966972615) (lf 3244315)) (node (node (lf 3288473609) (lf 9150593965840568942644) (lf 3288473609) (lf 3288473609)) (node (lf 103915996881045) (lf 7969732107153134878732) (lf 103915996881045) (lf 103915996881045)) (lf 66526963769417) (lf 1106026)) (node (node (lf 8043618172539944263818) (lf 8855419050058031251528) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564847) (lf 8191246163922941165590) (lf 1564847) (lf 1564847)) (lf 130307497681093) (lf 918844284206678088)) (node (node (lf 15235080355) (lf 1117024657037197418) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 7305793455477668479024) (lf 47833655337027) (lf 47833655337027)) (lf 974899) (lf 12080463924))) (node (node (node (lf 1188959098322862084) (lf 864785692227010604) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879702699) (lf 7305676339897124077576) (lf 11879702699) (lf 11879702699)) (lf 15101141137) (lf 3244331)) (node (node (lf 10403094675) (lf 8265096210403906191418) (lf 10403094675) (lf 10403094675)) (node (lf 104465954029718) (lf 972854492306014220) (lf 104465954029718) (lf 104465954029718)) (lf 50033282596890) (lf 1035913685531148316)) (node (node (lf 103914654638221) (lf 954875276960628812) (lf 103914654638221) (lf 103914654638221)) (node (lf 869299194305118368) (lf 7453376403172240179226) (lf 869299194305118368) (lf 869299194305118368)) (lf 127008761233574) (lf 1117004867103031372)) (node (node (lf 15369412773) (lf 1103500669115629636) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964745) (lf 7969885257028256448574) (lf 48933166964745) (lf 48933166964745)) (lf 8121147479) (lf 123158724870216)))) (node (node (node (node (lf 548899) (lf 16643981398) (lf 548899) (lf 548899)) (node (lf 101166882275492) (lf 7305577260705321746440) (lf 101166882275492) (lf 101166882275492)) (lf 981897982156300426) (lf 3195139)) (node (node (lf 95118293049477) (lf 8486340042399976734772) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686381) (lf 8781532959386884407304) (lf 16174686381) (lf 16174686381)) (lf 48933972254741) (lf 3219847)) (node (node (lf 117110136283269) (lf 7822338331533634011208) (lf 117110136283269) (lf 117110136283269)) (node (lf 855787295844221082) (lf 7305703368091958116372) (lf 855787295844221082) (lf 855787295844221082)) (lf 6510329944) (lf 900818890849321012)) (node (node (lf 12819095707) (lf 9150621005030519259220) (lf 12819095707) (lf 12819095707)) (node (lf 46734143692867) (lf 792723701350400036) (lf 46734143692867) (lf 46734143692867)) (lf 16175177901) (lf 1117015861950873696))) (node (node (node (lf 1597603) (lf 136355548954736) (lf 1597603) (lf 1597603)) (node (lf 837765199679471754) (lf 8191029983444245594120) (lf 837765199679471754) (lf 837765199679471754)) (lf 6375989323) (lf 3211535)) (node (node (lf 1302663) (lf 954862082821095476) (lf 1302663) (lf 1302663)) (node (lf 1466515) (lf 7969660049559096819724) (lf 1466515) (lf 1466515)) (lf 52232641372183) (lf 14228185172)) (node (node (lf 50031738740763) (lf 9150539933640156676168) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244511) (lf 1071938082557460500) (lf 35738356244511) (lf 35738356244511)) (lf 15369789603) (lf 981886982677020730)) (node (node (lf 1008911880453079196) (lf 136347495776342) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 117111478853765) (lf 7453277332776530870314) (lf 117111478853765) (lf 117111478853765)) (lf 62129856913457) (lf 112161729380396))) (node (node (node (lf 11074183301) (lf 9150485866255372320796) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 7305649318299359805448) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15101190349) (lf 3211553)) (node (node (lf 11879456909) (lf 7379562422871689527354) (lf 11879456909) (lf 11879456909)) (node (lf 9002857884217955877012) (lf 7305676342096147333132) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 136904298930377) (lf 16643981319)) (node (node (lf 18143888236557) (lf 8855446071655795523656) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362584112) (lf 999881587628425238) (lf 4362584112) (lf 4362584112)) (lf 1099008066820260036) (lf 981894679258415176)) (node (node (lf 1351717) (lf 1103489669972656136) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 972881985465417790) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 64877763379250) (lf 12482953274))) (node (node (node (lf 1138699) (lf 8265042159511796252716) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 7231916385199915925512) (lf 12819226795) (lf 12819226795)) (lf 1008919579920498832) (lf 3309873)) (node (node (lf 12013723795) (lf 1116994970223034426) (lf 12013723795) (lf 12013723795)) (node (lf 1581241) (lf 828747003763834900) (lf 1581241) (lf 1581241)) (lf 122060489244826) (lf 837764098019508268)) (node (node (lf 846764701413228684) (lf 1080976068271849548) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1597507) (lf 7305676353091263610912) (lf 1597507) (lf 1597507)) (lf 66527500755045) (lf 1026937272601968724)) (node (node (lf 8412526040113556504708) (lf 5534653800828964536328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 8191246189211708604484) (lf 57729259970569) (lf 57729259970569)) (lf 66528373178456) (lf 136352864600136)))) (node (node (node (node (lf 1204357) (lf 125359358771296) (lf 1204357) (lf 1204357)) (node (lf 101166882259080) (lf 666607518621007880) (lf 101166882259080) (lf 101166882259080)) (lf 5167988804) (lf 3318163)) (node (node (lf 7527046280383705464964) (lf 7822320306140008218676) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174817457) (lf 891787499989942280) (lf 16174817457) (lf 16174817457)) (lf 48384216432660) (lf 123154362793995)) (node (node (lf 954862087049461892) (lf 8412634141893413404744) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559227) (lf 909828289731313684) (lf 12953559227) (lf 12953559227)) (lf 15101321433) (lf 98965106901044)) (node (node (lf 14966841503) (lf 1117012562409111638) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 8191246171619522560036) (lf 55530505183301) (lf 55530505183301)) (lf 1080994217999302828) (lf 131950724382826))) (node (node (node (lf 2483101701) (lf 810733700605444124) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 7305604282303086018568) (lf 24741897609229) (lf 24741897609229)) (lf 7449862223) (lf 3195157)) (node (node (lf 1695903) (lf 981883680853770292) (lf 1695903) (lf 1695903)) (node (lf 29140413874196) (lf 6272586616372495335436) (lf 29140413874196) (lf 29140413874196)) (lf 48934106603593) (lf 14630838362)) (node (node (lf 102815008792731) (lf 1035937872303800392) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575599) (lf 7305658333195195957270) (lf 12953575599) (lf 12953575599)) (lf 1876069) (lf 1080966174479351866)) (node (node (lf 2617548835) (lf 1026943867457142880) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 7305793452179133595690) (lf 125908377182341) (lf 125908377182341)) (lf 7584153648) (lf 131952938975276))) (node (node (node (lf 73735) (lf 8855464061865049227292) (lf 73735) (lf 73735)) (node (lf 8707709976289488437388) (lf 6272640657369000624136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16175079631) (lf 3162407)) (node (node (lf 1187977) (lf 900822185827434554) (lf 1187977) (lf 1187977)) (node (lf 12819308711) (lf 7969786150348663422988) (lf 12819308711) (lf 12819308711)) (lf 136354006204616) (lf 810733704162213916)) (node (node (lf 15944663597068) (lf 8855464086054305038408) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115691421857) (lf 7969714100451206758426) (lf 106115691421857) (lf 106115691421857)) (lf 1099008066820014244) (lf 1026930672914726923)) (node (node (lf 11611185315) (lf 1103490769752735756) (lf 11611185315) (lf 11611185315)) (node (lf 1035937878814244998) (lf 909835988728627270) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1859763) (lf 136351925076026))) (node (node (node (lf 614411) (lf 8855337969871575646252) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 855785093397463048) (lf 1450033) (lf 1450033)) (lf 1728595) (lf 3227975)) (node (node (lf 7748434236364146507923) (lf 9150666026733141884986) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 693635713455046676) (lf 1531963) (lf 1531963)) (lf 53332690034775) (lf 954857688331354156)) (node (node (lf 2214846487) (lf 9150666036628746534988) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 101165808025632) (lf 13356277955) (lf 13356277955)) (lf 66527500755017) (lf 125353654517846)) (node (node (lf 1368227) (lf 6272523563778688778248) (lf 1368227) (lf 1368227)) (node (lf 119310502125765) (lf 999906876395864132) (lf 119310502125765) (lf 119310502125765)) (lf 16712106200) (lf 14227783764)))) (node (node (node (node (lf 1204359) (lf 136354475212896) (lf 1204359) (lf 1204359)) (node (lf 58827831861283) (lf 6124994647185017716744) (lf 58827831861283) (lf 58827831861283)) (lf 13758980237) (lf 3260681)) (node (node (lf 1187979) (lf 8412616116499787612212) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 972852293282758664) (lf 1466419) (lf 1466419)) (lf 119311307415701) (lf 11543863340)) (node (node (lf 10256777031044682629126) (lf 9150503904843137646664) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559221) (lf 882786897804951572) (lf 12953559221) (lf 12953559221)) (lf 123709958062240) (lf 1035926879670681652)) (node (node (lf 10625756967207516225552) (lf 1117015860944044118) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55530505150469) (lf 972878685722574886) (lf 55530505150469) (lf 55530505150469)) (lf 110620845065368920025317422) (lf 116558702215196))) (node (node (node (lf 4630618117) (lf 7822320292945868685340) (lf 4630618117) (lf 4630618117)) (node (lf 26391299260428) (lf 6051252706886319079432) (lf 26391299260428) (lf 26391299260428)) (lf 1958095) (lf 3227927)) (node (node (lf 1140957193) (lf 8486484157588052852788) (lf 1140957193) (lf 1140957193)) (node (lf 3557064724) (lf 6272613637970259607564) (lf 3557064724) (lf 3557064724)) (lf 66526426882121) (lf 15301927012)) (node (node (lf 120409073901723) (lf 8265123239698251857992) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575583) (lf 7305793441184017317910) (lf 12953575583) (lf 12953575583)) (lf 57181383442500) (lf 105562176667712)) (node (node (lf 12013838499) (lf 1117018059967381604) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 8781541985277836836906) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175177905) (lf 12080300084))) (node (node (node (lf 1122439) (lf 810742496698466348) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 7969741112153366380552) (lf 3154468903) (lf 3154468903)) (lf 16175079629) (lf 3309863)) (node (node (lf 1543675923) (lf 8486403096093294919738) (lf 1543675923) (lf 1543675923)) (node (lf 12819161239) (lf 101164465848332) (lf 12819161239) (lf 12819161239)) (lf 52232909840411) (lf 954848892238331932)) (node (node (lf 103914386186389) (lf 9150620998433449492552) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171361) (lf 765696606027989018) (lf 106115557171361) (lf 106115557171361)) (lf 57731273252903) (lf 1117002667811340360)) (node (node (lf 12148121765) (lf 1103490770692259866) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 111063023288394) (lf 48933166964805) (lf 48933166964805)) (lf 2007269) (lf 112163608428616))) (node (node (node (lf 1663115) (lf 1008900880974135340) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681342992) (lf 972878683709308936) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14698586323) (lf 3195211)) (node (node (lf 46732801122309) (lf 8412616123096857378880) (lf 46732801122309) (lf 46732801122309)) (node (lf 34088820293658) (lf 7969714097152671875092) (lf 34088820293658) (lf 34088820293658)) (lf 15101321435) (lf 1026915282369413164)) (node (node (lf 4228112411) (lf 116555346788436) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 7969885240535582031904) (lf 13624729795) (lf 13624729795)) (lf 66528037642313) (lf 131950724382806)) (node (node (lf 15503515811) (lf 7453115184498247565320) (lf 15503515811) (lf 15503515811)) (node (lf 972888033719779464) (lf 972886378143219782) (lf 972888033719779464) (lf 972888033719779464)) (lf 1941693) (lf 131955623329876))))))
set_option maxRecDepth 524288 in
private def p20181 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1802666c26b1999335e209808699ab16f414e4cd381b211c4668c5bf0c01333e28d81b0999b0a742c6860099970ca42c7825484d309a40cb8cb4986f065c61b4cc98226046c07482c8998f0674043864f8c26193a662cc77077d30de13a8c369987111c1ec46398c72189a318c6310339088e11b8222997710ec1bb83d4805f00bc1de4cad895e0162655c10303b200c257ec14b0221092e1258afc837f06fc0f7425188760f6a126c2510bfe0932654c02b01de0b2c0f74c4f98d219046274c8f8c4e18fc08e461d8c3a015a646c049190703440494c7d9956015a111c03d03720214315822298ef0df41bd85da98db096c061803d047231b2639c0e5024d196e32d8c6898db01c463e468f80e23232346c05b18d91a2e0608c8e8d1305dc63b422180ea0882343c42f19051a0e0bb8cba8ccb05dc654465f82ee197a1e7c0711959019e12f866480af015c033413380e604ca0f8c05b03e102260388088844701d4111413580e604d2042c0710109047e02e83ce80b3016408f412180b2048208ec0590239101603b8404810f01c404346118d16184231cc68b0c710276346809c8cfb1a3433e46738ce61a2232ac6870d05194e34386528c1f1a3c30746158d1e1952008c6150021184630880108c1f183c0084c6980b631a2627c0e300b231ca626c07d189d11d603e8474987701f46264c2d81b630b2205c07f0815026e03c809a812f01e404b45518bbe1542166c5e305990b3e2f182ce881b01fc206422f80fa08ba114c07d045108ae03e822a845b01f41164c1d80fa3072251c5e1094501b602f806c812b01e404a409380f2024a04cc0790131049e03081268a9f177c2a745578bbe155a2a9c5df0aa515562ef8554894f178425344a18bc21282252c5e109490b2e2f182ca85a3178c16842c98bc60b2260cc07b1831051603d8144828701ec0a143d780ca0f5a1ecc06507b111062f18c3a86ff0dfc2204cc18b221802312c0c70c4932fe190824e95fb09243004ac39586053c0a68aac95872b0c0a88afc994705fc02d8ca29867146c6194685831614640d643db80ca0f6a338c6850ce132f60c086428c8b1a343224cbb81be047260fc07d183d309e0238c2699730bb408841f380b607ca0fac05b03e932de23e8c20996b0374659c43d01753236646808899630a1c05d4caf81a205ca634c25f18d119fe347867e881f01fc207441180fe1042656c033011132ae30e86669953015c08f462d85f6173a04ec62d013931b663681f298eb015c63a4c7f84c6190a63ac03700cd197e062825b0c87015c32186850cbe07c4005800318e9190e02b86210c8631fa317c011013a18bc30746698d0a19a2653c0e5194b01840ca8126991b323404e4ca381c60472110c2f90441328623e84f709c5327e03a82208c5719a4342862a8c6b18d404e4c9d85420aea181c2a10605326e1778364993308041704c97834e0da264ac2ef05c5324e10182e8991315bc2f84163819a058a642c43f017519be0658c888cd70a8415c46638d1a198a32dc68b0cb518c6328861d8d161872312c05b0c49048e02c809d0cde048a312c03500cd184e3478624850319ac14041f5813a18c4309865b03e9199603a805b0376321411186590d1e1992648c05b1909323e0ba814f013a021c646c62d0d1a188a645c0c304720a02644c0790082024a643c63101390f3604e83cd0c6219de3458676990b06ec0f94c8386ea12bc1e74c81817600940934c7f80ce000408e4c7d810a31ee13f866d8c4a1a3c3364c7980fe10e405d4c638cde0272319c633013918fe345863e8cdf18fc34586308c6718cc61e811c8c2f185c337416380f2058c631463b8d1a18ea63bc059006e0314632c067013a319430c46498d0e192232ec65d013931ce0be811c8caf1a3432b462f8d1e18ba340c6490d0e1a0232ecc730c69193604e8c650c99051e03d81468c831904343865c98eb0474033863b0d1a186231bc68f0c6d31ae03e8c6a98e707c4638c6170cbd31be292858298db197c04e86170c6931ae137822c829301ec0a44c69837607c20a4c0ed0291319e13f866b813a19ac632c68d0c59318e024809298c301ec0a44c5f8b42181a0e3c5e1075212820e2c1c5038e176a62ecb4b166e15745a442b7839e0ada62dc5e50aee17ba62cc12d02a917e62f18c5885e3177417885f88bd317a41e584b098b30a8c1654c578bba17e262ac1bf0061314e0cd83508bef17742fb429b861e0c44158822a85130a6c14480ba98a300ac0168534989f072c138822a989b09bc114447584da08aa236c46d014e11d2625c5df0941312623c8490988f005c01683ba988b0cd41874c4386360c4a620c447032a142261fc3210c010f5603283d4987b1a1c3204c3b86320a9416441c1815a02cc01841bf837e07042ed444180ca11041ea4c39858a044261bc44b017530d60758488986710f4618c18b0a1130be0728112836b028405781b0835f06d405181ae8bf717742fd4c2d8a3610f42394c2b86c2036414e4c298bc6079c2ab4c2580fe0de46124c2780be035c1fe806c984b106c21c840a98470ca43004c218806138260fc271045930760e182289837100c2c344678806139a229c45308ce02ea60cc0f50289305e2408483006130562f98c138b8e0ae2608c2790b6d303e27b8c0d88fa1382605c2790475) (ReplayFast.packedGroup 6 0x284a61ec4ad0d65001633c8677187a321c00280589b9b142c6e64da1864604422adc59900ca018c2ad85690d852a3e55283e1151d35561948d5498b71b4462d85f50d8615f46d04de98a5615426f3c05f0421379600f8013022e044c6cfc5e31b3d197612d80550cb9378e03b86889b9b0f746ef8dcc9bc30f746efc0b3014236942394dcd9b9a36a436885770d8537366d48dcd1b521b0c6cb86d09bbb36b43004c658b7a2c44300825b18ca36b45804c6580aa05dc6324ddb815e02840d949d98046004c2f085df077e27626eccb151baf0fa458c4dd580ca374e6e983f107ce2f726e9cbd907d22f8a6e8cdd107de0f8c5ee4dd197a60fa45ea4dcf82d2024a5a9ccd104290466057801f0026057c4ca831902312ae60198cd7010d18e60a9863884c7098c5a981511581098e0a9814d1571048613181209b9b131c25d87809b970f746e34dc988fe14226e3cda909b137160db86689b870f746d484d09b83008c009858d0b160ef26dec0b3004636f26dfc0af003e05143158c608c73021c31c81009b7b16342064dbb8b16153a2f4c4790bd136e6190829306d936de2c986009b6b019402f8aa10ac22a4a6d9c6bb0d4e12ec3594db1803e004c0898327022d36be6d586009b5b02bc05081b3064606b26d5c0b3014211cc2c6846e9b530bcc62b4d33865234ca6d3c2770421369603280630b4215a26d1c6c31b4326b435f4d9f864e18026b2c335062e0da2694c59303d634a416449ad80ca018c4d4c52b0acd19ce12d80068cd3096c346464b8baa17640e64629845e08ac155859f86360c3a274c18d024d07ce0db826503e508860708151026902162748c6080070be411a800302660004005859e8007192c32486690c52088400180848cc3024c315c31d0c01167e12c862a84f70e1c2ed406780ee16040dd868d03e6019c330827b0ce6167a4cac15f023525be194816f02e6039c63048ed888a0e1c206477f8bce1dfc4ca84ff0c12181419683410b3223b44d685c70b860bfc2c18129080213c23bfc5e50bce26a42e28da1068e0d244b784f50a021dfc3be8d9e92df1dfc3be86050b32169c05d89ad12de170c6b24da18bce17142f289a90efe1df4304860709ea140c28085a91b3f02ec4d68c2112df11844b74d35862e34d23e1c7c30f4a03f43fd4c8180c232026cec08302b1366e18b86009b3316843024d978bca17ba128c25107fd3656292853e9b2717142494d91867618226c7c5411b1b170c2f84c978bfe325a6c5c1891a7912362e4848d0a853626295854e9b0f15c46c2c5230a7d360e2cd85270b05360619485950122094a6bfc3a1076200c26bec07900fa164c0f582549af70cb43034d7980fe01ec2784d778d7213dc35e4d75873614fa6b9c58b0c0135c60e9866a9adf079c2a84d6d83c609326b5c32100f201f41498b509ad30c8c03c807b1ad12be6292854095db086c5534abf80fe01ec27f84f0954f01f45768aa7029e054457c4aa795da01e403e8aa7029a2afa6b4c1a702dd359e2618d0a9acb100c2c14d5d80fe01ec6ae4d638d361a8407e86b0970f086c2018b869ac3149410d84030b11357e03c807b02dd357623f84f29ab711f42334d59864a35625a8c58f04a52bb603c807d00f62adc5a8815315d935660ef82549a37178c68d4d5785420bfa6aac3b303dd354e23d8492958b05445624d5184360bf20e4c1c90396176a6a7cd2b065202526a6c43106ea158408f4d4b80ee10bc04e4d49818603244f94309831e0c240a14d47831202ea6a2c0d9031602ea022c04500d925762be857912b9350e2b985770ade255a3b2c47b09c51d5629285428e8f1d543a383990ec91d561cd83950ea9350613c834e8c5708d43154acb84b2096c5654d3f809e045a315c0850c56327a111c25f0b02088a66bc61d0c4d19c605f80330ce2146c237814b19ad34f603e826f017503ce0798c609a7708d40dd8c9e9a73014c0184c638a62176a090c17718c6048269bc2a3064e0b2a69ac33305560c32699c09102e534c629185409a5f077c164411b81ce050a08ac11b002e0452696c5d50a9d071e23f81c6878711fc25043b98772006c1e14d2b81a2025a694c5d70aa9349e23f84a29a4b0a941894d2388fe1292690c2970b81347e26185f29a3b0eb4253437b8baa15442a7805306f60eea68dc31f0c01346615182cc9a2f0ecc2aa4d1589ea13ba689c5790be1344625c84929a1f0a7c15d4d0d852e0db2685c4930b8a17ca684c5c30a7d341e297852d0061341623f84ec98e316942d18c709a07169405d4d018bce17ca0d0c1a5034202ea67fc4b30be533f627f86090c0a09d46774cfb875a128267cc1bd045533de03b80750cf533d61458364887b10f4638c46b017519ee292858880b711142d5400780b619ec33b8c71190e001c0f94cf380ee10c404e43f786ee0fdc1ea4ccf809a0252338c0db199d18d60c580db19650cc612e834d0c6a19c4198404180820252678c26b0b7a33be21f85aa99db01ec28084ff0176007c0a24ceb8b2a10aa60cc4e91831193e042864f033904760c0811c82b7039c0c2815b028533a60a1814701ea13b2673c5e10c013396134860499c711241c44ce18326049a1c0c3830702176a634c3270591190606f8c690c8204720b3c1670c01337e2d1860499bb0a8c1644cdb80c2064c05d4cd986ba)) (q (ReplayFast.packedGroup 6 0x1dcc2868a488c87019402f83df94f629fc1f28a82806f0f74032805f006e375453d8a7f139a0f7c53c835d8846180201bc0370009090e1218bed07e22fc2121c3ed165900de1ee8065006e2a2c4e781d513d20fb44f241d587c60fa41f38bf4806f13d41ee8601006e147c6d540378c0202cc05880a106c6334c6688595053900166e686970ed61e3400281d504860f741f183e70c2a0fa40328bf50846180432180371ba507ce00f8013064a27ca01bc0b1015e0284031806106ba08245cd8b83175a2d3401b80c502ee015c30c861f0cae194c0ce865f053a16f4604856103e5197e18d8247132a2b9c0a78b6884871a5c3b5878d000a07541f382430c860fa40318061170619365d68b4d0cbe2f32321c51b033e2f82121c3dd07c60f9c12186159516279a121c3e707d20f8c1ee860108462fd20eac76b0f1a001432683dd00ca018c030851b0c862f645a28ba716fe27a40628bff07de2fb4211860103aa197c5e441d580ca0d741048b95006e01940318ba70162028402b86190c36195c30a81d5053a16f4600855d03e507560db8231048607545dd857104be3242321c78d000a01946e9800507e20fb43b586970f1a193428d83dd00ca2e043218bf0884702cc05084231b8211c2321c06100ca2d240bb80c513d6018c5d480b30162028400f80130cbe2f2c321847108461804161835d13e9190e03280611692018c5d485bd180a0994321464d80ca2ff41f88c02833f007c00982c302ca0442002c78d00ca018402f800514f6289461e8a7e800b1dac34b878d0f1e37341ee80b301420194031805f033e11c4326800507ca0fac4e88a5d150e27fc6e089fd0e0216f42b48a990aba1b0a38ec31b02851c0602f806513a21804161851b148a007c00985c10e0228dc0af81108e03030402f806500c228a40bb806314ba053c0ce86510c7e328c3018a848dc3018c6f340058c9a02841ee80b308e2019402f80050dc2273c4ff89fd07be27ea370c0a1016611c402f8a8b13fe280a002c06300be2984326806500be1c0454b83dd1516028405984711b821804038851b00c2017c02a8a31149212b40bb80c10dc216f45528265086a158400246e180be018451884ad14ea1b8438e876394d608d437c471d8162008411546e180be146c5248061146212b4057831b0652265451e814f0dc11c06032805f001b2a5c1ef8a8c800b048c002800d023d193602f80a107ba02cc23889d313fe280454f8a570586007c00989f300c6017c52f80651526157c28d8a47018201c40308a2d02ee1d8c32685bd0ad22a8410487010e3a099421a8a5303a21a323b1c06300be297c0328a93018201c40308a2d02ee02c4010825b0ec608d41158a688ec716b402a87630501295e02f89d300ca2a4c1ee8601153e37041f08a8893ff02840098d4f1a56163c300419f8f1a019402f819f13fe29465498a4b95120f8454f4a3f8142004c6e749ff833e1a4e032805f0d262a1c1f58a968d27017c34949cf80ca017c4e989d107be273a349c3df07ca2a320cfc69707ba108c54586010586067c00f8013004237946aa8110833f373434b876b0f1a1e3c209841b084a108c1ee8a8b033e1804161845f0162028400f80130d2619344fac29d13e70ca4088464d80ca017c326469380c6017c6d3419f8a36366c349819f058a007c0098da10c011a4e032805f0c020d74326ca7514e20f94539419f869609dc0cf832104ad067e4fa805f1a9202c4032806100aa0084114869313e627fc5258a4f143a28fc5288177033e10b43264a4b807a31ec044419f82ee067a4ffc06300be096c12c8a5693e7017c6a4806500c6018402a89fd13e627fc4f78acb02ee10b463349f58162017c01082310452292c4fa823313ed292e11a823914952a2e01180130bc2177c1df478f80ca017c54e8a9507ca2a8a3c6c76b0d2e0f74032805f0046004c3c68517152a2a8c1f0878f1515276624f8de5093e27623b6c01f0026178c3b64a658162017c00f801300420b0c6d88111093e0ca418e822914c91db62f081168ec70f2437c47478e8e1d8c1cb876c8f1b1dac3c683e307de019428b8c028f1b1dac6e686970a2e1e324ecc02300260efc2c883ba8f1b0f7401180130f1a1e3c28e8b7c8f1f127c3c7478d80ca018400f8013018a27645f78bdb168e127c0bb811702260b140a5878d172d27661ee83e913b2127c5fb49d997ee008c009878f877e0eec2c88de48f1b18c463a478b95060f8453c476b8ed637343c58de10f191e2e1e587728ed737346d4878f00ca017c3c589d90ed613146e18a9317da2cb61f78bfe93b3372c3c580b3015e019450a8bfd1b9212823c5cdcd1b521e3c1ee878b0ed6131426883dd1b521e3c0328bff1bbe15dc3c6478b9b9a1a5c6d4878f13b2019424f83b30f1615f450a8bfe964b171c15d4a159b9a36a450a878e93b30f7405980a108dd1a5e34b8dcd13b12c7e0328af115f605ac6f58aaa942b12fc3b949d980be01945078b2507ba02cc0508b2707e22c8c28b8da90f1e11cc2bb8da50f191a5e6e683dd016602840318061142a0f8c1f483e713b22cac58f8b0515d62cb428b869708e611bc6d5841b084a2ca4558842d1b4a00cc05f878d0ac22cbe6328b2e9573053c55c4deb829e1a6250ac05f142a0f746f58da91b6613645094deb80be01845028c3d0a2e) (q (ReplayFast.packedGroup 6 0x18561ee8746879f017c00f80130bc6178408b89c88017000401c805f151a03040388005006e000401c819f02f60cc4257843300be0f3c1048a7504b6002c32e43cf807e03040b4843302f60f7405980b10142018c02f8055004227541088a5519a2180423884130b2a08ac535825f046e1a3a198c06100be289c160c3e1146105a6219817b00c2017c0b482c1146105a602f855f07c22834161865514ca05a403a825f13f603040fa42c1895e02c402f802106620b041e78a171406195410481f3063a29d41148762879f017c1248a3f142d0cc625785ff00be285c52a8557058607cc37c871703a61dd20cfc03900020194031805f14ba296c1f08a6080730f3c01c83ef033e00dc00280af00ca0cc430a850b0a3a187c062817b0ca62c544f186010c6219541638441064a265451f84fd16c2053c56d4655803e004c0884631818a18c2329c0c50a16019400f801313d62c9c30082c3022218c60a584fc8c3f01945c0461586620f3c1f7819f000200dc00280651ba2019459384f5003e004c3b686bb1bca126c30086b3058613dc08886b702be13ba27ec63100ad0cc61e783ef033e0cc427e8065164d0cc6000833089fb0f3c01c83ef033e00dc00283dd00ca018400f80131692060c6d584a90a162e0406280570c3e194c0ce814b1971134e11c8088895314746d543cf80ca00040cf8bd300ca2fc41ae82f30da10d762bb857f0afa1b0c36586bf0b163622198c0651ba1067e002800107c60fa4091812180c22d02000c037000a0f74030802300260cc400083bb093e04841f48aeb024712bc359412180be0f7401180130776127c1de806300c228145048a17095e157c4d68778800300dc1ee89d900010466030805f02f6060c50d400188260014198843302320f74545803709ea02c405780a100c60154091835d030612bc1e783e9160a108c20d842508be14745948ab11602180403b80bf033e00040908af716222c741828cd9053a34cc67443cf895e060c285843300c6017c02a8a09142e106c2af8a110d0e19e432a84fc86bb017c030835c8247017c198800500c2048c257835d940a0fa45754123800a0cc41ee835d07d20f3a005c00b02450f3e1ae841308662a2c05980a100c601845828aeb0846106c212847303062ca45588077006602fc1e78d4d165d0f3e05f807700c62c140588055004219d433b8613190e0f3c12f823104562c2a1aec05f082610cc54580af00c6018402a801f140a2824211841b084a28441ba8a170abe1a1c33a867f080a137426f8a0707be05146ee8172866300dc00283dd06ba27640328a8b0846180428e850b015e0284030801f00262ba457d81830662353c5558b1f0d5612a434c814301060c6c34e44a980be019450780c500c62c0c058802102960c74194819d0452194432d8b0887bf02bc00f8c61063a0512198c05f00ca283c0308ae9018a060c28584f5015e104c20d842508be2c845558077085e00cc0cf8af1066233a40a58cc68663017c0328a0f018a02c4050805505ee0c5c18d8305053a2c6c1988b0e86bb00dc1ee800509ea02cc050846f13b2106c2698a8b0846126427684250c0236fc6d68b1e82330f74545838b006e12cc00280b301420194031805f0046004c21183df0776104c20d842506ba2c5456d84a908e6185408c8b528c2b01945eb84f516c213c426f84970ed112a602f806514f602fc28e8b730c02046455c8b6086bb0f74011801307be0eec20d842300be2a2c00284f500c212a45058a2514fa12bc3008119146a13c41ae44a987ba00dc4ec8dd687bf017c01b8065093e3764505435d89be1dc2162c19b0a29067e0628ab8806f0f74002803706ba0f7c16284a907c60fa41f3861509ea2fd45958423033e1802254c35d00ca01842548643968a0fc45a444ab97920fc45e544a986ba001401b83df058a13d425484ab0d6512a61ee8065164627a40cf8601013b108c1214001818e096c04e81230c32000402b42c5942a0f7405980a108de104c031806100be015400f801309520fa40ea8b2b179a2eb45a6841b084a031c12d8183180e2b9c6a580330422188c04382c515f912a650a83dd01660284237841308e616b4032806300c2015400f801316462f245a28ba70486031c0c1825b083610945fc8ae300ee10bc6a580330502188c0438239029630e45ca43df9baa0d76032805f07be00dc00283dd06ba36cc1ee80b3014211bc032806300c2017c02a8a73152628b452f843303062a7c1f0855f1512106c2128a9b14021a1c061867286bb0014032805f0c862a4c4e984f50952067c1ee8a9f07c20d745444643800a13d4254819f07ba1a4c21183dd0d262a2c30043eb87ca0fac543419f833e147a254c06500be190a01bc06500be00dc2548643941e284c1f28a16895300dc25483e907ce2caa254c06516460fc45934037800a00dc03284a91ba613d41ee80b30142019403180610412067c28f847308de16f42b4864307d20f9c5d68b4d181212bc2b087788c87019403180610486106c32f83f1172a2dfc5a28ba71802190c5fc465f80ca018c0308c0517322ea45a48b8117f6190e21b82651bc512a627a83dd01660284032806100be190c0cf851f08e616f42548a9314522914255850d0ee512a603180650ad2018402f84a9145a297c6da84af0ef112a602f84a907ca) (ReplayFast.packedGroup 6 0x272080c06501f20f74011801302be040412183bb077a128c2ea82090aa1057e1b180af014218040d5832906c602c4050829d19a2117c6d6410186c614746ed40e3884a090a049c3dd00ca2a2c4f583ef13c900fe002800100ca00fc5b9809316e204040af824700ca2784071415f80ca0284009809702c22e02080c06500c22ccc06f806316da00d41ee80550046004c5608071017e057c0b48627010e104c1048b6b18ea06dc30d860f0c6e0e340808b7b09160eea0b4c065158202fc0b4415f80ca2b0405f80611666018c5b680350296098c0af8b79030231fa0afc01f015e050c17b806506122dbc0af823704122daa0afc06300ca2db40dd825f017e31f464f409380020194030803f1666037c0318b6d000a02bc00f862504b61864331863b023a2de40af814b01262b04131830902862dbc17b8d3a81270004002803f00ca057c0a580611666037c0318b6d0c4a186431d811d0c42185c12d80c70142004c049823106a209fa0b0c3ef084a2dea0afc06500c22ccc06f806316da189430d86370c26031c01a83dd0202122c0af8b7b07de2e020afc0650046004c1dd8413084a021c560411f8bce12c2064c177018a13f204ac0af0142007c00981610e3a024a01fc3dd016602c405780a100ca018c030801f004200fc0bb817502f205ec5988b3d168e02541ef830509d6050c5a1860309fe0ca45a5847304522ce42c08da518ba1e4204ac03f02ee018403289dd000a000407c83dd012a1804064861f02e61a6204ac06100ca031401a83dd01660284237841316920fbc59f8057084a186c5598613006d00fe0028001018a00d41ee80b3014202542378dab082600fc08f815f0c0105a601a861c82bf03e41ee806500c2177c54589dd13ca275c0b980df02a618e41cc86e4823f02cc05083dd1b5611bc03284250c0217842ee89e507da13444f4406799ae00da01fc03f07ba02cc050809508de104c0028001018a00d4032806100aa015c30c861b0c76184c01b8683156500fe2fe80b301420f7404a84731b5611bc0028001018a00d403280b100c6018402a80130042109420f806700ae186430d863b0cae18dc08f82490cc208a46e88243041212cc01f8b3f17462f1c5f58bb701be199412d8d4b192217a4080403f806a0194031806100aa0fbc5d48b4917f62ef406f803e823f17f406280650162028402a801300421b8414785bd0cc208a408f815f02d233cc5f583ef17f505a65f983ef1809057e132825f177d047e032806300c22cdc5d28b9d170a2eac03b826108621a2204ac0050002031401a80950c3a194204ac50b000a000406280af00ca018c030801f033a052c0a98095159a098c559814301920c1c3208ace819301940008005012a054c1ee80c908462b841f78ae4819301944eb8600812b05340a5806507ba02bc050801f00260254212841f00ce03240a2811f13ca07c208fc0a10026025420f806507da038c2e889e90a2e13b2071c3dd03e1032603283dd13be07c2033c0a10296004c049814d018a00d4057806500c6018402a801f048a092418d814316ce2d645ae8b6516b62cc41b98c7501be00e430d4005800a1aca01fc373007100de0a98036807301d40dd860e806f0304043400f815e007c0ae830502850016002800f00be01942598a97006e1b44265803908be1b2c2ba857b1b4500e635783dd00ca017c01180130d560eec1ca8a86806f019402f8a9706ba0e2c1f9400f80be019454984bf001717dc36840098baa1292003c3b31a5a1292002c05f00ca0f746d98dc7152500061ee80b301620284032806300c2017c02a801f0026008400280010072002c2378dab082600dc1e78007150e28a452e8a0f0306377452286b30c020b0c0b481f3022227f40a5831d02be01c4060803f010e08a451b862314ce038c322825f026a13ec3454007879e0f746d580b3014211cc031806100be10cc0338a5b144e2a346ee8183095e290c0038a6f0b7a156c54740078abe096c0648007023e0024007866880cf0f7421983cf0166028423784131b5611cc031805f00aa007c00983e1142e37745248a6100ce16f453a825b0c020b0c0b481111406057c038803f0d1628f2033c06500c6017c2b48a8f0ac21b0a01bc0390002019402f8066801700e4000803700ca017c005819f0a3a29120cfc05f033e1474521419f80be0f8428e8a48801700e4000806500be002c033c78b14f5002e0cf803900020014032805f079e002c5438a0f00ce2a5a0f8c61f0c01019e032805f07ba019c4fe861f0c0205a60f98a3e80cf017c0328061145205ec1ee80b100aa008403880c1007e019c30082c303e619540a5831d02be08a451b8a6701c6097c0dd81f10cb2184c307838d010d019e058806500be00840b485bf0b1e16e46de8a7104562a64548825b14ce10dc2ae806682d302cc05880a100ca017c02a802108e2104c2ca841d04562a44533842f04be1a3c11a823714e20824527400b806e000401c8005033e019403181690c2a132c00583310abe12bc3bc87810ad215fc2dc877c80170f7401c83cf02d2002c30fc0b30142109c4ff8470801700e402f800b14051856000803902d2017c30f8a0d07c21854213800b13d9187e01b83dd003e004c08b82f509ad18561ee80b3014211c42c5861482d3001401b80010072067c0b483cf0c01)))) (q (q (ReplayFast.packedGroup 6 0x25ea183c0f905750c160fe856884b703f464e40b3816616220e5c38704b505ee133817a8377072c0dd42c38b3235ea160c4b9098a24e213fc4c3098a253a136c3ab1b11097e27b851084b70de42a74249866a1822123c5790be9091659285f084870eac0c1415983360562120c5230ada14fa110c31b0c0107d661a85da83e7066c28841f188f234420eac4bd1a01070e07e8d66837706f42a841b7897234020dac1cf057d067e07e82ba833b03f415f418383c6155a0c0c4c1098625620bec19b02a905ee13885c082f3070c136822e82c303f40cd8afe82bf130426184b51279057625e87f682a3173415d414d8982130c452400384ba000a099c1e51955048e0728ca8824315bc002411d872e361a08cc19119d902262eb8088807b00f4269410183aa090a071c56f12b9038607684e881bf15b469840cb81a2353a01fc191007d031e1928d7c818b064460c40c184da307205fc40f081a11fc1bc84a48167172427340b18a4e1622057c44707ed028621c840c813b04f401b409585560b82049c33b0c0d0226187831506363132043c5d70acd02165ef8be50b022ed203bc39b0ea900e601c8ac516ad019e36a86b109721ad2031c57b0aea15fc4dd4061913e249c07e884680af263c1cd897480ab15b42bd857912bd01064ac8d4312a500fe07a80848077032c020403788fe13ba01ac1910235008629980308027130c2f74011838611d2007c3251a5100162f285f08003018400280110002003c1f383e91699003e030805f145a0f9451840018002003c008800507ba004c1f180571b5d004e0088001001e0f746d5805f00c2272c300400180220014030805f00020f8c1604001801e36b4030805f0022001400083dd016602c4050806300aa00840098a1f143601dc513846f007e104c20d89ef145600ec0a9842d06ea00dc31186450cfa101426e83df143203840ba868b0266097c17b822f1441004e1f485fd00c20f740b08121166a0f74030803f01660284237841307d200d406280671569003e00880050002004c007405780c22a2c4ed401387d2145c28e80610026015c0bd8b4e80af018459a401387d214740308b3507d20f8c1ee806100262d04030803f1569004e06280350a16054c27e400f8a2e1474030805f0022001400083dd1396286c5178119010e18040098057001e27ba009c43300c2017c0508013007e353c04a8a270826107c50c8371145603840a684df080a1a0409a400f80c2017c0088005010e147428b8a2f0232286c2858001007603040a98a31001e08c4327400f80be00440308063143e00142af84331396003c05880a1011228740db8dc50d1a288c1328cd9053a16f4519408980be00440308063143e00142af8433001e0824511825b03e9021e1ee8423066101de058806100be008403a807100e628844f78a19048a0c1c114405988f61242008cda9002212cc62d405780e601c403a80b1015e017c00f802100ae27c44fb830704520ca40a1405780e601dc050805f002602546a7841f147100fe54580568073054c0a68abc80230044011cda90da10046002801107ce0fa42fa4011802230f40024011800a00441e486b28023017c0008011148e003c002869102ee017c4e980df07ba01540118633018200fc500402380c6017c52f825b04ca29cc55085bd153e1b2c179857f0da1004602f89d3001e00141ee803900220d7c6d7401180be001405780a1000200e40d883dd016611bc0448a0100e200ec0a584131b5606644e9806314be037c05880550042008c54e8c3309ba18040ae8329063a28ec114817d044229a43238649037618fc00883c700b1008e000803b01be001425780230e7e18f4309808701860d52044c05f13a60f7401fc057149500e602f851b02462a72007c05f007e00143c5800100be018401f8a2501be018c4e6800507ba02cc050805713f200ec04e8413083629f41ba809308e602fc52080390c7a04740638a7702fa28d40078b52807301c4031805f14b202c402a80210c26183c01c81b714c629341158231048202240618a6c818f00fc02f800100c228941ee89cd00ae27e404e8413000a106c05f8a410126037c08e805914ee12b42578a7f150236a461984d108fe13cc0078dae817f00ec06f8177191e00da04ec3dd01660284237809380be018401f8a25000a30f43598a7f095e145c5404057884602840098425018d00fe00283e71b52316a011c1831959001603280050046374404980050002019401189e3007e00d41ee80b3015e028400f84230a3a11bc209842515b602fc02b861b0c26021c0a58151036a2d846cd8142812700140328dd3004700fc002800100ca04040bc84ab02f20f740498a8b007e0004002802300ca028400980e3013a031e6a786008047060406f80c701f20f7405980af014201940318055033e008c0af83f117522fec12d86250c32186c31d8613023a2fa41ac8671033a300a0afc0c7016602bc050806500c601545d3815f17f2096c31283590c32186c3098671033a2ff2011c0230026106c6128d270775067e57283f115c506760c18d4a83030194030864282f30f740498a8b02c200fa049c03f000a01941ee809302c2090a0b4c27906a90586254851d1bb9057e063806500c601845a28ba717ce096c65e410182be024c080415f87ba12a404ec3dd00ca) (ReplayFast.packedGroup 6 0x28a43594a2b8b1e30fa514cda90d7607543684a27875a164c6c44a25825a3282511c5730be128862598d00943f1d8c0e78219049d28761d68d88943702446754a198b26060a309c5911a2d00f6061803c8523164c309428385220a0c05d4a1780a2311c0894a158ad21594509c53107a928460f18de8941f010c0364a0d864a34ba505c5a90c0d28262c5826918bd281e2a786191afd28161928600940701441dd4a018b46340a19fc26b1a890cf619f833d017519d618b867493ff14ac6b74671855e0ab44d6852b07a235fc338888693fb0134028816a93f72f0c5c88add18da2e7a4fcc07900fe10aa4fbc07b00fe13ca4fac10114a127ce13a85c093e3324c17149ef8b160ed425649ed83fa194a4f5c52d074e153a001c0c300051c96392866b0e7127a62c583b70959279e35e84c70d5127960fb82ad0399278e2eb82e293c307dc0e649df8646069c0b949dd88fe120c6304185830a318233fc051022d04e601881390cfd2756193817302de040c4ea49db843608ea484c9090972131447d49d997262b7c11b8bb493af0e9c24084a493ab01ec01849d380f601f418949d18b161542187c197061d273e4e78bb115ae08dc5c649cf939e08cc11c8ad2939f2b1c11a8b8884cf099c11649cd831e31824e2c21b0605239e4e288db098a239a4e2c4c31389102e137822e870b0e1420549c985ca3384170464d9706193454f413b890e04ec4e489cb8d4e13ca4e4c4ed09de103409d81c08cfb221c2ed46658cfa19924e2c4c711a926f6172899f81e2176a154c2a7055200c2443c2ad133d130643c8887098221f24cfc2af006126662e28490837706ec1174997982e00c408284a2932b2f3c5e1834d16e9261e02883bb022e0a8c63b40e981d203ac2ed4983855e0b82045c1a10176022c4b74979890a103225bc4b7100125d626287f692bb009445a42c1858224ac25f897e921323e425f8908896f1fbc25b880e922b08642008588919b23342bd88a4808b0854022820e8ae315c44e247738ee617ba463c78d059122c61cd88b0916b005408b867891630e6448f43438686202e2d28606900b31c4302444f88c2113c05d435d897a201a184c35d06111f0607c84a28f670e2c20b40218a620082333c5330ccd1e461d184a48f1f12f43d9478d83b2079401843d183fa14c41e885668f17260c0db89988f03130c60a80590a7a17d2134c5a11b3209a42e047738b8615023b8c34118bd1db625c88048ed7165c300462187360e6448a40958556188404a4769896a0fa23b1c5250b091136225860886631134198475f8ae234c23a3cc7707790bd617a8c568e7f0e041ed471d8736365238bc443081d1c0634886f9809a05c2372cd7f0a9d1b861c085668d6f100c6c146b184f216ca355c3b10aa50a6e19a829a8c930c7432446a78886103234ec4f50a1d199e0fc8566837306e43088667193d1a662c58de88d2f162c2ab469389ea3662348c16d02e2033404b468f88f6119a346c047042102ce20180b28d17177c29585da895b07a42ab414d829a229446384c111690536256814d098e225a256c89d098a22c2239c09f015a11ca000c0010d4d057e256815f0cfa2002256c68d095a1a2a346c979130e12fc492468b92a212dc4cf4689824e0b9a343c5270b361612341c7c1097a1efa340c57f114119fe187831100fa0aca33ec4bd098e1f8a09bc31d0c8a04e409b46658fce12fc4024137863a19143328137024d0ace15882b3006119e603d807902e119de29781cc85370c4403e829a8ceb0cd41b343dd87ba10aa339c267045519c60f4855285370cd414d831104e2181a334c3890061199615583410c420ba2331c0b90a1119861868c4d0bb5197e2ef8d728cbb07f429585648cb712cc25346598806105a32bc12908cd06d607c81b48cab07fc329c5670aca194622483d484db1644136464f8252139a268c27909a1192609e864585560d04187464385560d0418646418a56154a31fc63f0af215fc4aa463f937a15f44b0463d897a202a31dc4b30be918e62f385f08c6f0ecc319c5910a9d18c62c782208c4f0de4050462589b21282311c56f0bdd1886008830c8c3b175430e461f80da085a30ec1ff0ad5186e1c58d948c3314bc0ed85508c2f2c942f946158bca33fa309c52f03ba1542307c1fd05d1182e63785990c0917a607c8d0e8bbb11fc029804f094917461558314891709dc24545b988f611e44cb455f87360e6448d455b8bca17ca27ec4c309f7074c60a44e98736125226fc1d315f10d161a2860889a712cc2fb44d186aa08fc0a982be89630a5c1b244af8a42073c2a844ad8972131449944ab83a60672254c2bf057617342e384950a7a17c2245c19906a911d614c8cb088df012c04d427b870a09ea22ec1cf1bd110e60e580a0886f0e6c20b443381061062218c317055631120bdc17b045510be041823c884715bc6cb441f81fa0fc2208c3870a691016243814109dd0fde0e7854487e70d0430443f182a212521f7c47909250fb607e8d0a87d311e41cd849087cf0aac63143e583c6093a1f1c06d0421097e0cd825e87c315e42be88a287bf15e42be884c87bb10e420843cf89b2128a1e4c5790af6258a1e3c2ef05cd0e36073811086eb056c28f437380021d7a1b8c0f919390d8e196860a86bb12e426189988663117405d4309897a)) (q (ReplayFast.packedGroup 6 0x5ac6b18a7f0d820aec15084a90e5a0afc3898626892b034c0d982b5002a009408b807900f605ac6b1858b0576173415082bf039e155c1c5849514fa1cb2274c07f00f201ec5618af28367034c53f84e903660ad400a8025022e01e403d816b1ac6185a0d9ca7f0d9a15fc2b984af0366357415a8025002a044435c86c90d521b1413683610d6a1ab46bb8cb689d329fc2f5806714fe1b342bf8579056a009400a81b302221b042598d1d0d5111761d989f8836729fc366857301a601e403d887b02d6357c07c831d05760a8415f873308ba2a92069c0d30d9a06cc53f85790afe1b04354859115110c4653f87230af215fc2b9871b0e1e09b438f41b381a613a445a819914fe01fc03c8025002a06cc18887230e321c442bc857f0ae61c6c387871f0a561c8452b84030dda144c0d381110dae0d840418d631559144e38682790e850c4606981990152027c18881ab0a2603e433c83290d9a1a7c0b486a48a27034c18888b503321a9436686b90d5a1b2420182bb06aa172c2d78582862306cc0d385130622005401284e90222034c53f8d6306c21b342bf86a886c3132468e4311802a009427481b3034e044445a807f00fa01ec1778aef160e2c5c35e835b06c20c4458982f90e5e1cac20187348d7b01e4554807f162e01f45838b0d150208d438286fd08061eba289c0d3095f1b3453f85790d810d4e1778a5e836702a404f81b303321af454e851281a702a404f80d3036606b419182ef1521034e27488b5033202a404f845f095e2a8c0d580d304ee1bbc5468353063a1d0c1aa87310e791d0e1aa870c86a713a455180d308be02a404f81ab095e1bbc5468277116a066400a807d00f61a4407c835306222ac43988ab30dd91cc603f807d06aa1d043a186f10e4e1d140e98b8686a702a404f8aa3035613a403d80d3002a12bc3778a8d08be1a4407c827713a60cb40cc835306a21c321a9c73106a61bc2546c07900fa332a377c015004e2a6a069c0a9013e2a8c0d584af09d2005401380d303de0ca454640d38152027c55181ab095e13a40cc807900fa093406980f902ca274c55986ed193a1bba559ca7f0e621c3438d83510ade0cb462f871e8e630aec15082bf03a61cc2558c711193a1caa069c0a9013e2a8c0d580d30a36085c10882d70c112a8e14b801509d212bc0138d6b03de027c232806d05de085a257c4af0a363642257c45f0152027c0d5858b0bbe1804194862b09d222d40cc86ad15461d0439387450de21c34201821b0cd612bc2c44aa380fe01e403e86a10d461ae4364869f06aa19ac201821b04722b42274c0a9013e2a8c0d583271562197c054809f154606ac19381b30cf204345588a7f0d8215f427484650e9513a645a8aa30152027c0d981ab064e19e407c8ab108be1ae4356847b09d12ac653f8ab10d8215e43664ab195461a9445a8aa30152027c0d98aab018e02ac14e8a7f15621b342bf84590d512ac603f807d0d3e1b3436486b90d5a09e410d8403175d2abe3bf85f295571e5c3514aa594fe1cc42bc873695470c7c50f82eb154602a4012835b04021a22551c33b06c922d6054809f116a01ec03f81ad0a3613c245acd790a3601ec03f84f30bb202a401281271aba027c0d98323116a0bac19d82e29543357400e80790052009400a8027153f044c4ea8116953b13d46c84a9b851e07ba54cc4f70a1d1d8e10d8762952f02b4014846507a92a5630284f518412a4e2ca8c2295230cec2584a8f8a4e166c10d8584951b01e403e8b5095170c746af44738b2211cc544c3ab13f1274e15589d2950f29f41954a858652357a389c07d00f60aac621426384c61c4a518c5d714612a0603c807d1ad9034e00a809f00da02a403c807b02d611940694a7f9b521b5253ec07d00f629ee1a085d094e701f403d8a7294f30c8467a4a7783fa159c53ac5d705c129ce18b83108f2f01f403d83191a491c1e383879704361cda004c3b30012184a51ec02d090a13cc51e84ec83bb14bc0ee8612849f0c940ef824e94e3363429f4a6f834e147a536c92501fa2112212c0d1084a333a535c0fd109d29a64108573104519863e581d310490c2e2d285c0818b0c2c062866094cf16643b14a658c8a0384174456184ee1582531c5e1184529862f089bd85c20b940c989bd024d297e190833b19e929761518a0c806b13cc01a84ec94b7074c6c74a598b3216c2017c019005d026e024809a94af078c52ac5930aa123261d984a0867f112c19f430f83220c3a447c3c109920ef2430c861111e086c464487b8bfe05ba20ac415046e21ea529c04b1a55294602884a09423164c5084a4f8b22155a526c2ed19b9260e2f185da80eb260c652407380ea01cc5af444d889a16aa525c271045d10ee21d83d8949315e46ca47138e262aaa3b7caaf15ea053c57f471395f6053c57846278e261bdc0e9876e8837106c31340c9864605ba019c0330191291e0e48c3a948b0ef4016811087eb0fd465d4a43814602dc2384a418a8e176a51fc0830f7128f60c88142947700b41de40d381a606ca51cc58f197d28de27f84ee946b014c0f74a3383ce14ac1648a318bfe15423b9c5790ee51a9e0868d36870f175427784f3070e1a9a517c4b3048d28b660b84a0943f0c7c1758cdc8ac3149450f85408abb15842ae8bdc9453035c02f819719650d5e1ab86008d67) (q (ReplayFast.packedGroup 6 0x1dbe0608c6b05c11bee25c87fe849b01e412686fa8edb15bc6ca4745866a0c5c186441597be2b7c5da8bd51726021420a4743898a130c437433f8cca1fba175cd9106760bac19f474185da34da39ec5d70ac902fe682840d046602fa39bc4ff0c111cd62c18599152919b61a38a0a8a1b23242ea8612884b10940c1449788f604b43b284930a1a316215ec4c30a4a125c6c982bd0a7a004a01ec03d0cda322a398c4f503e51cbe2618d528e5b05fc45046bd83c60a3c34b85c1084b0a4421286bc807700ec126472b90021ea407e87ca87c30f8446646e58bae0abc372472791da13b2391c1291a290f7e1ef88568813175c2b282db0c0d08de06d823681db0abc0764269881228f209dc02b027505fe1348c5e800705fc00142438b2a090a149c5950951015606e8054831b0a4c51c4149831a0522356cc47130d04e618e81388277005c09d42699b4a09a2091c017024512de35684b685370c5c14d43458a0e0d12390c04f18a91c6e088811500a20f0a38cc04f006234fc0f783a714591c4e085810500411c4625c8c488e1b15bc4ad470b8b9a0bfa383c5990cb91bf62c78a628de304dc2ca862a8ddf0bbc24646ed8b42024a374c50519bd1b9e0ff81cc8dc707ec0fe85aa8dbf04b427146dd83fa0f1a36dc3c30836341236cc5df1b6d08de21f82368513140c28082890c0628040d4836a87cb164c190828b07c91b5e0e98d308d8b020c11f46bd84ae093418d8a4a8d73135423284d68d5b1ab425f89748d5b1f8425c87e28ac70cec2b1448d867e182215ec5cf091a0af2355c17302d60c744ee436d852a0db2334c10b093e19a22ddc5bb0c011a962eb82af055a35fc6dd43ab89762a621b3c5010b4e18121b2c3ab149d0cfe1b38365067e181a2b8c38107a9006600c802b02250f5e0848103004103360668098836326642f9416f82de01240b640a9813e02a40d8406387020f5a020c04100c615c42be8577137115c603189c10a6e018c2b846a39a0e154a076c333086203b464a430b890227b2143c287061512b650386191a0e35fc25642cf8aa6155c2eb85ff059d1a8629586aa8c4f15442ff8cdc85f32f445da82f916c5077e19281df1499158e18f82a3143e0bac64c836489d3179c40144b58a060d2430444af8bb60ba40788126846700b400d811081c7038c56c8ac904662b52140c5ff06c909660ae881f100212d440740f3855603ca0aec15d0eda1fe20aec4c302b908d62ec82e280e301c412c8235050112a62f18a04892b0ea4253423989720fa211bc2751a8d038e0718bb3046e2e3a071c239046a2e2a02ac26b19a9010602080e300aa2592188c0dd04d63212077c0ef133d035602f80d501750a6663b8d3884db0a6406b8216812b0d0418c8094849f163c147824e83671ec43cd80fd0f55015e02b89ba82af1bbc12a411781ae283a023c0d5008e01b2069c52b0b422a5c2b140c783fa085201cc4a90de1007653f807900f6034c0d98039095e007413680c70e321c8c3908aa10ae605ac38f86d70a562a9c52b821b0dd9031e00e84af0072034c53f8079004a005403d80c71542189c3c3857f0ae61d3c3c28de90c8221ec1d68112818f12bc063826d05ee007401c80d314fe045c2b9815703ce27fc2ff82cf0bb227dc35c426d955606cc350401d8366034c012801509ba0074136870b06222a2c088426d803a12bc01c80d314fe01e4012801500f61e5c39b87350afe15cc394873303ce09b46f486410e5621ec1d684030db2044c274401d89ba0074351831181a601e403d816b007206cc18884948d47034c00e82f7095e00e453f80c7022e15cc0ab869b93fe17fc289c1e71499055e03c807b02d61b9c3c98aed0e05007601c81b301a6007403c8029002a009c0ab85130e462754374451382ae12bc0d980d314fe007403c8029004a0054013857f0ae6144c54f462783ce12ba289c07900f6144c36b871f0e1e21ec50e4513821a1b7437381e7075a19020abc0f9095e009400a814b025a044408980c708ba055c35680830d3d11762c8845c895f00e4257411780f201ec0b586e90e0e2a9a01cc039002a034c03c8027003a00a44ea80d300f201ec01c816b154221ec0d98025002a1c645428d5f022e1bb418e870b0e42086c289871b08ba1c442018c1b0162166432e871e8a271c8453f857d1ac21c3c22d8710807306cc35080d300722a843138aab0a260bb42fc4513864a144c34f462781a600e45508aa71aba1b7c53f81b70dc512a636d87450e821cf403f8726807300e425486270f2e1a6c34f86ad0d821ae43648d610d451a6e03c807d0b1e356203fc21b00fd189e01c81b301a6009400a8626895300e40d980d3004a0054254862782221252254c039018e1ae434d869f0f2e12a4351851384361b22254c7970d5a01fe03f807900fa01ec0418ad1156e100c0968734892b1c6436b87110e42100c274403983661a8422d86a914fe117c22d89e701a617ac2bb857d0d82163422f8079004a005403d845d0226136c01c84950dcd00e601c876e892b079c34c41b383660ad40698a7f004a005424a8d5d0952052c08884e90a26163422e845b0d8215f435445138d721ab420186c889d301fc03c807b158613a45aa8153157512a6069807900f61a6c0b58d5f01f20c7464e86a2892b0ad400a8025022e1254069807900f6) (ReplayFast.packedGroup 6 0x53c2c68d9f029a25044a4889b10da13f449f414d8102053c2c68d9f0f9a016417f826f029a13046b881818302252a137c26f0b1a367c180831f914a35c443c430188460c043c086ae860316346cf889d07ae2282137c58d12b208763ac855b02fe254a02cc2ff0f9a053c0408373043a06f402c8949113624fc0e1884280b3057c02c41bd851e095c6c081bd045f08bc525826f0c0d016623d805909260e2c07c84d306020a840cf831e89a70ca40488a1b02e21004327421d86e608c415a84d3129223f449f821d098613860cd851109ea108c6cc894289a7057c1efc58d1b3e0f7c267c907109e105e162895087bf16346cf83df107604b43b283ed89ea3664211890087bf11ec2c68d9f08460f7c36f82c509ea36644a643df908a21241ebc6930a1d0dce2c6894112b2252c2618373113e070c685884701f20ca4048828f02e2094c1cec12904320c0a1b9c58d1b3e087e423812d043e1d921b1c7c710960fb44b1431f909e30542fa853d09210c0623d88a510661b7c27a84231b32228217fc08108be053a17ec58d1b3e20e40cd851109ea108c267421f89ee24d20a7cda9029e020410f801d0082000419d8d9105de29dc36e8a0b1882065422742eb80020cec377421f829e1fa4175821f114a0d4c43c84df12c5087e3b0821e85d71fa411c87ec84ff12e449d4239896e091a10ec86d1136210c2f18a92829f053c4968927125e15e42f885e71241053e040814f1282251c4a488fd0af20bac44d8293182221b20a7c1850fd208e40a787ef00020104292801d0af207f413f83e105460bb40ef82e110ee0cb410d83010b0a04b42cc821d07bd09fe23d82a10f02173c3bf894e847308e43f742558b2a024412a42398fd208e413f8904858315842d9427f9212091a11cc2390be217d43bf827e8473061404087e908f60bac11c85ff0b2a0bfc2cc86070c0a0cb427a84e1048e0b042c082fd0b8e17c217fc6b110ba21d457c82fb839e293211cc2eb14b211ec12384b904710bae5388245091e091a13ecd01126906160c288dc8473181444c84f51b3e1b7c420418591c623941b98246825f000421e40819b5202040978185121d087e18f827c830b244c23d891711a6247c0c285a11b3213d448d85250dbe20f417580010e92173c150889503fa08763a083d70ac90616311891e825f04bc4a08239124504be0978081030a0874495874b125e100c2928589043621a4090858f02fe24a210ec21d1b3213d423d839b1842258c1608058843b11ec10e821f12c6257c29284030b1231bc23382fb0ab2173a120c59918dd087e28a870c843b0e6c38e8d8512b506160978081124e256423d89550806119c61084f51b32254c2f285270c5a02c2098c00119ca181a097c8dd11ca236446a839b06e60162040c7df0fca04bc04081310da20902098c12f010224ac2af84d2825f020417f892712aa2504201847b12ae1d5c3a98467184204b4097813109ea360c423860512a616640c287430b06087c10e894b0a52105c27c84190b6a0e74061862e85ff238446e88d511b2100c21b40818102247c48e890f122e15e436182eb8bce244213ec00105d5020604089231256249c120c40318de166430284f5181a24820b5c5790806292433d8c6f07260e7c10f821d0b3216740b5824108ce13942e684f506c60bfa120c12f026218ba0b5c27d0b6d020612086f9010205ac4a3896112ca1456292840308f60e6c2488d9508ce19ec2f6862c82d7090437c8081073605ac4a48a49128905ae12086f901020e6c0b58659029d05ae1cd8d950e22258a040c95512b22504201847b08ce3084094812d09ea211c3a1894b09861cbc28a841901f20664040816a8e8700043ac860506ce18240c2827504360684521847101a225bc43846f991c2237447188e50af21c72120c7430736090437c896484830e6c120895b1492257a3a1c94112aa255c35b89528473252411c89308e2336346ba46c38d8617ba37cc71112751b461cd84d389a60162365c5210a7d1b1e1cd88e50e22235a311c9171232179431186c38972244235fc37b09d91aee49788b112b11ace3dd81d30fd11abe27d886e8c7f000427f8abf0f36185230dca6b125d185627f86048b97000446344cf9b32237a1b9c8d7097223520c2c6090c0a0cb42cc82fd0b961612032c18502e5008e077812680171634673400180ca008c005800109661aba032c0010c2a008a02fc59314c5002e00583730d66002c00084cf0da1002e00580011b4a26b43ba84b3048e1df2005ca210003002c31f86bb135a1b2c032805f00021b1c35f83ff0af2186a31fc63f0d851aee31f8da50d851abe68087788c7f18fc00543739b520dca31fc5e50c7e288c365463f82421794032805f0be600041ff863f0d7e0eb435740cb82da032c0b54257865202442ca82568953163c254463f8986119435d43c980a21be2003c591000d03d607a869082671784074849d0e41007e016801f0e8204cc52642bd81fa0af20a7c63f137e0f244e34003829e000a260c74309811ec618d830c8f5f17cc2e284e309d11eae26484a6886b305c25243cd80ba10d41e644858bb60d6e24384850061036606c835b053916d62da85990bee1814259869c8f37182411b851e8f2f163c3218341044a1e4e22686068f0f17945114785897e2032131c3cb04c5))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc2f08a4702ca2ed416d82dd01e62e8459d8c4f16c5023e2f0832914c605142ea85d9090227740b681710a32092c04781cd06c5092601786030a0613fc280801302661fa42f082d7068e0b4c2b885690082027c0b28173041b1d843878a5b0de505ce0d080bb01a21aaa0b5cd8f10f105962f084a50bb60e2c365409f865219e4045406f83a621e2017c609002600bc03781650a3e127c2ff860502d610fc04f89f908e105ae009802f00de045c08583290266181402a816b042a085c0fb81ee82d709bc017c06f065218142cc816b0c0a0d1c1a4806f065204cc009843f034202ec06b83110686034435584a5005e28d410b82d7034202ec06b83110686034435584a5005e029e51a821080df004c2f086010c0a1664124806f014e05ae00e873b0eba1ac437940a780261784300824900de05cc0828127021604cc302834709ca127c24d826f014e175c15682db066207bc0b5844519c505ae05d80d700aa0832053c2e503fa07dc2d581ef0b2e029c666861e80df004c3f485e11526112403786950e761d2439487610eba2afc3a7816b0eb511260098173020a18141a384e5093609bc27c89c90bae0ab427d84450892130227dc0bb01ae0c4410a44f9887e1b8a137c0130c0a139424d83470bc20b4c2ed84d319dd092600985e10c0205cc30283470cf210fc0d08caf017505ce0c781891486109c43d41458946129428c817302da10a40268a3b18c104ce00980ed821a1d02030c1330862364407685030289004e0098061066a29cc18b82ea837b213c123884c826713fc1244061826612cc2fb81bd11f2249c0308013125e09bc492874b024224a462f817f065a163c6298137107d09be497874b038609ba099cda90265026606780988267004c03081bd124e24bc2118771125100060008132886b000421a4485800212121adc00106b51396000879a89c7000439044e180021b92269c0010e2508de000823685130004144448d80021232267c0010e3111d600084748983000433444ad80021a8a24bc0010d490086000802088f7000463c429980020a62188c001062111e6000867c88a70004683444f8002282221ec00114590a0e0008282867b000419e43df800228021ebc001095904e6000813886c700044cb42a980020aa21a1c001089d0cc6000888681170004045431f80020cc2180c0010f190ace00082b285ff00046bf42fd8002362a15ec0011a79068600081a084b7000431a4239800230da118c001196902ee00080ba843b00042294031800200c20f8c001182d06f66d481bc838700046cc83430a0610f20dec7ef036e1f8a030c0610fc1061625b85f480c336a4030418189fe0fca030c7e900c224f411c893a80c306dc3f7405989fe28dc4bc84f0802736a40c280590026117c24b4013830a01640c0858d037a346c22f80610fd2004c427825b1149004e0af81c303e2179c260801283e3210449c889905420af20e1c933113a29b40f840138846070c009817f126d004e2f38c4908f214e400941bd830a01640c0845f00c2057c3f484cf0b1a06f421181c30462179c260821c846323ec420873107bd0876211830109ea05fc2888849033624020e1c75107ad06f62c6823105260d8c29282ff0846134c42081c3113106060308059030a16340de8d9f08be060418f815f0846087417e852508f6134e2f3847909830074009447b90d613ec44c447988f2179c2e782a10e590bf60ea8938843b3404499418192b2060410e4059830a016417e847b092f249449781d5124111ee3a584ff07d909f613e895887bf108c18042fd88f6125c0af83df092217142f982fc892f25640c0827c88f7020402c414d829a252a1f6c0010c120d2440243df8d760e6c31081d512210bfe17f8933108a03f41f741859b5206121b9cce909e106160c287ee84ff165461f4185830a09fc2f3893a84ff0614496827f1a3e253a13fc27f155d0bfe4378293113906160c2815f05fd061602c81850fd10bfe12387e885fb247c4a8876912790616517863e829f252c4ac814d83aa24d2040c4d70c7d01866d488d511ba0164472818500c2020422f88db0676317c46f856f0bca004a040c8dd11a61b1c46a406191ca2354467806111a6117c46d88e705fa222c0e18839037a13ec431406191aa0e6c374806111b602042b788df0b4207f450a408187363424009406189fe366446f876d11c101666d48081029e163417f805912462354493886908be2494030883f144a2482030cd9f1ae2225a02cc4b700b2053c03089411292108c376894280c3016417f87cd06e6158c23d8061029a20c46b8883280c301846a943738102053c02c858d05fe1f346cf8373063e25621b9c3730fd10f5e0bf894c86e7117c2118373153a143a1b9c6ed12990bfe1a98058829b2a7436f40598102053c2c6805912462354493892f029a21a46b888971b3e20fc10f826f824224a210fc12d1b32317c27a832d0e16138a0a6c081029e016446a81bd107e12dc491812d125e156c3d78693125101660a780810f9a0bfc02c814d02be087c4a0894911fa24fc2708842843f11ec10f826f120e20ec1f686de84df09bc4a8884f092e186c1ef88a484df11ec211826f060213d40f9878107be20ca180cd990c0a21cc4ad85990ec509be422894d0d261b7a10fc21f1295053602c82ff0102) (ReplayFast.packedGroup 6 0x54628f85030439053e27f860906920872091c1b7100d008622081e503be0c642f182ab003a07f417281230b960084370414d902e0754403414582420f440fe806900d60cc417082e5068e336a090c3d30b4e0c1208bc1d5134103160d4836c810716346cf40139b52004a023c19b1b39004e00985e1009a011c0a2813705360cd418b8d91018a024a023c11712b2013401388e5028a21e402385ff12c6086c5338d20808f045c090884f028a21e44728959004e004c005891f029a011c4b18083043608f2090c1210099045e02680270026178408b8317066a05140868d91012610c4062c0c51a6905161a9804c822f1fa40268027022e0cec62f833f08461faa090c02701260cec00985e1064616ec64d4117809a009c0a28d91022e04820a2c14500261784013804d14561fa4090845f0de61d246b0875a829b158c02641458e52009c02681219b22024c1778288809b1fbc02687d8821b1bf409b404d809a0434090802700261f9c0a681370289053637e8145828a1e72090c14d021b1fa4013804d0fc6179c35481c319121faa026c027009a043447f8891119e0a8439d81211202317c196817f0b1e240c6a88864826711dc3e0410d809a009c00987e90f9a04343d686fd0f3a053c37e81330f3904363dd86b30cd50136026810d004e1f643f4814f8fce05166298121065a317c3f5404d821a009c009804d0f39043608680130fd2009c099c7e30bce1f342f985f1096615bc04387eb043e1f92086c01301da1e72026c5e1021a0c9c2548601026e1634026409f825e0fb2013c02705e2027a08bc4ff0e9d03661c580f90cb5009e01385f7013f1fb43f4809f0fdd035623e80d18dbe13d405ec4e50c09027e2bc808b8be2179c3f1408788fe349c51b84ff06e901be0968d5a804f021c62b84b3013e01bc01384b3029e06f420b806f029e18ec2bc808a80df12cc13e806f017a2abc4b240bd8af21fba053c02305cd021e17984b3010d027e47f8905048e241a043c06f010e1fa2039c0a504e60f8a013c027002617843788072804f009c1788027002601cc04f810501aa029c23f80d1185a3642053c0130bc2009c039809f0216043413f81bf01aa036406483231abe041405386010296136419f86250746108401881c50392033c0c88c610a0a0f5405e860706d209ac14a80ba817b0cf430180bd022e00842b541178082301c5d68c0915ce2e6c1118bc0819f033c30440d9802617840138073013e042c086827f037e056c06a8105014e0c8c300834b0296136419f8625074610842798d91186202e40e0844b038a181c1ac80d913f50356009802700e6027c08280a702160c8c2f0827f00f2058c06a848103e2045c30383690ca209ac333844c822f0cec01340d58646178430084290c49029e19185e10c02069c21380c9014e273463085030c11029e27f841d1a09027e19185e10c02027c1e783230bc2180404f847f0906019421480a680cb01940b8409f884e277a039c09f08d9013626c8d270946129c2418481077a01cc026806481a303244e6803f0c11033e68289cc815f0c8c175409f804e004c04f80ae8183318406440af864617843b5409f8026009c19185e10c0235a419d8d91192e14042818282811f22644988911127205446104027804e023c04f40a789b2129a04fc0130bc21bc400985e1063a1daa047c027063a004c2f0860105560d04322879701c2183a013cda9004d022e4a781d5127501ce1e483bc804f009c039814f010f1fbc2bc87ec80e7009c19f806f8bea1fba036cd330916095a023c06f114900ce1948254805f084c023820e804f004c2f087e9026600bc280802701f2023c019804107c2134c0fe85671a1e15c2019c013004e023c039810b0fd2181c01980a504d609cc0368211039e2be46c7896280671fa40998013005e009c047807309fe140c0828c61024e1404045808705ce2f4459d80c100660be446740878a06004c07c808f0a0202ec27f808b0216027c16a81f703e2021a04fc5030026023c28084ff01160414093810b05d20ab40f78231022e0842019c50b0296068405d8b77069a2f1406a80cf150600cc56f408f803a1d8431c874c80e700bc3018027002601cc02081fd09a61592039c7e9005e140c28084ff068e022c05d86030026009c082810b01f204cc2f080730bb212740f885710c3a0d0c0688385045a023c0e7864b05ae1052047c16b011e296c4838c1112c9023e4528121114101ce2818501068e02ec05e81a109fe022c3018c610026049c2f08a4700e6021c16d82d30e7a0cc45bb8ba116762f94661836f02ee09942ae83cd17b9021e00985e10bb61484230808709661d1c2504087810e15040e98c9d10c5021e2fa88a4804f00bc00981330fd2009c0478087003a0832043c027005e140c2808013014e010450581fd034202ec0b284a3094a02bc2b380870a620ba4070809e814f009c01781330fd2004c04780a70f2607f40a281658baa0c2a0a2c4a3094a05940578086814f181c28180130bc207ec13580a70baa176425740a7802612940b28c27055a029a04fc46113fa223a047c50309fe1404194809f0cf2181c1398271011d009e017850309fe140409987e90c06092400985e1004e01040fe8569081215c2013c013068e027c0a2802700fa005403c86f303de27620a2c347013e)) (q (ReplayFast.packedGroup 6 0x8ac0df82dd00a60cec1a083050bbe00744f586190c02056c1958cff06c50b7601080ef0456092c2ef85eb003a136413983b7074e0cc417d85470bb60b740f8834118d6278217dc02101de092c2f584d904e60e9c1db80d50cca007430c83630be6179c2f2890b10a60b144cd422b804203bc0df85eb003a162c22789e905f627ac30c803103e2136406a83630b160a6c30c822b0946039c32f8a7b06550cd6295801d13d6153c32981ff048d06c62ef854b03610c5e20d84f2861713fc30a835b00b613b2079c0e101e60ba2184c0e113e103be077830b05f60c5c18442d78baa13fc393861485070a0c16b4317822e15cc188c6fb101908c619486d880e70d1c25a801d017a28a411882d480a71824303879304d607ec039801700a63294167425584aa03a206ac01d05de0cec6c880d50f260a5c12dc25b06d5035605782ef014a02d40d680d4807700ec16a430b8bd6096407783098be6179c2f2880885bf0b7c05d43058efe179c2f2857f126d0bee25a801d05f30a6c04f42eb94320a7606e829c85b3305414a416b874a18ca077c0210a5603bc17681e70c4d03be010865d0b52007407784b5043a008407781fd0cba16a40b58599142217ac16c84b70c8208460e782e681df008432e859903fa284400e852b0bbe17ac10881cf03b60964175854d05b213841eb80ef13e20d0417342eb804214ac32e85eb0a9e17fc2d48a11042233e43218259039e008432e859914220b9a108c0210cba16a40fe89a914220074227852b0bbe17ac6f486410bfe0b641fc82eb0ce2084413b829d04b2028c01182e9065a0d04178c34f05e10bce2f2896c85e317cc68085c7121a23446a8886685cf30543e385f30b86179c2c2888d0436217a16fc50101790b763c982bb016a008a16cc52b13520ddc3294131803a04c42e042838f8e0a0c2b988ab080622fa16bc7c70b12156c43042d5842e0b5c10842cf8aa6175c15dc2e903f61e4a017c2d905be00ba14dc3471015091e1d3824685130eb42648288837f0bb40f38d1904de06fc24f850c852b0a542b98680852b228c2bb88ca84df079c1374289803a09cc2508481090609fa141c8ad0f8e100c46041bf837e17fc526427f83d2076c018427d81d619fa139c5530baa1282137c01d0aa60b3c132c52d0a5e053a12ac5d708a60394174424b8a56007432083b7074e195410642478a560edc106415b802e0edc06d89eb0bbe00742a785d502b506fe30c801d05da0a8c0f38c290aa20b34296814f140506c624c85da81b700742ab8551076e114a068c46308a202ea010c02101b61194068416598a203a2068c0130afa03442bb88208267059440341178ffa12e440440db81a2008406d8117036203b437e810d037e26d44db88c311e2149c15085e50ab6173c15d84b3026506fe2b788c5110a35c447941b1822e1e2c06881170ade26140db899a822f036c01080d1036203b408681bf022e0d742ad41bf8ade1bf43e281d511d635c444141b1837e06c412341bf836203444c481b7134106c6068856f049606fc0d889a7131a0fa44b941b181a215bc0df80db049606c4132832704a9099645588bb0ed222ca0dfc02108b606fa12ac0d10ade06c43fe87f10f8a0bec03b41b18ade30543fe853d036106fe06880130afa15dc26381be81b7036c40b80db06ba036c2ad80d1037f34044d040db8ade034440c856f01a206fc12a82c50ade036c06887da84ab0754429424b897a130c4be42478612156a0dfc4bd1011036e010801d0496036c19b833905de091c68681a9037d091e00e85ff1a4210fc0e240db8496008400e82ef052e091c1b5843f01b611940d180bb04e60112125c33b00420bbc14b84b106d60c8c06d81ad03163642124c037088608f2123c2810b8108f623f803483df07bc172422383a606ca10fc349068e0222109c5e108fe176a107c12d08cd08362f081f108f1022622a808883df0a8c16c812701ca0b2a0e4c5d50a62128c0a7c10f029d071623580ba838715a42b28447142506fe22b80ba82c72944251415b89c61292029c0530d190346068802082971ef425c87be81a307f400e85a11b32317c1a483470aca15a4298844707aa022623480ba804f03840444021804e15bc2bc8827004e15e42be87ed01a206fc0fe815b004e15e43e482a305da077c01082e105ca1edc3ea8193024e0394166882b039e086c21784590fe503460138579101a009c2be8013004e15e40ad81bf056a052c0fe81c309661bec0b1881301a207143ea40d188fa06fc0ad801d01a1070e0138579155e056a0dfc15b004e15e42be801d0386215449d81bf0af22aba0e1c0270af2070c3d341c58cda05aa0e1c15b004e15f4009801d1a0206fe25981bd86ce19b40bbc1a102a105ce6c8844b0125035619d8d9101260dac06a844b04d602ea0adc0270af2056c0b6c81d097a20320adc0270af2056c680899c82b7009c2bc81d51019009e0138822829f041c0184027804e056a091c1a901ab0bbc14a836a804f201c0a681230afe009c0a7866d03fa05ac3d2801d1a0212cc3e980d5102105ae155834107e60ba428180e1024e0c540158628829f19b400e814e82cb12e43fd41638bc213240e38d270e36039c1c380e88247048c534415b8ae62082091c8230afe053400e83670cda009c0d0812302a212cc2648d0112f5) (q (ReplayFast.packedGroup 6 0x3bc2f581330622045c2f28d1285ab12cc31f8258801b12cc102800d07fe004a160c5ff058214d401885db093a27e2138c0f7086a260c6288270859f11fc10982cb082200d2165cd5d0426348c628829885933464083810f149a1a9c15185e30582053c0fb89c8858317fc1d1827b190610aa11ec213047a27240fb8410856f0d2417142958bce17944d0428d8c8a0d041844289939207ec5f184d5157e0c2a02dc737096a13fc30a834700b60dca141c311105d09fe4178d410fb9066e0cd87a884fb079c4e885d7059909c62f18299059909be087843c83bb23d410d8888814715ec0af81dd1001025e1c081c10e7d0196032809701463182132c56d0581098613082651315047657c85450abe0472135c2610ebe1d544e14265872a0e644b84261872e0e644b542558e12086c39c419b903e066c3ee4247848e15fc2be8822849b20b440a87d7104a1fd46b087b8849716e424940b5850a02d2124c0df104904064fa810107d60032123c82f0af620920f5c1eb067d02d605a836a83d719940f5402d83520f7a00dc02d0036044a05ac0a5016a06b20f7c2a303dd0036080800c83d7207c25d880e830b0b24165804f185d003e00781eb030a0b420eec3990a7e1724248404b8d6a12fc3544009801211741d9859113ae0f74025843503ba320a115c4bf100d060625a818109fe18541b98445081a01640168142843f11fc10f837909e503c669380f11a4507ce193865e83db00241d981dd03da10d20abc58f00fa01e40ab8252837333dc637867b04c206e20bec1f30e4605f2010c0210fd1089e1d98d22843f11fc4e5803681d3179c07442118f3e12e43d0420d8f4612f43d0410582160414229411d931a25a408e892a82cb059408941f983ce0d920f1c3cb17790736309845d04ca00220e4c07d0499007e193801e837f127413e40d381a6113a09dc02d027505ae296816a836312043c840c389361302038c0c300e1045e08b8828832b00cc48a8a1a830b0144664411b847a103405b811b0491060e63b80510781056e2f58001030901ae0ef869b00d504fe25b84d717c5047e2ed8c77093a280a035c06b05460bb40fe82e105ca064c2d08d99053615a422381c308d2320207bc5d90906120418082cc81eb13645f140f187521362035c2a305da07f417082e5032601ac2f1800101e20c4409389bd01ca148468c81cf0bde179c2a089a481e30a8c17681fd05c20b940c9806b000229842998127004a005c07281c9086a3464259838b039e17bc2a285e7134901ae03582a305da07f41708341065a0b9400085eb139203940788d19039e03dc25b80f481ef128c25980010ee617bc2e385e711d222046a889a281eb17bc3b985e7100d01ae15182ed03fa0b84090834705ca064c640806b01ba031a079c4b301df00042fa40e9800217c2064c1a713be039c06440db8bb603a407a40d583f2089c0e640cf89ea32da047c807097a205a044c3af009e129a039c13f00e613c42ec830e80e704fc279405f825a1a3a029c58f0766060a022c58f0d7900ee00e81c4805f177c6604021898a1fea000c0ef004200041d68a19003a008407780010076076c0f48045075a09bc017805306820cb414480d503e2073c67d84b3094a03e430b82f105ce17cc2d785e71179014e00e802101de000401d81db03d20114144802f075a014c2eb845313e203940928d230f26198c304405380420004077801d0076076c0f481f10bbe176c67d82ab0966181c2cc802101de000401d83ad04de0842022c52b07a2083201dc02101de00041d6826f051200bc00e83650c82154c13980d50baa148425984a501f200ec1a38349068201140358069017612b419e80e70492185c141404585d60b5201dc641059e329c304402f875a007414d84970d2e087c04489f1032a1822000c0ef0042177c00e80010b2628440f18a570aae036c2ea85d70766011403984b500a60b5c02f8221028e0d1c01781bb01ee00ec24f828d05bd01ce010800103c6164c17d404583c6164c09886fd051e1092000c02101de0074115807303d2076c0f8808f008a0cec1a080cf094612841d3854b0001033e0778021037e0a540ed801d03d207c42ef811f0a9215342ed85e90869011606784b5011e03bc010807303b600740f481f1045606fc2ef86090f26181c27f80a503f609c413580f3008a1744177815b09460954267415b804203bc0df81db003a07a40f88519023e1644182809710f5047e0ed801d03d207c42ef89eb0c0209fc198832b020a06c425240cf811e03bc0108073039e08ac0df866505b1023e077802100e6076c00e81e903e206fc2ef85eb0a5607f432e89ed066a091c31b8c4b135216a42d3802d07ce10d426c837f046606840478603019e294c43d408f804214ac07785eb00e6076c00e81e903e2091c62584d903fa182427f84f5086a03e44d483c5096618dc11581bf02b6092c2bf808f023e226a125c8bd1182047e23e811e82b7007401080ef00e6076c0f481f1048e10d407c868b053e0ada039c22b004203bc12582dd00a60d04635815b00e614bc4f2407380420ce4077824b00a606fc2ef801d03e20c14039833d13ae12941988a40867b007424f810509590c16010830501de177c2f984b309461284088854701d10ce601080ef04960c141db8cff04e5056e01080ef0496) (ReplayFast.packedGroup 6 0x20bc00d8121028a142406380550c09005e005800d001e0bb42f181df054607f44e480ed146626f40158025002e041c29084351a3203dc1c581cf09b20ea42a1805e801f002c15182ed03fa0b841728193146600342f189bd03de31cc68c81cf104a17fc0fe89c9004a148417282e103260b640bf882f0a8215ec10e801280170bd404a800f0016020c00c8327001a1d042898a4d01f2073c02185e300161d0408182a302120c9c52681d90a260bb416e820505b2003c041801905aa0a2404b801d00820a6418584d507fd010e0218825105e092c06f8116803303b4005c2ed0032002c506824f054e08ba005c04705da0a8c16c800f0032178c00580570b1a059400b8051009204cc215834908c611ea02bc2ed0032011c00581e7001e163413689ef0546044c07a802501ca04c4171834907bd002e151800f0016041c16389c9039a07dc04d404785da0a8c00780190bc6346413e81d903ca011c2c68269059614d411e8484808f0bb468c81e5003209f4151800f0b1a178c08e804708b6331464183dd04f610aa023c27d0546003c00685630bc6116c0098063008e043c03c87830dd61e540548262808f117c007401983be006200dc0a3002500660068019039e079c0e0401985da0a8c16c8563001e00342f18d19149a03e42ff804700ee0064114801b05aa051c02d816508ee13540248493053a273c43e401b803603e461a85db0a4220bc02b825900fd015e41280570a7e0e2c4fc84b5068501de00682ed001e1b54164404785da346407c800f001a07e40e6807708e60404417800d008e1ee2080c4b700ff092c400407785da0a8c16c800f0f260d2407a801d0685015e412856d1051011e007826903ce073400681f9096e011c16680f910020fbc4d588ef151e26ba023c5910bae0aa41da85548087263c4c580df1325003e0078043054a0bb4193828d0881010e0ef82f5001e0c9c176800d0bc60a8c289874101da29340c181090206073c0ec8057008e0b7404b82050085011e0078327149a073c080800d01da1d0417682a30ede178c289818300fe057c26d8bb900ee011a080c00f064e0bb42f186010546144c0768a4d0b2e0b741028100801f003c04ac2a505da283404a4147806a10442ed4143875a09ca087c2a31a3207640f381e504e102ce613821680ff098435d407784d6004a02bc07f02a2015c06f89c712ee01dc4c9407f937e27044dd80470d0d017e4b889bf11ea21644d88047025a02ca023c1dd137d003e17a805f001e077c07c856303020034023405f8ac6003c0c081af05460bb400685e31a3207640f381e5059e0b741008c5705aa13543ee86d5132a12141a4838718a2050a007c2ed18ae017c07c81df05da0a8c16c800f001a178c03f810f0032006c61a85db0a6a079c28985ff028e1a5c1368a1707ae115407282b70175051e12c8191105d043e00681df00fe017c17682a30bc6041c08789c903ee025c0a781f104f631dc1c4852d049904ce1718ca50c1101fe3cc86eb0e721c243b3807f0f11017e17681df001a34640f38c570499003e1768c5700be003c17685e305460b740fb8133003607d2099c5e305460bb400782dd00be003468c81cf040a04040e0405f85da297400782ed040e0034126400f85da079c099800f00be09f434b8465142d003e192800e80bf003417a813303ce0bb412480f90a260a8c16c85ff04a230a40288c270226085c0128c2b028e06444bb88f71326271c4d9805f10b5094628985ff0bc61ab4614424983ce0b3451882d08267079c17a82ed001a144c1518d190bfe041c4e481f704921b540994249893e30a2103c4cb0bf507064178249105106461258981132225ac35b898e82a3150c3aa85231385040623286b900260ee421d8100808f1f743dc87f50f52011c40f41478966054209fcc1f18d6181a01fc9cd007e183208ec147031e0644304400d83be0032035cc8d07b90036006806b000217ac07ac2ed03ce07340fc813e80d7003428985ff18520a8c00685e318ee079c1768d1900a20b6463480010ac601ac1dd8113004a03941718349184e085c14e845508e901ae2f18051020e12741d685db08a6012c2fa400d80d60bb404a811d001a116c07a845f0cc903d608e800d08be047400682ed08b600042f580f481ef03dc251409b8bc6043c08382c0804312d41ef400d85da0a8c3b78021000204742f182dd03ee03bc04d81cf03ca09bc2ed8481090607c40e083db00960034232838b0a8a023a04dc4b303ee0bb435380010546178c68c809b026600a402585350bb61274128820701c61a7a021c6b907fd008602181cf00020b9c0108001039e0b7a173c0010086073c08e85eb08ca096416fc5ef0b86179c2f2854113410b764e48c511379010e2f182a305da34640c18c69023a17ac00c81650036005c02185350bb612240c086e909aa0f6c1ff8101002507d629a81f48393273c0e486f70dea0fa437f423d805227e422d83be823b01ac17682a3023a03bc00085e3047a07640f2826f14c2176c24181f1012e00341c583f70d8109be628853506fa0e0c00689c8847b03bc2b182ed023a1a9c15184b30002178c68c8a4d0882043c083823d139207dc160813300721b3460885b10e0a166c3814133820e043c2f1803118ee09ba08ec06b0265008608e802085b30d1c0fd82e08267)))) (q (q (ReplayFast.packedGroup 6 0x13fc30a82750c11027e07187088137045408880eb0941026606b80dd0429025e1ce8170805f0ca4017409586a20d3c0cc82771a6606d412b401b93a2148400d4093839e020e60985f080fb0d9c25a866d0175004e00081fd002616842b240138baa004c31d84a080ef365457c838b039e065203ac39b083d015e2cd826480931ee410d87d680470bbc01182ef00ae0122034c6610f7100a6056802907b6007403e87950f061d840f1806584aa1e62031c3ad00d2153a030c4b505f1017e337809908de085a00dc2a1003500c62c5861913de05ac018405785360a5c19d825b1b2101462f388b8809302bc0248082809b04a418d8644805b08cc0d8402b8966143a011c0630bfa024c19d8173096a048c01080510175005e26f868280270e2c5384011801a00440008639100d004600580110026000400b80198bea29c406c8244802f000431c88a88027002c008800114e2004c00b824501fa17c42f38966802f229c0db88a8802720d44288245091e17d2008c00b0022005c1a082ab000200ac00685eb14e20e2c1cb804d0032091407c8d230f56008c016859f025207540008a710716091407c87ab1a4617c42fa85c50026119c401402d8002296c2f5800f0be9008e0008a5b06820aac01185f10bea167c2e284e90cae004a011c63910fd00660008a7107260e7c1c58d8f0022005c17b87c70be217d42e285e709660f0c41b88b70e2a100c233843300310046016800114b6005c538801100ae008c15583410f62089453e84b50439015e0008060805b000402f401780ae00b4000802b001a17ac1228a7101f20e2c1cb8d23009a1eac2f885f50b8a179c0098017041a083c40140578002363c538839b0a7617c42fa85e712fe05742e2818109d2100c39a402d80021f1c01680011b2a17c42fa838b0b8a179c25983c3111a22dc02b8466805b00b46ca40618366091202fca71005b17c41cd85e7115d00ae015800d029a00b4024c33b00923642016c3530002017c00580930b3201842d8802c80c316c43e4405f852e00ac177833b1b220dac0c5826d035900b641386d70f6d00ae01680010126166401540518676364402482ef03f601dc053404985de07f403a86dc805b287c006802d05de0a5c19d8d91096a05cc14d836b035214642328c81046a0122016c2ef0002287c0068115005a1f0c58c402d943e01441778001005a04545c98223163100b6028829705de287c006814b06763644030809306d6146409f80cd039200b2028c2ef031a0c8453c8db9018a115c17e40498946058c52284a0802314dc008403f8a6600fa020c07b038900fe15880d4802718f440d4011872e004a006c00d0a5619040fe83f50acd003600880a9001a008e2f5825901dd00460778665001b004402880230bd60034077402b8be216c43bf402388ca004600884b502b6012467e80ef0966012c05e85010046017c0d0803e804702f42808cfd0bbe12d401183b7074e0d8c198802b0a5e047c0208c61034a032a02fc2310bbe008c09f80ab014a02e40348041081e0f642ec82ad055e019402f403f8462177c25a8023027e017c03485550bfe1e4c67e805b19861c5c301803f0bb20ab415780658186129201fc5df0bb6025c241803f02de07c202fc4a70942042c2ec809703e1016e6778604809312d414d80ef0096027a023c2ab14c9004607780110966011c00081430be2179c2f2899b098e24da008c0010bbe12d40c080110046016a008c0470022002c2c5804919cd016e02d85f10bce0bca02dc5f10b8a179c2f284e910a623ac10789a6804f179c2f2877a80470aac1a086070576009c0114049809212d414d8a7d025e0fca024c0450655011e00580010be2179c2f288bb10a6016c4be401180160124008832300be14ac32086a1075a295409b804718d6028c4ae83a10bbe0cc406d82fe808f0e841d6852b0646177c4ae8479066206fc06d870100ca0bfc02381ff05d1017e02480a900bd01a62ea81050949017e008804905de01a42c9828b14320f945408291012a017c04d406986760bbc00883230092002c2588069050a1e4a034c2ef026e0c8c10b828100d215444ae83d713c604ec07281490d2102a607784b30285004619d80ef096601240a180b50516002c05a80010132004413382ef022a276405440b580920bbc10b828107fa155a008cd350ce6004401582ef078e19d40c38688815306cc58c404981de199407780a90126166400085b1009102a625a8d910536012c097405580aa348a051c2ad0dcd026e0bc8a550522102c53a409783ee19da04ac337066606ea041c33b012602d4226407f834e0324060407785de175c19d82d90f25018e19d848c80bf0ec41d0813880b703f41224057916e04b441b402d834600b202ac233023501461d684c904e501263c287ec808f008c0708ca5016e1034278404388a61212020c02301760d1c15d400f801e1ee200fc81508061fd200dc21b1aa20b0c2c24019825606e200bc7d1097a1f3a004c2270011003e3c787b4801b0a0c3c381168017002c0068319054a0bb4007400d85ea0032007c1fd05ca17e407289c8801b0bb4151800b03fa0b94170819305b200342f18127004603840128487070e13bc301831f03850036006800f05da002c2b1801703be0a8c0fe82e5139228cc012801f024a20940c285ff02fe) (q (ReplayFast.packedGroup 6 0x4e3d4829f006d0046009801500222094013847f005a232200ac013004e002c00c40139002009c40f834b0016007c12c84d50066004c32480408027002c00f801306e20052009c00b003e004c64e4015804e00b4693401380260bdc008882509ba002c00f86cf10021cac07d80fd01fe005401787b905aa0094197882d00920c0c3358135039e07443238365101e184401c838f1891009601287b8802b004441287f5105a005411887b8802b004c005801f004e19ac40082a109ba1b3c4e28d5103a20cbc09a880f04b2191c62483910c21004600880270016007c29b80168023009c005801f0022005402182a1060e03c200ac027005a005429b81c70786003c1c58d95105900ce3d481af022a0582008c5370016007c02286490086004400681cf00d203e401940458016007c013880106961ea40cd872b09560554006804d0f7100a65088828804b002c00f82a11aa220b2010c7dd03360d4200ec0210929005e40f87f5104a007400b8800803b0ad400cc81f101e00b4014847f1a4e0f0c10f816301f2039c088813d0019005e3b4880e802700046d486d2802319ac3eb400f848e00e2006c01f193a010a000c0010bea002c007804509660004008808f001a073c04186828023002c00780450966000400880390456007c049800c8023004c22c800f0966000400b80110be2179c14a87770379005e00581cf010601442f84013808a116400584b30002003400181cf01120074118801301d2020c3e48893014a217a009c1370049003e007800b00261f1a007c04509660004007800b14920e2c25380f9048a007a009c04500020062007c045002605b402586fd002617ac000800f0016005a025c01302da00043328af9039e116c0084013808a12cc0008d950be20e2c2f385e50efe129c07c82450016004c45d4045800217ac03384b704b212cc2f885c70bce179400587f7022e052c0cf83670cda05dc10840439b5201063eb80e90f9d00b601084d8801300540168009076601aa01ccda900721fba006c50d001900fe22e81ec8077075c01f40398002022a01bc31d061900d607e819d07e2073c1c58a4e8057074c2684027804e18542d48abf096a08740158da9010100ae27f80270c2a16a425a8abf06860b5c03e860904260b4c16d8098804f185421f80a309fe1824013818f0082016a013c615087e028c27f805b08be0162010c4cd01e6132440f880f0042116c01483fb004d00a640a8005181d009e07984cd0992207c01387a90966002c16287dd004211a422a845b0bc2015405f8d9b0d0a16fc6b2402780421bf426680f30042002c36a8027003e01a4335810d0fad008601580f3099a20bc264881f004213d440784f7102a002c00f809d0fae20b46828401006e04a418180491b06355c414832d144e2094120860c804303cc2668021104a00a401584f51a0a1004305882c805703cc26684c90056207a014c0f3099a205407984cd0992207c40784f70055008607984cd0992207c40784b300422a6440a4021875a03cc26684c9103e12cc014800b0d3a0082014c3ad1a4611fc07984cd099220bc2598641105220b401480350802360a014c82d1a4603e423f87a9103e20bc15585270b36161410c817d0e8a1f72013c58b00c500960438a6f0a0634ac03f402188fe13bc69185dd0719007e04880010c721efa00ec3ad06c21324027809a8007119400e800308be162c00f84ff09d900762c581cb0039007e23f837a803b117c05040039b52000c36a8060800b007c416400388be00340e780010016000c06983f30c0a11ac002802080071194001845f0e2e145c01280450b160a1c281800b0bbe180409782ef150d000e2c5861908be1c5c28b8025008a05ec2808503050e00ec00e805f004e170423586030232000a013c45f0e2e145c01280450b161404281800b0bbe0a5c23a8a7d06561802012c5010a06162c143803b01a6330c2fb845f003a177c2d6862b046208b4097807b00f200a40068025176a2f7c5b18b7715be2f740ba805d085a1b24038808519e22f12012c025024e082c10482030096193200ec51d0a3636a402181cf0b16177c22f846508ae01cc32f86090c0a08dc13a801d004e18ac0f9832901a600e4002c0050e3e19ac399403990521e642938064804f177c2c58357065a010c6d481cf033200e4192863101a61c9400e80270be100e61a883f30071010e6d4804280e71b6c21c86be80cb16640d0879900ca1612021c0430b7a146c3024043808601cc059869680e70d7c32f40438b161704021845f0019010e2d185a50b16177c021862b02ce06841188c1f003a027a021c46b0356140c0c4860880631fd451f87a880072f445b18b77176a2f140018ade802b0fcc0188015011900c60218d79080a00c2021c58d00e6010c0ed817b03d2025c53e835a812f05ac02181e90b1a27dc1598031028213cc18a8407032e11d44f980d08087025c2ef89d10d2e27bc2ea85d70a5e27dc0218141062d00562c68014812f1634143834501a2005600a8d5d047902362c68507050e0342039c0a70b1a0c6c300865f0526055c03983f3012e0a3c2e9831b02ae163412987b1011a08e42e040a787e60c6c2c684eb080e180418d85d3061e167c18984630579025e11280d0812336a43e540338652024404b8032814b09e400085b68147) (ReplayFast.packedGroup 4 0x2c441281cf0d3220a2003c82d0f72003c417800b003e163400a88250bbe001c31580430cd6073c00d40078016007c007882f002a20942c687a9006a2004004800701f2003200ac82d0f72003c417800b003e14940e98013026e1ea425582bf0a86200407c838b08be00b425340138f72002c00f8d710085003e416800b003e004c4128015001e1ee403482790056276c3d48137008100560098825105a004440a87f5000a31bc2cc880f019e1812007c82d002616b400888150016007c00a80f90032010c33581cf00da1ea4395812d003a0c0c007880f08fa139c2c085b080330054005859506360064673872a8033004c412800b003e20b42ca831b00ae20a401d801501f214942d686d500ee0254036800f065a07841e88138802b004c412800b105a1654006831b00ae20a40fe8341008d004e0058013002a006400680130b26177c1104019805e03e401f872a802b004c4168011000a360c0144013905a00443dc82790026010c02489db0032001434385870e0e20a2009c7b904f216b4005801f069600543fa801904fe0afc11d832d043205a411f82b902a6004a00cc591105a073c6f48365105200e42cd85750d6100563dc882d002220542018d83105200540e787b30c810056005801f0b5a0d2c13f832d04f20ae460586c50432))) (q (ReplayFast.packedGroup 3 0x100c37e84371001001e4168003104a0014007882f00222054005801f0f52001c3fa807510021784318880f00de010a003c00f105e117c005801f0006004440a87a9001e0d2c40f801703360084209835504ba002400380f9003a07ac12f880e800f001c15f40098696002c00f80030f5200840cd835504ba005c209881f001e2004395819d000f00f40ac4003800a003c417800b003e0d2c001881f000e1fd401787a9035e014c40081150486136c0af8160800f004440a800f105e000c40f882d0806303c40740058022001c3fa8005001200c420c4009826e00440038005105a003c417800b003e010c02480130cd6) (q (ReplayFast.packedGroup 1 0x8a001c00b003e000c0088815000a207c00b800f105e116c01c83ab101d0016007882f000a117c3fa4005800e20b40018825001e20bc0028011102a) (ReplayFast.packedGroup 0 0x1b52000400187dd0daa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20181 : (runProg 6 (evenMask 217) (s20181,get4 s20181 0) p20181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3926 := (m.poolC true [35] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h76 h84 h91 h104 h107 h110 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s20181 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4866 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z997 84),Z6727,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1871,Z7829,Z1871,Z1871⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z247,(R Z5279 u107 107),Z247,Z247⟩,⟨(R Z1205 u20 20),(R Z6845 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 Z2117 121),Z3666⟩,⟨⟨(R Z462 u12 12),Z5593,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7080 u116 116),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u127 Z2435 127),Z4234⟩,⟨⟨(R u7 Z722 7),Z5766,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R Z7472 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2735,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4889 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,Z6752,Z1044,Z1044⟩,Z1956,Z3357⟩,⟨⟨(R u71 Z319 71),Z5358,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),Z6880,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2183 u110 110),(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5663 u107 107),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u126 Z1541 126),Z7152,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2507,(R Z4300 u117 117)⟩,⟨⟨Z788,(R Z5802 u107 107),Z788,Z788⟩,⟨Z1741,(R (R Z7595 u28 28) u116 116),Z1741,Z1741⟩,(R u127 Z2856 127),(R (R (R Z4742 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4993 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,(R Z6783 u28 28),Z1103,Z1103⟩,(R u71 Z2016 71),Z3427⟩,⟨⟨(R u7 Z336 7),Z5394,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1325,Z6939,Z1325,Z1325⟩,Z2253,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨Z644,Z5681,Z644,Z644⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z7270 u116 116),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4440⟩,⟨⟨(R u65 Z847 65),Z5860,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,(R Z7683 u116 116),Z1763,Z1763⟩,(R (R Z2926 u116 116) u128 128),(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5203,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R Z6816 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u104 Z2071 104),Z3506⟩,⟨⟨(R u1 Z392 1),(R Z5528 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u91 Z1389 91) u123 123),Z7009,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4086 u107 107)⟩,⟨⟨Z686,(R Z5702 u117 117),Z686,Z686⟩,⟨Z1646,(R Z7355 u28 28),Z1646,Z1646⟩,Z2632,Z4508⟩,⟨⟨(R u84 Z902 84),Z6322,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1821,(R Z7763 u28 28),Z1821,Z1821⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4839 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1007 84),Z6735,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1902,(R Z7851 u116 116),Z1902,Z1902⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z270,Z5301,Z270,Z270⟩,⟨Z1217,Z6859,Z1217,Z1217⟩,(R Z2131 u107 107),Z3825⟩,⟨⟨Z483,(R Z5608 u107 107),Z483,Z483⟩,⟨Z1487,Z7111,Z1487,Z1487⟩,(R Z2449 u107 107),Z4248⟩,⟨⟨(R u71 Z739 71),Z5774,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,Z7508,Z1706,Z1706⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4644⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4896 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,Z6757,Z1070,Z1070⟩,Z1969,Z3376⟩,⟨⟨(R u71 Z324 71),(R Z5364 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1271 121),(R Z6891 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2194,(R (R Z4004 u12 12) u76 76)⟩,⟨⟨Z599,Z5667,Z599,Z599⟩,⟨(R u126 Z1546 126),(R Z7161 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2524 57),Z4376⟩,⟨⟨Z804,(R Z5808 u107 107),Z804,Z804⟩,⟨Z1749,(R Z7616 u116 116),Z1749,Z1749⟩,(R u127 Z2869 127),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4997,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,(R Z6791 u116 116),Z1119,Z1119⟩,(R u71 Z2022 71),Z3446⟩,⟨⟨(R u7 Z342 7),(R Z5408 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1336,(R Z6957 u116 116),Z1336,Z1336⟩,Z2279,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩,⟨⟨Z651,Z5685,Z651,Z651⟩,⟨(R u127 (R u91 Z1598 91) 127),(R Z7276 u116 116),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,Z2593,Z4472⟩,⟨⟨(R u65 Z854 65),Z5958,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,Z7714,Z1770,Z1770⟩,(R u57 Z2945 57),(R (R Z4796 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5248,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1163 71),Z6825,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u104 Z2075 104),Z3524⟩,⟨⟨(R u65 Z421 65),(R Z5553 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1393 91) u123 123),Z7046,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,Z2334,Z4112⟩,⟨⟨Z695,(R Z5713 u117 117),Z695,Z695⟩,⟨(R Z1656 u128 128),(R Z7393 u116 116),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R (R Z2664 u116 116) u123 123),Z4558⟩,⟨⟨(R u84 Z906 84),Z6638,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1828,(R Z7780 u116 116),Z1828,Z1828⟩,(R u57 Z3032 57),(R (R Z4843 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4877 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6742,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R Z1923 u117 117),Z3321⟩,⟨⟨Z293,Z5340,Z293,Z293⟩,⟨Z1222,Z6863,Z1222,Z1222⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R Z487 u76 76),(R Z5654 u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1497 u125 125),(R Z7126 u116 116),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4272⟩,⟨⟨(R u71 Z746 71),(R Z5784 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1717,(R Z7527 u28 28),Z1717,Z1717⟩,(R u126 Z2815 126),(R Z4694 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4925,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z6762 u116 116),Z1076,Z1076⟩,(R u7 Z1993 7),Z3385⟩,⟨⟨(R u71 Z328 71),Z5375,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),(R Z6899 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2210 u171 171),(R (R Z4012 u12 12) u76 76)⟩,⟨⟨Z618,(R Z5672 u107 107),Z618,Z618⟩,⟨(R Z1574 u27 27),Z7181,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R u121 Z2547 121),Z4400⟩,⟨⟨Z808,Z5826,Z808,Z808⟩,⟨Z1754,Z7639,Z1754,Z1754⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5002,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,Z6800,Z1125,Z1125⟩,(R u104 Z2059 104),Z3471⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5512 u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1340,Z6976,Z1340,Z1340⟩,(R Z2289 u107 107),(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z657,Z5691,Z657,Z657⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7295,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2608 u116 116),Z4488⟩,⟨⟨Z869,Z6002,Z869,Z869⟩,⟨Z1794,(R (R Z7739 u28 28) u116 116),Z1794,Z1794⟩,(R u121 Z2952 121),(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5252,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),Z6832,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u104 Z2079 104),Z3611⟩,⟨⟨(R u65 Z428 65),Z5566,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1427 91),Z7061,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R Z2345 u110 110) u125 125),Z4204⟩,⟨⟨(R Z703 u110 110),Z5741,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1663 1),Z7437,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2669,(R Z4590 u107 107)⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z6715,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1838,(R Z7801 u116 116),Z1838,Z1838⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z4854 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4884 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z6748,Z1023,Z1023⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z3351⟩,⟨⟨Z297,(R Z5354 u107 107),Z297,Z297⟩,⟨(R u84 Z1227 84),Z6868,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2164,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z491,Z5658,Z491,Z491⟩,⟨(R u126 Z1533 126),(R (R Z7135 u28 28) u116 116),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2487,Z4284⟩,⟨⟨Z758,(R Z5796 u107 107),Z758,Z758⟩,⟨Z1726,(R Z7550 u116 116),Z1726,Z1726⟩,Z2825,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4967,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,Z6773,Z1088,Z1088⟩,(R u104 (R u71 Z2007 71) 104),Z3415⟩,⟨⟨(R u71 Z332 71),(R Z5384 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6925,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2245,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z631,(R (R Z5676 u107 107) u117 117),Z631,Z631⟩,⟨(R u91 Z1585 91),Z7231,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2563,Z4416⟩,⟨⟨(R u1 Z817 1),Z5854,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,Z7663,Z1759,Z1759⟩,(R u104 Z2907 104),(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5045,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R Z6808 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u104 Z2067 104),Z3500⟩,⟨⟨(R u71 Z368 71),Z5524,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1373 91),(R Z6990 u116 116),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R (R Z2293 u76 76) u107 107),Z4068⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5696,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1638,Z7313,Z1638,Z1638⟩,Z2618,Z4492⟩,⟨⟨(R u84 Z892 84),Z6138,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1816 u107 107),(R Z7750 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u121 Z2963 121),(R (R Z4826 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5256,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1197,(R Z6840 u28 28),Z1197,Z1197⟩,(R u57 Z2086 57),Z3647⟩,⟨⟨Z440,Z5588,Z440,Z440⟩,⟨Z1461,Z7070,Z1461,Z1461⟩,Z2403,(R Z4218 u107 107)⟩,⟨⟨(R u7 Z713 7),(R Z5754 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z7454,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2677,(R Z4602 u107 107)⟩,⟨⟨(R u84 Z947 84),(R Z6721 u28 28),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1848,Z7819,Z1848,Z1848⟩,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R Z4861 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z998 84),(R Z6729 u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1879,(R Z7830 u116 116),Z1879,Z1879⟩,(R u127 Z3257 127)⟩,⟨⟨Z267,(R Z5280 u107 107),Z267,Z267⟩,⟨Z1210,(R (R Z6846 u28 28) u116 116),Z1210,Z1210⟩,(R u121 Z2119 121),Z3754⟩,⟨⟨Z472,(R Z5594 u117 117),Z472,Z472⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7100,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u127 Z2437 127),Z4236⟩,⟨⟨(R u7 Z723 7),Z5768,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R Z7484 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4891 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,Z6753,Z1046,Z1046⟩,(R u104 Z1962 104),Z3372⟩,⟨⟨(R u71 Z320 71),Z5360,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6881 u116 116),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R Z2185 u110 110),(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R Z519 u27 27),Z5664,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u126 Z1542 126),Z7154,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2509 57),Z4304⟩,⟨⟨Z794,(R (R Z5803 u107 107) u117 117),Z794,Z794⟩,⟨Z1743,Z7605,Z1743,Z1743⟩,(R u127 Z2859 127),(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4994,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1104,Z6785,Z1104,Z1104⟩,(R u71 Z2018 71),Z3428⟩,⟨⟨(R u7 Z337 7),Z5397,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1326,Z6940,Z1326,Z1326⟩,Z2254,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨Z646,Z5682,Z646,Z646⟩,⟨(R u127 Z1594 127),Z7272,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4448⟩,⟨⟨(R u65 Z849 65),(R Z5864 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,(R Z7693 u28 28),Z1764,Z1764⟩,(R u57 Z2939 57),(R (R Z4793 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5223,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R Z6819 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u104 Z2072 104),Z3517⟩,⟨⟨(R u1 Z398 1),Z5529,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 Z1390 91) u123 123),Z7018,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4088 u107 107)⟩,⟨⟨Z689,(R Z5703 u117 117),Z689,Z689⟩,⟨Z1649,(R (R Z7360 u28 28) u116 116),Z1649,Z1649⟩,(R (R Z2660 u116 116) u123 123),Z4514⟩,⟨⟨(R u84 Z903 84),(R Z6542 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,(R (R Z7764 u28 28) u116 116),Z1822,Z1822⟩,(R u126 (R u121 Z2998 121) 126),(R (R (R Z4840 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1010 84),(R Z6738 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1919,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z287,Z5328,Z287,Z287⟩,⟨(R u84 Z1219 84),Z6860,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2136,Z3854⟩,⟨⟨Z484,(R Z5620 u107 107),Z484,Z484⟩,⟨Z1490,(R Z7116 u116 116),Z1490,Z1490⟩,Z2454,Z4260⟩,⟨⟨(R u71 Z740 71),Z5777,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,(R Z7510 u116 116),Z1712,Z1712⟩,(R u126 Z2809 126),Z4650⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u117 117),Z6758,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R Z1975 u110 110),Z3378⟩,⟨⟨(R u71 Z325 71),Z5368,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6894,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2196,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨Z606,(R Z5668 u117 117),Z606,Z606⟩,⟨Z1547,(R Z7168 u116 116),Z1547,Z1547⟩,(R u121 Z2535 121),Z4380⟩,⟨⟨(R Z805 u76 76),(R Z5809 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1750,Z7617,Z1750,Z1750⟩,(R Z2874 u117 117),(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4998 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,Z6794,Z1121,Z1121⟩,(R u71 Z2023 71),Z3447⟩,⟨⟨(R u71 Z361 71),Z5409,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1337,Z6959,Z1337,Z1337⟩,Z2280,(R (R Z4038 u12 12) u76 76)⟩,⟨⟨Z652,Z5687,Z652,Z652⟩,⟨Z1606,Z7277,Z1606,Z1606⟩,Z2596,Z4476⟩,⟨⟨(R u65 Z856 65),Z5962,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z7716 u116 116),Z1773,Z1773⟩,(R u57 Z2946 57),(R (R Z4797 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5249 u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1165 71),(R Z6827 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u104 Z2076 104),Z3545⟩,⟨⟨(R u65 Z422 65),(R Z5554 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1421 91),(R Z7051 u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2336,Z4116⟩,⟨⟨(R Z700 u110 110),Z5715,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1657 u128 128),Z7404,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R Z2665 u123 123),Z4562⟩,⟨⟨Z908,(R Z6646 u116 116),Z908,Z908⟩,⟨Z1832,Z7797,Z1832,Z1832⟩,Z3071,(R (R Z4844 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4880 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6744,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z1924,Z3322⟩,⟨⟨Z294,(R Z5343 u107 107),Z294,Z294⟩,⟨Z1223,Z6865,Z1223,Z1223⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3907⟩,⟨⟨(R Z488 u76 76),Z5655,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1498 u125 125),(R Z7128 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z4276⟩,⟨⟨(R u71 Z748 71),Z5786,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1718,(R (R Z7529 u28 28) u116 116),Z1718,Z1718⟩,(R u126 Z2816 126),(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4940,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,Z6763,Z1077,Z1077⟩,(R u7 Z1995 7),Z3386⟩,⟨⟨(R u71 Z329 71),Z5377,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),Z6910,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2242,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩,⟨⟨Z620,(R Z5673 u107 107),Z620,Z620⟩,⟨(R u91 Z1580 91),Z7195,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2548 121),Z4404⟩,⟨⟨(R Z809 u76 76),Z5835,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1755,(R Z7641 u116 116),Z1755,Z1755⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z4775 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5024 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,Z6802,Z1126,Z1126⟩,(R u104 Z2061 104),Z3472⟩,⟨⟨(R u71 Z365 71),Z5521,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1368 91),Z6978,(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R (R Z2290 u76 76) u107 107),(R (R Z4043 u12 12) u76 76)⟩,⟨⟨Z663,Z5693,Z663,Z663⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z7300,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R Z2610 u116 116),Z4489⟩,⟨⟨Z882,Z6014,Z882,Z882⟩,⟨Z1797,(R Z7741 u28 28),Z1797,Z1797⟩,(R u121 Z2953 121),(R (R Z4820 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5253,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),Z6835,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u104 Z2081 104),Z3613⟩,⟨⟨(R u65 Z430 65),Z5567,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z7062,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,(R (R Z2346 u110 110) u125 125),Z4208⟩,⟨⟨(R Z704 u110 110),(R Z5743 u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1666 1),(R Z7446 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2671,(R Z4594 u107 107)⟩,⟨⟨(R Z940 u20 20),Z6716,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1840 u40 40) u164 164),Z7802,(R (R Z1840 u40 40) u164 164),(R (R Z1840 u40 40) u164 164)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z4856 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,Z6749,Z1032,Z1032⟩,(R u104 Z1951 104),Z3352⟩,⟨⟨Z298,Z5355,Z298,Z298⟩,⟨Z1228,Z6870,Z1228,Z1228⟩,Z2166,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),(R Z5659 u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u126 Z1535 126),Z7138,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u104 Z2489 104),Z4292⟩,⟨⟨Z774,(R Z5797 u107 107),Z774,Z774⟩,⟨Z1729,(R Z7562 u116 116),Z1729,Z1729⟩,Z2826,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4979,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6775,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u104 (R u71 Z2010 71) 104),Z3422⟩,⟨⟨(R u71 Z333 71),(R Z5385 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6926,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2247,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨Z632,(R Z5677 u107 107),Z632,Z632⟩,⟨(R u127 (R u91 Z1586 91) 127),(R (R Z7255 u28 28) u116 116),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,Z2570,Z4424⟩,⟨⟨(R u1 Z823 1),Z5855,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,Z7669,Z1760,Z1760⟩,Z2908,(R (R Z4787 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5054,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z6810,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u104 Z2068 104),Z3501⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5525,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u91 Z1378 91),(R Z6994 u28 28),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2294 u76 76),Z4072⟩,⟨⟨Z679,(R Z5698 u117 117),Z679,Z679⟩,⟨Z1640,Z7325,Z1640,Z1640⟩,Z2619,(R Z4500 u117 117)⟩,⟨⟨(R u84 Z894 84),Z6202,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1817 u107 107),(R Z7751 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z4833 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5264 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1198,(R Z6841 u28 28),Z1198,Z1198⟩,(R u57 Z2089 57),Z3649⟩,⟨⟨Z450,(R Z5589 u107 107),Z450,Z450⟩,⟨Z1464,Z7075,Z1464,Z1464⟩,Z2412,(R Z4220 u107 107)⟩,⟨⟨(R u7 Z714 7),(R Z5755 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z7461,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2678,(R Z4604 u107 107)⟩,⟨⟨(R u91 (R u84 Z948 84) 91),Z6723,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u104 Z1855 104),(R Z7821 u116 116),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R (R Z3120 u123 123) u128 128),(R (R Z4862 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z999 84),Z6731,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1893,(R Z7832 u116 116),Z1893,Z1893⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z268,Z5293,Z268,Z268⟩,⟨(R u84 Z1213 84),Z6849,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u121 Z2126 121),Z3756⟩,⟨⟨Z473,Z5595,Z473,Z473⟩,⟨Z1476,(R Z7105 u116 116),Z1476,Z1476⟩,(R u127 Z2441 127),(R Z4240 u117 117)⟩,⟨⟨(R u71 Z733 71),Z5769,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),Z7494,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4632⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4892 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1051,(R Z6754 u28 28),Z1051,Z1051⟩,(R u104 Z1963 104),Z3373⟩,⟨⟨(R u71 Z321 71),Z5361,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1268 121),(R Z6883 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2187 u110 110),(R (R Z4000 u12 12) u76 76)⟩,⟨⟨(R u91 Z531 91),Z5665,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u126 Z1544 126),Z7155,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u57 Z2512 57),Z4308⟩,⟨⟨Z799,(R Z5804 u107 107),Z799,Z799⟩,⟨Z1744,Z7612,Z1744,Z1744⟩,(R u127 Z2860 127),(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4995,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,Z6786,Z1110,Z1110⟩,(R u71 Z2019 71),Z3441⟩,⟨⟨(R u7 Z339 7),Z5398,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1328,Z6942,Z1328,Z1328⟩,Z2256,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨Z647,(R Z5683 u117 117),Z647,Z647⟩,⟨(R u127 Z1595 127),Z7274,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z4456 u117 117)⟩,⟨⟨(R u65 Z851 65),Z5866,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R (R Z7695 u28 28) u116 116),Z1765,Z1765⟩,(R u57 Z2940 57),(R (R Z4794 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5235,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),Z6821,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u104 Z2073 104),Z3519⟩,⟨⟨(R u65 Z415 65),Z5530,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z7020 u116 116),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4098⟩,⟨⟨Z690,Z5705,Z690,Z690⟩,⟨(R Z1654 u128 128),Z7370,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R (R Z2661 u116 116) u123 123),Z4530⟩,⟨⟨(R u84 Z904 84),Z6602,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1826,(R (R Z7768 u28 28) u116 116),Z1826,Z1826⟩,(R u57 Z3020 57),(R (R Z4841 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4873 u12 12) u76 76) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1017 84),Z6740,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R Z1920 u117 117),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z289,(R Z5331 u107 107),Z289,Z289⟩,⟨(R u84 Z1220 84),(R Z6861 u116 116),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2145,Z3866⟩,⟨⟨Z485,(R (R Z5621 u107 107) u117 117),Z485,Z485⟩,⟨(R Z1495 u125 125),(R Z7118 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2461,Z4264⟩,⟨⟨(R u71 Z742 71),(R Z5779 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1713,Z7518,Z1713,Z1713⟩,(R u126 Z2812 126),Z4654⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1073 u117 117),Z6760,(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R u7 Z1990 7),Z3382⟩,⟨⟨(R u71 Z326 71),Z5370,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6895,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2198,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨Z609,Z5669,Z609,Z609⟩,⟨Z1553,(R Z7170 u116 116),Z1553,Z1553⟩,(R u121 Z2541 121),Z4384⟩,⟨⟨(R Z806 u76 76),(R (R Z5811 u107 107) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1752,(R Z7628 u116 116),Z1752,Z1752⟩,Z2878,(R (R Z4772 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4999,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1123,(R Z6796 u28 28),Z1123,Z1123⟩,(R u104 Z2057 104),Z3469⟩,⟨⟨(R u71 Z362 71),Z5415,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1338,Z6964,Z1338,Z1338⟩,Z2282,(R (R Z4040 u12 12) u76 76)⟩,⟨⟨Z653,Z5688,Z653,Z653⟩,⟨Z1614,(R Z7288 u116 116),Z1614,Z1614⟩,Z2605,(R Z4480 u107 107)⟩,⟨⟨Z859,(R Z5990 u28 28),Z859,Z859⟩,⟨Z1788,(R Z7728 u116 116),Z1788,Z1788⟩,(R u57 Z2947 57),(R (R Z4814 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5250,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1167 71),(R Z6829 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u104 Z2077 104),Z3546⟩,⟨⟨(R u65 Z424 65),(R Z5556 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z7056,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,(R (R Z2342 u110 110) u125 125),Z4192⟩,⟨⟨(R Z701 u110 110),(R Z5720 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1658 u128 128),Z7416,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2667,Z4566⟩,⟨⟨Z909,Z6713,Z909,Z909⟩,⟨Z1833,Z7799,Z1833,Z1833⟩,Z3079,(R (R Z4846 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4881 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6745,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z1931,Z3323⟩,⟨⟨Z295,Z5352,Z295,Z295⟩,⟨(R u84 Z1225 84),Z6866,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3926⟩,⟨⟨(R Z489 u76 76),Z5656,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1499 u125 125),(R Z7130 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z4277 u107 107)⟩,⟨⟨(R u71 Z749 71),(R Z5793 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z7548,Z1723,Z1723⟩,(R u126 Z2818 126),Z4704⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4941,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R Z6769 u28 28),Z1079,Z1079⟩,(R u7 Z1996 7),Z3388⟩,⟨⟨(R u71 Z330 71),Z5380,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1288,(R Z6915 u116 116),Z1288,Z1288⟩,Z2243,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨Z621,(R Z5674 u107 107),Z621,Z621⟩,⟨(R u127 Z1583 127),(R Z7200 u116 116),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R Z2556 u117 117),(R Z4408 u117 117)⟩,⟨⟨(R Z810 u76 76),Z5838,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1757,(R (R Z7650 u28 28) u116 116),Z1757,Z1757⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R Z5026 u107 107),Z88,Z88⟩,⟨Z1127,(R Z6804 u116 116),Z1127,Z1127⟩,(R u104 Z2062 104),Z3489⟩,⟨⟨(R u71 Z366 71),Z5522,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1369 91),(R Z6980 u116 116),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R (R Z2291 u76 76) u107 107),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5694 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7301,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2611,Z4490⟩,⟨⟨(R Z887 u20 20),(R Z6022 u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1813 u107 107),(R (R Z7746 u28 28) u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z2961 121),(R (R Z4823 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5254 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R Z6837 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u104 Z2082 104),Z3644⟩,⟨⟨(R u65 Z431 65),Z5575,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1435 84),Z7064,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2401,Z4212⟩,⟨⟨(R u7 Z707 7),Z5745,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R Z7449 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2672,(R Z4598 u107 107)⟩,⟨⟨(R (R Z942 u20 20) u27 27),Z6717,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u104 Z1845 104),(R Z7813 u116 116),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z4857 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4886 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1038,Z6750,Z1038,Z1038⟩,(R u104 Z1953 104),Z3353⟩,⟨⟨(R u7 Z317 7),Z5356,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1232,Z6878,Z1232,Z1232⟩,Z2171,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5660,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u126 Z1536 126),(R Z7143 u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u104 Z2498 104),Z4294⟩,⟨⟨(R Z780 u12 12),(R Z5799 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1730,Z7571,Z1730,Z1730⟩,Z2828,(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4991,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6777 u116 116),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u104 (R u71 Z2012 71) 104),Z3424⟩,⟨⟨Z334,(R Z5387 u107 107),Z334,Z334⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6928,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2248,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨Z635,(R Z5678 u107 107),Z635,Z635⟩,⟨(R u127 Z1588 127),Z7258,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2576,Z4428⟩,⟨⟨(R u65 Z843 65),(R Z5857 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,(R Z7671 u116 116),Z1761,Z1761⟩,(R u104 Z2914 104),(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5196,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),Z6811,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u104 Z2069 104),Z3503⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5526,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u91 Z1379 91),(R Z6997 u28 28),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2295,Z4076⟩,⟨⟨Z681,Z5699,Z681,Z681⟩,⟨Z1643,Z7336,Z1643,Z1643⟩,Z2620,Z4504⟩,⟨⟨Z897,Z6206,Z897,Z897⟩,⟨Z1818,(R (R Z7752 u28 28) u116 116),Z1818,Z1818⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5275,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1202,(R Z6842 u28 28),Z1202,Z1202⟩,(R u57 Z2095 57),Z3661⟩,⟨⟨Z459,Z5590,Z459,Z459⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7076,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R Z2426 u63 63),Z4224⟩,⟨⟨(R u7 Z716 7),(R Z5756 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z7465,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2680,(R Z4610 u107 107)⟩,⟨⟨(R u91 (R u84 Z952 84) 91),Z6724,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u104 Z1857 104),Z7827,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u126 Z3206 126),(R (R Z4863 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1002 84),Z6732,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1899,(R Z7838 u116 116),Z1899,Z1899⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z269,Z5296,Z269,Z269⟩,⟨(R u84 Z1215 84),Z6856,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u121 Z2128 121),Z3823⟩,⟨⟨Z476,Z5596,Z476,Z476⟩,⟨Z1481,(R Z7108 u28 28),Z1481,Z1481⟩,(R u127 Z2443 127),Z4244⟩,⟨⟨(R u71 Z736 71),Z5772,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),Z7506,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4640⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4895 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,Z6756,Z1054,Z1054⟩,(R u104 Z1966 104),Z3375⟩,⟨⟨(R u71 Z322 71),Z5363,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1270 121),Z6889,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2188 u110 110),(R (R Z4002 u12 12) u76 76)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5666,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1545 126),(R Z7156 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u57 Z2518 57),Z4372⟩,⟨⟨Z800,(R (R Z5807 u107 107) u117 117),Z800,Z800⟩,⟨Z1746,Z7614,Z1746,Z1746⟩,(R u127 Z2868 127),(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4996,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1116,Z6789,Z1116,Z1116⟩,(R u71 Z2021 71),Z3445⟩,⟨⟨(R u7 Z340 7),Z5401,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1331,Z6955,Z1331,Z1331⟩,Z2259,(R (R (R Z4034 u12 12) u76 76) u117 117)⟩,⟨⟨Z649,Z5684,Z649,Z649⟩,⟨(R u127 (R u91 Z1597 91) 127),Z7275,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,Z2592,Z4470⟩,⟨⟨(R u65 Z853 65),(R Z5869 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,Z7705,Z1767,Z1767⟩,(R u57 Z2941 57),(R (R (R Z4795 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5238 u107 107),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1158 71),Z6822,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u104 Z2074 104),Z3521⟩,⟨⟨(R u65 Z418 65),Z5544,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z7032 u116 116),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4104⟩,⟨⟨Z692,(R Z5708 u107 107),Z692,Z692⟩,⟨(R Z1655 u128 128),Z7377,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R (R Z2663 u116 116) u123 123),Z4548⟩,⟨⟨(R u84 Z905 84),Z6614,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1827,Z7778,Z1827,Z1827⟩,(R u57 Z3021 57),(R (R Z4842 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6741,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R Z1921 u117 117),Z3319⟩,⟨⟨Z290,Z5335,Z290,Z290⟩,⟨(R u84 Z1221 84),Z6862,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2151,Z3868⟩,⟨⟨Z486,Z5653,Z486,Z486⟩,⟨(R Z1496 u125 125),Z7121,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z4268⟩,⟨⟨(R u71 Z745 71),Z5781,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1714,(R Z7520 u116 116),Z1714,Z1714⟩,(R u126 Z2813 126),Z4666⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4901 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1075 u117 117),Z6761,(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u7 Z1992 7),Z3384⟩,⟨⟨(R u71 Z327 71),(R Z5373 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6897,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2207,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z615,Z5670,Z615,Z615⟩,⟨Z1556,(R Z7172 u116 116),Z1556,Z1556⟩,(R u121 Z2542 121),Z4392⟩,⟨⟨(R Z807 u76 76),(R (R Z5812 u107 107) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1753,Z7637,Z1753,Z1753⟩,Z2885,(R (R Z4773 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5000,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,Z6799,Z1124,Z1124⟩,(R u104 Z2058 104),Z3470⟩,⟨⟨(R u71 Z363 71),Z5509,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1339,Z6975,Z1339,Z1339⟩,Z2285,(R (R Z4041 u12 12) u76 76)⟩,⟨⟨Z654,Z5690,Z654,Z654⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7290 u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2607 u116 116),Z4484⟩,⟨⟨Z864,Z5998,Z864,Z864⟩,⟨Z1791,(R Z7737 u28 28),Z1791,Z1791⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R Z4817 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨Z194,Z5251,Z194,Z194⟩,⟨(R u71 Z1169 71),Z6831,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u104 Z2078 104),Z3550⟩,⟨⟨(R u65 Z427 65),(R Z5557 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z7058 u28 28),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,(R (R Z2344 u110 110) u125 125),Z4200⟩,⟨⟨(R Z702 u110 110),(R Z5722 u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1659,Z7427,Z1659,Z1659⟩,Z2668,Z4568⟩,⟨⟨Z915,Z6714,Z915,Z915⟩,⟨Z1834,Z7800,Z1834,Z1834⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z4847 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4883 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6746 u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z3326⟩,⟨⟨Z296,Z5353,Z296,Z296⟩,⟨(R u84 Z1226 84),(R Z6867 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3947⟩,⟨⟨(R Z490 u76 76),Z5657,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 Z1530 126),(R Z7131 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u104 Z2485 104),(R Z4278 u107 107)⟩,⟨⟨(R u71 Z751 71),(R Z5794 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,Z7549,Z1724,Z1724⟩,(R Z2821 u117 117),(R Z4712 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4943 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,Z6772,Z1082,Z1082⟩,(R u7 Z1997 7),Z3413⟩,⟨⟨(R u71 Z331 71),(R Z5382 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z6920,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,Z2244,(R (R Z4018 u12 12) u76 76)⟩,⟨⟨Z628,(R Z5675 u107 107),Z628,Z628⟩,⟨(R u91 Z1584 91),Z7220,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2560,Z4412⟩,⟨⟨(R u1 Z814 1),(R Z5839 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,Z7660,Z1758,Z1758⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R Z4781 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5044,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1128,Z6806,Z1128,Z1128⟩,(R u104 Z2064 104),Z3498⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5523 u107 107),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u91 Z1372 91),Z6988,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R (R Z2292 u76 76) u107 107),Z4060⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5695,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1635,Z7303,Z1635,Z1635⟩,(R Z2612 u116 116),Z4491⟩,⟨⟨(R u84 Z891 84),Z6074,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1815 u107 107),(R Z7748 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u121 Z2962 121),(R (R Z4824 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5255,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z6839 u28 28),Z1182,Z1182⟩,Z2083,Z3645⟩,⟨⟨Z436,Z5584,Z436,Z436⟩,⟨Z1447,(R Z7066 u116 116),Z1447,Z1447⟩,Z2402,Z4216⟩,⟨⟨(R u7 Z710 7),Z5750,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),(R (R Z7451 u28 28) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2674,(R Z4600 u107 107)⟩,⟨⟨(R u91 (R u84 Z945 84) 91),Z6719,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1846,(R Z7815 u116 116),Z1846,Z1846⟩,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z4859 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4887 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1041,Z6751,Z1041,Z1041⟩,(R u104 Z1954 104),Z3355⟩,⟨⟨(R u71 Z318 71),Z5357,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R Z6879 u116 116),Z1235,Z1235⟩,Z2177,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R Z515 u12 12),Z5661,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1539 126),(R Z7150 u116 116),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R Z2503 u110 110) u128 128),Z4296⟩,⟨⟨(R Z783 u12 12),(R Z5800 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1731,(R Z7593 u28 28),Z1731,Z1731⟩,Z2848,(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4992,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6779,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u104 (R u71 Z2013 71) 104),Z3425⟩,⟨⟨(R u7 Z335 7),Z5392,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6934,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2250,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨Z641,Z5680,Z641,Z641⟩,⟨(R u127 Z1589 127),Z7265,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4434 u107 107)⟩,⟨⟨(R u65 Z845 65),(R Z5858 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,Z7672,Z1762,Z1762⟩,(R u104 Z2920 104),(R (R (R Z4790 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5199 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),Z6814,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u104 Z2070 104),Z3505⟩,⟨⟨(R u1 Z389 1),Z5527,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1384 91),(R (R Z6999 u28 28) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2310,Z4084⟩,⟨⟨Z684,Z5700,Z684,Z684⟩,⟨Z1644,(R Z7341 u116 116),Z1644,Z1644⟩,Z2623,Z4506⟩,⟨⟨(R u84 Z901 84),Z6266,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1820,(R (R Z7757 u28 28) u116 116),Z1820,Z1820⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4838 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5278 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1203 u20 20),(R Z6844 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u121 Z2115 121),Z3663⟩,⟨⟨Z460,Z5592,Z460,Z460⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7078,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u127 Z2430 127),Z4232⟩,⟨⟨(R u7 Z719 7),(R (R Z5757 u107 107) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z7470,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2683,(R Z4612 u107 107)⟩,⟨⟨(R u91 Z958 91),Z6725,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1868 u116 116),(R Z7828 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u126 Z3208 126),(R (R Z4865 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20181 ok20181)
