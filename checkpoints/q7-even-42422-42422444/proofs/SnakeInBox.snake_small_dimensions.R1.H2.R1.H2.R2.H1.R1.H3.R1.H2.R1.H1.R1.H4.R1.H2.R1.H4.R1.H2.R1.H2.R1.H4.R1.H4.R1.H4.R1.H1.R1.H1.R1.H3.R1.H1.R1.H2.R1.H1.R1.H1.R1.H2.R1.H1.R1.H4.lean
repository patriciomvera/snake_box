import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s33266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83572212826136) (lf 57349) (lf 57349)) (node (lf 10537353356) (lf 8634031088580233429044) (lf 10537353356) (lf 10537353356)) (node (lf 4362592287) (lf 7674476113383164837896) (lf 4362592287) (lf 4362592287)) (node (lf 53332622835744) (lf 972878684648833046) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 9740205138888510980100) (lf 112159246712908) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239724199971) (lf 1053944575440011322) (lf 30239724199971) (lf 30239724199971)) (node (lf 47834058006599) (lf 7969741112153366380552) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958125) (lf 1071975465952673824) (lf 1958125) (lf 1958125))) (node (node (lf 2214731785) (lf 954846689658306584) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907596) (lf 116556286427220) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 828744804203675660) (lf 1695823) (lf 1695823)) (node (lf 3187075) (lf 972881985465417790) (lf 3187075) (lf 3187075))) (node (node (lf 47832447000599) (lf 85769960865820) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557179412) (lf 1103475377529241626) (lf 3557179412) (lf 3557179412)) (node (lf 52232641470535) (lf 882786895388737556) (lf 52232641470535) (lf 52232641470535)) (lf 3260721))) (node (node (node (lf 1204357) (lf 94567060389932) (lf 1204357) (lf 1204357)) (node (lf 14966579355) (lf 837769592960401462) (lf 14966579355) (lf 14966579355)) (node (lf 860289795624386718) (lf 8781316786604770230280) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181492323) (lf 101165404782618) (lf 7181492323) (lf 7181492323))) (node (node (lf 42334217805837) (lf 123153356161035) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515687) (lf 8634085138372831739968) (lf 1515687) (lf 1515687)) (node (lf 44535120453641) (lf 855785093397463048) (lf 44535120453641) (lf 44535120453641)) (node (lf 974931) (lf 7231916401692590342182) (lf 974931) (lf 974931))) (node (node (lf 3422724115) (lf 774704904525938716) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 8053899364) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 855760899175350284) (lf 14966972619) (lf 14966972619)) (node (lf 3244301) (lf 7969876249829001691198) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768329) (lf 94566053642284) (lf 18143619768329) (lf 18143619768329)) (node (lf 531454995955236886) (lf 1103490771497566246) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 66526426882121) (lf 7305703368091958116372) (lf 66526426882121) (lf 66526426882121)) (lf 3244363))) (node (node (node (lf 2483101701) (lf 98965107179572) (lf 2483101701) (lf 2483101701)) (node (lf 87046200935750735069642768) (lf 1008906378532274230) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 3615931174303144902723) (lf 7453178234893030866952) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 531485236082262054) (lf 855774093314916384) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 7527046280383705464964) (lf 702645111464624152) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90067113590792198824411146) (lf 6845808712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175328513094792527882) (lf 7674728314962298044424) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1108019663920054450) (lf 7453376409769309945894) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 29139004497941) (lf 837755300651417628) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783085) (lf 1103496267042521096) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206735) (lf 855785093665898508) (lf 15101206735) (lf 15101206735)) (node (lf 3211543) (lf 7969930297422576746566) (lf 3211543) (lf 3211543))) (node (node (lf 828746454143238280) (lf 94566053871660) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974297) (lf 134704671424600) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622493337) (lf 8191246162823429537812) (lf 123709622493337) (lf 123709622493337)) (lf 3244399))) (node (node (node (lf 13221666949) (lf 105561169854475) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 102261292859450) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 6493992579054663139336) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906726093) (lf 104465953177632) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695889) (lf 819738703118647320) (lf 1695889) (lf 1695889)) (node (lf 8633913991695749628042) (lf 8634085144969901506636) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 43985633099788) (lf 5682263784414951669772) (lf 43985633099788) (lf 43985633099788)) (node (lf 991350) (lf 855785096081817648) (lf 991350) (lf 991350))) (node (node (lf 99516071190661) (lf 8265096193911231774748) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959857203) (lf 1103473178103300116) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 7305586274501646270484) (lf 48933972254741) (lf 48933972254741)) (lf 3195173)) (node (node (lf 10671579283) (lf 954862082686779444) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276715) (lf 1103503967784779846) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338135) (lf 972859988789952534) (lf 6510338135) (lf 6510338135)) (lf 774702708119928856)))) (node (node (node (node (lf 548869) (lf 837755301926486044) (lf 548869) (lf 548869)) (node (lf 2214846491) (lf 98964100268084) (lf 2214846491) (lf 2214846491)) (node (lf 4228341791) (lf 5534689829625983565832) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490641) (lf 8191237156723686408214) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 684626317392527492) (lf 1053958870097805396) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10847144907794593103878) (lf 105561169920064) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98530627489893313900199942) (lf 7231889363602151653384) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958065) (lf 855785095276511268) (lf 1958065) (lf 1958065))) (node (node (lf 5436088337) (lf 1008889885857857560) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 123152013983830) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 693631310576697356) (lf 7449747535) (lf 7449747535)) (node (lf 3260675) (lf 972885284000301124) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279781031942) (lf 8264952087519248678956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973625493) (lf 134703462531104) (lf 101716973625493) (lf 101716973625493)) (node (lf 65427317907479) (lf 999880487445200916) (lf 65427317907479) (lf 65427317907479)) (lf 3178821))) (node (node (node (lf 1204359) (lf 94566053412875) (lf 1204359) (lf 1204359)) (node (lf 35736342749213) (lf 864791189785149494) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362584096) (lf 6493929528659879837704) (lf 4362584096) (lf 4362584096)) (node (lf 15772442787) (lf 7231862351899992031258) (lf 15772442787) (lf 15772442787))) (node (node (lf 81000834017453136398098442) (lf 8053882891) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1450149) (lf 105561170165824) (lf 1450149) (lf 1450149)) (node (lf 48933166948361) (lf 972878683709308936) (lf 48933166948361) (lf 48933166948361)) (node (lf 679987) (lf 891813892429758502) (lf 679987) (lf 679987))) (node (node (lf 5570224147) (lf 6862999529118679597084) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 1103463281693196296) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 936825693675978764) (lf 16040845519) (lf 16040845519)) (node (lf 3162383) (lf 7969885257028256448574) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233365) (lf 954857684774584364) (lf 48930482233365) (lf 48930482233365)) (node (lf 101717107859607) (lf 1103496269324222506) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 855785094202769428) (lf 66526963769429) (lf 66526963769429)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 100063611633671) (lf 4630618117) (lf 4630618117)) (node (lf 2617548835) (lf 8634085132875273601078) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 765686706262507528) (lf 15235326147) (lf 15235326147)) (node (lf 60480320978986) (lf 972867685371379744) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 385041) (lf 774702703623634968) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 123152148201544) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206375243971) (lf 7674737322161552801800) (lf 129206375243971) (lf 129206375243971)) (node (lf 991351) (lf 7674755353052736733222) (lf 991351) (lf 991351))) (node (node (lf 46732801187861) (lf 8633941003393546321948) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 1103463281961631756) (lf 12953460909) (lf 12953460909)) (node (lf 1008921229322190992) (lf 7305766414088694906892) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326231)) (node (node (lf 972878684850651272) (lf 8264979113515059462196) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953526453) (lf 1103490773108179006) (lf 12953526453) (lf 12953526453)) (node (lf 14564360344) (lf 8191291198819703324692) (lf 14564360344) (lf 14564360344)) (lf 3187075))) (node (node (node (lf 188423) (lf 9060401224) (lf 188423) (lf 188423)) (node (lf 55528894275589) (lf 8265096210403906191418) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681115941660810297348) (lf 7305649318299359805448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906480301) (lf 118759604551712) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302663) (lf 8264979098121896673304) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 1053954470105104460) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 6272559594774731063308) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105581) (lf 7305766433879904206896) (lf 2105581) (lf 2105581))) (node (node (lf 117108525670533) (lf 954848890963263516) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959840787) (lf 1103489670777962516) (lf 3959840787) (lf 3959840787)) (node (lf 48384216432660) (lf 6272586620770541846548) (lf 48384216432660) (lf 48384216432660)) (lf 3227943)) (node (node (lf 1286173) (lf 98962892193844) (lf 1286173) (lf 1286173)) (node (lf 104466155454634) (lf 1103503968992739416) (lf 104466155454634) (lf 104466155454634)) (node (lf 6376054815) (lf 828753600967917590) (lf 6376054815) (lf 6376054815)) (lf 83571943997464)))) (node (node (node (node (lf 286731) (lf 85771235917852) (lf 286731) (lf 286731)) (node (lf 2080595991) (lf 98962892423220) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405471) (lf 6493920521460625080328) (lf 106115691405471) (lf 106115691405471)) (node (lf 140752589668568) (lf 8191246163922941165590) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 352267) (lf 116557561659476) (lf 352267) (lf 352267)) (node (lf 12282355879) (lf 954868680830386240) (lf 12282355879) (lf 12282355879)) (node (lf 113263053914246) (lf 828759097586614280) (lf 113263053914246) (lf 113263053914246)) (node (lf 1941713) (lf 7674728330355460833316) (lf 1941713) (lf 1941713))) (node (node (lf 14026940557) (lf 8634085116382599184408) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 8053882966) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 7010456379322219577356) (lf 6375989319) (lf 6375989319)) (node (lf 3178761) (lf 972886383511928902) (lf 3178761) (lf 3178761))) (node (node (lf 711652314142883974) (lf 7084369473998944649260) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1098977826827436180) (lf 134705073340448) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 6494001592850987663380) (lf 1777753) (lf 1777753)) (lf 3162439))) (node (node (node (lf 1335435) (lf 98965106786356) (lf 1335435) (lf 1335435)) (node (lf 35736342732825) (lf 864791192066850870) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115624272048) (lf 7674521149379438624776) (lf 106115624272048) (lf 106115624272048)) (node (lf 6778798116) (lf 891813891624452122) (lf 6778798116) (lf 6778798116))) (node (node (lf 112710479126669) (lf 9329115238) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589961) (lf 116554004594760) (lf 12416589961) (lf 12416589961)) (node (lf 396360752573218824) (lf 7305766411889671651336) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 2007251) (lf 999900283486847014) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 810733701544968220) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 1103473177297993736) (lf 1450033) (lf 1450033)) (node (lf 44535388905489) (lf 7231871351402665394188) (lf 44535388905489) (lf 44535388905489)) (node (lf 3293455) (lf 8781623061066245931070) (lf 3293455) (lf 3293455))) (node (node (lf 84122774184073) (lf 954857687056285740) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322647) (lf 1103492971191943216) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865689) (lf 7674701299961603538964) (lf 66526426865689) (lf 66526426865689)) (lf 3178841))) (node (node (node (lf 9463472261) (lf 102262634921995) (lf 9463472261) (lf 9463472261)) (node (lf 6644097059) (lf 1053942376416755766) (lf 6644097059) (lf 6644097059)) (node (lf 14161633475) (lf 882780298318970888) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962059) (lf 891803990382395424) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385055) (lf 810731502655930392) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 8053882952) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772246211) (lf 8781559980984648679432) (lf 15772246211) (lf 15772246211)) (node (lf 974951) (lf 882806693443436586) (lf 974951) (lf 974951))) (node (node (lf 83418980840614172431630340) (lf 1008892084880998428) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953460909) (lf 134702523580428) (lf 12953460909) (lf 12953460909)) (node (lf 5839151123) (lf 8191246158425383026700) (lf 5839151123) (lf 5839151123)) (lf 3277083)) (node (node (lf 10404224882845128286218) (lf 864790089333997620) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 864792845495992472) (lf 1103492972534120516) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14966939803) (lf 6125012669280108625942) (lf 14966939803) (lf 14966939803)) (lf 105562176487435))) (node (node (node (lf 1237127) (lf 128651921014856) (lf 1237127) (lf 1237127)) (node (lf 12148056227) (lf 1008908577555529786) (lf 12148056227) (lf 12148056227)) (node (lf 116561924366530) (lf 6272640657369000624136) (lf 116561924366530) (lf 116561924366530)) (node (lf 7449960527) (lf 936856480001851424) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695903) (lf 864774698050256920) (lf 1695903) (lf 1695903)) (node (lf 24741830492172) (lf 116554944135252) (lf 24741830492172) (lf 24741830492172)) (node (lf 114912724033677) (lf 7231790286609372577804) (lf 114912724033677) (lf 114912724033677)) (node (lf 7919747166) (lf 8191237171017337569328) (lf 7919747166) (lf 7919747166))) (node (node (lf 7822122132367603810436) (lf 85769960734748) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 1103500665894404116) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070630109380) (lf 7305604288900155785236) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3162411)) (node (node (lf 18143888187405) (lf 8265060178308352278580) (lf 18143888187405) (lf 18143888187405)) (node (lf 855786745484361882) (lf 5682227753418909384712) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123160269275294) (lf 7231916392896497319958) (lf 123160269275294) (lf 123160269275294)) (lf 83571944112152)))) (node (node (node (node (lf 548899) (lf 85771236081692) (lf 548899) (lf 548899)) (node (lf 6375596055) (lf 1053941276905127988) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299327662) (lf 7453151213295266594824) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6913040483) (lf 738675003700281370) (lf 6913040483) (lf 6913040483))) (node (node (lf 1400971) (lf 123154362826848) (lf 1400971) (lf 1400971)) (node (lf 1368229) (lf 105559827857472) (lf 1368229) (lf 1368229)) (node (lf 44535120453701) (lf 7453277314084833198088) (lf 44535120453701) (lf 44535120453701)) (node (lf 1712305) (lf 8191246171619522560036) (lf 1712305) (lf 1712305))) (node (node (lf 936845489248239752) (lf 1053925883742339096) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7449468967) (lf 123153356193888) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 747674506507845644) (lf 14027448519) (lf 14027448519)) (node (lf 3293449) (lf 972891881070067792) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 8633941012189639344172) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 1103496268921569316) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 7674593213570546450452) (lf 48934106603545) (lf 48934106603545)) (lf 3293511))) (node (node (node (lf 1597603) (lf 98962757812235) (lf 1597603) (lf 1597603)) (node (lf 35736342700049) (lf 100063611781174) (lf 35736342700049) (lf 35736342700049)) (node (lf 1597507) (lf 6125012661583527231496) (lf 1597507) (lf 1597507)) (node (lf 65428391780423) (lf 7674737332057157451802) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112711552835717) (lf 6862891440528599253016) (lf 112711552835717) (lf 112711552835717)) (node (lf 828759099600830600) (lf 1053958868151468104) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175202411205714526218) (lf 8191210127429340741640) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023603) (lf 7305793449980110340134) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 819740902141902876) (lf 12013756563) (lf 12013756563)) (node (lf 1369121227842879504) (lf 1103486371437723656) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396576851988690042896) (lf 7305676342096147333132) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3227925) (lf 7969930296323065118788) (lf 3227925) (lf 3227925))) (node (node (lf 119309428007063) (lf 8634085127377715462188) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076626847213796245654) (lf 134702926594110) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426767385) (lf 8191237155624174780436) (lf 66526426767385) (lf 66526426767385)) (lf 3244383))) (node (node (node (lf 10000375941) (lf 105562176782400) (lf 10000375941) (lf 10000375941)) (node (lf 11476983971) (lf 864793389747929146) (lf 11476983971) (lf 11476983971)) (node (lf 46734143692867) (lf 972852292208558088) (lf 46734143692867) (lf 46734143692867)) (node (lf 1071986469458690218) (lf 882802288551657504) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187979) (lf 7084369463003828371480) (lf 1187979) (lf 1187979)) (node (lf 6862972516324592599178) (lf 954875279242330188) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 8191327221019652587528) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 8781505956480817807402) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670547) (lf 918820092736274460) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450129) (lf 1103500665357533196) (lf 1450129) (lf 1450129)) (node (lf 1728707) (lf 6124994653782087483412) (lf 1728707) (lf 1728707)) (lf 3244321)) (node (node (lf 10671595675) (lf 864790091213045812) (lf 10671595675) (lf 10671595675)) (node (lf 34088820293674) (lf 1103512763743715396) (lf 34088820293674) (lf 34088820293674)) (node (lf 14899822746) (lf 101165136347158) (lf 14899822746) (lf 14899822746)) (lf 123154362793995))) (node (node (node (lf 40133852209157) (lf 954875280248963148) (lf 40133852209157) (lf 40133852209157)) (node (lf 12148056197) (lf 8634085135074296856634) (lf 12148056197) (lf 12148056197)) (node (lf 116561924366468) (lf 7231871349203642138632) (lf 116561924366468) (lf 116561924366468)) (node (lf 13503516619794991923246) (lf 936857579513495584) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1140957193) (lf 83568655663128) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 8634085149367948017748) (lf 95119232770189) (lf 95119232770189)) (node (lf 936861435992506508) (lf 7969660049559096819724) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2105569) (lf 7674755358550294872112) (lf 2105569) (lf 2105569))) (node (node (lf 7822230220957885309060) (lf 1008892086491807772) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550824099) (lf 1103490770423824406) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070629994644) (lf 765693303332274196) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3326251)) (node (node (lf 17594132365324) (lf 954862082821095476) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362592315) (lf 828739306377019400) (lf 4362592315) (lf 4362592315)) (node (lf 53332689952801) (lf 855785094336987158) (lf 53332689952801) (lf 53332689952801)) (lf 83571944243224))))) (node (node (node (node (node (lf 90117) (lf 810733703893778460) (lf 90117) (lf 90117)) (node (lf 86321998758028) (lf 954862085102796852) (lf 86321998758028) (lf 86321998758028)) (node (lf 34638576148527) (lf 7969624018563054534664) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332220182560) (lf 7305793441184017317910) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 9740205143287027277830) (lf 116557292945492) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 56628540137507) (lf 105558888218688) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630151028807) (lf 8191102041038283653128) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040960177) (lf 828753601907441700) (lf 16040960177) (lf 16040960177))) (node (node (lf 3288473609) (lf 954846690732048408) (lf 3288473609) (lf 3288473609)) (node (lf 1062944631225090188) (lf 1053958868151615572) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465227) (lf 7305586270103599759372) (lf 5436465227) (lf 5436465227)) (node (lf 3195139) (lf 1071961177267748926) (lf 3195139) (lf 3195139))) (node (node (lf 84022336846697872777953286) (lf 1053928082765594652) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 29140413874196) (lf 1103492969715548186) (lf 29140413874196) (lf 29140413874196)) (node (lf 52232641470487) (lf 891794094777696276) (lf 52232641470487) (lf 52232641470487)) (lf 3309873))) (node (node (node (lf 1335429) (lf 1053936877918584843) (lf 1335429) (lf 1335429)) (node (lf 12819095703) (lf 837769593094619190) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 675614713043927048) (lf 1581121) (lf 1581121)) (node (lf 6913024067) (lf 855768595756744730) (lf 6913024067) (lf 6913024067))) (node (node (lf 80999653353768227677749252) (lf 128649974808587) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1368201) (lf 1008911877701107776) (lf 1368201) (lf 1368201)) (node (lf 48933166964745) (lf 882806691161735176) (lf 48933166964745) (lf 48933166964745)) (node (lf 974899) (lf 7305703377987562766374) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 774704904660156444) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 128650914381924) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 882782497342226444) (lf 16040714443) (lf 16040714443)) (node (lf 3260685) (lf 8781532989073698357310) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233367) (lf 918828888829296684) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107957911) (lf 1103500667102363686) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106505241) (lf 7453277320681902964756) (lf 48934106505241) (lf 48934106505241)) (lf 3342667))) (node (node (node (lf 4630585349) (lf 98964099989515) (lf 4630585349) (lf 4630585349)) (node (lf 87046201075363972919820304) (lf 1053942375477067830) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13356277955) (lf 7674539163777948139528) (lf 13356277955) (lf 13356277955)) (node (lf 1925227) (lf 882795691481792544) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980976582794) (lf 702645111598841880) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884478223274941366282) (lf 128649974693960) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893214411) (lf 7969876220142187741192) (lf 13893214411) (lf 13893214411)) (node (lf 2007253) (lf 7674737338654227218470) (lf 2007253) (lf 2007253))) (node (node (lf 46731190542357) (lf 864776895194464284) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 1103500665089097736) (lf 11879702701) (lf 11879702701)) (node (lf 15101206733) (lf 891813890684928012) (lf 15101206733) (lf 15101206733)) (node (lf 3227927) (lf 8191327255104513048646) (lf 3227927) (lf 3227927))) (node (node (lf 972861642219094152) (lf 94566053888044) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526455) (lf 134705074077790) (lf 12953526455) (lf 12953526455)) (node (lf 15034163412) (lf 8781541973183208931348) (lf 15034163412) (lf 15034163412)) (lf 3285391))) (node (node (node (lf 13221798021) (lf 112159246352456) (lf 13221798021) (lf 13221798021)) (node (lf 29140078338083) (lf 1053944574500208698) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042086981) (lf 828752500516749320) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726061) (lf 107764488110112) (lf 15906726061) (lf 15906726061))) (node (node (lf 1302667) (lf 7084387477402337886232) (lf 1302667) (lf 1302667)) (node (lf 1417261) (lf 1008918474770874444) (lf 1417261) (lf 1417261)) (node (lf 42336164282380) (lf 666609712812425228) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121139288) (lf 882806693846089776) (lf 8121139288) (lf 8121139288))) (node (node (lf 117108257235077) (lf 954848889621086236) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187619) (lf 1103478675661520916) (lf 3557187619) (lf 3557187619)) (node (lf 48384216547396) (lf 7674521155976508391444) (lf 48384216547396) (lf 48384216547396)) (lf 3227941)) (node (node (lf 12550660251) (lf 98961818452020) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276699) (lf 1103496271471706186) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338127) (lf 7231862349700968775702) (lf 6510338127) (lf 6510338127)) (lf 810731504870522904)))) (node (node (node (node (lf 155655) (lf 954848891969896476) (lf 155655) (lf 155655)) (node (lf 2214846487) (lf 1008905279289163828) (lf 2214846487) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 5682263782215928414216) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345441489) (lf 7453376400973216923670) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1138699) (lf 116556286296071) (lf 1138699) (lf 1138699)) (node (lf 10847144912193109417990) (lf 918839883811356736) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 7305676339897124077576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248936145) (lf 972878685588357156) (lf 17248936145) (lf 17248936145))) (node (node (lf 5436219409) (lf 83570937479192) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 1053965465221333078) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 6051225687487578062860) (lf 5302214727) (lf 5302214727)) (node (lf 3318163) (lf 1071964475802632260) (lf 3318163) (lf 3318163))) (node (node (lf 100615582834835) (lf 810742497637990444) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098979476296319140) (lf 134703730999328) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65426780905495) (lf 6125057704176870785044) (lf 65426780905495) (lf 65426780905495)) (lf 3195205))) (node (node (node (lf 1335431) (lf 819754097556504628) (lf 1335431) (lf 1335431)) (node (lf 53328528793629) (lf 8265006136212335362102) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738289045536) (lf 828744803935240200) (lf 35738289045536) (lf 35738289045536)) (node (lf 128658095751330) (lf 828753601236353050) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 95117487743109) (lf 9329115236) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416491657) (lf 1053947873974894656) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852041) (lf 999900281473581064) (lf 48933703852041) (lf 48933703852041)) (node (lf 64877763379250) (lf 909828290939273254) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10134659219) (lf 810733699665920028) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 1103464381204840456) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 972854491231813644) (lf 1712209) (lf 1712209)) (node (lf 3211535) (lf 8781541996272953114686) (lf 3211535) (lf 3211535))) (node (node (lf 48929945329673) (lf 8265096202707324796972) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669463) (lf 134702523875376) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 891813891221798932) (lf 53332287332377) (lf 53332287332377)) (lf 3260753))) (node (node (node (lf 2483200005) (lf 100064618807350) (lf 2483200005) (lf 2483200005)) (node (lf 2885984291) (lf 1008906380142968886) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 792708304429383688) (lf 13624729795) (lf 13624729795)) (node (lf 58830449360938) (lf 792724797103849504) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 647185) (lf 774702706844860440) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 1053965465221333064) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772262603) (lf 7969885227341442498568) (lf 15772262603) (lf 15772262603)) (node (lf 8121147495) (lf 7969930279830390702118) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801122309) (lf 864776898415689756) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879686289) (lf 1103464381473275916) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 7969876222341210996748) (lf 1728595) (lf 1728595)) (lf 3162395)) (node (node (lf 1269787) (lf 837768493448773684) (lf 1269787) (lf 1269787)) (node (lf 106115288703129) (lf 1103492972131467326) (lf 106115288703129) (lf 106115288703129)) (node (lf 15034163352) (lf 8781587009179482718228) (lf 15034163352) (lf 15034163352)) (lf 3219847))) (node (node (node (lf 319495) (lf 123154362794056) (lf 319495) (lf 319495)) (node (lf 10773132750418740527108) (lf 954865382295502906) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681115943860034904068) (lf 7453223270889304653832) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1957999) (lf 122058139484192) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 837753101628162072) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 112158239932492) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 6493920523659648335884) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007277) (lf 7305793455477668479024) (lf 2007277) (lf 2007277))) (node (node (lf 117110136348821) (lf 1008892084881113116) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 1103490770289606676) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530437) (lf 6493947549655459119124) (lf 119311307530437) (lf 119311307530437)) (lf 3260711)) (node (node (lf 18143888236565) (lf 1053941275965325364) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454618) (lf 1103512765488545886) (lf 104466155454618) (lf 104466155454618)) (node (lf 12913153249393488019486) (lf 7305658333195195957270) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 83567715745803)))) (node (node (node (node (lf 548875) (lf 1053928083772227612) (lf 548875) (lf 548875)) (node (lf 4228112411) (lf 1053941275965554740) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309487) (lf 828743704423596040) (lf 105015911309487) (lf 105015911309487)) (node (lf 140752589668560) (lf 7674755344256643710998) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 614411) (lf 123154362794070) (lf 614411) (lf 614411)) (node (lf 819750800901554310) (lf 8634031095177303195712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113263053914246) (lf 7010555456314998652936) (lf 113263053914246) (lf 113263053914246)) (node (lf 15906513073) (lf 7969876235535350530084) (lf 15906513073) (lf 15906513073))) (node (node (lf 11879456905) (lf 1008889887468552216) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 8053899350) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 7305604284502109274124) (lf 7449731143) (lf 7449731143)) (node (lf 3211529) (lf 999907981276201030) (lf 3211529) (lf 3211529))) (node (node (lf 819738705199775878) (lf 819749698234925100) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1098979476296204436) (lf 134702523777060) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287348821) (lf 828753600833699860) (lf 53332287348821) (lf 53332287348821)) (lf 3211591))) (node (node (node (lf 1597579) (lf 954862086109429812) (lf 1597579) (lf 1597579)) (node (lf 53328528777241) (lf 954863182198407222) (lf 53328528777241) (lf 53328528777241)) (node (lf 140750441922744) (lf 7969669054559328321544) (lf 140750441922744) (lf 140750441922744)) (node (lf 55531914428452) (lf 972878684917268506) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 112711552868493) (lf 128650914381831) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515697) (lf 1008922871206674504) (lf 1515697) (lf 1515697)) (node (lf 1663051) (lf 7453340364479616499720) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 1071957877524906022) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 810733701679185948) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622125) (lf 1103475376321282056) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395921) (lf 7305658327697637818380) (lf 53331750395921) (lf 53331750395921)) (node (lf 3326223) (lf 7674737355146901635140) (lf 3326223) (lf 3326223))) (node (node (lf 119307280507029) (lf 1053936877918928940) (lf 119307280507029) (lf 119307280507029)) (node (lf 7010591510958326464662) (lf 1103496269726875696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 7969849205141493235732) (lf 66526963769417) (lf 66526963769417)) (lf 3227993))) (node (node (node (lf 10000343173) (lf 102263910498362) (lf 10000343173) (lf 10000343173)) (node (lf 11476967587) (lf 7822284280641524072506) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 891787497707929608) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962027) (lf 936839987327189024) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647199) (lf 8633886957998994522136) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 8053899336) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634004080183119200394) (lf 7969930263337716285448) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974935) (lf 972878685991010346) (lf 974935) (lf 974935))) (node (node (lf 86321931657363) (lf 85768618442780) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686289) (lf 1103486371706159116) (lf 11879686289) (lf 11879686289)) (node (lf 1745107) (lf 8191291194421656813580) (lf 1745107) (lf 1745107)) (lf 3326235)) (node (node (lf 10404224881745549475850) (lf 7527136372163099492404) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1531963) (lf 1103496271069052996) (lf 1531963) (lf 1531963)) (node (lf 14161633435) (lf 7010456384819777716246) (lf 14161633435) (lf 14161633435)) (lf 112159246352395))) (node (node (node (lf 1368199) (lf 8053653511) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 1053944574500323386) (lf 99517413499043) (lf 99517413499043)) (node (lf 954875284410613892) (lf 6494001586253917896712) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449960495) (lf 972885277557686304) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695919) (lf 8633941001194523066392) (lf 1695919) (lf 1695919)) (node (lf 26391299260428) (lf 1053958868151484500) (lf 26391299260428) (lf 26391299260428)) (node (lf 130306155323533) (lf 7305577262904345001996) (lf 130306155323533) (lf 130306155323533)) (node (lf 7919747134) (lf 7674737344151785357360) (lf 7919747134) (lf 7919747134))) (node (node (lf 7822230220957885309074) (lf 1008892085149630492) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550856883) (lf 1103503964429336596) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070630109332) (lf 7674539170375017906196) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3195179)) (node (node (lf 17594132414484) (lf 918833286741590068) (lf 17594132414484) (lf 17594132414484)) (node (lf 1564735) (lf 630578716770140168) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 7305703369191469744150) (lf 1843297) (lf 1843297)) (lf 1008889888475185176)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810742500255236140) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375858207) (lf 7822257256844736544822) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299327646) (lf 7674512142180183867400) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7181475939) (lf 747682203089240090) (lf 7181475939) (lf 7181475939))) (node (node (lf 1663115) (lf 123154362843232) (lf 1663115) (lf 1663115)) (node (lf 12416589991) (lf 1053947873035206720) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964805) (lf 7674638242969750470664) (lf 48933166964805) (lf 48933166964805)) (node (lf 17248690353) (lf 7969930278730879074340) (lf 17248690353) (lf 17248690353))) (node (node (lf 1204243) (lf 6641602571436743295004) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 1053965465221382240) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 765688905285763084) (lf 14966989007) (lf 14966989007)) (node (lf 3326217) (lf 1071975470918910040) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768341) (lf 864785694508711980) (lf 18143619768341) (lf 18143619768341)) (node (lf 65424633159703) (lf 1103503965503078436) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 7969741118750436147220) (lf 53332287348809) (lf 53332287348809)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 1053941277911760948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53330676293657) (lf 918834387595395126) (lf 53330676293657) (lf 53330676293657)) (node (lf 4765294659) (lf 828747002958528520) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 747687700647411744) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552966797) (lf 7084252369413516525592) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 116556286296136) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 8781505937789120135176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 7674728331454972461094) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 8264979100320919928860) (lf 14161240211) (lf 14161240211)) (node (lf 11215908654132681342992) (lf 1103489669972656136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632502292496) (lf 7231916387398939181068) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3277077) (lf 8191291225207982391364) (lf 3277077) (lf 3277077))) (node (node (lf 101715094446217) (lf 1008900882584829996) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 134703329247300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103971162662587912732344344) (lf 7453376399873705295892) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 1053947874981527616) (lf 11074117765) (lf 11074117765)) (node (lf 12013887651) (lf 864793389882146874) (lf 12013887651) (lf 12013887651)) (node (lf 55530505150531) (lf 999873890375434248) (lf 55530505150531) (lf 55530505150531)) (node (lf 1071986469458493610) (lf 891809487940616224) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187975) (lf 7822239225953552613400) (lf 1187975) (lf 1187975)) (node (lf 8633859947400709554314) (lf 1053954470104973388) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 8781623031379431981064) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 7969876238833885413418) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283283) (lf 8633995046589074866204) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460881) (lf 1103503963892465676) (lf 12953460881) (lf 12953460881)) (node (lf 1728659) (lf 6493929535256949604372) (lf 1728659) (lf 1728659)) (lf 3277089)) (node (node (lf 102814874558611) (lf 8633941016587685855284) (lf 102814874558611) (lf 102814874558611)) (node (lf 34088820293658) (lf 1103492972668338246) (lf 34088820293658) (lf 34088820293658)) (node (lf 14094516378) (lf 855766396733489174) (lf 14094516378) (lf 14094516378)) (lf 702645113813434392))) (node (node (node (lf 40133852274697) (lf 112159246434380) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517413499013) (lf 1008908579166224442) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 7305658325498614562824) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 972886377069330464) (lf 16040943823) (lf 16040943823))) (node (node (lf 2214731789) (lf 1008889885857742872) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 1008922872817385556) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697804) (lf 8191020978444014092300) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2105537) (lf 7969930285327948841008) (lf 2105537) (lf 2105537))) (node (node (lf 1237015) (lf 85768752889884) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 1103496267982045206) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 792714901499150356) (lf 52232775721031) (lf 52232775721031)) (lf 3178801)) (node (node (lf 86322065875085) (lf 8265096207105371308084) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356211759) (lf 7231754255613330292744) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332287299617) (lf 882806692101259286) (lf 53332287299617) (lf 53332287299617)) (lf 83570936971271))))) (node (node (node (node (node (lf 155653) (lf 810733704162213916) (lf 155653) (lf 155653)) (node (lf 10537304204) (lf 98962758090804) (lf 10537304204) (lf 10537304204)) (node (lf 4228341815) (lf 8190984947447971807240) (lf 4228341815) (lf 4228341815)) (node (lf 123710025179345) (lf 7674728322658879438870) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9731907717) (lf 1008922873824018516) (lf 9731907717) (lf 9731907717)) (node (lf 56628540203047) (lf 1008911876090298432) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 8781397851398063046664) (lf 56630687899719) (lf 56630687899719)) (node (lf 2105583) (lf 7305658340891777351716) (lf 2105583) (lf 2105583))) (node (node (lf 5435957257) (lf 8634031073187070640152) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693858444) (lf 116556286443604) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 7674521151578461880332) (lf 5436465223) (lf 5436465223)) (node (lf 3227907) (lf 891820490707484740) (lf 3227907) (lf 3227907))) (node (node (lf 84023517438318590189256710) (lf 7084360466799689891884) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557064724) (lf 16443179040) (lf 3557064724) (lf 3557064724)) (node (lf 47834326425623) (lf 936830091722489876) (lf 47834326425623) (lf 47834326425623)) (lf 3309887))) (node (node (node (lf 1597573) (lf 94566053412871) (lf 1597573) (lf 1597573)) (node (lf 14966579351) (lf 837769594302578742) (lf 14966579351) (lf 14966579351)) (node (lf 35738356162593) (lf 6051207670890045292552) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181459523) (lf 891797393312579610) (lf 7181459523) (lf 7181459523))) (node (node (lf 81000833945388945089052676) (lf 8053882887) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589989) (lf 1053947873035321408) (lf 12416589989) (lf 12416589989)) (node (lf 48933703852101) (lf 891813890416492552) (lf 48933703852101) (lf 48933703852101)) (node (lf 811091) (lf 855785095410728998) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 8633850931400998748188) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 128650914381926) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 891789696731185164) (lf 14966972615) (lf 14966972615)) (node (lf 3293453) (lf 7453376422963449479230) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346057) (lf 8633995055385167888428) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091751) (lf 1103503965637296166) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882073) (lf 7674638249566820237332) (lf 66526426882073) (lf 66526426882073)) (lf 3178833))) (node (node (node (lf 1409392645) (lf 98965375615028) (lf 1409392645) (lf 1409392645)) (node (lf 87046201075363972919787536) (lf 100063611895862) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 738665108095631368) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 891802890870751264) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046286980775231620) (lf 8633778871607937433624) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884532267570048622602) (lf 8053768264) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206509478091) (lf 8191237149027105013768) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007221) (lf 7969885243834116915238) (lf 2007221) (lf 2007221))) (node (node (lf 46732801155093) (lf 864776897073512476) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450159) (lf 1103503963624030216) (lf 1450159) (lf 1450159)) (node (lf 14027432081) (lf 972878683977744396) (lf 14027432081) (lf 14027432081)) (node (lf 3277079) (lf 8781623065464292442182) (lf 3277079) (lf 3277079))) (node (node (lf 972878684850667668) (lf 1053936878858616876) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288719513) (lf 134706147819630) (lf 106115288719513) (lf 106115288719513)) (node (lf 123159866671256) (lf 7674755343157132083220) (lf 123159866671256) (lf 123159866671256)) (lf 3342703))) (node (node (node (lf 1105927) (lf 116553870278663) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 102262635036730) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926090784102505085681668) (lf 7010501413119470108680) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941709) (lf 108863999754272) (lf 1941709) (lf 1941709))) (node (node (lf 1433739) (lf 7822257240352062128152) (lf 1433739) (lf 1433739)) (node (lf 26941055131685) (lf 1053954470105088076) (lf 26941055131685) (lf 26941055131685)) (node (lf 43985633050636) (lf 6051198665889813790732) (lf 43985633050636) (lf 43985633050636)) (node (lf 991320) (lf 891813893100847152) (lf 991320) (lf 991320))) (node (node (lf 117110136316053) (lf 954848889755303964) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187603) (lf 134702523645972) (lf 3557187603) (lf 3557187603)) (node (lf 48384216547348) (lf 7969669061156398088212) (lf 48384216547348) (lf 48384216547348)) (lf 3162407)) (node (node (lf 12550627475) (lf 1008905279020531764) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 1103503968053215306) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338079) (lf 7674584207470803320854) (lf 6510338079) (lf 6510338079)) (lf 810731505138958360)))) (node (node (node (node (lf 548871) (lf 1008892087498440732) (lf 548871) (lf 548871)) (node (lf 4228128799) (lf 8634085131775761973300) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405495) (lf 666607513789169672) (lf 106115691405495) (lf 106115691405495)) (node (lf 1153045214564909264) (lf 7674737329858134196246) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 106507) (lf 116557293224020) (lf 106507) (lf 106507)) (node (lf 88859811120685952352403462) (lf 8633995066380284166208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848774) (lf 7453250292487068925960) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17248936113) (lf 7231979450987862016036) (lf 17248936113) (lf 17248936113))) (node (node (lf 9731940489) (lf 1008889886126374936) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 123153356161110) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 6272586616372495335436) (lf 6375989323) (lf 6375989323)) (node (lf 3326211) (lf 909835988728627270) (lf 3326211) (lf 3326211))) (node (node (lf 100615985504407) (lf 8633886968994110799916) (lf 100615985504407) (lf 100615985504407)) (node (lf 1098979476296319124) (lf 134704133701664) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 4353854988144777773126) (lf 6493992585651732906004) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3227973))) (node (node (node (lf 1597575) (lf 837768496066019380) (lf 1597575) (lf 1597575)) (node (lf 35736342749209) (lf 864791190724673590) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362469408) (lf 7231799291609604079624) (lf 4362469408) (lf 4362469408)) (node (lf 55531981545509) (lf 7305658335394219212826) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 112709673787525) (lf 8053899271) (lf 112709673787525) (lf 112709673787525)) (node (lf 1515685) (lf 112156897542216) (lf 1515685) (lf 1515685)) (node (lf 396360752573235268) (lf 1071957875511640072) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 2023669) (lf 936849888703545382) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 7527082315773431414812) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 134699301470216) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412361) (lf 7674584201973245181964) (lf 53331750412361) (lf 53331750412361)) (node (lf 3244303) (lf 7969930293024530235454) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233353) (lf 954857685714108460) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642841239) (lf 1103489672657010736) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865737) (lf 936849887495585812) (lf 66526426865737) (lf 66526426865737)) (lf 3293521))) (node (node (node (lf 4630683653) (lf 100063611633675) (lf 4630683653) (lf 4630683653)) (node (lf 2886000675) (lf 100063612010550) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 101164196823048) (lf 14161600707) (lf 14161600707)) (node (lf 131407546245323) (lf 101166210138144) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 385035) (lf 810731501582188568) (lf 385035) (lf 385035)) (node (lf 102815948431523) (lf 123153356161096) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198019) (lf 8191246156226359771144) (lf 13893198019) (lf 13893198019)) (node (lf 8121147479) (lf 8781623047872106397734) (lf 8121147479) (lf 8121147479))) (node (node (lf 83417800140907063963435012) (lf 954848888547246108) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450157) (lf 1103466580496564236) (lf 1450157) (lf 1450157)) (node (lf 5839167571) (lf 7674737324360576057356) (lf 5839167571) (lf 5839167571)) (lf 3195163)) (node (node (lf 85231410240267290920763402) (lf 8633913994989921583156) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622745) (lf 1103496270666399806) (lf 12416622745) (lf 12416622745)) (node (lf 123159866671256) (lf 8191327227616722354196) (lf 123159866671256) (lf 123159866671256)) (lf 83571943604235))) (node (node (node (lf 581639) (lf 123154631229512) (lf 581639) (lf 581639)) (node (lf 10773348923200854310916) (lf 8634031091878768312378) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289283) (lf 7674584199774221926408) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449960551) (lf 891817184522125344) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695879) (lf 864774697110732824) (lf 1695879) (lf 1695879)) (node (lf 26391299309604) (lf 1053954471044661324) (lf 26391299309604) (lf 26391299309604)) (node (lf 112713566560397) (lf 828743704692031500) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181868268) (lf 7674728336952530599984) (lf 17181868268) (lf 17181868268))) (node (node (lf 117110136283269) (lf 85768618557468) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 1103492969312894996) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530389) (lf 828747003763834900) (lf 119311307530389) (lf 119311307530389)) (lf 3309863)) (node (node (lf 18143888236557) (lf 98964100153396) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155389082) (lf 5460866824533992112136) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101321423) (lf 7674593214670058078230) (lf 15101321423) (lf 15101321423)) (lf 918817895927611416)))) (node (node (node (node (lf 286739) (lf 85770967646236) (lf 286739) (lf 286739)) (node (lf 6375596059) (lf 98964100382772) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309471) (lf 7231790284410349322248) (lf 105015911309471) (lf 105015911309471)) (node (lf 140752589619408) (lf 7969930271034297679894) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 1155211) (lf 9060679766) (lf 1155211) (lf 1155211)) (node (lf 12416508069) (lf 954868682172563520) (lf 12416508069) (lf 12416508069)) (node (lf 13356253318) (lf 7231916385199915925512) (lf 13356253318) (lf 13356253318)) (node (lf 2105553) (lf 7674737337554715590692) (lf 2105553) (lf 2105553))) (node (node (lf 14026940553) (lf 83570937593880) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 128650914381910) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 7674539165976971395084) (lf 7449862223) (lf 7449862223)) (node (lf 3227913) (lf 1071965575314260038) (lf 3227913) (lf 3227913))) (node (node (lf 819742003801809030) (lf 837764096744439852) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1499191) (lf 1103489671851704356) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 7231871355800711905300) (lf 48934106603593) (lf 48934106603593)) (lf 3227975))) (node (node (node (lf 1335443) (lf 1008905281637974068) (lf 1335443) (lf 1335443)) (node (lf 35736342732817) (lf 100061330079798) (lf 35736342732817) (lf 35736342732817)) (node (lf 140750441922736) (lf 8191029983444245594120) (lf 140750441922736) (lf 140750441922736)) (node (lf 6778552356) (lf 7305793443383040573466) (lf 6778552356) (lf 6778552356))) (node (node (lf 95118293049477) (lf 128650914381835) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450121) (lf 116554944118856) (lf 1450121) (lf 1450121)) (node (lf 58829040083011) (lf 7674701293364533772296) (lf 58829040083011) (lf 58829040083011)) (node (lf 2023651) (lf 7231979452087373643814) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 8633886960198017777692) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605713) (lf 1103478674856214536) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 7453232280287582666764) (lf 53331750363153) (lf 53331750363153)) (node (lf 3178773) (lf 7969885260326791331908) (lf 3178773) (lf 3178773))) (node (node (lf 101715094462601) (lf 94566053756972) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 1103503966308384816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287234073) (lf 7305793440084505690132) (lf 53332287234073) (lf 53332287234073)) (lf 3277145))) (node (node (node (lf 11074084997) (lf 105557948629003) (lf 11074084997) (lf 11074084997)) (node (lf 12013838499) (lf 864793388808405050) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 909801896485847048) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411765419) (lf 891806189405683744) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647215) (lf 810731503863889944) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 128650914381896) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 8191291192222633558024) (lf 1679437) (lf 1679437)) (node (lf 974903) (lf 7231979454286396899370) (lf 974903) (lf 974903))) (node (node (lf 99516071190675) (lf 85769960620060) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460881) (lf 1103490769752735756) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 675621310113693716) (lf 14295916739) (lf 14295916739)) (lf 3178785)) (node (node (lf 10404224882845061103626) (lf 7822284277342989189172) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638576050203) (lf 1103500669115629636) (lf 34638576050203) (lf 34638576050203)) (node (lf 14899888330) (lf 7305604289999667413014) (lf 14899888330) (lf 14899888330)) (lf 116557292929035))) (node (node (node (lf 1630343) (lf 9060679752) (lf 1630343) (lf 1630343)) (node (lf 12148121765) (lf 102262635151418) (lf 12148121765) (lf 12148121765)) (node (lf 112163408068740) (lf 828753600028393480) (lf 112163408068740) (lf 112163408068740)) (node (lf 7449927759) (lf 999906875724562464) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842271574581133446) (lf 864774699392434200) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 116556286312532) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 7453151215494289850380) (lf 130305886822541) (lf 130305886822541)) (node (lf 7919616062) (lf 7969885249331675054128) (lf 7919616062) (lf 7919616062))) (node (node (lf 7822230218758660702340) (lf 1008892085283848220) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388643) (lf 134702523662358) (lf 12282388643) (lf 12282388643)) (node (lf 9002984002601856041108) (lf 738671705165398036) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244331)) (node (node (lf 17594132414476) (lf 8633995059783214399540) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356244535) (lf 6124949611188743929864) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018385) (lf 7674638250666331865110) (lf 53332690018385) (lf 53332690018385)) (lf 83571944226840)))) (node (node (node (node (lf 1106053) (lf 819749699509993516) (lf 1106053) (lf 1106053)) (node (lf 10671579287) (lf 837769592020877366) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299262110) (lf 7969660047360073564168) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6778806339) (lf 765696601867157530) (lf 6778806339) (lf 6778806339))) (node (node (lf 1155085) (lf 1053965467167572064) (lf 1155085) (lf 1155085)) (node (lf 1450151) (lf 105561170034752) (lf 1450151) (lf 1450151)) (node (lf 40136939708425) (lf 7969786148149640167432) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153052362329948336) (lf 828755801064947750) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1543675923) (lf 7527046286976412385308) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 123153356210272) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 792710503452639244) (lf 16040730831) (lf 16040730831)) (node (lf 3178765) (lf 7305793463174249873470) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 954857684640268332) (lf 13745439023113) (lf 13745439023113)) (node (lf 531458844581576742) (lf 134702523793446) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 66526963769431) (lf 8781397857995132813332) (lf 66526963769431) (lf 66526963769431)) (lf 3162443))) (node (node (node (lf 872488965) (lf 1053941275965161483) (lf 872488965) (lf 872488965)) (node (lf 53330676293649) (lf 8265096208204882935862) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033730115) (lf 7231817306008113594376) (lf 5033730115) (lf 5033730115)) (node (lf 65427854647335) (lf 765702099425329184) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 6346382602072256233604) (lf 702645109585575960) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 25841543503907) (lf 123151745466440) (lf 25841543503907) (lf 25841543503907)) (node (lf 12175328513094859710474) (lf 7305793433487435923464) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1859763) (lf 8191237165519779430438) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 837755299309240348) (lf 1220629) (lf 1220629)) (node (lf 1369129474381430800) (lf 1103490769484300296) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12396644407632502259728) (lf 7305703363693911605260) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3326229) (lf 8191327254005001420868) (lf 3326229) (lf 3326229))) (node (node (lf 119307280490633) (lf 94564845912108) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653868811560468630) (lf 134703463465030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103972048137830297584074776) (lf 7674737328758622568468) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3342687))) (node (node (node (lf 13221601413) (lf 105561169854471) (lf 13221601413) (lf 13221601413)) (node (lf 15235113123) (lf 864793391090106426) (lf 15235113123) (lf 15235113123)) (node (lf 46734412161093) (lf 1071931485487104008) (lf 46734412161093) (lf 46734412161093)) (node (lf 1062978719843958954) (lf 936845484885409824) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302673) (lf 819738700836945944) (lf 1302673) (lf 1302673)) (node (lf 8633913991695816810634) (lf 112158239801420) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 8781650052977196253192) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023606) (lf 7453376411968333201450) (lf 2023606) (lf 2023606))) (node (node (lf 99516339658901) (lf 918820093944234012) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 1103464382010146836) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 828744804740546580) (lf 1744981) (lf 1744981)) (lf 3293473)) (node (node (lf 10537361555) (lf 864790092555223092) (lf 10537361555) (lf 10537361555)) (node (lf 34088820228122) (lf 1103496271203270726) (lf 34088820228122) (lf 34088820228122)) (node (lf 122059885199514) (lf 891795194289324054) (lf 122059885199514) (lf 122059885199514)) (lf 702645114081869848))) (node (node (node (lf 9739988966106397196292) (lf 112159246549068) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 810742502000967812) (lf 102262635266106) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47833655337027) (lf 7453232278088559411208) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040943791) (lf 999907975236206624) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288473613) (lf 83570937364504) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 116555078467668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062962225558880396) (lf 8781316788803793485836) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248821441) (lf 8781623053369664536624) (lf 17248821441) (lf 17248821441))) (node (node (lf 47830433718291) (lf 1053928081826021404) (lf 47830433718291) (lf 47830433718291)) (node (lf 1482805) (lf 1103500666028621846) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 101165002129428) (lf 52232775720983) (lf 52232775720983)) (lf 3211569)) (node (node (lf 86321998758028) (lf 954862083760619572) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362592311) (lf 7305541231908302716936) (lf 4362592311) (lf 4362592311)) (node (lf 53332622901328) (lf 891813891356016662) (lf 53332622901328) (lf 53332622901328)) (lf 83571944390680))))) (node (node (node (node (node (lf 286725) (lf 819740903148535836) (lf 286725) (lf 286725)) (node (lf 1302559) (lf 1053941275965440052) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 8781280757807751200776) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490649) (lf 7969876227838769135638) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 10268844169) (lf 116557293060180) (lf 10268844169) (lf 10268844169)) (node (lf 10846928735012479320070) (lf 105559827742784) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687883331) (lf 828755799051681800) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958097) (lf 7674638258362913259556) (lf 1958097) (lf 1958097))) (node (node (lf 3288604689) (lf 954846691940007960) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 1053958869091172436) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 7969669056758351577100) (lf 6376005711) (lf 6376005711)) (node (lf 3252619) (lf 936856486981271620) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546408279848181766) (lf 7527082324569524437036) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 99517816152213) (lf 134703328296992) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 972858889278324756) (lf 52232641372183) (lf 52232641372183)) (lf 3350935))) (node (node (node (lf 1138823) (lf 94567060668460) (lf 1138823) (lf 1138823)) (node (lf 14966841503) (lf 7822284278442500816950) (lf 14966841503) (lf 14966841503)) (node (lf 4362584112) (lf 6124994647185017716744) (lf 4362584112) (lf 4362584112)) (node (lf 15772442819) (lf 936833390257373210) (lf 15772442819) (lf 15772442819))) (node (node (lf 81000834017446539126980612) (lf 9060679780) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 105561170149440) (lf 11879620745) (lf 11879620745)) (node (lf 44535120437257) (lf 936849886690279432) (lf 44535120437257) (lf 44535120437257)) (node (lf 811059) (lf 882806693175001126) (lf 811059) (lf 811059))) (node (node (lf 3422740499) (lf 774704905868115996) (lf 3422740499) (lf 3422740499)) (node (lf 12819226795) (lf 1103458883646619656) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 909804095509102604) (lf 16040714439) (lf 16040714439)) (node (lf 3326221) (lf 7674737351848366751806) (lf 3326221) (lf 3326221))) (node (node (lf 18143619751945) (lf 918828890037256236) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091735) (lf 1103512761730449446) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 7969786154746709934100) (lf 53332287332425) (lf 53332287332425)) (lf 3211601))) (node (node (node (lf 2483134469) (lf 837769595577647158) (lf 2483134469) (lf 2483134469)) (node (lf 1335331) (lf 1008906378800791606) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 747672307484590088) (lf 14161584323) (lf 14161584323)) (node (lf 60480320979018) (lf 936838887815544864) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 253969) (lf 702645112806801432) (lf 253969) (lf 253969)) (node (lf 90068884532267569981440010) (lf 123152013983816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980291) (lf 8781532959386884407304) (lf 13758980291) (lf 13758980291)) (node (lf 2023543) (lf 8191246172719034187814) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465157) (lf 864776897207730204) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953460911) (lf 1103512759717183496) (lf 12953460911) (lf 12953460911)) (node (lf 15101206673) (lf 7231979437793722482700) (lf 15101206673) (lf 15101206673)) (lf 3293463)) (node (node (lf 972878684850667656) (lf 819754096281436212) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416639129) (lf 1103489673596534846) (lf 12416639129) (lf 12416639129)) (node (lf 123159866671256) (lf 7969930269934786052116) (lf 123159866671256) (lf 123159866671256)) (lf 3252619))) (node (node (node (lf 73735) (lf 116557292929096) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 918836586618650682) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 7231862342004387381256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941677) (lf 114361557975072) (lf 1941677) (lf 1941677))) (node (node (lf 1695883) (lf 837753099346460696) (lf 1695883) (lf 1695883)) (node (lf 26941055131661) (lf 112158239916108) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 6124985642184786214924) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105589) (lf 972878686393663536) (lf 2105589) (lf 2105589))) (node (node (lf 99516339626117) (lf 8634031075386093895708) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 1103486372243030036) (lf 3959873587) (lf 3959873587)) (node (lf 46734747664404) (lf 6051225691885624573972) (lf 46734747664404) (lf 46734747664404)) (lf 3211559)) (node (node (lf 6862900449933387776138) (lf 98962757976116) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 1103500669920936016) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376054863) (lf 7969732112650693017622) (lf 6376054863) (lf 6376054863)) (lf 837753102903230488)))) (node (node (node (node (lf 155659) (lf 85770967482396) (lf 155659) (lf 155659)) (node (lf 6375612447) (lf 1008905280631341108) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405487) (lf 6124985639985762959368) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709958062288) (lf 7969885235038023893014) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 221195) (lf 116556286296075) (lf 221195) (lf 221195)) (node (lf 12282290339) (lf 918839885153534016) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768159698950) (lf 7674611221371986198536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040730801) (lf 7305793448880598712356) (lf 16040730801) (lf 16040730801))) (node (node (lf 11879456909) (lf 1008889886260592664) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 128649974808662) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 828747003226963980) (lf 7449731147) (lf 7449731147)) (node (lf 3350935) (lf 936857586492899398) (lf 3350935) (lf 3350935))) (node (node (lf 6715326495144419672198) (lf 810742498980167724) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002839869819446395028) (lf 134704670638112) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 4353854988144777773078) (lf 7674584206371291693076) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3342661))) (node (node (node (lf 1204363) (lf 864790093561856052) (lf 1204363) (lf 1204363)) (node (lf 53330676293663) (lf 864791190858891318) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691389105) (lf 7305586267904576503816) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778798148) (lf 7305703371390492999706) (lf 6778798148) (lf 6778798148))) (node (node (lf 95118293082253) (lf 8053899275) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351817) (lf 112158239719496) (lf 1351817) (lf 1351817)) (node (lf 396360752573235208) (lf 7231979435594699227144) (lf 396360752573235208) (lf 396360752573235208)) (node (lf 2007267) (lf 972878685722574886) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 7822230220953321111580) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 1103472077786349576) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 828753600296828940) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260687) (lf 8781587032269226901566) (lf 3260687) (lf 3260687))) (node (node (lf 396334361072549908) (lf 8634031084182186917932) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 105015642742935) (lf 1103490772168654896) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972287513) (lf 972878684514615316) (lf 48933972287513) (lf 48933972287513)) (lf 3342673))) (node (node (node (lf 4630814725) (lf 100064887242806) (lf 4630814725) (lf 4630814725)) (node (lf 3422871587) (lf 100063612026934) (lf 3422871587) (lf 3422871587)) (node (lf 15235342531) (lf 855758700152094728) (lf 15235342531) (lf 15235342531)) (node (lf 130307900137643) (lf 882796790993436704) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 385031) (lf 810731502521712664) (lf 385031) (lf 385031)) (node (lf 129204227498147) (lf 128649974808648) (lf 129204227498147) (lf 129204227498147)) (node (lf 15772278987) (lf 7674755336560062316552) (lf 15772278987) (lf 15772278987)) (node (lf 8121147447) (lf 7305703380186586021930) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980732527781374738436) (lf 85767678918684) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766673) (lf 1103473177566429196) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151171) (lf 7969885229540465754124) (lf 5839151171) (lf 5839151171)) (lf 3244315)) (node (node (lf 10404098780955983101962) (lf 837768494790950964) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526425) (lf 1103490773510832196) (lf 12953526425) (lf 12953526425)) (node (lf 14967005339) (lf 693636808134836246) (lf 14967005339) (lf 14967005339)) (lf 85771235328007))) (node (node (node (lf 1122439) (lf 9060515912) (lf 1122439) (lf 1122439)) (node (lf 11611185315) (lf 954865383637680186) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 7969732104954111623176) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076833839) (lf 891820483057057824) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433759) (lf 8265006119719660945432) (lf 1433759) (lf 1433759)) (node (lf 26391299309580) (lf 1008922871206690900) (lf 26391299309580) (lf 26391299309580)) (node (lf 130306155323589) (lf 7010429357724455305228) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449862207) (lf 7969876242132420296752) (lf 7449862207) (lf 7449862207))) (node (node (lf 6641530511650192507012) (lf 1053928081825906716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170915) (lf 1103496267847827476) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 7010456383720266088468) (lf 119311307415701) (lf 119311307415701)) (lf 3326247)) (node (node (lf 15944730714125) (lf 7822338320538517733428) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816283967642) (lf 5534653800828964536328) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321375) (lf 7231889371298733047830) (lf 15101321375) (lf 15101321375)) (lf 954846692946640920)))) (node (node (node (node (lf 548883) (lf 85769960259595) (lf 548883) (lf 548883)) (node (lf 4228112407) (lf 98964100399156) (lf 4228112407) (lf 4228112407)) (node (lf 7084410014100092207262) (lf 7305577260705321746440) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1859683) (lf 8781623039076013375510) (lf 1859683) (lf 1859683))) (node (node (lf 1269899) (lf 9329115222) (lf 1269899) (lf 1269899)) (node (lf 11208532105) (lf 1008911876090413120) (lf 11208532105) (lf 11208532105)) (node (lf 13826056326) (lf 7305703361494888349704) (lf 13826056326) (lf 13826056326)) (node (lf 2105521) (lf 7969885242734605287460) (lf 2105521) (lf 2105521))) (node (node (lf 14027202705) (lf 83570937610264) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 1053965465221365856) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 738667307118886924) (lf 14027448523) (lf 14027448523)) (node (lf 3260681) (lf 972888582535184458) (lf 3260681) (lf 3260681))) (node (node (lf 819742003734659206) (lf 864785693166534700) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 30239992635415) (lf 1103490771363348516) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 7305658332095684329492) (lf 66526426882133) (lf 66526426882133)) (lf 3260743))) (node (node (node (lf 1597587) (lf 98965107015732) (lf 1597587) (lf 1597587)) (node (lf 53330676293661) (lf 1008906378532159542) (lf 53330676293661) (lf 53330676293661)) (node (lf 140750441873584) (lf 693629111553441800) (lf 140750441873584) (lf 140750441873584)) (node (lf 56631493189671) (lf 7453376403172240179226) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112710479093893) (lf 6715317487938654404632) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515657) (lf 116555078336584) (lf 1515657) (lf 1515657)) (node (lf 58829174300739) (lf 7969849198544423469064) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023635) (lf 7305766428382346068006) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 810733702887145500) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 134702523547656) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553310987325458780586000) (lf 8191102043237306908684) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195157) (lf 8191246189211708604484) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507017) (lf 1008900881242652716) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651925142) (lf 1103512762401538096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769369) (lf 7674728321559367811092) (lf 66526963769369) (lf 66526963769369)) (lf 3162463))) (node (node (node (lf 13221568645) (lf 954868683179196480) (lf 13221568645) (lf 13221568645)) (node (lf 15235063971) (lf 8265006138411358617658) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 936823494652723208) (lf 1613893) (lf 1613893)) (node (lf 1071986469458690250) (lf 101166881308704) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81605370723245044590002182) (lf 6863008534118911098904) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167022243) (lf 8634031101774372962380) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 8781587002582412951560) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 7969849217236121141290) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516339626131) (lf 918820092602056732) (lf 99516339626131) (lf 99516339626131)) (node (lf 1581233) (lf 1103496267310956556) (lf 1581233) (lf 1581233)) (node (lf 14295916691) (lf 6051207677487115059220) (lf 14295916691) (lf 14295916691)) (lf 3211553)) (node (node (lf 102815008792731) (lf 8265006135112823734324) (lf 102815008792731) (lf 102815008792731)) (node (lf 32439015923739) (lf 1103503967650562116) (lf 32439015923739) (lf 32439015923739)) (node (lf 14899888282) (lf 747680004065984534) (lf 14899888282) (lf 14899888282)) (lf 9060401163))) (node (node (node (lf 1122313) (lf 9329115208) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 1008908577824047162) (lf 11611185285) (lf 11611185285)) (node (lf 116561454579844) (lf 7010510420318724866056) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449927727) (lf 909835981346619424) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 954846689523990552) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 1008922871475208276) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697860) (lf 7674512144379207122956) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7382745150) (lf 8191246178216592326704) (lf 7382745150) (lf 7382745150))) (node (node (lf 7822230220957683957892) (lf 8634085118581622439964) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 1103489670912180246) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 747678904554356756) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3309867)) (node (node (lf 15944663597068) (lf 918833288083767348) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356244527) (lf 6493884492663606050824) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690018337) (lf 7969786155846221561878) (lf 53332690018337) (lf 53332690018337)) (lf 83572212662296)))) (node (node (node (node (lf 1138821) (lf 954857688331354156) (lf 1138821) (lf 1138821)) (node (lf 12819095707) (lf 8264979114614571089974) (lf 12819095707) (lf 12819095707)) (node (lf 864796144030826654) (lf 8191020976244990836744) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778806307) (lf 792718200034033690) (lf 6778806307) (lf 6778806307))) (node (node (lf 42333143932933) (lf 123154362990688) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416508041) (lf 1008911876358930496) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852103) (lf 8191147077034557440008) (lf 48933703852103) (lf 48933703852103)) (node (lf 974947) (lf 828759099599880230) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 7822194192156302082076) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 1053965466160939104) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 101164465258508) (lf 13893198023) (lf 13893198023)) (node (lf 3195149) (lf 7674728344649111994430) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346069) (lf 1008900880974020652) (lf 48929945346069) (lf 48929945346069)) (node (lf 531458844581576726) (lf 1103489671985922086) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332287348761) (lf 7231916391796985692180) (lf 53332287348761) (lf 53332287348761)) (lf 3195211))) (node (node (node (lf 1409359877) (lf 98964099989511) (lf 1409359877) (lf 1409359877)) (node (lf 87045020344130017658339344) (lf 954863184614424630) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033746499) (lf 7305604282303086018568) (lf 5033746499) (lf 5033746499)) (node (lf 531485236082262086) (lf 792723697592205344) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 7526974222789667537028) (lf 7822122132363240767512) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 6711590984) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328511995280900106) (lf 7453367386077380771848) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1728691) (lf 8781532975879558823974) (lf 1728691) (lf 1728691))) (node (node (lf 29139004465171) (lf 8633913981795782049820) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702701) (lf 1103492968507588616) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 8191147079233580695564) (lf 14027448525) (lf 14027448525)) (node (lf 3162391) (lf 8781560015069509140550) (lf 3162391) (lf 3162391))) (node (node (lf 119309428007061) (lf 1053936877919043628) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416639157) (lf 134704134553680) (lf 12416639157) (lf 12416639157)) (node (lf 103972048137830297449857048) (lf 7969885233938512265236) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3162479))) (node (node (node (lf 11074183301) (lf 105562176946240) (lf 11074183301) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 1008908577555415098) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 6272631650169745866760) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941739) (lf 972874282441244704) (lf 1941739) (lf 1941739))) (node (node (lf 1433745) (lf 8264961083723387158552) (lf 1433745) (lf 1433745)) (node (lf 8633913990596238000266) (lf 1008918473428697164) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 43985633099844) (lf 5534689831825006821388) (lf 43985633099844) (lf 43985633099844)) (node (lf 8121139288) (lf 7674737340853250474026) (lf 8121139288) (lf 8121139288))) (node (node (lf 117108525703317) (lf 954848888681562140) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421747) (lf 134700106776596) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 7231799298206673846292) (lf 46734814781461) (lf 46734814781461)) (lf 3326241)) (node (node (lf 12550643867) (lf 918833285130944564) (lf 12550643867) (lf 12550643867)) (node (lf 32438948806682) (lf 1103500669249847366) (lf 32438948806682) (lf 32438948806682)) (node (lf 1826911) (lf 936831191234117654) (lf 1826911) (lf 1826911)) (lf 774702707851493400))) (node (node (node (lf 79791760533807327459983364) (lf 112158239719431) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 102262635282490) (lf 1368103) (lf 1368103)) (node (lf 56629748359235) (lf 7674593206973476683784) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407344681134) (lf 936859778536783904) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 5435957261) (lf 918817894920978456) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693907620) (lf 1053958868151599188) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062963875027648652) (lf 5682272791614206427148) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3162371) (lf 936853188446388286) (lf 3162371) (lf 3162371))) (node (node (lf 47830836387863) (lf 85769960849436) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557179428) (lf 1103503964563554326) (lf 3557179428) (lf 3557179428)) (node (lf 48934106488855) (lf 855765297221861396) (lf 48934106488855) (lf 48934106488855)) (lf 3244337)) (node (node (lf 10537353364) (lf 954862083894837300) (lf 10537353364) (lf 10537353364)) (node (lf 4362592303) (lf 7453115184498247565320) (lf 4362592303) (lf 4362592303)) (node (lf 53332622901280) (lf 936849887629803542) (lf 53332622901280) (lf 53332622901280)) (lf 83570936971275))))))
set_option maxRecDepth 524288 in
private def p33266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c8164fb780d63eda846c20921193e1604c8f849f0f02647c34f5b80ea3d6a062c0950189030604a80c0871f1b141c743918d8a0e42269c09b09a50a4e039829285c3026417042d981320b6216dc09905b50b7604c82dc9eaf02647ab42df81320b7a2b9c6c30ae5063e038818e832f01c40cb40bf812a02fa05ec0950179030e04a80c2832301c40c845798d8615e22bac6c30ae915c636185708aef1b0c2bb438d8d8a0e321c9c6c507250e2e362838a83cf025c0f3449580ea12527b8c6c51ee13db62258f6c950b01cc542500d865e4032848c1ad0481423e0cc9088a05b40b403e508d811e047c0f581cca117189c01d50898256064e03881929ff3040c7fc419580e20652843c66905fd1df61868107084a0cda3b9c77d0ee51ca633484f681af035c28385f90e521f243d2853aa10b03842f847bb8cc60c023c2c7bb0f091e8e3c387a28e971f243a55083811a03f417580470145420608e819b030541fe04b822120ed41f601b802108ed41ee096803aa0f30d843555007a00e0b1a7aec0571eb93efe7df85ea851301ac144408980de022206bc10b0a0e035a397c72f01ad41de08b90758a3603d2839cfd7014d41c61a280f48e771f0c39d506f85c60ce2836c425047d41ae3c88710a08b035c8228728a0d31d343c9449780ea125a833c6210c91408e8118244a0cb10fc81f4fdb9fb6035a7dbc3111f6d418e08b905ea0c31e4c3cfc7cb0f3d417e04c831d01e941761a980f49fbb035c7ee8184a0b70cbc33f505980e60c7c07a5057894e14da82ac4251285414e1cc876ca0a30ca433f504f87321f02826c03d014d412e38a8774a08f140c033843f208d412603390478942122a822c7c90f4a14e2399c73301ad410e06b87290f921c44040504180ce06840c2503f8c8a13027b2c5f91ec940f638a87a8a0771ca406b45818b021aaa7dccfb9051128761fe8a1ca06f019c81b50398202020e0338082a06f010403e503583420404185876ca067019c7e94fe5884a0cf27e4c5f90a791db60338fe50f761db41438015000e3f227f2c0670e321d1c7f24fdb9fb60a2a7e5c01b01ae3f2c38147778f761dda818c12b205f01c411281908f1b1f1c3c6479b8f0e1e6a7ebcfd701ad1cae39580d69f9b0f5406b8fcd03993d9606b853d1eca1ca2816d003047d40ae03380f9014601fc814c7150e410b061ea82c0a04f0244160502587f2109a811c7430eb140862c88610a03f1ebc3c38726a03b1ddc3dd87249feb1b247d542fb812a043c17d8ff48e171c2c3d748d3920a234c5008143126924164828141028a259a482c90502922312398c73101ad406e1b08380a0330d841ef50178a861a7280ac6d32027178437a5011843e108239bc7370f961c4a807c36107b5403628e80f48ecb04343b2500b81e219fa804c36106fd401e06b8fcb0ee51dc63e48770a00b093431d828c8ed31f1c3b450038eb21c563e38714a00307ac11f4ff980d63fe23e0c06901ae3f740c447078ed21c1c3e086789fff3d445554ffd855a0bfa7fdc7730efa0ce27fcc03f00f93fde7a889c48e3f1f2c38f4fb39f660ce27fac05b01793fce3e587729fb73f6c3b44feb80d63faa7f8c45f0c693fbe10481ed01ae02947ebc7290f921c72491c0fd05d60ce23b2c09500a202f2387c9231266099c4bd470b81ae1c3c39947018eca1db4380870b0e221e647eb472d8e5a035a7ebcfd701013fb606b848b0e5a1e563e387949fd709341444fe9887e161c2474fe781ea00bc0c84fe580fa00140c14fe381460cdc7f0c71f0efb1f2c3be4fdf8136145c07a4fd99fb2035a3a1c7c70e853f763a18fdb8f8e1cb27ecc72f1ee6060a3c1c70b0f053f5e004848a8e7f1f2439f4fd580d2010408081a11fa701f47d8c0d71f621c423a8c7c30ea13f167e287649fa31f243b2474d8f961d323c8c7c90f213f3e0e780d71f9b1d347e5c7cb0e551dae3aa82408e8b1d143e1876a9f93060c03e8fc78e7e3f163e487109f871d5c7e0c7cb0e6d3efe36986f29f7b1c2c3b64fbb8c36191a7dcc76d01ae1c2c3984fb7849a0a1a7dac3371f67035c3bd8fb18f921ca27d7c0dd01be10827d6c5910dbd1b2e36886f288371b2c3704419883603bc20c4fab8b661b7a7d4c355086d3e9e05884fe9f4b1b2c36f4fa38d921bd27cec6c51f393e8619884268dc716743714f9f8a9a15927cec36b07193e6e113841d01e617c27ccc25700753e5e36986f49f2b08ec2144f93846e10a27c8c6d50de93e3e361836d02ca0e327c6c3eb07da0de416d435b86b60d1e1a380f49f171a043764f89816208027c3c32705b13e1619282da9f0719847c0c4cb09ed3dfe36a83fd07393df62ca8f7b8a9a158a6a5cd4b05d63bba7bcc3eb07de0264129832705b53dde36283c90715124603a84909eeb1e5c7b9c7c30e893dc61b6838a9edf039c076803a84af095412b86c09edb01d428f84909ed714a407a4f698a0614ea3dbc7c90f6d3d9e09581709ecb1f243d24f6382aa09cc01d46098c121bb27b0c6fd0dd93d7e28c849380ea110c2494f5d80de04540444f5b8a3212427acc6b10dd93d5e12c82d89eab1ac47a9c6690dd93d4636486e09e9f1b342d286e29e9b1b3c3714f4b8aaa155c01d4f4986ce0fd41ec4a8584b20c941494a83950616742d08a8495072a0c2d98a969e8f2a74551859b1511) (ReplayFast.packedGroup 6 0x97436051d78d8209741f751d581220c2439851d38a1610fc24790610981474603582490dfd473e0928fdca39b024c28687bea39703f40838bf2a39305841c94f3d80b2471a739ce730bea17ec73a4e739e7a17e473951c7821e0bdc06051c5843e0f940f351c38c860b6a8e0c4eb0dd946fe2938496a37b0c7417a91bb84a60b628dcc055011146de30d863290fb46b407a809707dd218e8db886308c221f28dbc46308ba21ba88dd11b0911006e3d1801a9b3b0c2c1878d9c9ff719147fd51b5807a136405251b38c8a12ea8d8c7510e4602920e6c211024a07328d7d09d0e4142de02690b6a35b026419380f4a357040c03e47378952158439b807ea35304740928ce08e6f1cdc0a751a78e061c4a7eec0691fb9412e8259026a34b0b9c8d1c24d204d4686031803aa33f092c17490268ee70c2419b8773204d4676184824b05ca0b0a8cdcfe10671466610e8133032d105e10f83e5064e105a8cbc3e51f0d465605084e4a32719241f982bb07d14646206837307d1463e21b90f50c2946362a685930ac9462e30c8630a3130d2421b518782ba0e328c2c275071505e609681e682e705e40108172a3070c9c20f51818bda134a8bfc5530ae145f632f86eca2f71854308843721ea10ca8bcc54d0acd22be7a888ae88f3099c178447188e2009423c517789da11e28bac111018145ce2a98572a2e30db41f7516f8aa615da1eec3f907b945b61b68390a2d702ec102516986ae10c28b3c5a90dbd3eb63648faca2cb1be4376516386be0ff41cf516185a20fba8afc5970ac9457626585d4a2b7077c2eb51598d921b7a8abc6fb06ae10da8aac3270839454e37d86eca2a3159435086dea29f08ec301514d82d215da8a5c52b0c0545262a985d4a0bb0d0c82e51478d5a1bb28a2c16b0721450e0af8572a28305240fb513f8b2e1b7a89ec3cf086d44ee1688658a27306fc0ff51378d9a1b7a89ac6c30dd944ce16883e8a263094c16d512f81260244894512d811e0234895c23703e944a630d864aa0230c9c1f290108f3301ac3cc87951f7a449e396801105114496049850f0f7d448e02e80bea243122c88fd06b01013dd603485871fd23dd40c4511d83e2028a3c2c30d084a102e39887850815446e835807e9ddf3bbc77a84a91dd53bbe24e84a31ddd446602880bea22f087409981e6a22b19a427e50e181464384120511382720db40f3502d884a083481643db878e065a1cbc2170732060a163c311049a3fe43888fd10ee23edc163839707320f6a09dc1e7027617527fdc2e504963fea888c2230321422e314908aa21f1814886c51b0be1113e227844d0d813f3604883131f99401e048831307aa401a885c12b03620642884c249206e3f14143510786d60e2a882c5070f7d440e01e84a709ba01fc880d029014943fe112818e8ed7198432e469b8e7e1daa349c69b0d261bb287ec0f9007a01f287dc3150e5943e633286eca1ef107420f837307dd104620880f4a1eb0c841139076a1e7089c7b550f182e205e4097838aa1df17ec29b50ed88761222875c67b01e943a60958196a01b088c038900ca1cf0644872c0370921438e12080a521c31c7c3ab4f6b865e3daa86fc525092d437639c8720a1b7197c32e50d9810640f429b50d784460eea86ac4ab0bf6020c869d0030481434622190cf8a4a1242849c7150e721d0c849807ea12b041c0f880452129433626e80a4a12b0b9c84a50cb8bf60902864c5190a91431e34a90c58d221bb2861c36107b1430606f80dd083942fe01c8474a17b0d9c1ed50bb8f7e1daa85cc459029d42de2b0814ea16b0f4c20b50b38846107a858c715010142be804814ca15b10ec24550ab8cc60bfa854c223214f04ac0c74ffb86123fec16150a58f4a14da851c6610dd9428601a8135071a09f284fc7150105427638a807ca13708240f5803f2059426608884f10181425e2218476a12b028c80e82c2a127053c2ca8184a1033f1c03e50738892111c3605065842a1efa82bc32f083d41361af837e8ec709ac3b187749fc703f402382eb1fc50eee095819087670ecc35c83baa0930b8c26a80c081af042c06b4fe3811a3f8a820c08d20e53ee60358fb89fb701ac7ed4fef81f63fba380c06d0e013f561058fd49ec705847b142c181220b0281fc10520ad3f262838fc8a0770c347f25035812640fa815c09320c9401603690049fd314347f44f47811a40aa541ca831e8d1f2e10590808f93082c82047c7841640d23e2c50520911f0e046904c8103019c040407d80ce01f203fc06700fd073604781cc850f01ac14340a7811a029a161c0910585073e04781ce83ab023c0ea448b80da122a051c08d014512ee04984ba891301b4244448f80da123a246c06d0919074604781d0851b01ac146428b80d60a2a0c4c069031106160348184830f01a40c3418380d2060a25cc093097112f604984bc897f024c25f40a5811a0292054c08d01510b1e04882c68983024c26042c581220b120e9c08f03a51c163e387048f671f1c3d947638f8e1d8a39cc7c70e711efe3e4903a8dff1f2437f47bd8f921efa3cec7c90f391e1e3c387c48f6b1e1c3de47af8f0e1eba3c7c7870f1d1e2e3e187b48eb71f0c3ad47038f961c0a3b0c7cb0f151c363e5876080371c3400d47098e12006a382c70500351c0e381801a8dff1bfc00d502d8202)) (q (ReplayFast.packedGroup 6 0xcf42748237014a350a86ecf0f1e8712747834c27a466004c247473b80ea01bc613873b194a12ac92e8f111e8636ac2b785c29e871cec0378071027a070493f4ef7829e3b1e2ae85c28e77309c03a80710e764934708473b984e3d0c07680e900ea1cec2f88dc08e7714d42978c2724e24a0c92b85c30aba066425380db00ea007401f811d249a39f479b856b1c4a354439d81e9017e13b42ea473b80e601d4763803f029e1cec38b90371ff23a641528ef69c4b07c486e4d139a2638940f78d249a2707c40f58d12a4af12ac92b52839e8649c42558c2700ea01c42e58e0f1b7e0674940c6e50ff93d0e07680e924e212ac93f81bf1e85163635486a30b1949fe93884ab01da03a42e58f438be23d0a93ec1a11cdd49ee03a80711bba06746c152798996195a93ac5b30b362252938cc2700de01d49268ccc99bb19a405d84fe997309249184c9f837e15bc2e64c278932128424f852d0a5e14d407680e900e201bc03292710df61a1434b9275184e17c466c8cab198a30d464f85cb0b8615ac0cc81bf0baa307c62d811d041649e465c8cdd061e3f6265cc0eb01d20e5420f8cb8a4f301bc04687d309da3012613c07300e201bc0328c83184e321463985d1061e31f4049843f09721e8c399820b188d49d624f84a1093203b4074806f0be2336466285d70ad6170a938c4990942127c03792711986328c93a85530aee49de0df85caa4c703b40169262a4eb01bc24c84a1093e170c6615273887e12e28e7c211239d49c6016801d08ee499489a526f85661a72936c8271082099c453526b87323f62934cbf1181a2fb40f68c0a97e32fc45f981ef186d2fc60f881eb17e1499e1338634a4cb00b400e866508e9437605290dd029d498e332865f09a5498618c830b195a1a24648525fa4ba3292890c019000e448260ac075182a12842538db4982b01d40378c1709323052923c07100de491a92ec4a1094e3c1292dc02d003a11da92cc1450ad1495e9268f4380ea01bc66c84a11e85495603a80710942383c929c1a11cf50a1681b8711050a1efa724c07500e601bc24f84ab18f5379e6f38c6f034239223f4c7e924a6224c2da8868a4a7167c2d1886a8fd31fcc3f4859b0fe149463b08464a49f01d4038806f19b230d42bf8ccca49b03b407485f0a49732a40d18c2aa48f490c9238c1300e201bc924c19b1855491e0389243248b01bc6265243a48606840d38d5ca48735f40ce8dd88e8b0a343a28188997301c40378c35073232e2920c3fd1f2148fe0ef81fea47b06840d38d628fc720cc3f1523b80ea01c40378dfd194a068473247f98ff21fa424287f0a47317f43f952378e2e1e5c2508489001201fa91acfc7030d48ce1858798a4630c2c7dc47018e020a22917c37307d548b610e922b836e0642914c43b09361222913c96d0b3a25ca912c24924470c6414452218a6e42c685887a8a43f014408680888aeb0094016803300723d2c2ba521d8a06135c90dc4b908ca1e343d052198a4e124290bc0e101be19fa3bac047062a092c17487050eea0b0a90ac30f01fa1cb2909c091011e323c1f28c42a42301a410c8730a41f114c360520d81b6036422280610075482e188828ca41307ec0bc47078c761914126870705111e1e3c38678a40f0f0c2195205805a007437c86150a8611d23f1c7db0fde05243f148339066200c0a2880a9067050c0a088329fcf01c47f35203814207e2900c46123ff186c31751fd8d4215928fdc3c11f3947e622f862e8abf1a942af8632a3eb08040ff8059018147ce26584fc9e1718643174e1f8dd2131427d4e1d86e2056c1c84d798cd202ec1804d6d87fa10a26b5c5c122e535a602e80c49acf3c2c656849d1e29348663a8ea7093a3aa268dce9d1d5619147594d0b86ce0f62684c143108920ae1b3840523b5207e04d80970bb1207634884fc90371b3489f47e788c618ba3f2c66b0de51f866be8d6d03da33b21e5c3cb0fca1f9c415881d0792206c1e787e106ce213c40f8145070133fe3328d6890570d2404a809905fa09841e486e10d9e402441548478d9e1b82416c09501320d4470e480586be2012408c35f0701202604a809704051f963f287e7908e0f3c1e487e7105a0d7c8f48809100b05041c047e5a3d20f243f2880510221fde13390088fcb00bc1e7801f079205bc1718d6f012a00c404b8d1b1a42359c6b58cff1a12066c3f2827d0fee099c6854d21879e0f24017801f02de346c07280e3012a0f542108d209ad70b9c17481f11c3e0a9470c4d67812a025c67082e705d235ac1528d669ad3026c04a854309f5346e04c8d691a3607b40f78d789a3735a404a809919d207ac68d48918b524542429c13d0405213e04d809723dd21162a685990ac90f2e42991f31032213c1b3809b012e17642ed88970bbe152c2a9889123ea20041e5884523ef05241c051f58db606042cc858ea3e7213c1b38095012e0f244228203027a0e028f8c261201147be2a985da9c3b199c1804d69812a026404b8d0d1c3a07c46b451ed8c3618c28f2c095012e34466908d109aff1b3c1cf4d21a3ca35fc0f78d209a23344471151eb8d8a1bb28f4c09523cf025c1004d6f805e038c0cb4d1583e207ac68a4d119ade07c468851e583d607b467751e39f8e060a8f0c05d0181477e34f86a50b19477633686caa3b70afc1ec51d984b6) (ReplayFast.packedGroup 6 0x1be4863861498e319345ea47df85d61f7c3834c5f8fd2006c37c8615049e006c038807518be383c73d81a102023c4492b8c711e6a010c03e807100ea383c73d820b034204040398ec501d603a438b875b048a108c1598ef50f8e10941ca841f1e5131c662f852b08ae12b262fc24f09521fa400d920500ea2f3c8634c0f85d646bc3e1424f80361fa4127882091371f7c82048218df218523efc7df02fe2082440c07500de3294654849f194d1fb66528c2b195231340e39286849f006c12782510fda431a43dc01d22ea212e33386ec8e0f0c2c12482eb2082029c24187210ed20a22127c7e90036093c38387ed0d2218223f6c07500de2d0c59e849b16751dd6039806f06160c2463847078c9a13bc3f4801b0c12093a327c2e705d6317a326c02d003a1b0c23b424f80de01d46668cd9093e093c66a401b8fd2226c00d860500de093e5a290c68037226c127806f1096006c66a8cab093206fc662856f0b91006e12787e91136212c03786070036126432681bf0b82496c651464d8c9a01cc037802d003a302c63c464d871236e4282806f0c9a3224188868124c6331c3838cbe8c9b03ac01586670cbe0b6a0bec029003a1b140be4389a3d600a400e913502e905f6361817480371fa4303889b00de2d04376884b113601bc1278ca710f215bc660843b00e230c462b820b00e631fc075802b003619a433082db05660ab46478c9b18da024412682e5020e013c09384811041006e425889b00de093c65388790ade330421d856d037e01c4618807318fe03b406d8065005a0074440816b071202fc6368c01009e0924046801b199e17442698c430c861934327812519ae1dd4647401b811a10ec032850b09b61fb443d84b902fa006a440c06f005200740b78881181e17440fd8ccf09b63002607c0ed01b600b42ed91f50cc6134a440cf511101221e0ef922e90f306fc2e4486390c621e422f888690974a24037889b00ea01c4617807318f6093c65281bf18a6082c60780eb01d205f40c08db7109636fc42f8231102a0acc1568c9718d20c2c212824919620a1c20e876707a6077c3a681d5187d36fe0378075078632926dbc591226d303e7a887fc913716443f4824f24ae01d4038889b094e12746db85c11b7e38346078e789b7f164403a80710c0a38446078e7c9b6f1274253845700ea36dc3028be1218d36de03a80710052007486e8e0d037e05d40b88e79071207a408081a1041636dc74a489b8fd2093c92b8075005a00746df8605113606fc2e0847724ba3c1a44dc24f0fd2226c2c892809d2f399c2508e649b8339bc2508e709b7f00b400e8dbf181639d26dfc89b00ea01c4014801d020236fc79b8f131c2215bc0df820b02ea05c41c481e91b6e3a626dfc89b0b2212846df8dc10b824a02724d1370ff938261598ef09b83496c5eb90c69b7f3cec6dcc56f24b536de8699036913700b400e889b181715bc23b489b80ea01c444d84a124fa380a44dc89b1c0a0684738489b8c0a38240d08e748fd3495c3f4889b090a224a3f4d257113e01d43f48c0b110a16b42e18f3508c22262605cc0b0b22495c60f4c0ba2fe1fa692b87d9049e03a403a807100de1fa4295925b0ade36b46058ccb1e22383c156810518320acc77a830b1cf6495410587c71faa1fcc82983950a120f3c79490571e891fa6016801d08ee495c12792750fd136c635183809817495c605889e8fd3227c03a8f0f193e1fa26d6c07500e63b147248ec298333a5c2558e948fd3302c7a0424fa4ae093c03a806f182e1fa46de84ab1832307e44f913711253066127807500de305c3f48dbd095636fc60a8c1100de01d460b80711ac2360c607c1a125011fa60378075049e305c6e080711ac21fa43028dbf038606943f885a10ff91fa692b889f11361fa4605c5a111251fa67d2889e849f093c24e92570fd2302c92690c6981712840388d631b5a302c3f981a11b09302e6c783cf056636c46d247e9849e127425184a100e21fa46058db71b8e361491e8c0f1823170492d4c0f80e2358c3f88d9d0ff9302e038806f0c0a35946c381c303421fe23f4d24d1b9a37246dc85858c16094427786ec84a300b400e8474849f01bc60f9285049e1fa42e58c1c849f01bc0398c0f00e230246098c0d250e30743028c1b0a0a042494484850b0a162c1278c1104a2024c0478c190ba2302a608c06f00e6303c18582b31821093e0378073049e303a128c20b1f71093e128824f0d554a267a88894a50f068c2bf87f0a50b01bc60f807103864a1430285c11836496c60a52858b2201c40378c0924ae4a0e449889f1b3b162c36f4c2180e201bc604820b00e6303c03a8c1700ca1a643438c111842367408385130c764a0c2478013002e3f72941c7970f2a3dcc396800f0309495e2f99256a4ff0ab463652758d86431a094c2b31935049e18580650e5648c4381863d0c6e049c09486aa9fdf023c7f752718f3e1d9a92bc73b24ea17f26e5c4e919e5363e1568d8e9b6301cc6cc830b020609240388d6301d2361491e820b0f8e40dc82983950e2236c47e89057051218ec6e548278dca209a926c02d003a1b0c23b8b689c37082c70d5233807a3f4a731cdfb0342398a786ce01034239a2772c4d500ea01cc0388065093a010c7548dfd1cca3b9418c8101041601f438887130e32449438f87831e1a))) (q (q (ReplayFast.packedGroup 6 0x2fe6600849917f52e8664a8499193501ee03c80d7049e006c03a806f00f62fe4629806f17423142637c2b318952e86637860b174216162c286ec98df12640378c5697f301ec03c924480f701ec03c80d7049e006c03a806f041e31bc59b8ca51946144424c843b194e331c66c887b17f133660378065011a03ec93087329877471461d4cc780de01d465280711856161c288879b091e18ec3438cac98df01e4127801b1742177c863817c90f7182c37686e909e621ea2c2c5df0b09309e038806f185a306e24c8c30982b01bc60a8c1a974301bc014801d0d8a1b0c59481bf02e9161637486eb218e184a1c4c07100de2cac6168499218e30c203dc07901ae01d4039806f18f631e424c8c7f00de01cc59890c680f301d4039807900f6129c1c48ba11d850e2603c824f00ea16146138c6f0c160e245de86ec8713182c03a838916d61bb21c4c1bf071131be6138079049e31bc663807524ee360a663c07900ea2ef48634c6f81da309c06d854900f6010c03c824f003601d40328101041e31bc91d86870d3201f478a8ee50e22145418c87d90f7d31be107810101da036c2a4807500e2019493b8d610342331c3438dc30a2a01f438891cd0f7e36ec0468dca984f01ec2538079049e006c2ef807500e23c3c6de8e0d037e08641598ef3184e172a62fc3990f8d309e185810300e201d470680eb01d239e430981a10f8e1bf48298395083e3c9a43cc1a10fd3434c03e458580f6129c03c87e90b0a01d43488dbc8fd301ec25380d700ea1a4486e47d78e2201f22c2c24f037e006c34886e90bbe184c2e544ad85d6029a03dc07901ae093c00d80751e0a36d403d92770bbe05f637c861280f701e4127852b0b2212b203cc0d700e212742c28e630b0a01ec250849d0036144406b807300e205f47028ebb0432161c3eb82ad056601e20bec585093a035c038817d1abe06846c0417d849e1fa43058585033205f486247e98b0a06642e5824e8b0b128424e801b0a22035c127807500e601bc03285850432161c3f490dd1d4e1a1c34c8d671dc618ec0818c271c211fa600d824f01ae12742c280730fd206fc6ca82b31cfa367a3f4c01b049e035c24e85850f6f161c3f8470785663bb22c2c59100e237ec6af81bf25010a161ca8fda80f33a44776824900f211fc91840d7805a007406b84748507161c372889481af1fa412780d70ade21e2093c07300de31fc0848c4681af093c2c284570b2212c43f4801b01ae161409385870432144403982b305060a1427884ed1b3236946e28093087e01e2142c07300ca33dc6738ceb09ce33d4671809303423842141c51109aa049c10c82b30b0e01cc032808d01f20a0c27382ad0e0e36446bd8d8d0f6e068481b828524691c1e07c803d011a01cc03287070342384403e8d8b0e260bac38f80a68e0f01cc0328d770e0e35d23dbc0651af6368c6c681a11fd241ac81b42838f6e3692093c4d500e2358c2788cdf1aaa083c09382b31ab5049e038806f181203e401e80731ab2019438382ad1aad01e6185810300ca384439680790f2a049c247801505061f023dbc0f9007a01cc6cc80650e0e363a385c70b0a75161606b84a100de006c0388c090b0e1354288858500de01c46048219181a042429d87a50f6e17aa2c2c0d700de128400d85f91819035e3f4801b00ea161462f8dbd00ea00b400e8d8308ea01d42ef84d501ae33cc27685d50aa6496a06bc07500e23584663821900ca023406b8c6e998f01cc03a8d97061631be1598da098bf36e41274585849e317c326858498bf093c00d85df01da036c2a484e70b8630662b585d48fd300b400e87e908ed1fb630586ec8fd3093c00d807500e215bc6d58d5d0b0e35f40388d5d00de304c0d081c10fe1093e00d85df00e601c403787ed049e22043f48c190a22331c64e8cd318663204085830b0b0e1f5c156921118de3ef41248287072a0e6465b8c5f1d321832663cc190bbe01bc24f857b0c1e33644494c1980ea01bc2ef80711992332c61785f50afa183c44947e99102177c03a80710fd230642558e0d0afa225430785b31125306603a8dad0bbe01c47a08ef51c1e141c18582ad1832183c73d85f90fb23f523f4c88100e601c428884a309423b2c70a8efb055a08642c381031cfa3a6c3eb8079049248c423f8126849f093c3f48cc6849f01d4039824f17432e84863424f80ea01c4127876d96f2431a127c7ed198e01d41278eef175e49941cdc6950dd9093e6638075049e0694929424f8616331c081801b0432093c2ef876d20a60e541cd8ec50afa1b8444a4ec580ea3ca43088e9981d603a437e841e849f01d46db824f17be431a127cdb7093a093a73ec51100ca08642c387d71c23040c18587bf1fba1c44002807c9b6f36dc6dfc59b0b42227a663c01b1b7e3844663857b1b6d331e03a807100de331a708c06f1686431a6dfc01b0bbe1be43084db7912616cc44a4cd98bee315a663cc2f18a615f42fb88928fdb006c03a807100de0acc3f6807500e201bc6638f111bfa15f40d281c70fe1331e038806f094638042c381c71e1a1fc2440c0751102331c25184a11e31331e78884ab1e1d31c65ee84a7179d317e038806f18b2334c61985f90b0e224a3f4c49d0946093e63890c68037093c62f87e90036331a66bc24d1f7133561338384998f12742518c711957) (ReplayFast.packedGroup 6 0x1a1c34c8d671dc6144c31d830f06723fac33c82e323863b4219bc0db005a007405f847303d2181a17dc02d003a0b1e2738121a2e611ca06bc2ad072101e603a80d71cca01e41598e5a80f3006c03a807101ae377408e80731ca2399409e807924f603a40148ff906161c443b8873f072e39b409081e9058e349468991c503ce39541e991a4858f006c03c80d700ea399409081e900e2377408e813d24f601cc7288ff90e221cfc1cb87190f060c2c08180db003a02f41718429066d048603a80711bba047409e927b00e639447fc87110e263f0438f8103007e053c2ae81211cf20b1c737845d08b2029469282ad1c8a474404987d309d239da163c075005a007423984d509e20294692412180ea00b400e852b094e11dc6e040d7803601e401f807500e601c40d380d7058e0bec31280d1041608346f58e0d1be6129c25584b71ff2380c70787110e263f447e0925b0aba053c00a8121050e35fc44f85c10ff9189603c801b034e040401f807500e601c43128ec31c1a3bcc08e8ff90e221c4c43c873f1f8217cc3e4814f1b7e15742e18f408c4b01e400d81a7020200fc25b87e88c0f15740a742fb858e01e4080801b007e01d403882fb096e0acc3b68dfc896f17cc61f42fb81ae01d41598f0e858f035c03c801b034e040407480db00ea01cc0388029003a07a40f881eb058e3b0c7068d4d1c72082c05e81e705c60f4c25b82fb05ee3a5476f903704920c4482544b7805203a40f383d300e201d470680731d863bcc5bc8ff920a61c447938771238a468c76f42c7803607c40f48079034e040403a80db00e601c4032801d094e1f6c1638dfd1bd6340c70180bf017a13b417182b31c1637cc5bc80930a063fe438887190f7e1e0c220c229066d0b1e01481e901d2006c03c84a70fb6079c0f8807501b601cc00e82c71d5234cc75c80bf017a0acc27684f51d463b0404985030882358c1f28e851d6e0c347ea444185663ff2163c20b003604740f4802900f2129c3ed81eb03e2069c080803f00ea01943038d43056634f45bc8ff920a61c443898d490e7e47143e48d3901220b1c6b087bf0a9e12dc31284408c0f035c03c807500de006c09e80db00e2007405f80bd0cd21fd417d82b3072622045de81c10e8e497437687e30c0e13b460c47f597fa2de406d801d017e02f4334820b094e069c080807509da17446388eeb1e6e1bb43e385f90a0e414c1ca87f51e3a3a643ec4bfd96f2036c00e80bf017a19a407480290416079c0d3810100ea13dc32686ed17fa1fd428485030d0a3cfa5fec09101263b741f290531e492de603a802906160c5c1888ee9238a3b3a3fac20b034e040401f80651fa51f6e0f581e9034e040403a80db00e601c4032801d1a2638b47188dd51c6a02fc10584ed1c6e0acc04985031c5e3fe41858fb08edb082c43c474781ae01e400d81a7027a01d4038806f1e1e070461f87f281af035c10587468e9308143ed474780e201d43b640d780f2006c0d38101007e03b406d80d70a9213543a38749218d1fbe8148ff88e9304f403a80710c9a2de45e78b55040a04740f88e2508c2203a3a3c0ed01b6152403a84f1218e1b0c5e784a90b862f7a06bc0790036069c080803f01ae42743ac40d78be601e400d81a70202090400d807901ae07c40d3813d0d2201c403a8d0316aa01bc30486ed1aa2182c0e187471a9d035e0f481a700ea01bc09e80db00e2007405f84f109e6035c5e78e030c1221ec79b81c31e6a1d1e2be87f081af036c00e80bf09d201d425480d70d622f7c30285d481af036c00e80bf09e204f4038806f10f6070c2bc87ef08c21fd203cc07500de006c0388b3d185e047403c8d5b1996314c0cd820b030a1d0c3ac80d70e8e33245fe80fb0e912ff62f9806f00ea01c4617820b03362cf412081f10e9321ec5fe47478be601bc03a8071185e082c08e819b030a1d0c3ac87490f6a2cf406d801d021209040f481f117fa02fc05e86690dda181c66685070bd5035e037807500e230bc00d807918a6082c08e819b030a1d0c3ac80d71992042461f824103d207c43a38bfc987f17e439d474780de01d40388c2f041604740cd81850e8e1e0c06d801d017a0b8c61f8c97191530fe084806f00ea01c4617820b023a066c0c287430eb21d047f9807318f603a40148091062209347ee90270a5a0f4c12081e703d630fa64bc0db003a02f4171807300ea01bc63d82f7192e0c2c08383389abb07c46ae4d6381b6007417c80bc9ac3024412687029abf01146aec0fb0149356e037807500e230bc0cf8591027a35660e187f080f3006c037807501ae332403c8ccb094a32f409e917324b5305e038806f03861ff203cc06f00ea006c0388c2f00f2066c629407980f21644724407980f217040378075167a305c652c66522c930860f890e2982f01bc03a802d003a11cc4318cbc8b130114127c0fb1c49035e0378075167a431a03cc06f00ea2cf4863806f00ea33240388c2f1b7e314c03c85f90b1201ee36f889e80f336fc39d9137113d006e03a806f0036093c03c807b01ae32946109277182d3086038806f24ee30246068587184206642e54ca581ae01e40378c15966e431a06bc07901ae01d40378c15194a328c24c8ca6982b035c03c8c149aaf01d40378cd998a2315c24c8c52982b305412781bf00f6172a663c49918fd)) (q (ReplayFast.packedGroup 6 0x13a42798b3f07351f4607680db00de15243e985c110f61f5422e8b3a8f970234037875d964e431a141c07901a20a0c03787db17420c2c1408d57020e082c0cc801b023a01943ae8cc1087601343e587d108fe0a2411f8d610e0607a40f88c8f04922fe46b18c6c8fa301bc048808f0fa2323c62186fb078a404421a47cb85060c2c08380eb01d201bc2118425196a1f2c909841c8f9701bc660804d0876082c141811d00ca0a24381824924fd0a263a082890e551d7603c80d1050601bc3ed8ba10616355c083820b0332006c08e80db00ca00a400e84990a0a12dc3ae8423084a32bc3e5824103d207ac61e91c5191202440f8870b17f2135405f475d8616041c105806f00ca00ac12287590eba11fc3a187830122023c1cb833b191230f465782e3232d1dde813877723a91f2e105811d00de01943ac847f0e86024404787cb191230f41ca84168fd304743df87351ded11fe3ac87550e861efc144c48103090a0e039806f198e31e2068c079093a0a2414180d1066e2e1c86340d185060a2403c849d003600fc3128281033201cc0688e4f1a320ab43f880f91c7613541598c0f1c95034614082b305060a24312828100f2006c23f80d101f2040c68e40d18fe2139c26a81990fd203423f8c0ed01b600b400e85490b8211ca068c03f023a019468e80d1055a38fa3f4c03f023a3fe418587110e321e0c19c87e91a4e0ab4049843f23a2345a3f4c11d1ff21c4439f83970e261c7c01f80650052034405282e703d207bc1568e411c7a471470c447f850601e424e801b007e0a040cc811d00ca348c07c80d1055a390a141c28900f2127400d81990c4a0a0403282830eda11fc3f48699066e2eb486347e9820200fc84080ed01b6152426a80650eda047407486790f9211f424086070be21a6469f447f8416040401f8199023a00b400e85f30c0a17043de845908e61354610847f0cf20acc69f44598416047422c87430eb209040f882b31a751ef608083372102116633c8e08866f193422c428382020a2403c849d003600fc0cc8625023a01cc19b86050b820a0c23f8679174a116475e447f82024202141c6250c0a17cc105801b023a01e403982831a623af40f8869b0cf10a0e31286050be6082c2c8801b00f201cc016801d08e6135461082831a6d0cde1058101007e0cdc23f864d218d1d1e04680931a6911fe07680db0a92135403980651a621a1c34c808d1aba3afc750871d0a260c3c3df433781da036c2a4807309e22e7c863428980f2006c01f8625050206643a38289020211fc3de807d094212740398ebb007e047438887130e7e1e747e087c9066e11f424084d509da12e476447bd82021274250803f00ca1db4156807d0e0e01943b684a1007e047438887130e7e3f043e4833708fa13b41598ef91d0e024c8e8476d8416040408e8ff906161c4438a873f1fa21f242428481224d11fe156811d08fe040425080ed01d234b481b87110e7e19e42f88d5288ff040401f811d03e201f43898fc11ded034604680d085131274250803f023a01d403980651b82394c1448d29011a03e41568e4701a30924068903708fa469a144c289055a391a144c0731ca600fc032824904a213b41598e7f1cba024c21f91a71ff10346124808d01f240dc388873f1fa247440c2847f01a20a223a3c5c1093a12843a382b3005a007423b8eec8e8f06642e082ad020600fc03e87111fa21cfc08e807324b6128424e8ebb1ce23a4418587c90492121414446258e8e189400d819d027a305a3a3c62500f2128c37246258036189403c819f0afe04f4038806f1ab1189600d8079027a01c4037862503861d1c24087f08e8f1894037801b027a01c40e187cd18b201cc640828100f21d1c1ca8399196e082c039806f1902047407680e900ca0acc64e830b020e1cbc7ee875b0b0e493c2f880eb01d217cc3b647478f9a082c037811d00ca1ef47ec81070e8d1f6e15982808f7b01cc0378c8106161d1e1598c9c8c4b01bc00d819b18b10a0600d813d248e0a0217dc5c10fe10a0617d806f0c4a329c03c8505003601c4615811d00e631d409e80eb01d201940e08c4d0f9a082c08484b70e8e1d0c1cb87cb030a32841ca847d05021cbc3ad876da1660912140c7cd00de01c4615811d00e631d4032830b05023244382804b0552318a3a3c06f00e230ac105807318ea019401487590e5a090418b831103d207ac6508c3b190d189603782fb1829181e022808d023a082c6ae80fb0e421c743a187050f7e0a040c14459a4ca03b406d84f122ca152217dc2fb0202040c72b869900ea0bec0808e9685f7006c01f807d08b21c4439f8713003600fc03c84a3027a01cc038806f00ca07043e687470c4a39a47008eaf05f61f2c105811d1e2e142c21f86068e8f01bc00d813d00e207043e687110e7e1c4c03c84a1007e01cc0328e671bfe3ab43e5820b023a061423e84810c0f181c381462580de006c09e807103821934389871f00f2128401f84a301da036c93287ed0a92135427887470c4a177c91c47479bb23574680462580de006c09e807103821f34388873f00f204743128e6b0cf308642c381848c4b006c08e87110e7e1c4c01f807900e601943e487cb041611f42c384810e063ac4303c2810f7d116603c849d00e63a9c2508f070e321e0c38887bd1fa203ac03a806f0056) (q (ReplayFast.packedGroup 6 0x3446f684ed0566384c6fa850b087e3fe4388879d097103b607680db005a00742a4847501a10736037807b00e2049c2c881cd186212dc60f41cd80de01c459590c6824f01ec03c8127039a1274128860b21890946038864d16ed0736093807100de01ec03c8b2b0fda49941c441278b2201c4037807b050201e4016801d01a207341598c29024e11d427a8669055a2fbc61282eb104d049e03d8079024e03420e6c07900f603442c88071003604f4016801d0942377c91e8101073601ec03c807109420a043fe81cd056637d20e6c07b00e201e425080731bda0a0418582ad1bca3d3488440d180e2309c24e84a11c0901ee03c807501a2073424e807b1b820a0403c81cd093a1284068807b00e63aec00d819d00ca1db4383407b80f618942e5807b003607340ce87cd00f2127401f80d10c4a0474140807300ca17cc302825102020a0c75e876d0f7a1162141c01b039a067403c807b0f6d094603980651cea393c10c85110b0e0acc7088e58839b034403d8625003607340cd85cb0b921b0c6ab806f0c1618142c28c5a81a30734312859101a2115c00d819d0961073603d87f900f104a60228c2081a3006c068819b00f618943fe84b70fe601e42c8802d003a11dc6ce82fa81a301ec31285cb01a201e4016801d08ea01bc2508bf309ea049e326916481d31d9c14340d180f21414250852b00f6006c14080eb00de00ac04e804501fe034462a84d904a213ec334866105b60acc62582ad00de01943ba864f1135034600d8079050201ec02280d104a2135407f84a105660ab40378c4b00e6311c04e8065188a0c143ef40d1805a0074275847480f701e400d82810c4a03440e6828302521414295807300de01ec0938c4718fa12dc04980e9056631ca074c06f00e6311c1058199023a00a407481851fba1d0c18687750eb231dc12081e903d6471461c40e980de01cc07680e90b0e320c60885f080f707343128c1100f5093e3d7853a80f701e400d82810c4a03440e68283025214140cc811d00de01ec62a8093049e1cec29a82190b0e3f741858c6e849f189403c8591250501ee00d80790502189406881cd050604a425b88930b1601e400d82810c4a03440e682830252164425b807a82530664037802d003a11dc23a85c109aa093c1cb847f199e315c144810702510a2608e806f0252082c21f850b01260194144447f833200b400e84770b82093c1cb847509aa04740378065066e2ffc5f980930a1610fc159820b17ee041c144c30b051211f63cf84b8872f01cc0378c7f066e2fd2127c01d005a11d426a84770aba0474039806f008a0e5c1278c46872f027400e802d08ea135407680e900de01941cb8c5718aa142c21f847f0566312c8e5847d043217c462d447f86160c64625868f18b911f60328397008a0274046811d00de00a47ec828907321c7c6b08c4f014a31240f491c517e10e5e022808d023a082c07d83971ab90a0e0e6802d003a11d43ed8282872f1c8438f87430512061406a847d0c0d0a0e0e684ed0c4a0a0c068806f005a00741cb808d18022fcc25b87d90737170423b4397839a13b426a8625050603441408079003601bc1cb8c5718962fcc282810b073608641088c5b0ba230da1cdc04500de01cc623830b00ca4104175881c872f073427684d50c4a0a0c06881990036047403c807300de0194105839718022fd45fb8505021212dc18587d308fe161c1208c050ba22fc21cbc20b01a2066400d811d00f201cc0378065008a07c407d8d5f18421c7c25b828918fe0c2c64d428389ce1fc20e6c0d10c4a066400d811d00f203b406d807300de01943ed8283073607341cb820b0f96152426a84e90eba31e464a8bfb0616041c0f88d5f0e3e0a223aec0ed01b6152427484d5041604740378065087601343ae80d50196144c144871f1aba1a1c603475d81da036c2a484e900de1d7407680db0a921354105807300de01940f880fb0c0e1fa4639830f0d0e32123e5c19907360e5c08e85f30c0a17043e5843b009a218c105806f09aa13a43e880cb0a22308460247d180e601bc03287d118e6181c5fb47d184160474039806f020e30845fa87d118091f2e105807300de31e464a8cc50616041c2c385111fb90e5e0378b2d218d073603c862501a20a0c1cd87db0502066400d811d00e601bc03281cd0f96142c21f839718f2314464a8caf0616082c083926a872f0474039806f00ca01343fa8c47189e0e5c3a08703049220761568c448feb013408e807300de01943fa8c9318e60e5c3a0870304920ab463047f58416013408e813d00e601bc03281070fea31dc212830d08fe09142f9916f0b851fd6083820b023a01bc032830b0e5a3f64382839904920ab463247cb80e601bc0328c5518fa3264659820b020e0c2c1cc8fd90a261a1c66841cd80f21894068828307361f6c0cc801b023a03ac039806f00ca00ac3e58c5518fa32fc64c820b08760134083830b05121d3438f87031ac209246468c6b0fea465c16c8c4107a607ac0e647f585c60be488e8bfe8fa7082c0838fdc8f9701e431280d105060e6c3ed8199003603b406d87cb0fa61f5640e85488fa71704863806f0dd62cec27e88628f97142c08e807300de1f2c302887b168a2cb45988b350fa308642c3810706163f723e5d2750b8513ce36185c287371f2c049806f0fa2) (ReplayFast.packedGroup 6 0x12cc44c80d0969709841c24a779ea22c7a44ec6a723ed226644e912911311ab680c8a788c0744a453b8a470d5a2a7a032c80f0c0601924eac593162924be0a483848c071a543014837906e1592494c5a922b120c600d883091e3169c2d48ad0911b169c2d48ad4906716a42c988948c07180c27f84c7106520ee8048a80906f1a94325483391ca11da403c23311e11f8e80c8a808c0713fc26184c70c05181e038806f03861f8c61c4603813611dc00e806300e631221dec23703e5019640784c3098e026c26a806511ca20ec2738607228e22ec62388e51172445c0e58b4b057614ac301825905c61bb435984910b860ef41a68305055e0ab444681c3106620dc31288068c0724bc4f089d5140608dc2d986028c0f0194472883b09ce130c40784c709aa451c45d852b11ca22e404d8c47222e174c5a589291146096437684910b862f545b88b5917be2e8c5f48b7d171e0514036843b0a22181a494c09b11ca30ec61b8b291876180c11b8929126224ac1fc8461178d2d2e1a8843496534764170862b01d61b0409c803a84b3096419282e0911b2d245ae806911192396011802105c203bc0f348bb81be0374170803503cd22e609681769147169c2d48593158920ee40784ff098e11da41bc60b120e16744804833828240644724807917622dc45c86ad87ea403a326c3f9201d019640784c3098e0aec04d82e303ca0f9c1f282cd0dda0194068cc4900eb00ec03a811704ee0c1203ac4ff00c601ce1a5830480cb1ab425984d5003a01c40398177077a1934273883701a201d4039806f00ca201c44688330292006c41d488d96e62d9c5b48b6116d62ca410d8049062e144407c9040900f01cc0388b5316922d2c5a781490732201a326c64d09fd034644680d122b120ee039807100de228c4038b3916620e645954837906e44a441d480f8396130c26382bb013612cc04e84e9017202cc407880d1892312c62791411275313e80c8a689277406449d4c4b941644a45064c498592078c07a480d906a20348a08884901f0bdc04e880f03960aec2598c4b0df63124894896322562a42625d0510d3931264b3912b1525311e19391c5043e00a407a4c4593fa44a45004c399b0e371c2fc8dcc901f02744078c38987f1594409c6a90701203e0e582bb0966203c8a09019127e44a449e480f83960aec04d84b30592078c07a8813228244a44074813a282204a61ed159155530e617b85d303960aec2598c3d006a0794170832918721a7261ac591186a17d42fd8e730ac2362261acc351e7617dc7384c39987630e461f8c438c961a9c30d83df139530f617b809d20a21a7437381cb0576026c25986fb187a00ec8ec82cd0d8e30ec61c8c3f0dbe3106325861b142930fe1ee89cc987b200c895882e9877169c2d489ec98731bec61bd15913b930d62b08dc90bee3612618c5a90b562352615c2370c05309e0829220984b018c23a4c2181f6438260fc225032d30661098fcc982f041486a4c158426401a608c12b214105460268150825303ec0944c0f820a48da603c43d2439301604692149803117c7854bff82160cf25fec10121212fee10c8f7497f30c2484a4585812a1612140c663050112b602384ac97ef08540ea4bf581fe43325f9c04522392fc607f910297df069c84d42c186260b025d2c1091f912e86083903a973f143c81a4b798a1640aa574c3152009247e0368fe8914700f47a343978a060e5a128c10f04a1226e0228d5c91271bec8c44883826648b2440c22720ad1f0e07c87c290f70db41f4487982ba47ea431c3251ead1f7e05f805d0fbd030e333865f0cca212c43180e10fe6030a431c6670cbe199442584d30fe60094062484b8fb2207406047758cbe1dd241ec05b04f920e62698553104f11142bb482389a600e4228915b05bd207601180250ffb0b6c07984d28ff318ec38047f583be17623f9c1df0fe3175c35f83ee8fdf023c04890188fbf01648b747d981be038416d803909a51dd63ba808d01221f7c3ec847911451fa6294832901e91f7e0498091115e1f6e310864a8fb3199c41147d188c6138a3e6c13d07091f2e0ef847e8f7b0dcc1da47b78da61bc23bac65f107a44bc41c41518ac205423b6c36d07d51d760ca90e903911d2608880c28e770b943be4701a2421c02383c24d2415193e23191b68c4b490c654460ba48630ac92181a31899162e8c586310c362ba217ac3ef05ea3de22c2c06f021a3daa27ac249062e0a1a275c10d223112de029812b036205c2258c91d1242118c48f447f8aa6175a22cc22102f10e6e37d869c872f10f426b84b887130fbc210433784b23e1217dc6610c4e132432b42898df2212a141c03f23550a0616882fe84a30bdc0e6c05d0179049e2cc859f0b4a2bea076c0570111034606888850b3a220a068c5a90b2e224a03dc35f0d5501e631d92228037034403d8079003601c407684a3093a381c03784a11c2a0cdc683813d038637840f881a70e9103b6038806f027a30cc24f849b186230b49328db701da30d42bd889500e201bc61985b91ab103b6038806f16561822068c07100de01ec03c80d11846127412890c7094201c46ef40d1824e01c403d828100f2006c03981cd007e127425081a704a203b426a80d1218e37b468282b31aba1fbc6fa40d181da127412890c709aa069c250807100e6))))) (q (q (q (ReplayFast.packedGroup 6 0xfcc6284c97942a27dc625c46309c6312c8db4c95822202fa63bc61b0fcd3146198842a9897098404e8302988f098417f4c438cda3eea61cc5170a461a7261ac55b03ca175a4b6c59712d92dc628b84d296bb02741824b2989c6027418282610c692bf650987db1421204e40985668c0f0aec259860715fa44a45ac4b098b422ae257ecaff127b1f6c57e4607927a0aec00e80650966181c8948b0918b6260c5768b150292118c8bc4b09a252298c0a4915115da118c2b44a63a2b2260a303c93d003a019425986070df24084531814912fe2a4689b896c94c745447cf8b108c0f29b415d8a630c0e29e663b8b1894db2c8c5878a6d12f9298e15d8a7914c62c645b88b1094f330e44b94a638292454249ec4b3003a0aec6228c410d3e284c50389f518a222262a6888588c6158a34fd1290c96281434f913e90af17842ff480d8896147c269480b8d7e0faa303c5a90b2e2c2c8948b0880cb077c2eb87f10ab6114416684d31ede02d4100401d80ca1fcc00e40eb8b2e25aa00ec0650fe2078c0f281cb0986131c04d893d07be00740758885139903ae04d80eb0c0e215c4058a631065181e04d905d14c20bfc12a826107d20fcc8f689631f262a42075c8891399007603287f103c624f41ef81cb14f2007407588b91066027427684e9101a30d459483e90c0e107a419c34d0601181e419807100de181c2e383c703812ca63f8801d11721acc59484e90d260c02594c5c30c0d29e604d806509861fc40f181e5098e2732531c09d2255298682e803b13b302e418049cda0ba0bfc18080b904de00ea49ec4c322a60d44359830107d213a420780d18cfe0342486c08f011a4502472c4e722fd231611b8231121922ee04d8f4b0ae215cc2228159007522767fa89ea904f026c01d816f104d201e403894490eb03c420f486f846e23123f1c59b1629180e04d85710ae6111483d41e1a2b22c7a03ac09b0aa6131c26185d710de078405d81dd03b2180c03a8b5c8c0711bc8a641e18aa6175c43791170136130c45d8c4711ca276412c81cb098e1b0c15d84b322a61f8c01a81e1025a0b8482f85770652139c276869d0df20c1413082ad07662ca4363889d10ea44a449e860290eb21d441d47e38d86454c2a985d710de026c47281cb098e0aec2598b5d23b21b1c89a86f9113a1f8c89489cd1ea22c624e6d129127b24f47d58a60927b406449e47e38fc621d643a9019139922762598c4b18862272530d01914c127367fa8a78913b276c44e89cc90eb4064531486f8986131c15d809b096621bc44a401b803621d2437c8712252006c4374871803621c2649c2f905ee0ae2624c13d077922560f282cd0aa6312401d80b308de13fc2bb81171129324610f841c991f04f480d4c8d806e00940ba4c4198822862645c3f907b132262cb85a91611321e1f986f495e316745784c85857644a2641c54319031be43064c7d8fb644a45904c778b262c42639c34d060931c636a83fd0de531be22b91fe98d7072c1004c658fb625ea631cf51130531867a88a8098bb052480d4c5b8b2e16b45614c578b5231562cb8b0a98a3165c5034c39a252192c61c897e989f36c43704c398d3e459a5d1c23703f12e3e1ae83ea96fb16742d98ab096a7018c23b4a99846e17fa539c10b208929b62a68b52869714fc291839a80cb0d2c032493da25229f21a5c0bb040224f426184c703ba07641a549cb8eba071a1a5c0bb13960d2c18249cb8136272a1a5c9d90696417a4ecc02b01d60b824e5c25304ee2d7249ec0bb1277077c100489580be0c1203ac02b04a64174182406580ca175c3588075112a0aec259893b127a1bb437c912913962c0457b86e38d9a1b8a4e5d12915e124f68a982bb14da2df4549493b857612cc622489580ca01d42eb86b10a9622544e59153057612cc37686f9225224f44ec893b12e62d4c58c493b8df2276415d8a73029224ea539d15f202a29a61fc8a7c93b325b45888a69161124f654c894516e22a7a49dc93d07f224ea4e5c6ed0df61be415d84b32252312c4e589d9140a24fe1fc90149277430c49e489580ca175c2a5807512763d6415d86fb0df222545398b7d127e2d4c5404b7d87f2430a5b8c14923192d7617080eb007529ce53983f916b9225655089491536164c44a4891829222425aed0c314e524ee49d8a0d0df23d5249dca070da6164c36f8a18913b0fe444e40758bae156c35f86b10a960fac376893b0df201d25accf51160d2d4e0a4915e949325bc40d8982948f3d4458a4075859a0b2415d807490cf052440840758986026c263807507e612cc433887d082a29248948a4715e2405457b4a4796b22c245238b5316312d665a78a69202a25b25a7d015162129265248af9202a2bca524cb4f16162c7c5248b538b2e3d325a7c86b14d240544b74a698b5222560a4856490d7405458a486787e6006c433801b10d620cc8ac90151129272640d8a069277175c35886ed0d7e0fac15d86f912760fcc259912914164054502493b87e6283444ed015140d019603283df8df20f7a407c5910ad2158c0a4854d12dd1ab60a4864b01b71a9c1c0407581b602cc03a43df8a86184a068c351073501960e582bb0966203c03280d107be1ab449d90190c96227453443df89660aec4e48a0d0c961a9c1ef4899803621aa068c2cd03ca130c26382bb0136) (ReplayFast.packedGroup 6 0x206e33289f31262028433289f30966206a3b1c01d0cce1994205801d0cce12cc1e986651236262c3b1898688171ab43f9406587e63e8200ec0650816007448e86f90a8618342c8895b22b2280a49ecaf115ed247600e8065127a256c48e89e1160d24764ad89a91ea224724d4c9b1135616744d4495b92b64564583495b92b6456448e495ba2b226c249ec9fb14064564494c59d13f11ff636a83fd20250fc62cb85ad157901961f8801d00ca1ff437c8aa512fe256c4c147fd80ca0fc4494898303be175c58a87fd163d24a603283f1003a12cc494893d12b525ae80a8a0892b724dc34f8926925325fc0ef85d716222c643fec6bf0da6178464383ea80cb0fc420587fd112224a40ef81ff027a0192494c92912ed1ff61f8840b0ffa22462a186f912b51ff625987fd112224f664287f291231b942cb85a912d51ff63fe81df191228340ff43f18816007449e83f111222c8c4e289e784ce24ba448c149112245442c8859719062c2a4e4c35707350fc600e840b127a05244e483f119aa279a1f8c3f10292229e4088a4c87e3052425988a722520aec8c883f119aa266a1f8c37307e2279e90089a0914f0524261809b13ce27a45538b29081a078c453835b086927a61b984b313820fc60a4838507021a9c32582bb05d20b948a0842703960fcc1f849e78df22c648c68b10939324f40a48c4e927b24f44e48a1893bf19b450b496d86b241c249ec4b3127a3eec336920113d1256e7d6860c927b12cc3f38a109243099c1bf44b18db21b82205c40b0fe612c4490896709661f9c4b24921803a12c449089af15ae02842598aff09c6117c55c492189620074490492d80b60312490cf51140626c448ecb010d3f099c8f644b188161fcc00e869f125a256c00e840b0fe61a7c49684b3123a12c4259895d0fa225fa258c921096247fa48ec7f3127a24724b1c267209924f649e87d112da1b9249ec95704ce33543728561236d24763f9891d18ee2482496c91b096624d449689310fa3118c89484e305d2193a34fc01d0d3e24f42598963029212cc4d28aed01421f44271845d159d26ce228920e934b26944df84630ace15344d94963829207a44b189df0142138c2318a6c93bf33545724963829226944df84630ad2165c4d9493d896627ba49dc7e713851a7e34f840b003a3d4449d8149096624f44b180a118ee450427081f9039614ac2eb86130a9615942fd8b1892c73354573493d82921be437d87f1039645040508a8f077a2b8a49dc9a718ee2702425c1490dbe0e142d6826715591f9e310866d0c8d1a7e34f801d1096186c3f389f6909712cc4f9898b0142206e271845d13cd1d8e3b191288d3f12cc34f83d31036212c3b1c4631f760c54271864f0142027c1258763233d212e40d8837a402277a40dc81b14091ab6425893a8817007420586ad16b20aec2599129109624ec4b146ad8816007415d893d106e0aec25986ac927b12cc15d840b188920de4d78ad714922bfa356d1291279102e41b86fb154a102c00e86ad15fb24d44adc92512b625f413384630c692a960ef89fd8dda1ac42eb46ad857612cc35647fd925225ca356c6ed0d62175c0ef912918c9102e41b801d0ffa207415d81e902ee102c4fe8aa5057612cc35649fd896627bc259912915f9102e37d82bb096627f40a4884b066e20342054b2986e610341f5440b88460f4c37686b116d62d845b98b490bae01b4288808d03960f940f98b671022083c07d8317081527f634f89ee906f007442582bb096620dc4fe8c7d13062bb459181df0406118c2eb813d0a96159a584c6211641283609e915093fb28343724837857612cc4fe8837155644a45534837803a27f43fe881d03d205dc15d84b3188220dc552c9c515da29245914837954a052415d84b322522c6437c9021106d2bce9018ae6954b08dc25982bb225205244258ce3138202845734a4984ce028417849fd93fa05248a88a0d8b5a165c15d84b318b644a455f49fd857612cc34f8c5b22b11ff601a80370ff927be4c68a1313ea118c4f1c0a109c5275602d80be92bf16744af401d803a27545ac49e196122bca4edc9690d921b7c4af85a11299275600e84b31ea22c047dd88698cda2c1242dc237085610b41ae8331188e0dfa419c9ef13fa186c8fc89e0901f32641c14607869a0bfa068c33105fd019662b9150803b181c00e806513aa20cc06888691491034600e80650c0e034404d84b313b6216c5468aa10df21fc40f18aa508c62ca482e880f0a2e1832434c065187212cc4f191650fe21acc0f183e907e628340a4886916462bb42318fa11651283650989f508c60d3459449e3963e28340a48c5522a120ce4ea801d00ca181c259883313c61be462590210dc9278e62889789067007430387f10396278c8a0809d106521a637c91510b22165c2d6860d0a2e151c434887c93c712cc64b91590b2e16b44f149d5803a019430380d113a930e606f80f30686134c1808025017d034637d835118720bfc180805b017e037c08880d0885708dc1f783e903960fcc895842b013a0cc41804cb388c6326e0a4881299331aa42b34c5181d61b924eac01d00ca31444948b2314322bb44c1814908c627542b44c518c0e007403284b312523144625c97f18962572628cc51154e312c5474c51846e325c0a483bd03f2072c04e83ed0602)) (q (ReplayFast.packedGroup 6 0x138454d482f88362c6a413c01d00ea1f2c2a985d70396078425987e3104e2bb44c18aab0e1e2712413c4b3003a01d42a987cb0bae072c0f087e322b216442ce9173027a25bc1de81f7151a02844cc47e395c225dc2f189b883c301d400e85530bae21c426184c7013629dc0f084ed104e1f8c44e8a188fc7115c41788330fc62b52419c59d0b662b0a417d1591646499c4e248278cca078c82e88950601078600e80750f96154c2eb81e10aa615dc33284ff013a15c42c8813d039607dc53141e1803a01d43b187cb11ca164429581e114c630ac61e481d866e0fa205bc0b708de13fa40ac3ef07d60c9c16d47d18aee057c2e547638d861a5e33291528c0714bc2fe44e387da0aec32544e1846e10b2205c6bd07d101d600e86c30966154c3e585d7039601d48a986670cca3d44205893713ee178c4c7440b9ea200742a980750d86454c33387cb09661384493897f04ce186c894840b05760d7c8c8893889c33d4400e807509c21b0c8a98667096624ea270c01d00ea3d4434f84e088170e0c205863289c3154c2eb86c322a6199433381cb13822b9c05084e3122a2b9c259845115a2170427044e3828207da270cb190a5e1382228c5530ae245cc222806108e901d600e87cb00ea154c61a85d70c061f4440a84e30ec6114425985530bae0f7c26a81cb07a620744dd82670aa61a5a40ecfbb22520c5489583bd027a051c2b985770b22115c61591b701fe099c8cf901d014d138e00e87cb00ea154c61a85d70c061f443b1881500ea180c259881d151e266c05084e308be2a2240ec01d0aa61f2c61a85d7005a205403a8603096620744dd8ae30142138c22f8acc903b154c2eb81cb1235205600e87cb00ea154c61a85d70c06270440a83df154e1f2c4bf85530bae072c58c8237077a04f42b98b110b22215a40acaa712fe072c0168ae70e1e2c623e8c1cb0966263c3e883df126e28544ee8a0f188208dc0f981f5027a0ba42bb880388ae46da3e8c93713ba072c01689f7141e1c3e050912a8d2f46dc20583848c0701d400e86030d2e1f4400e87cb0aa6200c8ac841b0b2215c422b870f236d200e4a98a910b2216cc4728c8112e51f463e88827150e3fd41ef8a9e8fa3154c259881d07be154c2eb81cb0fa207dc1de8385070226dc35382e90c951a5e00e87cb0aa6175c61a802d0d2e209c9138a908d2f01d4259801d0aa6175c0e587cb186a00b434b881d1516178c4cb4697803a209c2a985d7039612cc34b8adf0bc626da34bc5530bae072c4014603803a154c3e58603103a24c2301c075003a1f2c2a985d7186a180c34b89d1102a22444eb48158b6630da34bc697102a209e2a9881d9f5a31bc2b8481594161be42a1860d0b82233c7a78a048d2f154c2eb81cb077a04f42b985770b22115c8ff8fa51421180e0e584b3005a1a5c3018803877a1f4609e8fad0ae5180e4e985e3130900b63e884d3007200b401288270b82180a34bc98913e2178e05084e303ee102e22b813d0aed01d634b840b0986131c333801d0d8645942a985d703c630d43e5809b00ea178c40a8aa710be200a40ac09b103a20bc4bf88151005207604d889f1632200e82e881c8bc7199c42089dd141e178c49b46978816130c2638667003a154c2eb81e3039630d43e58075100620cc33386c30dda20d434b881d8cce207241bc37308260fa241ac667013621644e648338cce1b0c26191650aa6175c0f187cb106620bc8ac85b30b3a253a419c667013645642c8857109da226482e8300905f199c42d48038986131c333809b100620bc4e648038986131c333809b1066200c4e648338cce1b0c2619165013620cc41a8a0b20ba207617f826123d917962c888368bc729841bc842a8817199c00e86c322ca154c2eb81cb0f9612cc205881d0bc62a9c7dd866d1551178e2a984b3120a247448d893912fe205c92085e50bc20d7c1fe86d51efe186c89485e30d560e041cf84290622048c0cd823d1fb9247658c8a4b225241341fe82bb04c20344213491b846e0ef409e85730b2217fc2f08b111f761bbc214490589660dcc63e82bb109610ac3f3898090971f9c58e481d8816207400e4837827a45ca419c6c90dbe16446249172903b199c3648c350f96154c36f85910ae245cc222813d00c2134c1c28f6f01c2098416687df0605102e2598f510815206e1fe84268fb7107c1f447d18a2e05f23b1c9270d3e25fa228c69f1335102e50a89df1f750bce33686d10de1030e16d83e8803b030c00e86650cce1ba4259840b08a21d8c56b8967135e028457f826705e20bcc27082bb066214ac3f881cb03ee24140be8af9225644f454947639ea2114400e80c316021a7c33389b088a3007433280c310662802061c01d0cca199c259840b01862bf4332866708a227bc0a48cd502922692228cae5142626fc050814909c22c3c295918d02fa2c5a061c4b3103620dc3e8801d0cce199420580c309661f9c4bd40c3906e1d8c40d801d0cce199420580c30eea02840a48c35096645040e584e103f2175c3f882090212114415d8337103a134c3ed82ef05e205dc2808cb919cd20de00e86670cca102c41b866512ae12cc6218958906f1d8c40d801d0cca279c57386c91095206e00e84b3103631dc33286671886268a40dc6670fce26f23b1c763003a199c332840b0966206c3e88665106d) (ReplayFast.packedGroup 6 0x263c4208a0911aa271c4f689f70302117c2a981df0f9648fc4be85ed13f247d410081d70ade0de41ad87d9107a378c6f882e51bdd0f46372896f005624d44f986bf06f20dcc2b9815f02d209f41e88e8b24da22ec4fcc1df0bb527ce01586c300ea1be487c897d80ea154c0ef897c93bf099c1c2837f027a1a9c4ef8578926b48fc49a802b03be15b41b980750d861be487c897d902a00e43e591810bb524d691f897d005601d436186f921f205a40ef884f126925f64be802b00ea1b0c37c90f913de0f8c8fa497d805601d436186f921f2077c4be4935840224d47c649ef81be037420f49d79386099c50b499789ae309a4c5c443092921f62a0854710f925be01580d786da035a4b5c6fd123b103490343c98792455a12fc2f1071500ae03a802b0d7e1acc1bd836d0df243e4376825f1239217e231896a84bf077c2ed926323d21be40ef915b0bde17b48fa89a510be151c12f491d80ea1acc37c90f9123924d606f80c0923b0dcc35f807503be456c2ed85ef013625bc06f91f49047407c29d46ad9a963a4a12fd1390c2900ae015825f03be01d437e8f79102a0fbc0ff82010046471c8ba84370c2a06fc7bb893484bf077c1f7882312f601d437c825f00ea077c40a802303fe0fbc19b8039126a1ab42f689970c2a134c0d981bf0bb61adc1dc482380ea03c42f788230fe9075e0eb891c8057199403a86f903be262c0158814939b1b4c36a8a449317077c55283eb07de3e242f685ef235925ae2308aae92af099c8db485f8df60d6c21b407590be255c03a490983be0faa435c46d0aed20be3d7875e904f0f0c8b447f184ce1a8e1c2837f027a1a9c4ef857681af05ac06b42f184e209e401d425f83be27e203ac07504be1afc591915b0bbe0bcc590425f80ea2c640ef83eb07e62d3a03ac07513761fc4507826723da2c7a03ac07504be271430d81df1652264c4e689b50a9617844f9425f84be0bc234fc3cf22ad0bc603a87f103be2ca41f583f30d3e2864528826705e11a7e0ef83ef05760fac1f9869f13ae44a435184b313dd1a7e0ef83eb07e625aa03ac07504bf1afc4e6407583be0fac1f9886b03be0fbc1f583f30d3e01d435681ff0bbe04f480a8add08c61bd4350856680eb1fc448481df07d60fbc15d881504ba0cdc1f98f791f1201d420a825f09861fd42ef89b90cda3e5c58940759212077c4bd882f00ea17623f8c8270fe1212e33284fe8fe30db40ef8f791ee20efc3f8836d03be2c7c484897b105e1764259884a8fe31fc4413c36d104d1fc64c587f093f33de41df8f70931721e40ef876d07e640544c58f9512151fc61b6890903be1db41f7897b07e60aec41785d9096644a44fc469f93621a7c5028a0312c628fc0ef8b2885e3077c36a835f05e21bd415d85df0fe128161b6869f104f077c7bc8f768d3f2bec4138a0313621a7c583482786da077c3b683f3104d280680f853693f71e7438e49f9955610a411d898712311dde184877693eb042c1878fb2904f2a54214823b130e241a40ec1cb104d1ef61b9881d0f7927ce36a8f910d560fcc5c749f1839607fa4f7c7f513d3177c37a49e5a332064c01a89e186f62052444c593111116ae2d58145187d277e22b863293af099c17849d39b621bd24e8d1d710291ab60ef86ad0bb127360ef915b0bb6247446749bf84ce26f61bf86a70c6126e630d8648936f077c8f749af828a20424d4c44f092126960ff89a38402266602c8174932f45d4100498d919e176a4c5d0151539035e06b838c931303c42a44987879a461a4c2cfc10f2525f64bd80dd23e925ee1f7918307d524d6011803512690cd619a83330e5d25be20f8f8c92cf1484269495b88ba3df24acc14511f9255e1f891589277292c2d38a38926b05d40ff4931960e47745824929925227b450785a7140524a64988c3b125124c64f285ad13f5249651e85ad146d2476071882e9237146c26184f691f7025c013889e87e30fc44518b7d11f5241644883e884bf00ac12f82d301e9006e7a8801a824f0fc44518899120e049c57a43f192360fc4482491b95de2bec2d08ab29213025c0188814920b2b342ca8b0c91f72bd42cd8aba91cb06441d947d18fa215c2467c5210be1227e1f583ed0132224244ec09701320fb244cc5b70b3a16cc47c4895912a16942dc8abc912b23ec2d0890891230de41bd803a90e31b343678a4090bf154c42787cb03be176c290882f0be1216e22284d290b3166c2ff48538bc2166c2fe46cb8c4219b48c986ca8f6f17843db4835827a2d2a419cf5115c520be07782271f190e0e7a88afa85e30e0c178809d10a5209e09e81fe8fc702845d147df8bc217f22f1c3f3245d1386175838489bf1b3437041e180b202f2016d1591431007600e86c303c21be42a985d7186a1f2c87c802c83c300742a985d703961f2c03a86c30966078427091530cce137c49a89f50bc6263226fc5530bae1b0c8a9866703961f2c25987e309be2bb44c185e31389137e36191530cce1f2c26f897d124a1b2413386df0b221f348b944df8aa6175c0e584b322b216442ce91730ae204f422b8adb03e617ec26f44e180ea00743e581e10aa6175c0e588270cce1384576898315562c7c1de813d22e61644615852f15a913862a98c350f9620bc8ac85910b3a45cc2b88061088a134c0708f6f0fbe0b34180833112de))) (q (q (ReplayFast.packedGroup 6 0x29e653c8b0091e32b1c4788ab49ba71b0c84b4dcd91aa099c48a4dcb92d2051449b4dc98d861b145828149142d371e50481451215371648b8145142d34660268d1890f70bfc032887a81a30fd47a48427057603421dcc3b50772088c56d81909b87176c22c85d49b7f0b341f74dbd804642fa6ddc103206d36e602c80c49b6f132c3fa4c278442309a1b1c3630701090e2fc82429b6b019c08183090e5d367e212830d1fc531260288c489a1f016c8ba4d0b80c215c252dc4051a15116e52d8d9f1a1d09b6175801900121d9c38f870d095a09b430e845b0c5d36c609681310bad36b61df91069b57150c27b4a5b83e2343a509c6b7142528be52d8405145d1fe628987f89b4b15fc6374da381f202026d0c20d02121cca6c1c32905c135c628c84969a3f33cc6c181ed1ae1343e68f81eb1a1d367e0f78e209b3b1d6c3c04c9da49606b40d08e00985330a40d681a11bed30a661481a31939120e03684830f7d366601e80a29b2f04940c24d95a3b20b626c8c605044a15cc2ab81908893112423a4d8f8dfa10d26c6c20d1ba5362e21f850b0915362601e807e946b1b3c3668a3490b7145c42d4d7d804235f26c0c22103cd35fe11281949a1b02440478d0c8ee7092c17287729afb00dc23a4d7b841635dc81181829aef066c67649758f1e1c9a4a3c975118608ec4a34d758212432a60ac1331829359e0ca819301ba358e01080889ac31e642458013802600647dc4d5f893e43ba6aec5150a1217f21d0c06900d60e826adc6e905fd356690f82b89aaf199c17f4d53879e45a26a8c4cb0bb5353e0b283929a9b140c29c4d4b80c609f26a4caad007605541c644538d76175c2ed845312cd350e7a585709a83179c3974d3f8576430a4b0c4d10ba903ae07589609a7b3d444bc4d3b8df610d269bc06316b134d633391529a67042c29c4d3180ce410a623c03f023e07ac08081cf188e01fa696c2190afa2d3a693c51124513496282857f2451348e08a806f044e41d268ec50b087e122216ec11f0412073a12ec2dd05b2097432b4bfd8bee083c5fe4737807e1cda68cc43b093615842324d17822a18145464d059d5e0e6478043f787ee109a681c1cb201d202e0ef880a9a03077c89c4cd5823a15442c74cd18caa134a667c101047e400c03f4ccd9d52331e2c38eb0998b1af435a83b8873b0d9c1fa839c997f3264168840a9933198c89d4bff861e2ffa637c19b18dd325e37e86128b0b089c2c244ad81fa12b2643c66123e52fce07d8bf2990b067c8494c8380d23f6263ec6fd22f51e16106878498df082c5a74c0f894e010c03f47c98342303c2508f730f92005c002911a80ab01547cc4c65a2ca01d2270c4e108590d061a7834101e9316e36185c917813166029808898af01842394a4394a2137c5214c558b8215ca628c05d00c207f2627c095013613f2625c0970136176a47dc0970132038c07290f711f5312608680c0876f1af435a83b6988f1d3438948d787f2235a49dc22708392496492893a95df2bbc01d4c4580c205d2621c53f1c3d310601d81db113d30f690b869c86870c0c182834305c130ee8ed8b1498670814100815718650f7615f83dc9827490c6269249182530e60af8d6a986f0b942134c33812e00ea616ced31dce0b9c6a24b5981362d62613c22707d5307e0ed8157040524760ee891c982f17c42ec498981ba262260ac21d03212fd67708d4105d63a225c7c04917e92df612982de96e70db41c6418f843a04cc0c74b61857e40625acc44500752d2e5a58d87183a06846b24b4f823a06125a5cb291866069c6f04b298336067462c4b1b864e0b8258bc645058528de1dc91110769249649285b3146d283637a8f9114192c3e36a91629617161c8e74aff87f210a257ec4c709ed2bde2ad81dd15ee2be64b385da95ef17542eb84d303ba3dba578c1d90bad2bbe0ac81db03fd298e7008ca91dce3abc3e38e68946f28cc51b85a9147127964f28a6295cb29ec2f08a7495c300fc03f4899983e070244ac89911292b7e54a83f914dd2b6e1dc8ad7826e1b02567c9cf057e2862561c65d0cfa0b6255cc15700752ace4cf85a913392ab61b7837100752a6e02e9098952726844dd85a713612a4611281c6951b146c2a44a8b94fe0fe45544a8780d63842540c5530bb607ec8b94a6d835a305a531ca5d080a28c2530ca810cda29fa529c16b072529267a5803b02b215ca513c0bb09f528760ae839294271afc1da4a1187f2287249dc93b147d28363688a4e94173c0477384251cd1281636e86c093e7294c2028a2693cb0ff41fc8a24939b07642ed497d825e04c4360496f8d92273249ac24d182924860578200923b156c2eb49018ee21d52208c40f082121063318f608b3302bc1a7830087a300ac2c8883d00e9075e1e881d70b5e1664562483d8df2150c30a48318b5a16e448047cb84c2115c31a43d195ea241c2d18aba83af23f42ca890a8057456403a83d10dfa24741e8807500561bf40eb87630f9618542a381df23e91f2e4be86bf06ba01d42e089e503be1f2c91f89f923ea0804302856f101a043449089b5134e232c4d0845f0fb206044c947d99c0a30b42508e0283af01d401586c307a21bf44b781d7123a1f620ebc07523d21bf430a86110a82151c34981d7086a103c41880f48fb30f4403a802b12de1d8c8f485c113ca) (ReplayFast.packedGroup 6 0x128475e40c9860e00a40178035150e339c185831119d633a406480cd20ba0b6a066cce7062233a418b8cef019a0f9418c8cfd05eb156c74940d5898210fc067d21919e50336673830b19d62a1c017830701920c5c677802901ea0c4467480351f0e0d3c8aa40c98052339c7328cf7062233a41858ceb062e33bc18c8cfd01920c1c08d8035150e2d242948cfb019a108420e82e1072a0ddc6718423085e194c2fc8adb076235ec66f40cd863233f42918cf50a4e33cc21f852919f600a41888ce9061633ac18b8cef01aa033c066811b006e008401783d311220f946708bf70e9e1d4c3d184c10c860bd467282490e0a01047394e65863233f4543851d1cc93b7e1078ce29d2f083c74b4edd820206b403f4b17862a2c5a767c7af0a6d3b060828ebc950f2a1c6798e3f81e2125a55ec07f0012122a543ca8719ee3b0466f8ce302120874670808f040e3954673806b044633bc18b822519f62af45f684a11d2d2af672a8ce700d62a1c67b8ec119be338c0848505043a33840478207044633bc18b872d0ed22af40db8e3f072a359a765c49921d92af65438cf71d82337c671822519f617e467c860f093e15ec55e4ec1950e33dc2828e5519ce01ac1038ce302123b042c38cfb044e08846778ce123520c5c1cc808f0e5a320c3b4819903422fb471fce5519ce03748dc8e3e9d930adc6bb4ec1950e33dc671850502121f2475e4e739ce62fb271fc4f519c92a1e75e8e5519ce01ac1038e3f19de087c1138ec919c6338467d8101011e2a1c6798ec119da0acc7af8ceb19e20c2c0218fd2950f38fc677821f19c2023c6718101044e33ec1118cdf23523b2472a8ce7040e14442c38679150e3dcc6758717206e3b3a71fc7451d96337c6718101043a3384047822519f63954673831700d6081c3438ba119fa38fc3bd4ecb9d963b460d08ce29d9739546738399062e338c0808c5f22123b2a767c2a919c93b2e67282a919d53b261118ce30342337a762d1d905c13b0628683a29d7f040c75e43a5874a33ba75eccd317d93ade3778cfa8753144c28783a8853f068414f8bec85370a6c6764ea3892633c2750c1051a613a6e11181969d3310f425d429f853e33b23a2cceb056633b2146c3d503a9004610b80690732004439687c10ed200541464011801e00443a24ad7826a2b5a440c42f11013a5e2838f649d2719542ed429599da0a546724e898c860b82155c2ab19c93a1e037811301e939fe106830d0f7d063604883130e5901c6038818d037233b2038c1b700e13996185831119d6418c6744cc38a3a3992038c3db00e233da1edc5050a060ea667983a39eda33d20c6c501169207241d583a300e233dc28289a919e501c60c5818d00e204541ed4071831a01c40cc839519f22d246618bed03920ea41d583a319ce39fc6798e85889e3d6a73fc0cb01aa1404251850b0a2633d467e809b01ea0ca4674824d050e3f140414e7d88963d6a73dd073234139de0db8cf89a4714446918cfa9ceb04140404e73856233b2738c3290a46195433f4e6f85ca0ce2736c3a919d90e961d28cec99af024466b4e6b840e083c733d10f19f5399630285f08faf0a2c7ed8fd100061f5a731c63b0a261e543b4848b1cc3006403c4e5d82160c6425087f890b7139c42d4d238a16141467a8cf70136348a72dcbed05570aac6764e5999d60c3c08584a10ff2395e6738e55854233b2728c2231c9f06546768e4b836a06e45f684a319f137de6718209233233826ecc07919e5334e15b8cec998706d46764c4d8216142429d9049067129a6057820494b315cc8a1817894af295c66184a11e71295e24c849d19a528be1b391da8fc3199c1a68df688b7116c3f04a2d94d22a9a510ca21145a101452c4a2187fa0fe45104a23945e0ff41fc8a22834b39a462681a51bb128ae515840514ad35560d281ab035a3552724ca95129605244ee4e47820a42c46a64e4583722cda721c5050bf6127c29e4e41823a320a6f7cdef17cd38fe28a87be9c7b01640bb4e3b80ba1b0c8bb4e3989ae353432287a70f3e12ea71bc06102ed353626b8d4c986730cc1814e3584221d440e74e31820a12ac29e903d00fd38be80f85389ba701746e94e2d888a11da3b6c1e30ed9259600b848892670fbc10f83e89187230c4b281451265235e46b88d89c4b1af432983889c43117c8ca4e1f869a09841404a1f87f20ff450f4e19982e03d270ac13903cd384e01c8476901305ac40443db83920f6c0e14e11846207ca619c01f00623842013c84f004e0254019802f003e00c40b88c3302e938461a6827c982f039c071809b012e305a6d1c03d20d6368a6d4ce61034237e268fc19d1b51344e6898d1e9c1f1d440ea4e0b880a1bd2704c09b0132436a703c1ed04810f2e04c809707860fb41e54e058132025c8b8491f923e41a45fb4e0384ea28726ffc0370ab236062ed8d810ba9241644f82cd1209227e01d81e5113d37f626185ed0ba937ee16882810606043c05f4df784ea0bfa1b2c365027e0e026fac2f70ec91f0e81487c29be712845cb4df18bbe45726f7c4a117bd37b6082810317650dfe353837e9bd741ac68e4bb786320c2c5db4de5855a2cda6f1c4f108e137863c887889bbf13c48914dd59ea22c32607c105181d2b1e5638bcf1776128c15b8b3a958f126c2548bbd056e2cf255ac6c307e1)) (q (ReplayFast.packedGroup 6 0x33cc01b8021005200bc54385010a1603d467a92170caa10844488388836b33ac06a8e5519ce093467980cf19be06d467781d51a462fb43e38ce283ab33ac0da8cef1d7e006467e80cf19be0844047824d19e6032408d8029005e2a1c3e085870afe33ec67c90f31986334c08c41b581aa3afc00c8cfd1caa339c0678cdf0422023c1268cf300d2032401a81b50e560aac14d879f19d20f4c17086430caa33d421f84c0836b093467980cf19be00a40178a870a02141407a8cf7022a2fb462f8ce281ab006467e8e5519ce033c66f82110192046c197832919de33a41ea80d503a9006672a8ce7019e337c108824d19e6032431d8513003206d46758ebf074e0e6414a8cee836b00641268cf31caa339c0678cdf0422046c18e832119d233bc1ea8399050a2ba200cc24d19e63954673863b019e337c08d8029005e2a1c1d2801901ee3b0475f834f01ea33dc67583990a36145c6778ced19f633d421790b5123d00661268cf30a263954673863b019e337c108808f00d2032439887331f7a1e6c1d382a519d606d403c8bed0032001c24781811fa50a960678cdf1caa339c676824d19e6144c10880c9011e01a43988fbd0c760a949128ce4874f09346798513019e337c10880c9011e3954673863b1fb50e961268cf30a263954673863b019e337c108808f01920e547ed834f849a33cc0678cdf023600a40178a8701ee3b0407a8cf70a36145c67d8bfb19e90a6e0678cdf011e01a414d42ab819e337c047806907aa0a6e3c28ce2852b0c841938ceb19d23afc66b428d819e337c014802f150e43d408b8cef20b20e64673424d806e12520cac081000e0a1a0c5ccdf026f082c67140d58e9e1da41268399050d033e01b818b19fa033c06a818b19fa0c8c675832f19de3afc0648ced056e2fb409b81991c96020c6718719084a1e0c19e413781aa062c67e832d19ce04dc1948ce91f6e0e545438194826f03540c58cfd026633841978cef065233a41ea813702360a16142876683170a343b380d5031633ac18f8ce7063a33a41268dd901aa03cc872428d8266338406a818b19d60c84677831d19d20f5409b811b050b1d340ea418b8316339c0998ce101aa0cac677832519d20f54142842519c50a1675f8773052906d675f863b19720aaa0c5c0371af63afc09b806b0266338404780c90e5a03540798037150e1244679863b1cc63f6c1ca8e4e826f04cc14d8ce081ab00dc0c580d5092233ca06ac0d519fa00bc0148a87031603d407b81b519de0e94673813319c2032431d8513051903560178029150e062c07a81b519de0e946738133026e04d401b8b49069e0e9c67a82850f021b043298e2519d20e547db87670f3e0352142ca87026604d40da8cef069e0bd414243a78ca2195414286c0869f062c0da905b19dd0a3614d808f1fb635841ca8e50850b0ec41c4418b874a339c142818b19d21404035813319c2023c064834f19e6149428f852719f633d467e82150c8a1ccc3d1828c869f0e9c67b83a519ce0a140c58ce9049a1404035813319c2023c064811b069e33f4294852319f633d410a80cd0e5e1cb47dc87510f2a18dc31e8bf71a3a0f5c2c0434f849a14040998ce10192008403c863b0ede335c3cd8215069e33ec21f852119e90e9e142818b19d2140407081b519de0e94673813319c203240178519201a146c6798cfd19f618ec10a8cd6850b334c5f681030e89062e0da8cef031633b41d38df6831714041d28ce700d604cc670808f0192008439787310e5a1ccc3a88fbd0f2a1e8c1428cfd0316147c28b8cf319ee18ec730834f8a02038424587c5093e2fb473b8088831704cc670808f019214041d28ce700d61cbc3a887330f460a1467e872d0f2a03840da8cef0236008401a8cf5069e0b841e98bf719f6149428d8cf319ee18ec21f904709162fb4728818b01110d3e67a8501011e032403587330f46190c146c501006e008426084bd087a135423a8cf0850b140408d80350a4e14a42918cf319f633d45fb843f069d06d61d28ce700d604cc670808f026a032408d803507e6084c0da8abd07b61d4414685010a4e14a4291873319e633ec67a87a317ee10fc1ea828509810a360178029150e03d41ed8751036a2af40998ce104260fcc1d28ce7026a046c01b80350f02399467a893515b60a346744e65806e06d490c8cf3157a04cc670808f0192084c1d28ce700d600bc0148a8701ea1e0439987a3087e19fc72cc6430981035632180d4926b01ac3218655126a33a23c0c7811cb233ea3c0ca87243233cc2828cf70a8e17c21edc1b5157a04cc6708213074a339c035808f01921cbc1ed8037036a04cc6708213011e03241d28ce700d62af4397802f00522a1c72c8cfb0f0233dc83b8ce31fca33aa72cc511019d2af6014802f150e03dc76080f50a3a33da0dac029005e2a1c67e81b501ee3b0407a8cf70a363ada142c64315b633a20daccfd1d6e0ea401b90cf19e633b41d28ce70c7601ac0998ce1011e0324109872d0e2a1e541428d7f033206d47258abd17d90a161d28ce70c7604cc670808f0192084c1424d7b8a12144c67b8f5b19e52b6e1f582e0874b39b41d2470585460ddc5f643a5806a0a4a1bbc29d1cb10d3e26083d31d110a6e1048ce281930c1c01a80c905360a4a14fc183053e338a14dc0c9053633ac18683a4819b) (q (ReplayFast.packedGroup 6 0x284451444498bde2bc2217c66124f10f6e01c82d905be0ca417d43d78c520a321d4c04901f607b48d881ce874f0f3450e43038cc60b44181432582ce0c921d2c66704ee31ca1d1c67d21d50e3e5568390871311bc2bb437786d60f040b0838e869f08c4214432d84ea36b2195c66906090c9613d916c863f00dc012816e863b182c31243118dfa10ca17aca57094e332a170c65f0892195a158c31119ad069664e81a485570dcc14f42a58e72053a14fd15b13f2309c467429b844e17c214ac66305a21972149c03b0c520b5c146c4cb0ed50a2e13d816d07210a1e374828589ee13f408880bc849b19a451341b58d7a1ad41da4029820e00a20cac8d707fa1014471418b843e07f20c4c109220904de21e91b281ab01745ac40c7a38a29a48cb407183063f1c81b401180e233cc06a80110a4a3b7c67d401181aa062c09b8cf700e233cc3a28e5519ce0c2c6698bed00222a1c0cb839503121c447e88287000e3db42498cf5018e33c20c4c13719ee01c46798cd317da05fc75140d5826e33dc06a807119e61d1472a8ce70616334c5f68ebf031233c402184a71a62024c1d1418980e233cc2218071092a33ca0bfc043094e39d209bc0711ae233ca06ac3a901a901c60088a87026e034c0bf819100e2065a09bce5519ce04dc67b818919a62fb43a2830b032a3afc38084a319f239ac67141959caa339c09b8cf703121d141858cd317da3afc0088a8702fe065c0c8839503321f5a0c4c63b031105fe09b8cf702fe06263438cfc82ff334c5f687451caa339c66f813719ee0c2c75f8a870ff2144c0da84a30b0e399c67c41379caa339c6698bed0e8a397406accfd1692033e3428f8a819b0c2473740c9894239d2063c4a71c8d00a6187872c8033141424c90ac8027110c90c4011849a33cc00c8ce100221444285829519f5004600c8ce1019e337c064811b005200bc54380cd19f60654008801319fa035429480f5018e33dc83f811519c633ac5f681a10fa5031e00880cd19f6004c67e80d5050a06541268cf3019e337c064811b19c6082c3e48fdd1d922fb2009c24d19e605fc673863b019a33ec0088285032a033c66f80c9026e004a008c19502fe339c0668cfb003233840678cdf0192046c2e88cf50126031c0088cfd065e33bc10b904e8023031c00c8ce1019a33ec2e88cf5032a05fc673824d19e6033c66f80c90c7600448e98cef0c8a0c9c67440c781e606540668cfb019e337c08d80c71d823afc67b8ceb051a0c8c18e818919fa33a43a0879f052506560bf8ce7019a33ec1268cf3032a3b0475f828519ee33ac079828d06460c7467e8ce90c761c1c9388292832b033c66f81370562033c66f828b03020e540ca8cef049a33cc03480c90e5a1c5414d817f19ce006467080cf19be01a4064803519ae3ee4674824907ca465c20b8ce5237a0b8c2118fb519d50a6e24280831d790a2e0ca8cef049a33cc0678cdf0afe33e40668cfb0192046c014802f150e0a2c14d8cfd01aa330c8798c8319c61a246bb82b7023106561268cf3019e337c0bf8ce700d203241cc828b053633f406a872d0e2a1da414f848509ea065472d8ce4853f03240bf8fdb19cd0a6e0bf8ce7049a33cc064863b05623f6a145c0cd19f60064670829b02fe339c0678cdf00d203243968769051633f41948fb719d10a2e1268cf3019218ec145417f819a33ec0bf832519d20cb467e809101920c7c6758ebf019e337c034832b19de085c39987a305270064670824d19e617445bc8cf482ff033467d80cf19be032408d8035050a05fc14f8cfd01aa0a4c1ca81370f810a7e15282a317da09341bb8cf282ff0a941268cf302fe1c1467e417f819e337c155817f0302033467d828500d2032408d80d50e5e3dcc14f42ab819e337c0668cfb050a032408d8035056204dc15542b1819a33ec00c829b19c10aae641839505250a960668cfb050a0064670824d19e6033c66f8069019200dc014802f150e33dc28d8ce301ea082c08a8bed0342174467a8093087e1cac819879f0086010425c8cf119ca1354612429b81260a562e88cf4850b00a40178a8701ee3b0407a851b19ed033672b8ce3019a33ac1268cf3052a33f431d80cf19be0324676829b02020a1214dc2190b0e004a14ac0cd19d60c8c06a829519c5035600c8ce1006a02440498ce901aa33d214ac0cd19d60c8c55e80cf19be08641268cf30b0e032408d8fdd034235dc142c2b117d903360668ebc83ab19546c141b58c76004a066cebf019e337c10c824d19e6161c00c8ce1019200d4009863b19fa0334048809319d233d419480d58caa079417040cd819e337c0648219049a33cc2c3811b1da23f72009c7990026123a00cc0d5003233f472a8ce7019e337c108808f049a33cc064811b005200bc5438323157a033407a8e87022e2fb46718cf7034214146768b0b190633ec1ca8399110233ba066c01919fa033c66f8211011e093467980690192140429185290a3a1ccc67a8cfb19ee1e6c06640d5803233f40678cdf0422023c1268cf300d203246758ebf03aa1ccc3cd80d50a4614a428e8cf519f633dc066c43f0b0e033424440d5819e337c54381cb003233f406a81b5072a3954673839919de00bc01480f5006e008490b842111220bd41f741d5819e337c72a8ce7036a0e64677839501aa006467e81cb049a) (ReplayFast.packedGroup 6 0xfc436f429388de0a4a668c01b1aa2078c265865f14523e0c2a28cd107460b5432d4d9b803635440f2915d0996197c1f287810cb643cc2a28d99815a13ea205c2d108160a526b4c0c51ad201642bb480b901627e26cbc5290be1363600d81df247e456c0b38ce692c32aec42f8ad092a7006c64e8961007524ae495826712a50a4e00d84751aa207941494d8986f60db40b74d858036422a6c1c7150f4135ee0aa825e9ac30c946b0425f8036097a6bbc01b04e20bc43138ca0989b02bc3dd4c11989a30426b2c6630dd9358600d87f322b60b3464e4d3b88da15c2038c10300e10b0602382e90496028c80e82c09573006c0b38ab895af2b5c0c84d33893a3aea698c3f313d134b637e86149a5310ec2324cdf99be0e32693c6fd086d30de61b83909a47127473c4d1f82d615da686c66d137134161f9890899fb04940e74cfb8a0a122261bc6bf0aed0fd61fa8c371e9133e605d832a99ef083c1204cf59a0a3802679c36d121133c637c8cea99df05ac676c5770d7e0e32675c66723d533a621786bb22b9339e35f8c9d19cb0b5c1f74ce385a245841f686bd06e6089c82b8c9899c31b041f38d9499bf1afc2b94cd78cae19741948d9499a70c9c5fb4cd18a7e151470c4ccb999607bc0f68d84999700440f58d28999313ac394c7290ec9330e22180e10921096632b8258883b038c702841c891b144c2464cc18a06136429b901f014d32f603685131fd9096612c830099431b0464ec55b0ab200ea64ac5090a79321e14a8523193118a62a3869c859f172c2284211859e08241088dd6859f386c6e842178cc618a416786588427084c108820b042e388a109cc870412084c6ed4c879b1a373a642cd1f19411eee16887ba98fb148c66847e981321fa21f1c08f20c9087e10f83e31c29267e00e91488b5b16b42d4899e94e71424539407d807e04040d3807c98e70244184872c989b2254566859f11f901ae78d8e8b1e323c440358eae988f1ba430a4c25877e3e7260ec6bf0aaa155c1789144982322544858ac50b6a2c32605c5cf08b215ca0e6c4fb039a13da491c4ad1fc2248a4bbc0ff12ed30262ef92409807068c6044819a3ca2062550c037004a05da3b4c7690eb109de031909684df09bc13b803a8ed31d0c3b4497789b2140c820495187e6403a0a1c9511b96050c0a08a0292a3241c463814911a924461fa90bc862f2c741798b1e86270c5c1898e9c90df21bc5508977046224424a1c8bd128608ec4a84bff83d62bfa5fdc23715fd2fde35c86b30d7e3b125f6c1351d352de636190f88f8b08243e24b4984762bfa383c2090e0d18f6021863c965304247214b0b898e37fa57bc0911b692ba62848d32929300d44a44adb8a1649ca561c6fd0c212af637d8526956314147654a878cd247aa534c1bd18b1295e1e68e02945319946d54a2781f2362250cc3511aad067e0cf8d2c941b15ec69342dd83d60b723e3c0330f8d281e0468d0c80df04446ef405580de01524ffc11d190927d67d18a0c93d7197c56143438cce0d0a4ecc50913e925d62e08c7c9293008457b491f8042304247dc19f16511f1e00f88fa83af1f1c0eb434b8cca0d2a457cf6d1ebe13ea3e2c0fb1c0d1dbe0b7817300c245fa3b4c2111b2d0c663cd871b00f909fe1738d9880f301a410b873080d701ac13f8d4480d7092403c8fd10e22011c0648ca900d60ad4773427f849201e43b7879b0c76006478487690efe0c64130827f0f8a3c5c276891f1dce0ae4085906f18911f1612480790ede1e6c31d80191e12017445787690efe1ebc18c8513087e411c3e28ca91dce04340858bff189a3ee41178e68915f18ec457493580ba11142768474923f18ec9128fd10e221f1400480c9123d1f1631d92250ede1e6c3e2891f856a32a2481c21f235923e607e919b01450bd617a8a570946127c24d8cc085eb0bd447c84a9094a332247ccf33095632f217ac2f51e6923ce92f8f0e90df21bc119823b129121be43788f291ef19a41f389d91121238e2f08e0a91af101480a48d18dfa463c18848cf9eda1ca2461c6671ec122063619164805b00b45038a190b4227aa418c6190c7d0bd617a8f408ff3018c709827c8ecf05240f9470d88e211dc02e84fa84db36a4650426b811a019c07c923280d7092403582eb008e02343b3826d0e3e1c34381908306ca09aa3ebc20f041a3e8a3e4c4cb1b86156c0b8806100b2321a3e3c7c70b4220c23e3c7c70b4a16c455847c791ee165c47c41af80c2302a0c0c181035d1f067268de9034231d23d8ce9d07aa3a923ccc21f083d1e16024846512ea0292146c28d0d7635421adc35b1a751e0684590da8d1b1e04373801b0d1a1e141008227065e077c21083c31f511e06294878105351e1619782270402077c20e47818a52130482d47738342068c601474584160902346d1e721e51a0e34686830dd91cde0d490b68e0f069c62347059b66369c6b28c1d1b0e317c6cd41378a1e04da380c061191a11da329c023006a05c2328c8c30ca2050c0a488d08ca3240c0a089fe819716ec3d887b30f221d6424480d30196090231ec4a917fa400c76e4637835235d47e190b68c4b047c39b460b8a1a12e22f7c20100b207fa101c05f00b6080a2c0d05120b60fa2293c6672269147602c8c948a03016405f41af828206ba27ac44f0929130637c917c897b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168c5864f058712097a71ccdf7071929ae71c8f08935b29ac15f89ac9a132b144aa8abb1a1223f277dc90b161a08cc4b84e7f857e26c2651d25d0932328a73bc38b071a017c7b34e39995212747884e359df60e4a352c5630d4a18ba5ffc55315f211142ed43538c9a2ffc80d434386a602fc1a14dfb88ae1392229c1df08a52ae68898ab89867199c04c809518660c026c6c96d0d3935ee01c834d04de199c73b4af98aa62be423f4d598576296a3e5c7cb14a50d4e33380df06a62fdc17f4d0d857e343268fc3f523152a162e68bc0918b0d3433388c485732a1415c4a9f8d8a4592404c8091a3d231617f8305150a3562403d0df0c2516b62d688c5100e2a7a1c4c6bf071123462e088d09abf0db46bd415d90f20572675ce0519d5334e40f8d8c8c531be43144c958216325213fc0f904fd230608488c0848704241214bed8dfa3a22559c5431095252601b894895270f846694a73875a2fb2435c55510d529662818e3893ff049471a49ab861e29ca4b9c03f13fd1896020902c835706ac312495f820e39fa0c4c20f031125162a98a58913f227444f49058cc637ea460c5051abd090e10782428b5316a454945b3913a24122d6c945118208ec4b945a9956616b42d989aa81d703ac2d4895e9df701848784ef98cce2202039c669016601ca3edc9330fb53a8e74384d301e205e47514ef7908e24923e5c7cb19dd1076072841c9deb1afc43583889de737dc178839287130dbc6fb838915593bbe2c88615024d391e7238f7091bb0f345568eee90e3155412f46cf8dca1b8436686cf10e216dc46e41d981ba0762777cd49006a097a2abc1932112155c2b94e9b838e3bbc74d4d7b879a35ec5b948db8b9e1b022d8c5b10b5216dc46d4ef18692343a777c1c90256071a4bec6dd12f90e9605a83a48bb3078c77685d90d7e309a776c1e30bb5322600e85d8947b309c4bd493d991224f22d8c8df0b6228f24f0c1e513c12ae60bc838c88432ae413c827108412ae61c5839302ce2ab2210cab9155a0e321adc0df01ba0384210835a8f330db47b88eeb0f323de2775c36d1ee244c41f448e994e21694474435586de0d52774c80322fd27564ea82fe9dcb3a1c8b94899a4820ff42fb8428874f170441e415d879a1b144c3815d11320e9a771c0b309f53b7e1a084349da3016c02f82049d9703bc56b4ec9881a10c2760cc9d0ba93afe1e183491a4d251e1b986ca921f251c1188237121d27564ea83009d7b151429f80f49d770d341404eb79cf60732413c40d104d3a8e23f85211d0d07660ec91f484bb097432d4e898b821852743c5531b8539ee06e90849cf31b0c2a986c09cef0b3417f4e758826105407a4df782da37da739c5f10442176a737c4fb0baa02b464e4e6b81ea151c0be4d0b9a1615ca6fec22701e937de0ad803a96e317b42ea8dfd192e13342678b7086ef09e41bb43c186d647ec1e08df7071539962a18cf9049a33740318e2c9c8f09e47bc8b731bb304b40b84d6189920a1a468c3cf11a1343e1e78d2699e708c46b64ceb86da0c948b081db1bb128d60ef836d19e63584113897a93e328d451c8a65122233ac68789f11599343e5328d0f157a268436184c11c8d343e4aa8abb1a1e219c4f64d0f8df61b146874e4790562b52675c911146a28e45328e6515a233ac4f68e470df6199c1a886ed1cd639b68f88cf89cd72aec568885f08e22eec4d783cf11f933ae37d8dd119d62b5441589a09ccf14ac8ca4911946a24445668a65147227c636a88e31589244651a8a391cd627b44888955100a23f437c8a6506ce27c42e08e6693e325548fb8aba922328d47358a8914ca28e44f68367070204f44f8891091330dc444c4e679472101436a8e669cd71b1437c8a3514ca28e4687cdd115aa0d9c202828923b6268260ec4d10cad22661028289194a343c624889902f920264048c1c958705ac4048ac29ccf27a43084e65880a3e442ef90bd039611fa561cc1d0ae523468f488d11585165e2cb894c9cc7476416f4e618aa61fc272fc6c3098139768048a649cb705041c241818466167c0c04a35946a1b8255fcad109be2afa61bcdb10edd09ee2bb8c370aae155413d82730075395e1848e9c9cab45d430a4e5188a226da727c16b16e530a66148e5e9c97299480d89ec9c8f4024329c65313d9390e60a81fe99cf05ac612494f88ae185c317465384ce26821aac65307210d1e1aa83468b2f25542cb894e8037006c67347e980361fa2650c01b1941327600d8c9c983b006c60e426f803609ba481c01b1205234600d88d091ef006c47b496d803625b23c0c01b0f010e3e00d838e86b7006c1ad43a380360e8a712c01b1fbd035600d80d49c47006c73d4d37803634da482c01b1209227e00d889e9c33006c70c434780360d1a6a1c01b1a850d0600d83409a93006c6a44c4180363102577c01b15dd2d6600d8b588823006c2084a4980362922556c01b155921f600d887c85e3006c17848918036224245dc01b1175386e00d905e9c17006c8d64975803625d2703c01b20b9380e00d90f29bff006c87a4df780363d8a07ac01b01e900ee00d803a9bbf006c7a54ddb851213040154dd99b0a32626ebc3cf0b913746362917c9b9f05247cf4dcb857e192209dc13b0bb136d62e486149b671b146524dab869233e26d4d18b15a5207640e900e9b4f) (ReplayFast.packedGroup 6 0x211c6d44393956e2aec2588a3286df0dbc479838da2b22b4442f856886df11c4479836e86e326244e5436f95763d345194343855e3a6a15cc46114423c2c51141618d8a058465282b882c30584013918506de0e3401782b9804e058413a918506de0e3415c834285d326445028b008573058413a8663069a1f8418284eb057105860b086c5194a0f24013838d02c20e4c4888471018a10644128f5106e227944c88d470dbe2644362838b1d1a1afc1ae86b91cc6171476a82e924022712412c1610fbb1b1426043719ea227941b846df84c2162a1c9c5c107251b264f983f907fa286a1c9c16519bd0e3613c91c886e329f45268b2306ce1f720b0c16104f209c40138371005f18d4585802f1a910dc60b08271071a0b7c36483c913ca0dc4488841908e220941f88f2107263b5a30bd18b236e2c921c6c16104f209c401386171e2a27ac35d86bd1b860e3230bc6c9079227941b8816104f209c41308419004e1b7c30b86271a9218c445546c98d920dc46d346df88e20f2448882710d8a27ac7b690c7055e32d21c9caed132228144d64161904a0e2c1b7835d0d7e009c1c9816102aa0f241b8841912221b7c4f2883905be171431a8471018a28147468d471e42250c76a4a0588ba1184573483982c2055441c499188be118456c46df8d923bdc36f494385d216a246ec82b164521c653a8c3b136920e66c0809b09a22372412c3710b851f7653e91db138117162e289b086e30f2420c802702ca353c1c682710d7e0dc43ee89e510323bcc4358f331b02133441c47dd804e05947d68cde8f333e945114681846608c455142979b0a2812136ce0907463c32109c6cf13c903c658e85e11625021652792411551009e0138df9010a03c41578c7e81e3009c78780271bf2487c06f81130d8a03c48c282750d7e1ae46e840f1804e03c4157838a81e3009c6fc80dd157203c46b38115079227bc90f80df02261b1435f86b91b2a281c37c8881194a45f47a889e517fe15dc1c382131dfe1a045fa8ee11e0620944ec4027804e03c43628caa804f17240138b730ade03c41e486c50df245f4863861321be250a013c26d07921064013426d879209b414b841903ae3d443cc45c5960e476c53744519ea2279214bc5c904db09b477c80f084db09b414b8cde86533cb465b84a11e510a5e136815b08a215c4194829688a31afc438432988da3c12136c3c90b2209b41c9838d19da09841b884570326106437289e5190a329a136c56f079203c43628f51083242244f2826d118e232c4888ca5065214ac48a8e2111fd0ca637c880711e503c61e480f101b2381420e8df9004f009c6b78095012e304c0ca8d110fb903c619480f0852f114474340f181e20a5c2e2836d1c8d171614b85c507923d4409384190f33279478045c58b8a0a5e1e480f11ea20a5c1b68f7116e63de43cc813d1c6a072c06f8ca30b9606944638913077a23d24a1cf5111e62b4c5448a3915aa19b46384297879203c420c85cb13220e4c1c682790d7e0d741b88aad1a76250c0628193161a0a5a4c8c15b0792172c0788991185a064c76249918b9603c44c88df901ba2ae473d847e985b3d4447588e106ce250a4c8c15b07920e2c1ae8943034a063c87f847e92873d440ca88cb11d6476c48c40f181e20ca613a88c481e33ce466b827901e20ca41c6891f82e204c40968d5086530db455683db1e4d0a9e24892191eda03cc12e40f199ae09e406282711e720ca41e485cd024e247c4c88aad00760e3409680f11a8a39a471981ed128503c609385cd054e25ec06e80f1131246e463d42a788320a9a4c8c0370c4e05c45b984d113d50a9e15781a505520a6446c4297871a1ae435f8b730d8a304c6fc82a7052e037c5058cf51b2a30b44c8491f923e064a79cccd704f209c471c86271bbe1b1479c836d14093ce666b827104f238e46ef8f329ac311b46b0913493d7197c4f5865691b3282c67a88d89e6700dc5844e35831e42a41f54cd787921b141c9838b1ee21afc35c86bd08323ccc8788e3500a6197c66b89110b9a049c8448f6d034a06547908f37996e12747944f3387160e4c7b8836f1bee13447434f278d7a3c7c5564b03963e178458a46359616305c01d458ba3da18d42c5918b08c62c0a74dce9b06da0fac8cc81c6961313446c046479f762c243234f1f89921daa4c6c98d0bad3b1615781a49d2b0fcc4fa4df9a372022402983929ba30bf418286631d8934ae6e88074990b32146fc4d07893a3a5265acd07196a12742538f269a0f3c7c65784a11e3931b663689c48ee7341c3b98d2a96f32de423a4f258d7e15546fb8390996b32c424c8cb49e1f0abc7b84ca78c6a245260dc6dd20e530467878c748fb31f646538c1b185d2c365868c109c732ab471c4b0d912a2c3278ac09b09922372789c6fb22f90ca62388477088a198417d80370c4e197419482d902e22dca787cea909423ab2786c6590cb6026c6c24f0780c211da761c2f907dd34ce7418d2f05d23a72576cb0708ba2bb263ccd3318f13ae601b802502e131fe878839298f7124417a4c6d936248044e04c69919620ac4704c6798d231b424c8c6698f331fc63c849918f534ce69984a709423ae2699cd331d8538360808244994f129c24e8e0c994746e4044816d072523ce4798ca31e86329a586cb0d0b6a166c4854b0d9226)) (q (ReplayFast.packedGroup 6 0x29720b0c027079a1b942db859d02c216dc2c88f93113216c456188b682c3009c1e683c911d9030e1e480850186058450f8a2a82c3279437181608187030c01383cd052e009c15c83c9010a030c1e682a714f6292c5518b19163a347c4dd42a783d20bd415382fd06530d9c36a84290de6109c11d823d045e357418787ff0ff61cbc1cf89ff21790bf67ca88ea85eb28c436a8a3114ba238c54e42b98186009c1e69159052f164456181268187009c1e48085079a030c14b42a7946223847ca8a4a852f24447a889e5071a0e4c60082f48187009c1e68b0d0792021448880c313ca197c153829705710bd64c4891685730f240428027122210641e686c50572173415b90c70651030e1e48085004e24441e680c3112a197c04282a707921e6414bc3c9010a106401386c5055a0adc86382970d920e4214bc329193e32d2061c12722b1021606183c91c0a28d4061827522da199c1a6830500b226440428db3017e062e90b8628810b030c13a916d0cce0d341828059027a0f244c88f51004e1f8415d82fd079a0db4702818b1bee0a5c05f851d09d603744bd81cb09ea16b417a91490bbe0d54179808486ab2aac4c183bd163d0bd67a884b3088a1ab214bc0c305fa09d48b68e05031637dc23686670d8a431c57e418b818609d48b68667069a0c1402c82fd1322009c1e686c51d7205c4315897c8187030c1b686c5052e01d46d982f502d6202460d818a85eb030c362829700ea0f2401382f51bb60f340eb42f59ea22c8c5908a4d118a19b436c86f2852f030c1e489ac831f09841b840c3804e0f341e4818f052e0db42c080f30186148c29488f122920d5214bc02705ea063c15683c906da19f43ed82d71c0a1b148b68e1d1e4a05b414b42f585ea36cc01383c9079a0ab48b6813d03ae45641c988d910be23721c9c915154e25fc462834e85eb009c1e685cd031e0ab415b868722da3ae441c921905ea1b3c684438d95c625747c98a8e831f0f2401383cd06da063c36282b3055a0a8415b916d071a0e4c37c86c111021a4430a856d0dee15bc36e89d102fa177c4b788191ea2105c378884718f21f6465a839909fe21d2423cad50cda2b4a40cce9507d11b0637c916d06da1b1475c8355102a18ac86386dd0b92236c3064393804e0f241e682b3055a0adc1c686c50726154c7a8836d0dba172c4f786c1129e45fa356c9f3225221ba27fc66d149d13d67b690df22910e4e7a8916d06da063c41c8355024e173440a8dd900b2211c40c84ff11910e3636284c122da0db470286c50dba0e3470e816d1b0a39e21c6c3931b721b7427a85cb161a04f40c78839071a14ac37286ac8727197c26590a319d21a5475b438d85ea0e341c9468191ea1a044a549f393e62a246b68a3893e733646e084a71a4527be58c8a4d154e1ff458849cb81de0b6c499477391ea252c5518a9d0d02215a356c5cd024e20e44e589ef09ff1ab43b984ff11f927be465914f1375272e47a877313350bf616682fc87b30aec833433f85760f6217ec27522da0db41e487db07de037c19f908705fa07ec28049ad86da077c51e8cd2831745b413c827106da38141e482f11882076c4f7897b0182062a4c8c36d079209d41688281067e1f6a4c4caa9130233cc527418f831e25ec11183ea8b5b3d442d68a4d1ada2a9a4a1cf51155628c44cd882b14b923c689887da91bb15a446cc969147e2a546798906918b2a9c1fe8a4c90eb2aac1fe8a50818703cc25880c28ee71dcc6f382eb185121a654492411471211e636881909fe1ab240ccde70ee630a41758993124e33cc4cd44ff922a118448343438a8613fc71681cc854f3db4153803906851b2620c8ef51ea2279440c42b98d920ae451048399d723c1a16fc83905be3cda41ccf1d195e128c79048259522272a16fc4a9093632c20aeca7d057e2702067d10d1d6d009e01382df019e1b1437c815d1c9e431c6da47cb903e32742eb46f7a1be35c430945c58bbe1bda16fc0270d8a033c702836d0842461403a862705be197c32b86dd1365162e0ef84bd8ab213442ed44b181e621d2227c1a511b10b7e01380cf06da46143428d2a819f009c25e80cf0792106401386c51222171425888251ea21f2c33282df08ae1114221844f218e13ec058858b118a298478589c3164a20ac527458b855e287407642df8f961994013803909620f24067882505be3d442e2891108321b14677844f0b16211c23090c709ee112c78e8cb5107218ec1518eb4908f21a4583458b9e463b64230858a8f97009c25883c9019e20947a885c5122210643628847088611c452990c7055e23143e58b210cda2c8a462cf2b1e5e128465d48479ea233bc22789911e1620e68ff8b24904b00e436fc4d1068517161e484508b172c1c73f8a6e8abf1adc35a8454897b47a421044b184ea295c462444f94fa2934202c8dd13810dc62b4855f0ac50dbe1ed8f1e819f1b1406743438c4e27aa0b0c4bd080a284452a4027804e36cc1b7402782c2009c7b8834302c2009c7c785c286df0dbc0b0836d0d8a3814013844f1abd0dbe013837102c23e3c2388f7104c22dcc36282af06de431c17a84c11ea2162c568436f88e204f42c890c706dd0dc60b08e05004e357c1b68f8f16e63dc413086c5055e0dc4227c6dd089d0dc609e84b108e2170c1b882f489630e4c1c6892511e2) (ReplayFast.packedGroup 6 0xe3a145c30f0e1509e65ac8ec084eb03fc660419d833a377212fc55304bd09ce2f8910d0a521a72138c40d1635097e4a2898c8477089423f41b58f8643f20cac90500ba0c0a0c5cad9014226c20b3c4ff1e11059635d865682bb0a2c1c582731c71056e4da80a115b903462ca8f9e810b2c644bf8237154d00be4bc89690b2625c2013c02f010a0efc7ce832d06da381401386c51b66199406890f9084201d417d84c90cf61a2c27d81fb01620dba068c085077e00bc19680270cca36cc6d6827904e23e741b68e0501a23de44e58c9d025a097c263839281a3021401780271b6636b413c82711c0a03446af82fb0cf60da464e85f122b9034604283bf004e00bc1968dad04e23e740688279123d00be013802f010a0efc6128dad02ce09c43328db323d2108464e84c70bb617544e681fb221a13ea017c15b0792021419683bf1ea2009c0ca8455027a0a9c138827902ca0fc4017815c82cb19940c5415d82ba05943b983f90aca3e7c35488708317062c1c88342832b056c04283bf065a009c22a82a7036a1f220b6c48511f9056e01386c5054e09c413c845502b6329431a415d94de29d48c68a7a82ab0cc45ae40c5804602f2013c195004e3d440aa836d230a3dc40628b7302ae04f413889871c9e1b140ae8075139608ec1e6841310fa376c37c8eee82bb0654062829702ab03147a88155032a009c196887919ce36b41308b7d02b9059656f893082bb11c40eb84ff0b923b6c30b815c82ab03140ca83c9004e0cb443c8c251b5a055c13882b90dbe1082062c195018a2dcc09e8f7106da46147a883c902aa3de40e5816502da0d543658419082d05b606281951ee20db48c281551ef209e40b28e0503ca0bc4013836904e2327449686c508e20d620b2c195018a0db48c2802706d22dcc09e8f5107923e3c1dd816507420b3c2e581a5229239ec651416582aa06540628f7106da46147bc81e5004e3e3c11d841306d22dcc70282f110fa1be430a841309ea07942b782b10abe13342e88e6a82ab03140ca8f7104f209c45b9836d1c0a1b140b2865f02da357c0aa84d11aee0bf433d8471092e157a0b6c19507921b1406284c11ee205947a8836d230a2dcc09e8e770b8e3b141d04165832a03147b882791c0a09c464e8b730d8a056c71c84c1067d03167a88195004e0cb41e4816d06ee03140b284ff08aa055420282a704c209c45be82751b020a641b3440582da11540aa8f51032a009c1968377054e09c432f82fd0cd619f48dd8329112e21dc45888ab0da612144184367993a107450942759eda185c28e416582ca11520b6cf5102da075c2e4847109fe115409e8eb9092a3cd42b4817995ea2c142428aba82db0f240ca802706d61b1422a815b02da09d420286c7054e0a642a9836701de05e44728d310bad1476573897f13822c44590815d15a202842428d3884eb213c01382751b5913fe174896088ab06547ce802688332c4c5828aeb11122c7220bcb111602463458c415d82ba2c8a202cea313663a1a1eec2610c2d0f365808b11108a24521d0c8f5119623fc46387e312250e7e482805906050e7602080c887333a047668cdb1c2e3bf462f8f308727033c2ea4359a18e3de40be90df0ba217b422a896d0d6a1ef415781191ce9062e1ac818a872302f4087818a867f197c17e895309a23bb433d85f0836b09e413883c905323e740aa8f15067e27ac20e81b4871b0e8c32c436f9cea0faa1b4c4150ed90d9e19988e50766089488b847e869f0a44199433f9b0a0dbc01d4333992224ec2eb422d845a3822194c03b09a21e0217ecf0d0132361460e803a85eb150c2e142b981c610747048191076d0ac614c8a36854f36b404242979c0a162c210427584e2327458482f084770dac7b8827113963bac14888e484731864320422d8d76312a109c8950dc906561df808482c3150c93740d19c0a05b46fb86611ac1030e11d823112f102161e480c3010a009c4f283cd032a24442dc87988187030c67880851ea2034406186c502c2084c0f484c104ea2124512884d149a264c5288429045a08e415f84271372476c199867106d23f3c1ee427581863d4436284c102c2034413a8405085208b411c83670daa109c37986f5061e14541ce83a114b602441588d1f1f6509d604280c31ea21b1426086d514c21bca109c16101a23d44109834f1271084e0b080d1010a3d44109834f124e25fc68f898084270d3c4a04161804e0f347a8808501a223ac47089151196347c48b40d1810a0f247a88a3114ba0d9c068833f0fc1034606187dd079202144a140c382c20f2404280c31ea227941098b1f14f6292c51789bb04ea199c068421382c20f2401380851ea227941e68213052e1f8415d8f951e92238214bc161079202147a889e51f2a009c1e680c31ea2084c6348918842705841e48027010a3d444f283cd05f905861e4808501863d445558a3114ba05844cd8d590fc105864f28a31145e2972061c027079202141e6821301861f8415d83c9010a058414b8a7b14963d2455142978792009c1e680c30fc20aec0b0829722b20a9c15c85a51e92290215ccf4911bd0a9e0428027079a23a214bc8ef1e9e2a5a0b0c027010a058406187e105760f241e68297054e0bf47a488e10b3e2912153c2a703d20bf47ca832911c10a9e17e8f9517f6231a14bca3114b6))) (q (q (ReplayFast.packedGroup 6 0x1a8a19ac2df14fe10bc03a833507660b7c53f8aa908420fcc0dd44958b22376a217c33505be29fc01989c31642099c3e6923e8843109c198916b106a33e220dd00904c2109c86183310576355a20acc8f22d50b7e19a83b315520fe41c7842e849b40941988e6c83770ecc5548909110e077c35f8a4f1812175a019c3b3155200cc1f9841b0cd606ec1fe8a4f083a0dcc59283e9057626e459041bb80660ecc5454033883619ac2e280331302199c3358ef90376164420a8c8083772c1437c86ed1b9247f43794033849a199c0dd8ef9116200cc1a682df082a05f216fc5291c0631342c0424d8cce29fc1268a9f071e285a126cef9160a260419a8c5d14fd06ee37c8667037644d458241bb95a609344c0841b0aba009c50b814905122ee45b38aa102e606ec0df8f0724320b7a126c41b08421a1c34486f9049a337473286c3238110865698b210df2199c575845f226a10848b2442f93020ecc1a98aa8884311c45e3441b869a199c44086f90d3a10562a184fc87670ecc37d8527160a009c50b869f122e2b4c59085af08c24962202c2c906010ca60f2832887672c844e18027142e167c4b18a4e81b7036c3244335804e285a176c02700590af60f7811f011e01b4289830f1f9d098e391850d012603ec5f9872f047e098c15e833505d90ebe21e84db0c1627ec052439f8a3637f21a7c1bd068b15bc62243338ad611da167c09121f50afe2c2868c853b0ad4656863b053a31d2155c66103990a9e20a898e85230f0c764428f844e382a141c6e10d9a03aa11ac2350eed03ae560841b158900be075802e84b30684607423b9da2084e129802704f907ee20883ea81631984265839f1b6e176435886bb0c1202c20d4c6b307dd069646582bf11d505e628184d7207d05b60858fb3208a0b8c26a8c4882d31cfc3c885870a22259433c4167808601fc60781011ca504c65a58d55026223ec0d48c22826335546018c0c818749a42b684a11a2501c610985cb00e2167c098813d161a030c5e0831d0a3a0aac0b387011e1213fc3328e4b14d6014c1d04167872a342c11d83b3066643041a2808914c504c6586816d0a3a3c42038c1670b9622541518ca900ce0a747738299178204c4171866700e20c142dc81fb1cd238cc86386ed0b4a023c78c868513b23c6a038c5cb112a3a2c0388ee68263059c2e58895054632a414c8e8b00820a74773810305220a3c0bc81e90c2e05a43808c8d092a29ac04087130e321c7c3c19083019a3514769899910c604c415541699952040c0b481590842377c6a188bb1e2e39442cc82d91e363fec76941798b96225414c8e8b053a3b9c151807199520e5473487d702f205cc11d876f054e380408d807082f339a47738ca91b5e0a0c60a83af1c66282c5f741678b3e059c15185cb161a0d34773866705c60a441478ca9020605e406183a50a3a327415583331e020c3419c877f0e2a06943808f0914d6010c04041a5851e3274155917f02b222ec1a7859915020962061cb0d0b96030c18f84951e2105e68b98daf0b72050a0b3c2a30b3e2c342e5828f059e1474788816d080a3a2c1dc817908e2059a0bcc5cb047606920b6d1731b5e05b40bc42cf961a172c28e8f11018610840bc816d1b5e10143808e8b14d6194c568416d885e37142428dc681872c342e58e690d023bec061816d059d185e77385b99c863804141820b1cd10ee66e688ca863b1adc1dc42839c0232a41ca831d1b5e0a0c08e91e28b6f3d4449345b186ae349a2d6cea90a223ac22d2c20b0412380460a8e328b3f0f0c8ab459d9ea2050a2ccc279139a365a2b6cccb1c4e332c68a8d728acb1784179451da1be3db424a844d0ba913f65698b13160a256c57544f59d7a13ea266c59b0a5e1f7a1a7c6bb04760edc1a78cc489933af442544c5960a05244c0441593620524493438d81660462181c373069a199c3dd913322c20b440578415071a189c0ed8d8504de02d41814455924e0504465442f92b227b2119c90715f608cc4b4427186020c141298270882705a46288576827717b4261813a854f154c11d85cb054e342c73d808903490ee635d86bf077108ee60a823b0825108619f8a4908de05a42bc441d86e644ca20ccf6d115e13f220bce8f1d22128463343dd88ae0f721a5c6651d7a0d2c90b89c88697199475e80f506960732018c0310075104e2a9898c880b017c13e425d898a09721e6c69309f500ce3599164803f007c0198477189d0776077900a82a707740a94083a07a020a1d4c0bb22d60ea410040b18cc213ec32b876b01621fa21dfd0611b150e4e1cf86bb0725054e0a981fe87430e8404443a9825a31121d0c1151f4d0e7e26589f88727132c2178db70bb2365a14bc29717bd0e462cc8410871f207480d401b83be456c2f7801a86230c441598d8e87171bec1b3437786ba098403242b985a20d0c65f913307da1a0c15c436f99fe1be41b34293852633421b4cc1705290d9e33484cb21461ac435785d50bb610bc110867d07463af47714359859203d21aac79d21490a56265829508161aec6cd42818aa637c2032d13300ca0a02018c0311af50d0e3138f1e867f155469d432d81b23b7a17ec0d91cdd0bee0848e9685e310f452c42cf8846243a15cc09711ed0ac610483a8854f30dc8b94297893a2f520cac195073e45ba0abc03702ae) (ReplayFast.packedGroup 6 0x3675885f91c99000e758800d1d52000c6978e4d011a01b40538ead0a0e0c0c07b820f0152062439687a503b614dc63a84d509b213747558ea700ae0dc2054c2fb014e3ab4283839d18ea044c74f830d06123a9474e817f0f4e1e7c38f80a91d5610fc26c84b88153029c75680f701be19541f184ad1d06094c89881d505c60f9427e80a887c7135426e8c7d088a3a9a0bfc303014e05fc756439d841e0bec33580a71d5a141c18180f703b61ea43dc853709aa136426e8eab1d4e111463e83131f7d076e03b830301ba076a17dceb305f63a7c0898c751c9a0c0c0538ead01ba2e943d481db8e2a076a17dc08d00da029c7568303061e0bec726421383323052001c00d1d523ac40018eab021a31d40538ead1d620c0c1ce82131d4d0e762838043132d084e75580931c9a043c74f806d014e3ab418182131d3a0c2417d421380ba04340538ead07c60e7417c8212873b31d41ce8e828007000c1f1c71b0f5e0f8a001c0a71d5a141c18180f7000614f21f1c303014e3ab4283817f81ee14f2001ce4d021a31d403680a71d5a141c18180f70f4a000c0878e9f01c20c3c1848eb31d3a19540bf84d3007216040ea417f821a31d40538ead09da05fa006ceb1001a0f8c27044fd83da38aa1f1c0a71d5a141c1f187a70f3e029c756839719863a9a0bfc17f1d4d0f8e18180a71d5a03dc29b84d909ae34bc753810f1d3e0c3c27e400d814e3ab47588303001a34bc086810f18ea3a7c1f18c951eda3acc755801302f23a9a1f1cc7500ce39340538ead0a0e0c0c07b87a50007000c1f181990f82147660a8e2a8007019c3d487a50e2a0624001807e801b003472644fd80263aca006c08d014e3ab475885070606037c27e879d0312019c000800d18ea044c74f8f6d1d56136413a84bb05c60bac17386431d0644c474e44fd8606029c75680f70f4a14dc26c84e19eda3aaa181c0a71d5a03841818eaf094a127c75384c589263aa2192c26d1d550c0e18191bf0606038475983250857124c753433583e21a6c6374325866a3ac40538ead0a1203dc2538c750226043474f8d2f1c9a137419285f910450cd60538ead0a120c0c07b80e101ba43447b68ea71d561244253809309ae00dc63a8113021a48ac7268e9f1a5e37a4192830f00d2082c7eb4303814e3ab407b8c111d52044c086806d0a0a126474f8d2f1c9a3a9c04683350e3e0c0c759830f0e560ece104820b1c56220c6f4430382263a7c03680a71d5a1414726810d1a5e0cd438e879d00ae0ecc1818adb1d550c0e0898e9f1c9a0434697842f1d3a10ac1814441836e37a2217c655242d10ae023808d014e3ab41848fef03120f7671583bb8ba23ac21d9c0a71d5a135426c8eab06e3111423a433580ae0c9426c8eab088a055a192c4ad06070abc74142df8952128c75380131d510ae6753827ba1a23aa2136c1ed031d029e05382578d0e3aca0c7c5d11c55045663a8e4d01ba06ba053c11518ea0444697803d1c9a03dc0c782571d6209b469080a700fe045e0cc87c1034e40c46c940a784da3aa428982571d62045c74f830f022a31d403381111a5e023472680f70e22029c3df82091c5509b612b8eb1031e3a9c08b8e9f061e045463a8067022234bc01e8e4d04da3db4755850f09b63fbc71580a721f9095e0c781171d3e0c3c08a8c7500ce0444697803d011a393407b80dd0a2a083c602871504ae3484819826d822a038406e819921ce1f0212bcc751c9a076e51381af83321f040d381ae814f1c4c38f8711031e3a9c08b8e9f061e045463a8067022234bc01e808d1c9a03dc0ed895f0f7e3a941058de90266029c26d81ba814f029c05282e703d2471474e41db8a1e06ee2e88eaa831f045c74f830f022a31d403381111a5e00f40468e4d01ee2e747af8ea90a26063c75784a31dba1c44389871912be1efc38f87831d4a083c104820b1d6238ac6f481bb1d06420c1758440837704cc08a80dd01b21d7453983b11c46173c12b418f9ebe3aa428981171d3e0c3c08a8c7500ce0444697803d011a393407b80dd031e301438a903300fa06643e081af8776364a0c7ce4d041e3ac43028e7a82af11d40d784d51136364a0aace4d18ea1f040d390a71b2503c60ef82d102ad035e1c9807480670ecc55482df14fe035c4c08033160a06ec58e8237004e285c26280f081fb08dc2168155174503c67c988110ece0fcc52781cb245d00ce0c78b2100660ecc55480d713022c7411b82df14fe063c078866909aa1b0c17188ad1f2635b41f983ff0802293c216922f05720dcc0e58b2508560ef4895861b0576011407e86490ce24102078c3b31552035c4c081bb163a08dc5758ad30a5e03c430041bb8066063e5908027142e275c4de416b89c207e20abcce30fe5035e16f8a7f1642063c58281571386035c2a987f1142d055e0b582df14fe22c40ab8a1702d60b7c53f88b11d760c0c130904d149d063e5908ad302d610bc58e82df14fe169c23080270376063c75d41bb93ae0dc20abc2d10cbe1b141b6832502ae33ac4998d8504da1a0c6264157864a0db40ed8c1f1d86055a0b5cb21085e0cd4575816b160a2c744448b1282d72c9421782df14fe01d433383b3155222c459084fd22520aec0dd887b02d60f7413d41bb85be29fc0ef81bb133e0fbc1f985df06e627d227ec2df14fe12cc4db442184c2)) (q (ReplayFast.packedGroup 6 0x6640298d88810f029c75680011d62141c181803d1d41001e72680071a5e029c75680011d62141c001830301ee17e410780871d4a29cc6f480c71d4e03542f587b90f6a1d0c3af8c6f0482364c3e081a301523aba06ac0011d6203842c384c4818f13745008b8e810f0004758820f014e3ab42fc800301ee03740318241048606642128e9f02261f0409a819080c7000475880a71d5a0c0c3af87af1749001e0538ead00023ac42838003060604340878c751d3e3934033800714e63a94212824305f61d52003c0a71d5a00047588e4d0bf2043407b8de90f821d143ac871506a900060018303014e3ab4726812f00023a9c0038c75022a059c02187110e261d2c38f80c71c56021c5c78ccf00c634ba043c0871a5e00047538007022a05fc18180a718ea059c388879d1d5a0e5c27040c780023a9c18180a7000e045463a81670e221e7475685d10739021e0008ea70606029c003811518ea059c388879d1c9a3ab4136839c800f001c0008e4d000603740868d2f010e07b40f88e2b1b2604e470a911300a605dc6c481bd22fd021e0008ea7014e3ab40868d2f000e000c726812f171e1c743a5808714e6087c6f48cfd1c55021e089800706060152003c007010e04341004087800e38ac0f480011d4e000c726812f0606029c7568c75022a059c0218bf10e22333c697874b00c7043c74f84251d4a29cc0e781251bd1001e0f480011d4e000c726812f0d7a1ae435f8303014e3ab407b80df173a001c63a811500ce059c5f887151a5e043c0578e9f19c2174474e8eab0a0631ca003c1e900023a9c7268303014e3ab407b8113021a3a7c69784dd171e0dc439287270f061ebc5748eb3057e3a94212830d067500060018e4d025e0c0c0538ead01ee031c63a8113021a015c74f8d2f011a000475790d11d5201b4282800700c602a46c981fd008a0dc4051871d05f61efc752830f0d1a3aca031ce4d018e31d402b810d1a5e000475780070226000c181805514e637a408d80871179015674f8e4d1d4a10c482a4007800603740f481ed03e238ac6c991130ade22e2000c0c718ea043469781131d3e000c726812f0606029c75680f701ba17ec02a81e903da09b47158eab06e23854281827507a60f9c00080070eee3a7202ac0d5018e31d40868d2f0006393409780a71d5a35d43af87af00c6015422184451d523aac26c88c080c7029c75680d51c9a000c0978d750eae1c7c2fd80c718ea043469781131d3e03dc61080a500c613642228eaa825f08341058ea514e637a202ac10d1a5e000c35c86bf01b22e7402380451d06364c097805481ab393400186bd0d7203745ce819903462b5c6f440c79c9a065c6f4820b00ee04540338003014e3ab407b90d11d52141411f810f1d3e0d3c38a8c731d3a096c0638093011e3aac715813901a9031e00180771c9a4344754823f021e3a7c03381971bd2082c0538ead0a0a03dc08a834f0e2a31cc74e825b0d7e03741f18ea500523acc54983e11d2604e490480c687c701dc72690d11d5208fc0878e9f014e3ab4282811500ce257c3888354832f01dc08a80671c9a000c18180a71d5a03dc06e8a73026a065c752837507c6364c01f90d100fe3aa43888505047e043c06a8e9f1d56024c4af43e38006037409a819706d60dd41b98a731d4a40bc72681b3241a3abc1f181e91dca38da1f1c20d014e29b47564255973a066456b87c080c7000c06f80d905c60bac1738e831d3a0954031889105b10dc600186bd0d721afc06f8b9d05c60b9c1b8439d872e3aaa1b8cce11d390d5663a834f860640e208dc003022e046c7264325804e05da08dc19b1b2602a6013812f069d000e0548eaf000631d472681ad06060dc2004c5031d55000e0548eaf00060c0c0538ead01ee04346978e4d0bf6046c75384dd001209b4755850306aa0e5a004c10d1a5e029c756811b1d4e13740048ea902263a7c1818b8f0e4e1ebc5748211a37e3aca08dc00919863aa2004c10d1a5e39340548eaf0006029c756800909b23aac2e88e2b03da082410882dd039e364c08d81251bd206c481742118ea61ebc5944009814e3ab42828e4d021a34bc0548eaf00060c0c06e88c10f521e9c3ca879f0e3e226c6c98211001212242bf82bda21637a2108c10d1a5e0c9472640a9800602a4754839d1a5e10bc15e8ea7014e3ab426e8210857b10bc72681131d3e0e74697808d014e3ab40548ea90a0a01b400180f700ae12b426a84d91d5611142e884731c5615bc1048d9305ba0af43a88eb30e5e0f8c72b44ad885e0e7469780a91d52000c108ce4d014e3ab4282830301ee39ec2f985370f4e1d343cf871f064a2b6c44d80051d56364c2e8826d037a40c47158211039d10be001839d01523aa4726823f9a5e31d401e80a70606076c08c81170e421d3c3ac87a10662289c11f871087ef13640ddc1bb1c5508fe04680a71d5a141403680f7064a136475585d11c5607b4104823f03a20fdc3df432581ee029456d8324873b000c181810d18ea393408b8371a072029c756800301523aa4282830301ee1c6c3d7853d0be639ea17dc3f3084a257c218885482ff043463a8ea9060603dc021807f0e361c543d780a71d5a39340878e9f0a0a01b418180f71a9a3aac2e88e2b011e08240148c731d6610bc74e41179c9a045c63a40a9a1be000e00180a71d5a) (q (ReplayFast.packedGroup 6 0x4340f485f3013a0124753800518ea39340638ead02be02a460884ab0dd2110c757856f115e315a0afc0f90006289c0b387171d621d6c67b40c7818e38ac726800518ea0124753810d173a057c757856f0fda13bc238415f812e03e40f485f3000600047af8ea90946289c38987170e3e1d6c1208bfd041a3ac4752851b120637fc74e827f1d3d031e04e8c6a8153184c8688c10800b39340028ead021a01247538193000202a4757809d03d217cc001860f040208840638ea9093e141415e820b0e8a15fc0bf8754818f018409a815f011100160248ea71eba057c00281351d5100160248ea7018e37a40f48003021a17cc0c98e4d0e8a1d5c38f87590e86082c7ae815f000202a4757857f030a001405284d508e10126024819381f63932024c0491d5e07a40018001173a29a463a8bf1218e3ab2024c457173a16440c98de90092065c63a80a70362155c18e8570832f38ac08685f3000612a451387170eb6034e3e28e4c8093064c6f481e91c9a034c754849b0876012426d8eab032e31d431e83ba832f06c460a40498092000c0c8878518ea157405340d39c9a064c6f4804903d204342f98003173a034c26a80a50e461d6c120820f041a3ac47528525233229cc1d889a881a7393404b804903d204342f98003000206b4052871d0e461e743ad824101a6083c1068eb11d4a14942e889031c063aac68d8e988327064c2bf8ea9021a01240f485f30006068c05281970e45068e26d84e08327043402481e903461e5c3918193014a3aa426a81ad89b63aac406810d173a13020d1c1e9021a17cc00181978eb61d1472641938876126c02485f3000634942448d1d1d5a034c2898eab1d663934610868f1d3e0b9c7388e9c8323289c07c9100831b04ac0138e3c830f0c1c07a417f8f221cfc2448017030905d608480030002140426a84ed1d56140c86c41678212000c51387130e2e1c7c3ad91b50f8a06ea041c1090006020a053c12b00a606c40534163800200a41868eb31c063a920aacc750006427a09cc00109aa13742808d2e821b04e408685c2827304341f88eae815306f4076403d98ea000c2788d2f09ce3aac054850b087e03e43a384d5007a123c87e820b0e22120c39f879d030e12ec36c86210cde190201ecc7501f200f40018318826b018484b41258bea433c7584115981e1c6c3d7817909c1043608681151d5204947b69148824b43448bf4115821a3abc0778ead093e0004075857b0afe04547588de902c6057c1128e4d0bf621b48bf8ac90be2097c29085291d6619b456582e1052a0aaa08dc57f022a06c46f441138006289c38b871b0eb61ebc089857b1d6239342fd87c507ee2302089c003144e1c5c3c581130b75045e39484f8822b15ec2bf8eb1206237a2089c5fb1c99043608984d50219044e0778ead0ade3a9c089855d0006045c0de8114822f03bc756856f1d4e044c2ae80030002316408acc750086303c38987611a521194754843d09c1044e00084a714d231d2086c56f1d4e03bc756855d000600040898ea914d23db463a8eab094e010c60784d7087a0432089c56f1d4e03bc756855d0002126421d85cb02be06cc0de85011bd2393463a8d2f0086096426e810da4a21c4a077cb9d218d035617581b4818f06c47ae40a99bd6289a043c57f01d5000e0018e4c800f03fc71780a480070664000800318ea001c6f4819b18b2364a031c4dd0f09001e0cc8c15000631d40cc8001000e018a040c00100c7358c6c980011c5607ac8dc921f1d0634bc15a8e9f1b3e444475240078332000c63a805300020222001c19900ee069c3e08d930256000c71f81908007000c03b81ad1d5e045c0d38d930f82066404380c7000e11fc0138172800f009c11183eb025601dc1a28ea71a42064c1da86c7134638ac2d68eb1040215740f482231d4a03bc754820f0202019c03b80a900c6001c21d804304463a94047820f0202019c06a848b021a1c4c040410d84a63a0c21d8ea50ec211a431686ef0c8103563c987950ec21cb4694830d09aa3cf474f40a99d52010c08080a8818f01dc0d740a9a23e43b2043c07704261f02001c077035a3abc08b8eb1034e364c3e0812b020206645ce86b90d7a000c697803d01520eb41b9837506d60d1475380c701aa3aa42d68ecb0a3a00f4758820f020207b41d78eab0136072c752803d1d62019c043810d00c73a741898062821b023416c81d505c63acc051831b1fad035660a8e2b03da0ebc27040c782560d14753803d00ee34842538f6d1d5a3d6c755831f03d20eba054c077034e364c84787c0814f009c0ba40879c563a940438ea700c215bc0ba838706da2ab47418439088a0b042448eab1d3a1e4c5fb879f1cb1021e21d8da30911000e03b8117034e364c3e081990006422410e805906ea1f2a031c3d5011e07443a88d40800f324c16c40038d7a1ae412a40018002000c35f85d7000e07a40538ead00023ac4283800301ba04e410f81e71d4a0f9c1b9821b1d3a018c697810d021e31d474f8e4d15ee17e4212875b1c1a06640aa40638006001c0f4821f1d4a04e406e81e707ce3a740008eb10436029c756850701ee018c74f81131c9a31d403381db0319018e001800703d204e406e81e707ce3a74048821f1d4a0c4c0008eb10436029c75680f7010e31d472685f900c610940f882451b26) (ReplayFast.packedGroup 6 0x3aa403680051b26000c0008eb10b5a083c044872b169e0c1c6f4821d1c490126754851700022e74069816718ea345c2a48eb1021a34bc028804882cf034c7548517000a364c001800100ee04040b387110e2e1d6c0b881e903e234bc05f806f0e9200942e88d2109a63ac40b48de9043a445c8cc8e2505a220da0b8c5170002152400185f30c0a09041078eb082cf001403e8d9281a700146c98e2b023e07ac10480c701a631d408080051b2638ac10481eb0a2e000c00082410be61522069ce2b0a2e00140008d170a923ac40698d2f00a207fc05f411b800a364c0f5811f00063abc08d90b718ea04ac753415f800a364c26a84e902bb226c69741558002389428b80051b261d3c84681551d3e386c19087b082ab08240008e2502723acc08a8209011e01b428980288273000c191832f1d3e044c752412b888a015c163411b800a364c0808bfd03563ac475390d11d52128c3834117841200146c9811f1bd2045c63a810112e61d3c0e74117800a16440e28de91b26047c0018f5d1d4e42dc39a873f1b4a045673e8ea88227041c836410d8be63934046851100da00146c980030002083c07d81f12176090418387591c4a1d0c10e8de90b0e2d3a069c0051b2617cc001811f042a07bc72687c5018f1d5c060c74d039d02a65068985216d02262c3805f182a37a2043cde9023a19e2030cead056a00041578057011200dc75480eb00be3ac403085f30a0a3a0c74f810b000214f43d687ab0f061d6c06680530fd23a72030c6f90d3a1994238405f8af6161c2208eae806f00dc221805f00ae11da02fcead006e110c7b68eab00be31d408280051b2600fc2f980031ed242743d4405f89aa1364239805d1a5d014e0028d93000608941108de91c9a38ac0f58744806f00dc75385f31d5a000c7268053000a3db402f8de9110606dc040405f9d4e3ab475584d70a0604242f980051b26000c10581291a5e33240f48745049e1d7a029c11518e900f6607903d02f100de0028d931d4e01347568eaf0ac2129401b8de9023a3934307820b0c6e07ac01e8e2a806f3a9c7568eaf094a00146c98561009a183c01b81ff007b17446038eaa806f183c7268ea71d5a3abc25280051b26158401b81c9129a00146c9800103e207ac6978e2b00a202fc2e88116806f00146c98003182a22fc0f58e2a800b0004002803d00c23a9c0438ea9006e37a409580531d5a04e48bf84b718ea03040548d2f0a0e140c04a805903c238f47588eab02e2112c1e0882480a7021c75485190922021c7548061007a0014226857101a500de0298037010e3aa4086803d0c1e1494872403780a600dc0438f5b1d51014e0438ea900c23a9c01e8eaf000a017c25284a91d5a31d4029802702ee15c42aa8f5a80bf05ec0438ea900c200f4002810d173a017c71580c718ea014c01381770ae21adc35f8e850c1e14944d440c79c9a0184753803d1d5e001408685f30006000403b80a7038e1c5c3ad87c51a5e025402c81e10a0205c40b7833f0712057202fc05f1d6200f4757857d01d5017e0bd8061007a00142e784590ae2017c0e380530649017e0b9817100be3dc2053c0431db9021e0438061007a45fa043c005014e34bc043818d1bd1021e01e8eaf00c23a9c24d8086814f029c0868061013a2aca053c03d1d5e0184753849b000a000c00085011a5e031c75584db014e37a425b8c75144e1c443ce8ada814f031c755850b014d031e00080050a0234bc23d803d1d5e04342f98003018e37a42bf80a70b5a39340c787690f89031e01e8eaf00c23a9c24d8005000612dc63a8a270e221e445068eb10ba2065a053c03d1d5e0184753849b021a17cc001857f21da1e5c3c58f510b79018603080ef1d5901864c58ea9007a3abc00280030002141424f806102261ea43d28715018e3aac08d8d2f144e31d40538de91c9a15fc105817e823713b4280411393163aa40308113007a3abc72688c109aa315a089c00501a7009c55040c7807a3abc24f8005021a17cc00187950e2a347408d8c75144e39340ba8d2e80c31574754803d1d5e127c0698c75020a031c01e8eaf093e01840898d2e81a73aa401e8eaf093e046c07540c1800600f475784ab144e1c6c3d787170eb603e408685f30a6e141c2818eb11d5617440698e2a80c300140378ead0002140401e8eaf021a17cc08284ab001100f601e80c11d4e01842b79096818300040868a6918ea0304697800302be3ab43028eb102aa3aac286843d09b606140b387a0830b12e475541678e2a43f20afc03d000229a463a80a90a0613820aacf6d00790306000810d000a2e740f085010cd203043f68eac818314ac00080050a02078401e88cf131600f6000810d14d231d42f98ea9007a3ab46088505020a02a4753856f0182135429b80c782aa1ea2060c0a91d4e0414002810d0be6000c000912318ae34bc2228a271d561c6c26c8ece807b3aa4000810d14d218147268eb101823a9c2b780c7036637a42c3803d08e1031e002856f00c204343028db102e103060868e4d0c0a3ac4107800114d231d408085ad1d5201b42f98003093a010c03f87110e2e1c540b4875b1bd238340d990d70fd63a941ff872c8153001408685f3000604e4607903d207d00165ce810d000a34bc0008059009204345ce8ca480930a24060400989aa13b40048536800b))))) (q (q (q (ReplayFast.packedGroup 6 0x42426b8536801b1e7c0058eab00020034756851b0a92135425c400d8f3e0e5a005cf6d001a34bc72680051b2607c400380371d4e01340058003009213540698c751a420642006c0171c9a02942748ead09aa00146c980371d4e000c05f8e2b011e047c10481eb001a006404180c70136000418380f5044e3a9418d8313061a3acc74f865505ee031416d4019800a02fc0ff400d8932141421d806d021201343df872d1f961cd43c48795029a119c0068018817f1744041c0a509d23ab401b8ea709321414726810909aa00146c980031d6202fc10785f9048214dc0f587a9010638ac3ca8c7501122ac2063c4c3014b029463a84eb018e00142e881fe814b029475680371d4e031c72680051b26000c60787110e96174416e8e2a818f39340528ead021200dc75380031d62083c2fc80bf048207a42758c75094e020c5d240bf802e1d5405f8003006e3a9c3ac8715181e31d43ca8eb11c9a0014558808900be05a4040c0811bd102fe01b8ea70932005a054c28918910296726800b1eda0122031c4d5238d016e15a8e9e806f00146c989351a5e00dc0928006806f002c7b6814e801700140638d2f019601440058ea709da0292005c03703d2002c715805b1d6208540028d93023e3abc00190b70e6a1d2c0e7403780c6031c69780cb00a2002c7158eaf000a364c00080bf09d213b42bc803701f200ba031c0c71a5e032c028805b1d623abc0028d9300023aa42bd8063017e135427484ed1d5a3a9c5588de11a31018e02d8eb11d5e3aa42bd80cb000a364c0058e2b023e000c0f480a91d4e04ac756806301d5032e02d8eb10966055202dc0cb018e34bc02d80bb000a364c75784ed1d4e15842748ead094a15e40058e2b129a00146c980f983d6393202dc005018e34bc06584ed0af23a9c0008d93001638ac08f84d509d23ab402d80bd03d2000c75790b70e7a1e3c68c801680b700146c98eaf0ac20134252800300a2016c63a8e83181e1c4c3b08fc108d60544133899c819700146c980cb1d4e002c71580c71a5e3abc07c805118ea12a43838e4c81f3032c75380c71a5e000405f81e91c9a00146c98eaf001638ac08f8003216e1ce410486371d5a045411281168197002c0638d2f000a0004007c1ff2245002e1dd811b1d5a031c6978eaf096600146c980030bea04140948e4d041e032c08482410eb21d543a187b3033e37a410e813300163a9c276806302ae026c00080f501f2134a005c1090bea000c10782410eb21ecc39c8755013612cc0028d930002129439b800b001e055c0c381888253031c69784b302363ab40828eaf0bea141c0028d93000607a427584d509da3a9c2b084a5025214dc3d487b31ea216fa094c11b1d5a0424726410598ea0414094411b818e34bc25984e90ba23ac408d81e909d6055663a81290202393208dc5d3018e34bc2e88eb109d23abc08d8af109d601bc7268c750c7a3a9a08dc00522e600040638d2f1d5e364c712811b00de3a9c7a8856112d1046e0638d2f0ba23ac427485171d5e026c259891d1c9a083c06584d301f231d4080812881f3190c1838051189200ec17182cb048e085c74e82c3120204e2065c5f7000a364c0018439088a112c7538ea90ac2126c2bd80ca818f393407c8eb1031e393407c8eb1000a364c0f880071d5e047c1048117044a045439c80c7023504563ac815481f312cc07c80051b263abc00180fb041e07c42fb8007048204ac3ac8ea70f2a283408a40f998ea03e4094c1291d55055e3c885f51d56000c28f85231d523acc2bd848d0c721b842de41299d5e04a475685f518ea12ac00180051b2600fc03f87170f163db47548f510af616f2094ceaf18ea000428b81290a9200146c9803f0006135427484e71a5e3a9c2548125032104a65ce86f9218904960f88e4c82433d7c75440ff9d060bac74f8699000d0296222812080c7127c00bcf6d1d510036132918a800f3ab407f80051b260114001800d1d5e001c75384a50ac22e3c0318721002e0a92003c00d1d5e3ab407f80051b260114003844302523aac26c8503014a1c9c3d781250a7504a67b68007801a3abc7568ea91c9a14140028d93008a127c00384d91d5603fc00185fb16521eac3ad82410f8a083c1ee400d9d5a03fc0028d93008a04a47548f6d1d56136428180a50e3a1c9c3ce87af0a76055c868800c82af3db47558ead072e3a9a094cead000a364c022850502523a9c26e8499000d04a6756815f000a364c001800101da39340db8de9023a082c0ab8eab09b204a42c485f31d8d055e0028d9302be000407681b71bd204747268057008a000c222815708ee1c842ae82a482bf3ab40028d93008a000c63a815f144e0644388871b09b21d2c3d78eab02ce3ac42e88e2b05ba39320b3cba51c99057e756800318ea2fc4753898b1821053e27380491c9904360028d93021a135444d871d0f3a2b6c6b88ea8821b37a4086820b000a364c001815f1d4e136c09485f3029d057e6f480051eba3d7c0e28ea91a2e331a0a7c00121922a34666410d841600146c9811d00d207c407d80450126000c0008c6f066a1d043a18f730be61c7c7e087591136053c0a684d509b61574753805708e62a3421c8eb104c61c22069c4d509ce13a40af8ea71a5e1c8438f808d01f61d0c0868e2b1cfa034a086c0051b26047c15840d38ba2) (ReplayFast.packedGroup 6 0x3ac40058eab012600146c98001006e31d401f81011dba015438b830d06261d6c74f87e9002a014c1108d2f0bf638ac17b8ead03d606ac54d8ea6806f00647528049008a00dc186805a808b00347578eb100163aac0028d9300da3aa40228ead21a23a9c2b084d7009901160368ea91d5e00146c990d11eb63a9c2ba856110c900de75880091d6614a400c8ea5041a002c7558093000a364c00087310f7e1e0c3aa80151a5e0254028803703d207ac05e8e2b05c6088407a83230efa3a7a01bc20d00163aac04987bf0eaa000c089805a802b08340028d93000607c400381130d1e3a7a004c0191d4a08340068eaf1d62002c7558093000a364c001866b0636005475380091a5e011407d81f1006e01548688ea900da10fc65e9125053a1d540898e9e80ab019c02a4037802a3a9c0068eaf1d6200dc63a84a304f500de0048d2f000a364c0f880fb002a3a9c00c8ea506360834758800b1d56024c8688ea900da1cac38f82af01fe2fca004c0151d4e00347588001173a002400b803680ab3ec476e4009802a3a9c00c8ea5063600347578eb100022e748688ea900da002401bcead0a362a6c27886670c121522004c20d00163aac0498003000204242fd8da121761ebc0f480092245005600a806d006d01360058eab087a00146c9804d243500560068eaf002a126c01bcea921be3ac200ac00b1d56024c0068eaf00323a94106831b006e31d400a8049820e016a00ac00b1d56024c106831b006e31d421e80051b26158402680030e5a1cac89287390f1a3fcc3aa846509aa136c697805109d631240f482e3022642dc74f8015238e2c5c74e403780ce12a40808fb1014d00660068eaf1d62002c75580051b26000411380190a36382c74e80371d4e01342b0843d009231d425480a70e221c4c3ce876108ca136c69780951c062e7c7594049800a364c0068eaf006e3a9c2b08eb100163aac001800100923acc2c28e031a5e025c26d8589023e38aa024c0051b2600dc753804d1d62089c00080190a36382c74e800b1d560c540248dff012e025471581fd08b634bc3e784db1fdd01260058eab1d3a191475380051b2600045ce8e9f055e3a0c125919d17f21de469787a3026e13540548548806f3ac400c803718ea089c000851b1c163a7415782b51d063a7c12b810700163fec75540378032003475780370946048201bc101000a364c01f8eb1044e000400c851b1c163a740068eaf1dba1c4c38f80371a5e07c4051827f1a660aa474f40378e263f043888771000a364c01f82270002146c7058e9d00163aac0018095153601bc701839f1bfe0b8c0f48eb31a360c1c74f8b17058a467400a90ae8033003475780051b26000c75685fb003231d401f8e3080330ad400680071a5e009c7588ead02123abc2fd801700323aa40368001012a380c759800b1d56024c74f8c95061e05b43d68783067a0ce4157842304523a0c410892b1f3626dc1f84019800202547018eb3044e002c75585251c163a74178842a802f3abc252849f05710036758800b1d56024c0028d930006437c754806d0a1600340778ead000e30440848d2f0766487c15a81b71d3e37a408e80171d4a1614759830f19061f4c36d86f4802f002c7558093001f2e844af877a801b3ac40028d9300060004006800f18ea00fc080807f0e261c7c00b851b0c0a152426a84f102b9005e00180051b263ac40078c75007e040403f871b0f5e1c443a5873f0e2a00340058eab21be3aa4285806d01263ab40038d2f00ba00646f4811d0416060c3df80170442089c7158ea50806423200cceb1001a001c697805d012a3ab407590df1d52002c755850b087e000c0028d93001e31d401f810100fe1c443c8848b0dae1c6c3d7871500da16440498b9d044a005c104812f041a38ac752813323320ec4839803b048e335437f4017812a002c755850b00da024c00087bf060e058c07a8e9f0a523acc1678e9d00c614e2007c00d21be3aa40028d93000201dc1d980171d5a001c6978037001e07a40f591231c561354110800b1d5617c42948adb00320efa01bc00101da1704030400f802e001c6978ead021200341d9800b1d56437c754850b00da024c0078e2b044200dc2948eb300b60c3c0b64037812a042403b800b1d5610fc285806d0126000407a83070e661cbc3cd875b091604e414e816d1d3d003e00080ed036e00140e5800f1d5a00146c98de9023a01dc0058eab0a1601b426a8037009200642c28ea500aa30646fa8e9c8093362c0608792806f072c00281fe8033002c755806d01263acc14e89ab1d3d001e0028d9303e2001a00bc001001a03b40db800b1d56146c302854909e20434697400d80163aac86f8ea9087e142c7538017091600dc0068101020e3a7c347829c801b00dc28d800b1d56437c754850b087e3a9c00c800d0eae1d0438980051b26013403680930006000403f8c7507661cac18380491bd204740c18083012a03d41cf82211d4a38ac1fd90008107000401b851b001600643ea4049844a06dc7f3403780163aac86f8ea90a1610fc7538019001a1e9c75681091a990066753800b1d56437c754850b000a364c00185f30c0a3ab408484d7007a14dc63a87a70f561c7c3ad889b1a5e332490f81e9036e1d146f4401780163aac86f8ea9087e142c3c987950f5200342f986051d5a)) (q (ReplayFast.packedGroup 6 0x69c0ce4031804e27b2010c66d005900264ca83f91335000e0018027006200fc01a802306e6205400485d10039002600480210cca1a5427b40318006002437c80d70cca132c01885d9019d00d600480030df2035c0108c170cca00fc02280350d2a073201ac0090df200fc0018035004e035c37c801d0ba21bec7a88023102a0d742ef84b300661b4437a83f307da0aec7a8803d225200da022c0df01ba02b4264403f804e008400180090df2035c01f8286807b2a9c52680851ad900d60138009004245bc01a80590d2a212a01ac0090df2305c010855319a2000c06b8665007e0a12010c00300121be460b802108da154c149846f1122035c3328027133e00fc61380ce8043000c00486f901ae00842658031007a2a6c73d82aa804300243328021008a008400486f9182e000c01a80d70cca1a540e6847701c200e42ac8e7304f1011602e869509f50086013800300121be406b80351c6e115c25984c310b613b401f801d00ae17447a884930066008478580c312fd00f600486f9182e1994265803d0bb213ec16a8ebc806b00d44f0403f80121be400e8c170986131c2e8829b11220faa018c0090df2305c33284cb007a33a42ec82d70d160bf41d14009801200c401ec665099608b414683d70cb60ca40f1867d07463af46cc40318cca000c004803f007a00c43b1915306ae176400f86b307d2103c1a540319ea200c201fc1df03523192018c03d0006199401884fb007e073437686b113f100fe0878c3c806300f4001854301ae199401f80310bbe3d642ea403180660c5c1798030807f150c29f866523d6267c2a98e72807b199400491eb003a17440d490f8806f260c01691f7160d00c64c18b071556223454c4021908e191c56a40098cca0024265800300421bb44fe84c30d6620541698099184e3af433290511b1900862e886ed0d8a0072004c6650dda19943588eed0baa002401084fa80131ac42ea8eed001200862a1910c80131ac44fc86c30d8a176c0f28e3d00061d941f280990cca13540e684f701be03dc08780ad0d3a004c004864305ae00ec21c8021006200dc033807d16c62db45b38b6f16d6128418680930a060834822403796822cd459c8b3f167a024c281806d001d00c638887190f3a1e0c25f8bb117422f2a010cb5f165a2e2c5c68b89007e03246c184be80131b0c70982da8007199401880090bb2000c5438c33069a008418282ff01660b243f48ebd0d390086004866500061bb45438c330bb200c401082c905f213d2010c34d0d6630cc2ef866506020fa405983f31c061a7429f8e7513e9000e37380090df2305c0228031000602e401085cf1ce5000e1a680310012199448d80f300061be460b86e7008a02e401080bb0bb21bec84382af004e00dc20f91990b6611b455082ad05320fc42e181c3089d00de33286f9182e1b9c00480450172008405d80310006421c48d8027055e079413782ad08da2a842e181c900e1000e00486f9182e1b9c02280b90042079405d80310bb202cc1b48665059a0b2400183e705ee0be43f4803b1d7a03d457e852508da41cc01388b90dba170c1f8803705420adc1e383ab07321c14328866d11a500de038806b05460722010c5db0d7e36fc64e4009806219942e884c3001200dc01086ec806f1acc1a68c2707d60fbc70580b30a8a00f2010c34d0012131c04d866504de0c146ad80b9059a00ea004c031098e130c2e8809b0cca00d4010837b113e309c1f78e0b1c0e0b2405983050992002437c829a801300840044031903e00dc61a881f0baa1ac42ac8045017200c2022c5d90cca13ec1e684051d7900f63328301060a212c1668d36806f0a54013801c80331b4c2f0854d0b26215c7cf87df0de21bd410681090a120c6c720858e802f0b2420783ec802b072c2f1400d919a137c46a400b890e188c31f400996f22d4a003c6210cda372a000c0011c990016294905a80070f9458d4001800a364c00180010012083c0778ead000e04242fc8d2f002e3a9c00584d5224607a412087590e860054754800d010d005607780071a5e005c753800b09aa017422184748017005c753800b00da262c754400b801203bc75685f90212002c755850d041e024c38580ef000e34bc00b8ea700123ab42fc810900163aac286820f000600646f48037001a004c759830f062a3a7c74e825103d214ec4178240801b03bc0038d2f1d5a3aa400a8c11093e003490f401580163aac21f87150f2a03bc7568109000a364c0018cfb002a2b8463a403781de002475685f90212002c75587a91ed100660028d93023a005c75380ef00123ab42fc810900163aac286820f000614ec3d487ab0e861d6c0c18679048a0e54754842307f6124c2588ea4802f03bc0038d2f00123ab42fc810900163aac286820f0126000c26b803d18ea487c00b84a509323abc75481b7056a37a474f80690516084200bc457021214dc3d5875b048207a4664401580120014044858700be0202006c1b71d5d00260058eab0012142c754850f042100260068eb1002a002400b8eac80130024759800d1d5e005416f8c7500920064752820d1d62002c7558093000a000401b8ea71eba071411290d10fd23aa474e831300da1cc43c182af056a3a0c39d8e9e806f0024759800d1d5e005424d91bf1d5100560048eb300323a94106800d1d5e) (q (ReplayFast.packedGroup 6 0x2a2400581df00a2322202ccbff0fa101462ef924114720dcc028400b86fa2b540298abf00162abc4aa8cb31576267c2ef805106e621a2029cabf00162abc55e8c771575005e1688017151228641568892802f2afc21180f112aa02c455d8ebb0aa61082005c34d01d6000c02c89f100c2014c37c89550da6299401389ed072a2b5455f8873014e19ac8f6826904ca00cc0ee8239001604ec33f8307002e04fc80d4061804e27b453286670176093454486fb06a209c421a405392aa000c532802713da0d8402991f7157a2aea02cc06106de000c02980ea80a301441e4805913d901462ef80ef159a01441f58909039625540138a89046e27b43b383bd1532179455d40ef81de33c44f6405187e6014202cc0030cce309c43b86fb06a22af41398abb09fe11c42f6916517760164208840d0a8e28e430a88670b9234044aa405987d201641ac40ef81d6199c4408abb0a9a1b4c55f86f90bbe1bb400186b3155e13fc44286f5193634142cb40ed840609f2074c37919c9038653e8267139d020e5a9808281bf10d421983cb068d01460288acc818331c4920851507fa0d7c2138429209a3dfc083820f0181035e7a8803281a73d4454a4017812203a2007c017001d006600b80188083005c02040cf802e42ea03cc01700f1032e00b895e8053005c01440c9802e40ca063c0171b41031600b8fca8187005c4ec40c1802e32e205cc0170fa5026e00b90448127005c3844091802e1c0a047c0170e65023600b872e810f005c3954081802e3eca03bcc1303820032037c3df1c06029a024c6c30b91003648a800d007a02e448c802700920ee42e58ee880930244006c027001a050c01e89070126244a006c06f0172246401e8075034a01dc013800d009212cc80c81cb0bb6156c4d2406f80de009c05d804909660ea488a406f922a23fc01e8907011a244a024c049057602e403789188093020447a8049010e098450c4087810223d40248915069202e448c8907004e003432788ff070a35e40a14049804e0ee4013800d0092021a037d1291229012605c8027001a00f403a8143070900f6024803d010223d4013806f07722af4461814302e611c427f8b6880df245401e808e8093012404088f501722464013800d1002154c5b8844900de072c0ef807716c2232c1a089511b1d01be04088f50092154c01e80c30172009c1008af917fe176c2eb844b0ae21814037921f01362af41dc4049922a00f447f890708c6012409e91791215012605c8919122a186c024923f012201dc4838027001a242c2a686d320f102460408abd11e901260ff81cb01722464013800d11962d8491f8076807b030c04088f50172009c006803d1b56232c48a83d1018100f604088f5004e003406280c700ee00f40248090807b031401e40c7818a009c80d800c818b02e448c80270286245430d86c3010223d437e8f53077218c2061c91504c202e48f6891881831fdc03b40bf86fe18ca05cc0b9010223d437d8027100202fc1b383b8817f020447a859f11c2009c826800c817302e401940bd84762e5205cc8ff122a300447e40b387f201c2058d1f706ee24ba049d18d1215024640888e0811f23fc7f888fc8103023c03b800311fe009c0068423122a02444658093118e32cc48385531df21a8c70f80808127000c013800d01e2077c4a480811df22692048c915011e01dc013800d04ce0e1409e923f004e003413381430aa61a8a047c027001a023c1a988c6811f0fe4013838f0019020648988ff122a0204046890681030df42e5855322e645fc5ff8d0b027a04b40b781df01010236444890a811727dc49b80a1131d005e7a8801680bf05644488ce50075005e00b8861011a205c02f912d1141017e454805f011e02340458816811f397c447408d811e20a40468091115211e405e408f817e005c07880b28117243405e405fa25e22d200bc0bd06fa1dd402f8f61002d017e37586c3111e017c40b80170dfa023c046914123d6210a02fc0170116023c048805f0126009c42180b1116a210435780b9190e198c1688390816722d4058d12f1151024e41488a9004e167c42189631099017e00b8d8f06620234048834905de20a200bc027108602cc02f80270162205c047809300ea077c00b89211a6a32243598b83184e148470c405f804e02c440b80bf0b16017c3ba81df0116023c049808d01221bec8a98aa50d662e045c18b4d0a4207ec63e810f02220e6a05fc0270166210a058c0b1017b009c42140b1817a02c441440bd921a2af444740b9a0322142059c7ef10a102c6046809108f222a2056c0f304b902a636183f11509029e3329016814b2574547823715c5028e01d88911b7d026e20b8c67094e341a04bcb650dd9025622a898e81133d444da4087a01201da041c47108ee01741954081801a406c03b407f8bfa16441028579013a37ea03ec145102501de47584df11cd01c621390090662098469f82fe80df0a0c47e406b8b6a16bc1c1400b8dae002a031c44706650186416838a80b7199402d40598dfa016202fc0b107250106020903280b71be40b0405981ba0cb202ac0d906b5014e5668a65127e2a22028d01501d501367a88a0e80930d24148404594f61b9453d8a5f0b4229c201fc15b12e100f6013800d07720e1201bc98f13620a9c4094035806a314c0cd8c2e806b) (ReplayFast.packedGroup 6 0x26a014c0131ae22efa009c00b0002127c2528bbd01e62eea000c00500020adc01c81b718b5000601c8001001e018437386c30dd603ac34e4001800a0adc62d8005055e0adc00980011725004e00281bd1781000602080050086004c0cc82a3056e002c0e2804903d2011c00786e70dd62f145ba8bc31776025c0008b85061e01a410c8515009e047412481070052021c048873921710126002800f0dce018436184eb014e170a021c005055e0a8c15b82050dd60184182804700862d42023c0611755010e007806100860c3c5db8ba680870bac023800b0d861b1449188f909aa3d440c5808b05d2326a020c00f00c21b9c375869c8073001415b8bc0801f003c00fc2b70009004e3618de2801f003c3438013237e2ef2009cbbf00161b0c24f85c31781003e34386e7001e201c5de400f80c200140058bab177e042c2f986c30dd601b42828499177611c402b847709aa05f45c284450a7613ec3d2858501962ee2002c05300260014005800f094612a4255801f0a862f72009cab50009003e002800b0d86003c59d849b167a3db41f88a290091003e00780050d8611c42a183f0801f001400580610dce1bac34e8b41093e129459e8013167500160078b4300821b0c01c8b3d0016001459d849901d62d02002c00f16860104361907d000a2cac722902e800b1b0c238800f168600e459e806d00c22cd437386eb008613c402e8e3b0d3a2d0423b80f71bca02f45978b3f0a06018459a80410d5e1bac02880671666197406680050f0601e459c406780060f6a028c04100c21bac171807305fe020410387e88087003c361847109aa018459a8b2700862d1c18789231bca2cba021cb270d8611c426a8061166a1bac34384fb088a2d4c0418b2f12460c2c1848b3101de2cca01cc04100c21b9c37584f30c0a010a007c00f00720142029d0df0081014603086e70dd6010e8df869c807335c4007c00b0d86003c00f86e505d1007e00586c308e2007c029400f80160104361800f00a600e4253849d01d62f7201cc00b00a61b0c00fc04101d603e2007c4d50082018436186c5001e2f7c5d7801f0c0a13c42e68b55033206d417182eb0ff22e5a00fc6c30b86018437386eb0d3a1b0c00f800b00822e2401c8bdb088a38ec7838b5302322d545b580f11c0607c405c40398be62f7403086eb175e040c36184d50966140c7b4870d0f4e10e423e400f8d8641f4375801f00ce002c02080610dce12840218543014e2e34028870d17c600e421c850b001e2e640358199034240bc5bd400f80722e340308bb300821b146a5838d001e380c5e6406b971a01845d98ded09aa019c0208dbb001e1c4438c8bcd0f3a1e0c701832f097603341c6864305b62ea2028cb8d00c22ecc02086c3088a38ec7838b5316ae04645b78b991c06069c0f886251799010e361800b0942170c02086b117ce146c2a184e71ce5010636186b101ea014400580410086014c23884e70ba9014e5638296808735c407a40418d86010407a82f508e1010607a80a90086014402084f300161b0c2a180499ea20ba2020c049008214347b68bd080832e1c020868717b101060588b770342083c0308bad02060c3c02082ad172901265c3820f00c22eb40338bcf0d0e14445ec80290e8602c45bb80490b0e06840df8b4f16d1010e054805101ea010c5bf805301622fa2029c061176a002c02880f50d8612a42518bd717c211c4278827709aa150c5ad806b1735010e5c881a1041601845da868717d60c3c081800b00a62f5c021849d01922f842878f6d17c9014e0308bb5061e1b0c23884e709e22f940298b5a8153014407a86c3001602a427985430a8211c45dd849d092e2ef2054c00b00a21b9c3618bc10c2212a425180a917762ef409a81c880d701ac06a40518dce1b0c07f8b45020203d459586c30b86041459e858700a22cda082c00b0b2214ac23d84ae82031b0c08081050b922d0a028cb3d0a2201b40308b350d86150c2388b2d1676083c21d8687168e00a43ca848f05420142082c6c303ad040659b86e70d8606e407fcb430c220fc207ac0f500c21b9c375869d001646fc0808def0dce1b0c07f410181ea1b9c3618b4301ff184c2e140f9979e2f4c2508b3a817b0c2c05e8b3081ef01846f6810b166903d637385910c1a2ad2079c6c308e21bac6e9841881e337cc5cc40ef8caa0cda076cf51137503ae30285c2817b0a8459b40b980c22ebc5e48b891b3e2d52058c6c30372172204dcbbb09e22d42030c2b500c1024e49e8a7880f73d44006406185661b0c3758b370d322efc00584a709422eec5de84711eda374c27d40538a1e09aa028cb31167a18ec5a340318da2186403d8c7110220ff458792410852206c09186770cea066c2c180b880170a0c0054017861a042c04d400b8062002c4d0887706fa005c0f48abf04ce01441e9800303be014c03a858b01d203b4030855308262bba030cabf10e62aec27f84710c66203c714861f0c3a047c0a581d30ea2024a029c1df0006014c27f847100c202f40d44061a2ca376c2c88c470a8e47d2029c0030d86125472840518016268455f82671cb9005e4aa800b13422afc4f38e611575002e018800b002e2b545328667201209841a682ff0066211c1ec4017801627c45328361201209841a690ab0576322c2cf8a888017005c1be8ad500a6)))) (q (q (ReplayFast.packedGroup 6 0x1ea05ac02701fd02ce05980a8815f16dc11b80ca814b001406b409986c20d7c05e40838106199c04c8606814714bc0054099804e0fcc04c8c3301ae1b4437a86f30bbe19ac64c8627186a09ba04cc3f301ae4774006408385a2003404383f300ba002c00180070c36020c8fc80a48107009c00183e504020b441f082cd07ca0c9c04c808708a6252405780b500223224051808308e2089c70c85210a4a157a052c0a5085203da07ad1ff001903460198abd021100ce06a811d001a001c00880030846035430d800b01a2166c01940d58bbe267a00bc0f5014a20cc07b80f90f6e405442b85e1085a19c4200859b002e1802068d1f901f100ce2ff8603014900460088003002200cc0688045021e045c3db40d1882a01fe0268059927e0432019cabd01e200b620a810a80232af40038011005a00cc06881090216235c04d40338cce00cc08680b3021d00ce0258013017a24fc064402d8aa6077c02c40118022199c0068007157a00b4019804b00fe199c059804480ff199c3db80b3022d012e026893f01dd00ce30d811301ee03c4084810b0da617843db901b06c2402437a86730ce204f402586ab04ca102403f85510a9e14cc062402d821a026c059810f00230dcc019400d800e04ac0068fff004e00b4008804918c100460088c63001a3ffc52386d30256021c09186f500260fcc4438a42802304ac043800d1ffe291c09582e301aa29dc09182371f261edc3008011085904ae1768ff7025326fc003cf51000d015e7a8805681c33d44070408b9ea2022a092cf5115c902567a8809480ef3d4403b40a59ea2029201fcf51007d00de7a8803680133d4400441239ea22c0a090cf510465047e7a88efa823b3d4418b411b9ea2392208ccf51159d045e7a88a60822b3d4441f41139ea22172088cf5115e9043e7a88a74821b3d44504410b9ea22972084cf51154504167a88ad882073d4451d41019ea2269a07fcf5113ed03e67a88adc81ef3d4454740f59ea221fa079cf5112b903c67a889dc81df3d444e740eb9ea2271a06fcf51140503567a888b281a33d4451840cf9ea228fa066cf511361032e7a8899a81933d4452540c39ea2299a060cf51132902f67a88a2481733d4453740b19ea2252a054cf51128102867a8898e81273d4449b408d9ea225c2028cf511115003602e8f51004e00b44e2800704ce20ec0138f5100a2260c34f8007001a2c5401580858b46002a02fcf5107a2001a028cf5100a22c7c4b58a51005a3d4440280cb001901462cf8051079200b2028cf510be62c0c58a8a510daa01d44c18181001a1bd41f98d528067154c14f401f868609ba008c4010185001e00f8011000e2a9a008c97f015200cc5808149002202e2019c0a9006625fc02f89c100a2007c5538bed0a561704008917f1dca115c273919515cd017e028801f1de22a9a028c01f154e2c64008805114f900ce00680330023000c008403d846205040b5403392fe050405c401195ce004458c8b11003713340054011803e2a9c455803307922854042801112ea0f1445340118066021c2a9801b000635a44e0897f15ce028400d8027007a2854042801080672c445808027142a0214068800a803f006c4bf803300be007c1188915004e2854042808d160230fc0188b10811b02344e0805f0b8245fc22b801b12fe000c37c8ae71cce3a22046c08700bd007e054803300be006c4bf80851022293400f8428810b006c058405f87a6108c00d897f114a2c64042805f08020ffc5888027142a178436988570c021bc42c880930a1210b48b98365021604f40468e0f0779017e00d8b191f2625fa019ca7d003625fc01383531429006e5888007154e1b4c019805f14fa006c1f980c0803722ac37a85df0036077c0138c8880bf1b4c0038aa707f21bd42f485e7000e2a9c1fc85f30da6009c50a81e9114a10a421386f3020e0c3c0678199201e177c48e8027039611fc4d240339622001c5538b1901924052003c0270066108c02e869f000d00ce02e88ab163200cc53e81df00ea162c074805f02a617bc01d405d8df6017202fcb19001a22ac05e8553019a29f40ef8075082607fc2c5805e819b00cc58c4007954e001c0338665142a29341af86fd001a07644d78381160204f42a9923f22de08145b880df1f5e478201ec9c1027a2854453897f007a04f42cf8aa704622bcc57f800314f9032e1ab8d0e800f2a9c75f8aa7012e001c4138a7c80670144553803316922452028c59f149a235c5884033938200cc5538a4d004e28541fa9008806727041e98879142a0d84804869f154e28b40288426800f2c8c4e080070065032621183f3145a03061fe8887149902f658080270b56285205cd01b14f902c64bf813d0282052448a8d6b16010176333805c8153009c50a409b9ea22a72000c0011ac9025e0008f12812300046ed408780020a22041c001194101e600084c080e70004341406b80024592034c0010d2d019e0008f6080c30004863405d80021bb202bca09028225c2029d02500a30b94645404f91e6002a024c3f90835011e429800a80870fe41c7404188be002a01cc45d001500c62ca800a80531184005401f802a07ca009c0310181003e42c800a800b30040054001803e002c000800f000a01843618bc517560c3c0098bbf00522ef424d8bbb055e11c45c984d51246) (ReplayFast.packedGroup 6 0x2840778025078a03ac014c82b012e0032012c027005200c406f8017004a15a403480388063007c00b83c3005e008c02a402f803e005c013802f079e05ca017c0170052007c01783cf0b8e049c6c381211f3e047a017c027003e005c1e7859c805300d400b401fa2ae005a00cc0270115005e0138019003e005c0268029004601640774029809a024c11b811c802f006400f8017006200a41b09009005e014c066402fa0120d840178f7b00a616a2017c0530111005e00c801f0052005c01180b9008a01f40304017803e00640148017006e326c046802f1ef500de1c180510221005e00c801f0052005c1c189db022e044200bc39500fa326c00b8d3c8063007c01480310092004c01b80448093012400c403791461a940034031802600dc00c401f8032009c00f80df006203340098037809202e2018c01f004e037c003802924cd007e0148027003e04342a68030803f006401b83d30be600a41fc807100fa19340e580730292007c02f40738ace152c35089e90bad01c600385f303d2406c804814504ce017e1b08aff204a1934645810704120c2419c8d9d048100de0038029006e008c038805f018101c600386f9000203d201bc029004e326c05f80a904ce004c01b40198032001c038810b004e03c48048267010e032a00cc02701a601c4085810901e200a403e8019013501c601380f10052004c065805fa4ce001a014c05f0052034a02fc02700be008c01480b901be012403380cc8033235c00c406180c2043a00fc0a9003e0d8402940618ffa006202fc02900be009c066812901bd017e013801300ca00a405c835313b500a60148006803b007402240518ffa033a019c4571f01007e804805f0709007611b80a8802b072c2ef847e8027009c00f800d00261afc36580d68027001c00f800d010e0194001801300c2251c06b401380ee001c03280150162276c00985ab002f0064046401580ee021c003800d00ca186c0418017002a01440098a99046e30ac2ef801d00650146069811b187d005600a809a803b00743b381cb0bb90056006808700ca186c0098237002a177c00e85dd03961d9c0884015846e019404186010066052400a8924806708dc03282e300a2033c1b9922f002a10b421483e90396051c1868401057607d44bb864a802f17841f88a991b9e034a001c087003e003403b8553004e0194001803301a2005c058809b013e04f42b9859100d7028c3ef401f8106227403b82d1197e44cc1bd807100d6037400f8667069a2752035ccbf0cf622741d18e0700d61eea038c2d100e642aa035c2d107d2102c05584d11121008600680a1023200844dc40678fee001a018c0310ac5017e0548149017100ee038809a8047008c03b80750cbe00ea015c69f00f500960268c3101bd008e035805f00f2001c03b802b0b22077c01d86e900461afc2eb85db12ce0094033402383be205401180679caa080202fc0770cc2017a01dc1df0076036407180e501ce1f1c0338e18807701ac03b80750076133c3fa85db0a52059201dc07700ea12f407485ef1882224401d83ef123a39ec1474077800e01dc006861b03be020c1f586bf0bb612cc271407783be0b4404183ec80df009c03240618212004c0644035806a018464b40578256001a01ac0270b620f0c2ef831107e6015c01a831080af3e44075403587e6177c01a89d280ab02641c0403580c21bf41ab8437006a375c6964035827a01746b58035040a01540be8a9b22dd015609e8d6b006a001c37e807b02621644048807703fe47a4102805d0b9e15dc1ab83c31b1e015403791e0806b001c03d8035079202940994035874e0f2403d8057074e01ec2a1813d10d61bf430990cf22ae0f0c6bf82b701ae02b401a413381fe05040794077840a234490f81ff182a01da098c5790c2a18447ae8d91026104be1e180ea825b02848ca8092824703fc4df8100822f17840538a98813b027407f4105800e14ac2a180ff0082465201cc0ff0072037a04ec041000d022e032809d000e041404580ff00821394295817c820b0f7c04ec093009a08dc08b80ef024604b4895809d0cca013409785d509f604148a5412f89960072096c093009a0194050870f01fd04ae78580d68247024c0268237039611fc08ec04d021a24a442b411781262fec02641058aa624a2005c4810015040e24c800a81fb14c400540fb8a6a002a05ac52d001502b6242800a814f166c00540818cc202b203fc6f9014d019605a866b00fe01940418cbe80ff017407880ef00fe0204003836f014a03fa040c0ef0cce0034035805d016a19cc33880f107f20b8c08a804d15fe109c11e822f010102d607e800d01f6017405a80f081fb0174078864300ca03bc1fc86f301f71b4c08640b5816a1bca06dc0870021019602e80db000e00340788667000601ac032803318ee037a06dc0831016003425987e701ad02d61f983f918e203bc20e80ea802b0ef400a8f92813f199c0418381070a0d941b186a706ba09841f583e9226603f40e582bb001a044c0f981f701b6192c11580fb013e19c433984b50189019605a811700ba03cc0328103020a154c08087f1000d04164338104822f019408180f70026001a032c0070b3e03dc07980d700ca04142a987f10d4604041308195022d01961b9892f13ce09840808065022f251c00640bd98aa)) (q (ReplayFast.packedGroup 5 0x21c01380170016170400b8553002e001c0148570801700040188017001601ec00985b70142032c0448095010a0e0470880150b19004e018807b0002001c00980b101e2099c72d4013800e004c006807b0002005c02c803d0116177c17980d68027007c044801f0062032c03d8013000216dc04a8231002e135402a838507fe07e4491842c803f04a4009c661006201ec000800b000e024c078808b021a02842ef8085020a477c019862e8003004c0008079003d0006000806e803f008c0008007004e008406b401380460004008c027006203c4025810c8003000400880250046005c017867b010100060088025002e02ec0008c43005d0046012801306fa005c0068011000e008c1be8017003e0304070855310061f4200fc3f9002e154c3e8845712ae022400f8f96804b004c012808700ce022481283310da60fe43f2807e804b005c61c8023021e1b4c3328543005a02dc27b83a11eda013c02d866b004900b600b846f000e021c01180c106fa038441e80630d45004e01180310216001c00987f70195004e01880230059002e003803100da012401f801301360424541800b015a178480a87b70bfa17fc2038103018e47fc3c340138092004c021803a807f021c01f40498026008c02440398da61bd42ef8d0308fd004e013805d0062004c01c806500a202c407b810b06c200c400b809b070204f42a9857300c21644035810880a3017403286670062004c059805d00ca0d4c028805c80c3005c1b08381027a050405e405f804e26fc078405d80ba00e400380270245017605280068033001c00b8019004e01662a987f1012500660038429002e3e4c118807b0032375401385c113be043200cc007002e1b4c37a85530bbe1fc400c40558da60a0437a4039807200fe003803b137e00fc04440538062009c07883f901dd00ee013803f021900e6018801300da014c01d810f0152002c013803900c900ee029802700ca00c433480d7015a00ea029c05100620fe401f809a80a300c40098049821e00fe05680d6807300c400982e3002e043c36980310216001c01c802b2292003425991ed22521bd4213842904ca17a411a4039821e1b4c4f44037802e27a423f4035808e00fc272403181ae025c006803500ba00c4044856501d90096003802501ad00c60138097006a035c0068007002e1b4433686f11a1a0354092402f8aa6132c739802b89964522014c457025500960568830803f03b42f08088802f005c02e802f0046007c01280cd00ce02e2012c01f004a005c0a2802a803f007c00b8027025e00bc011802701de005c02e802901410096013802f0046007c00b805d0062) (q (ReplayFast.packedGroup 4 0x40518034800b009c0028001000e02940914005800a000400b855300121f446be8dbd004e036c1d28b5922920b8433d8e72800b009c032800b0002001c06b800501e60d4c0614009802e3be4007801300a6001c01880090002002c1fc800c8027009c0098001013a015a009c0130002001c00a80f90082002c00392670836022200ac0170072004e00b800f004e001c07780871cc20302007c027002e00c400180230002002c003800f0126043408a80ff013a028404586d3025a177c4f1850301fa0064378840107fe023c8ff8f0b0f0d003e09480170062000c0008007014a0402006c0c30082499a005c00b010e00c400080f70136006c084400b800e00c402f80ca8003009c0188017001a000c00785530016001c008800100261fc40444013814e215a000c007002e0004005855300620034001800f00221fc40574011802e1fc4076400f80160004018804d012603c408b810c801b002c00880310002002c0068045024a042c087801d001d003633280310002005c2a9800b000e004c1f9845107f210242038113013602c40848015001a132c015802f0bb6302c33d91170b96195c1e383b6802b1b4c1b0861b008e402480d86ab01f602d41328269027e153c06240138062000400580130da6026c0468f931ba9004e68180368017) (ReplayFast.packedGroup 1 0x6200240008007002e154c00280030046009c091800b00220132005c0070082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33266 : (runProg 6 (evenMask 217) (s33266,get4 s33266 0) p33266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h94 h100 h107 h109 h110 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4044 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5378,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u63 Z1563 63),Z6726,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7253 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4546 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z928,(R Z5582 u124 124),Z928,Z928⟩,⟨Z1770,Z6814,Z1770,Z1770⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7485 u80 80),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4859 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1126 u94 94),(R (R Z5777 u114 114) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,(R Z6907 u28 28),Z1977,Z1977⟩,⟨Z3318,(R Z7737 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z503,(R (R Z5049 u115 115) u124 124),Z503,Z503⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6246,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2200,(R Z7074 u80 80),Z2200,Z2200⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4218 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z746 71),(R Z5425 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1605 u127 127),Z6747,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2518 57),(R (R Z7297 u28 28) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z267,(R Z4667 u124 124),Z267,Z267⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5634,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1825,(R Z6839 u28 28),Z1825,Z1825⟩,⟨(R u57 Z2940 57),Z7580,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4931 u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1163 71),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R Z6937 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3375,Z7772,Z3375,Z3375⟩⟩,⟨⟨Z551,(R (R Z5256 u100 100) u124 124),Z551,Z551⟩,⟨(R (R Z1365 u28 28) u155 155),Z6422,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2250,Z7121,Z2250,Z2250⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4306 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z780,(R Z5474 u107 107),Z780,Z780⟩,⟨(R Z1680 u161 161),Z6773,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7402 u80 80),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨Z296,(R Z4745 u114 114),Z296,Z296⟩,⟨Z1044,(R (R (R Z5675 u100 100) u107 107) u115 115),Z1044,Z1044⟩,⟨(R Z1897 u45 45),Z6858,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7612,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z452,(R Z4977 u124 124),Z452,Z452⟩,⟨Z1210,Z6010,Z1210,Z1210⟩,⟨(R u120 Z2064 120),(R Z6992 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3424,Z7823,Z3424,Z3424⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z5301 u114 114) u124 124),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1423,(R Z6554 u28 28),Z1423,Z1423⟩,⟨Z2281,Z7155,Z2281,Z2281⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4463 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,(R (R Z5526 u100 100) u114 114),Z864,Z864⟩,⟨Z1726,Z6795,Z1726,Z1726⟩,⟨(R u126 Z2806 126),(R (R Z7444 u28 28) u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4811 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1075,Z5734,Z1075,Z1075⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6885,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7688 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z480,Z5014,Z480,Z480⟩,⟨(R u57 Z1242 57),Z6118,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z7046,Z2151,Z2151⟩,Z3489⟩,⟨⟨(R u109 Z638 109),(R Z5353 u100 100),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1484,Z6642,Z1484,Z1484⟩,⟨(R u63 Z2407 63),(R Z7198 u80 80),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4068,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z707 7),(R (R Z5388 u107 107) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1569 63),Z6731,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2488,Z7269,Z2488,Z2488⟩⟩,⟨⟨(R Z189 u100 100),Z4574,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z940 u20 20),(R (R Z5596 u100 100) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1787,Z6821,Z1787,Z1787⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7522 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4869 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R (R Z5796 u107 107) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z6917 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3323,(R Z7744 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z519,Z5201,Z519,Z519⟩,⟨Z1328,(R Z6322 u80 80),Z1328,Z1328⟩,⟨Z2208,(R Z7079 u80 80),Z2208,Z2208⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4247 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z761,(R Z5434 u107 107),Z761,Z761⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6753,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2551 121),Z7312,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z271,(R (R Z4687 u114 114) u124 124),Z271,Z271⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5645 u115 115) u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1833,(R Z6844 u28 28),Z1833,Z1833⟩,⟨(R u57 Z2947 57),(R Z7590 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4938,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1171 71),Z5958,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R Z6941 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3382,Z7778,Z3382,Z3382⟩⟩,⟨⟨Z559,(R Z5268 u107 107),Z559,Z559⟩,⟨Z1375,Z6474,Z1375,Z1375⟩,⟨Z2254,(R Z7128 u28 28),Z2254,Z2254⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4361 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z814 1),Z5490,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R Z6781 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7407 u80 80),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4772 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1051,(R (R Z5688 u100 100) u115 115),Z1051,Z1051⟩,⟨Z1903,Z6864,Z1903,Z1903⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7618,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z459,Z4987,Z459,Z459⟩,⟨(R u84 Z1219 84),Z6030,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2078 u100 100),Z7002,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3430⟩,⟨⟨(R Z598 u80 80),Z5333,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u84 Z1431 84),Z6574,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2292 u100 100) u107 107) u124 124),Z7164,(R (R (R Z2292 u100 100) u107 107) u124 124),(R (R (R Z2292 u100 100) u107 107) u124 124)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4478 u100 100) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,Z5544,Z884,Z884⟩,⟨Z1736,Z6799,Z1736,Z1736⟩,⟨(R u126 Z2818 126),(R (R Z7449 u28 28) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4819,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,(R Z5743 u115 115),Z1082,Z1082⟩,⟨Z1954,Z6889,Z1954,Z1954⟩,⟨(R u126 Z3201 126),Z7698,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z484,(R Z5019 u124 124),Z484,Z484⟩,⟨(R u57 Z1254 57),Z6138,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7056,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3501⟩,⟨⟨Z652,(R (R Z5358 u100 100) u115 115),Z652,Z652⟩,⟨(R (R Z1495 u94 94) u125 125),Z6690,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u63 Z2420 63),(R Z7217 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩,(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4100 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z716 7),(R (R Z5403 u114 114) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1582,Z6737,Z1582,Z1582⟩,⟨(R (R Z2503 u80 80) u110 110),Z7275,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4584 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z948 84),(R Z5611 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6829 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7541,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4885,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5805 u107 107) u114 114) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z6923,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3351,(R Z7750 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z541 u107 107),Z5209,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1339 u94 94),(R Z6338 u80 80),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2242,Z7096,Z2242,Z2242⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4266 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z770,(R Z5441 u124 124),Z770,Z770⟩,⟨(R (R Z1653 u80 80) u94 94),Z6759,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7355 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z288,(R (R Z4704 u115 115) u124 124),Z288,Z288⟩,⟨(R u84 Z1013 84),(R (R Z5663 u100 100) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1844 u52 52) u164 164),Z6849,(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R u121 Z2952 121),(R Z7594 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4946 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,Z5978,Z1182,Z1182⟩,⟨Z2043,Z6963,Z2043,Z2043⟩,⟨Z3388,Z7793,Z3388,Z3388⟩⟩,⟨⟨Z574,(R Z5275 u124 124),Z574,Z574⟩,⟨Z1386,Z6510,Z1386,Z1386⟩,⟨Z2258,Z7140,Z2258,Z2258⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4415 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z827 1),(R Z5504 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1703 65),(R Z6785 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2757,(R Z7416 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z314 7),(R Z4794 u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1058,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1058,Z1058⟩,⟨(R u109 Z1914 109),Z6873,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7644 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z464,(R Z4995 u100 100),Z464,Z464⟩,⟨(R u120 Z1223 120),(R Z6062 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2099 57),Z7019,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3446⟩,⟨⟨(R Z623 u45 45),(R Z5340 u100 100),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1443 u124 124),Z6606,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u109 Z2336 109),Z7175,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4498 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z892 84),(R Z5552 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6806,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u63 Z2839 63),(R Z7463 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4832 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5755 u107 107) u114 114),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1963,Z6893,Z1963,Z1963⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7709,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z488,(R (R Z5027 u107 107) u124 124),Z488,Z488⟩,⟨(R u121 Z1271 121),Z6154,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2183 u110 110),Z7061,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3517⟩,⟨⟨Z663,Z5366,Z663,Z663⟩,⟨(R Z1499 u125 125),Z6715,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7240,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4116 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z723 7),(R Z5413 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1601 u127 127),Z6742,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2509 57),(R Z7293 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4650 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5619 u107 107) u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1819,Z6833,Z1819,Z1819⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7549,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4899 u124 124),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u7 Z1148 7),(R (R Z5841 u114 114) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),(R Z6933 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3357,(R Z7759 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z546,Z5243,Z546,Z546⟩,⟨Z1358,Z6382,Z1358,Z1358⟩,⟨Z2246,Z7102,Z2246,Z2246⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4291 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z775,(R (R Z5452 u100 100) u124 124),Z775,Z775⟩,⟨Z1659,Z6766,Z1659,Z1659⟩,⟨Z2630,Z7378,Z2630,Z2630⟩⟩,⟨⟨Z292,Z4737,Z292,Z292⟩,⟨(R u84 Z1017 84),(R Z5668 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1893 u45 45),Z6853,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2957 121),Z7605,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4964 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5994,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2053 u56 56),Z6975,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3415,Z7808,Z3415,Z3415⟩⟩,⟨⟨Z582,Z5294,Z582,Z582⟩,⟨Z1391,(R Z6534 u28 28),Z1391,Z1391⟩,⟨Z2262,Z7149,Z2262,Z2262⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4446 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),(R Z5515 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1714,(R Z6789 u80 80),Z1714,Z1714⟩,⟨(R Z2767 u125 125),(R Z7436 u80 80),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4800,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1070,(R Z5715 u124 124),Z1070,Z1070⟩,⟨Z1928,Z6878,Z1928,Z1928⟩,⟨(R u57 Z3033 57),Z7659,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z473,(R Z5007 u115 115),Z473,Z473⟩,⟨(R u120 (R u84 Z1227 84) 120),Z6086,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7040,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3471⟩,⟨⟨(R u109 Z629 109),(R Z5346 u114 114),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6626,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R Z7192 u28 28) u80 80),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3947⟩⟩,⟨⟨⟨Z156,Z4514,Z156,Z156⟩,⟨(R u84 Z904 84),Z5568,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6810,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2848 u56 56),(R Z7469 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4840 u100 100) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,Z5770,Z1108,Z1108⟩,⟨(R Z1972 u110 110),Z6897,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7718,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z492,(R Z5040 u124 124),Z492,Z492⟩,⟨(R u121 Z1279 121),Z6206,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2188 u110 110),(R Z7070 u80 80),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3525⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5373 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1557 63),(R Z6721 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2463,(R Z7248 u28 28),Z2463,Z2463⟩,(R Z4030 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4058,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z5380 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1564,Z6727,Z1564,Z1564⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7265,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4554 u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z932,(R (R Z5589 u100 100) u107 107),Z932,Z932⟩,⟨Z1771,Z6815,Z1771,Z1771⟩,⟨(R u120 Z2908 120),(R Z7491 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4863 u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1127 u94 94),(R Z5779 u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1981 7),Z6910,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3319,(R Z7740 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z514,(R Z5052 u124 124),Z514,Z514⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6270,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2202,(R Z7075 u80 80),Z2202,Z2202⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4239,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z748 71),(R Z5426 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R Z6749 u80 80),Z1606,Z1606⟩,⟨(R u57 Z2521 57),(R Z7298 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z268,(R Z4679 u114 114),Z268,Z268⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5636 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1827,(R Z6840 u28 28),Z1827,Z1827⟩,⟨(R u57 Z2941 57),Z7581,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4932 u115 115),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1165 71),(R (R Z5858 u114 114) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R Z6938 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3376,Z7775,Z3376,Z3376⟩⟩,⟨⟨Z553,(R Z5263 u115 115),Z553,Z553⟩,⟨Z1370,Z6434,Z1370,Z1370⟩,⟨Z2251,Z7122,Z2251,Z2251⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4307 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z782,(R Z5477 u107 107),Z782,Z782⟩,⟨(R u65 Z1689 65),Z6774,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2719,(R Z7403 u80 80),Z2719,Z2719⟩⟩,⟨⟨Z297,(R Z4746 u115 115),Z297,Z297⟩,⟨Z1046,(R (R Z5676 u100 100) u107 107),Z1046,Z1046⟩,⟨(R u109 Z1899 109),Z6859,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7613,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z453,(R Z4979 u100 100),Z453,Z453⟩,⟨(R u120 Z1212 120),Z6014,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2070 120),(R Z6994 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3425,Z7827,Z3425,Z3425⟩⟩,⟨⟨(R Z594 u80 80),(R (R Z5305 u115 115) u124 124),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u84 Z1425 84),(R Z6558 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z7157,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4470 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z869,(R Z5528 u100 100),Z869,Z869⟩,⟨Z1729,(R Z6796 u28 28),Z1729,Z1729⟩,⟨(R u126 Z2807 126),(R (R Z7445 u28 28) u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4813,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1076,(R Z5736 u124 124),Z1076,Z1076⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6886 u80 80),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7689 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z481,(R Z5015 u114 114),Z481,Z481⟩,⟨(R u57 Z1244 57),Z6126,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7048,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3491⟩,⟨⟨(R u109 Z641 109),(R (R Z5354 u100 100) u107 107),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1485,Z6654,Z1485,Z1485⟩,⟨(R u63 Z2409 63),Z7207,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4082,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z710 7),(R Z5397 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1574,Z6732,Z1574,Z1574⟩,⟨Z2497,Z7272,Z2497,Z2497⟩⟩,⟨⟨Z194,(R Z4581 u124 124),Z194,Z194⟩,⟨(R Z942 u20 20),(R Z5602 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,Z6822,Z1788,Z1788⟩,⟨(R u120 Z2912 120),(R Z7527 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4874 u107 107) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R Z5798 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z6918,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3326,(R Z7747 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z522,(R Z5202 u114 114),Z522,Z522⟩,⟨(R Z1336 u94 94),(R Z6326 u80 80),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2209,Z7082,Z2209,Z2209⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4256,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z762,Z5436,Z762,Z762⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6754 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z7322 u28 28),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨Z285,(R (R Z4688 u114 114) u124 124),Z285,Z285⟩,⟨(R u84 Z1010 84),(R Z5648 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1836,(R Z6845 u28 28),Z1836,Z1836⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7591 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4940 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),Z5962,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,(R Z6942 u80 80),Z2030,Z2030⟩,⟨Z3384,Z7781,Z3384,Z3384⟩⟩,⟨⟨Z561,Z5270,Z561,Z561⟩,⟨Z1377,(R Z6494 u28 28),Z1377,Z1377⟩,⟨Z2255,(R Z7130 u28 28),Z2255,Z2255⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4362 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z817 1),(R Z5492 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R Z6782 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7412 u80 80),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4782 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1053,(R Z5689 u100 100),Z1053,Z1053⟩,⟨(R u109 Z1905 109),Z6865,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u57 Z3020 57),Z7623,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z460,(R Z4989 u124 124),Z460,Z460⟩,⟨(R u84 Z1220 84),Z6034,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2083,Z7012,Z2083,Z2083⟩,Z3441⟩,⟨⟨Z599,(R Z5334 u114 114),Z599,Z599⟩,⟨Z1432,Z6578,Z1432,Z1432⟩,⟨(R (R (R Z2293 u100 100) u107 107) u124 124),Z7166,(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R (R Z2293 u100 100) u107 107) u124 124)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4486 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z885 u20 20),(R Z5545 u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1738,Z6800,Z1738,Z1738⟩,⟨Z2825,(R (R Z7450 u28 28) u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R Z4824 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,(R (R Z5745 u115 115) u124 124),Z1088,Z1088⟩,⟨Z1956,Z6890,Z1956,Z1956⟩,⟨(R u126 Z3204 126),Z7705,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z485,(R Z5022 u107 107),Z485,Z485⟩,⟨(R u121 Z1265 121),Z6142,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2164,Z7057,Z2164,Z2164⟩,Z3503⟩,⟨⟨Z653,(R Z5359 u100 100),Z653,Z653⟩,⟨(R (R Z1496 u94 94) u125 125),Z6706,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2423 u45 45),Z7220,(R Z2423 u45 45),(R Z2423 u45 45)⟩,(R Z4003 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4106,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z719 7),(R Z5404 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1590,(R Z6738 u28 28),Z1590,Z1590⟩,⟨(R (R Z2504 u80 80) u110 110),Z7278,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4594 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z969 u115 115),Z5613,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6830,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u120 Z2920 120),Z7542,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4887 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5809 u107 107) u115 115) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z6925,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3352,(R Z7751 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z543 u107 107),(R Z5220 u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1340 u94 94),(R Z6362 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2243,(R Z7097 u28 28),Z2243,Z2243⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4274,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z771,(R Z5444 u100 100),Z771,Z771⟩,⟨(R (R Z1655 u80 80) u94 94),Z6760,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7358 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z289,(R Z4713 u124 124),Z289,Z289⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5665 u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1871,Z6850,Z1871,Z1871⟩,⟨(R u121 Z2953 121),(R Z7596 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4947 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1184,Z5982,Z1184,Z1184⟩,⟨Z2045,Z6964,Z2045,Z2045⟩,⟨Z3390,Z7798,Z3390,Z3390⟩⟩,⟨⟨Z576,(R Z5281 u107 107),Z576,Z576⟩,⟨Z1388,Z6514,Z1388,Z1388⟩,⟨Z2259,Z7141,Z2259,Z2259⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4416 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),Z5511,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R Z6786 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2758,(R Z7418 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z315 7),Z4795,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1060,(R (R (R Z5700 u100 100) u115 115) u124 124),Z1060,Z1060⟩,⟨Z1920,Z6874,Z1920,Z1920⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7648 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z467,(R (R Z4996 u100 100) u114 114),Z467,Z467⟩,⟨(R u120 Z1224 120),Z6066,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7028,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3449⟩,⟨⟨(R Z624 u45 45),Z5341,(R Z624 u45 45),(R Z624 u45 45)⟩,⟨Z1447,Z6610,Z1447,Z1447⟩,⟨(R u109 Z2339 109),Z7179,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4505 u100 100) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,(R Z5555 u107 107),Z895,Z895⟩,⟨(R Z1760 u100 100),Z6807,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u63 Z2840 63),(R Z7464 u80 80),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4834,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5757 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1966,Z6894,Z1966,Z1966⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7713,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z489,(R Z5036 u114 114),Z489,Z489⟩,⟨(R u121 Z1274 121),Z6158,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2185 u110 110),Z7063,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3519⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5367 u114 114),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1553,(R Z6716 u80 80),Z1553,Z1553⟩,⟨Z2454,Z7241,Z2454,Z2454⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4192,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z725 7),Z5421,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1602 u127 127),Z6743,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2512 57),(R Z7294 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4654 u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1001 84),(R Z5621 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1820,Z6834,Z1820,Z1820⟩,⟨(R u120 Z2924 120),Z7557,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z387,Z4921,Z387,Z387⟩,⟨(R u7 Z1149 7),(R Z5843 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),(R Z6934 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3359,(R Z7765 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z547,(R Z5245 u124 124),Z547,Z547⟩,⟨Z1361,Z6390,Z1361,Z1361⟩,⟨Z2247,Z7103,Z2247,Z2247⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4298,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z777,(R Z5462 u124 124),Z777,Z777⟩,⟨(R u1 Z1663 1),(R Z6769 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R Z7398 u80 80),Z2632,Z2632⟩⟩,⟨⟨Z293,Z4738,Z293,Z293⟩,⟨Z1023,(R (R Z5670 u100 100) u124 124),Z1023,Z1023⟩,⟨Z1894,Z6855,Z1894,Z1894⟩,⟨(R u121 Z2961 121),Z7607,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4972,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1206 u56 56),Z5998,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2054 u56 56),Z6984,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3417,Z7809,Z3417,Z3417⟩⟩,⟨⟨Z586,(R Z5296 u124 124),Z586,Z586⟩,⟨Z1392,(R Z6538 u28 28),Z1392,Z1392⟩,⟨Z2264,Z7152,Z2264,Z2264⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4454,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),(R Z5516 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1718,(R Z6790 u80 80),Z1718,Z1718⟩,⟨(R Z2769 u125 125),(R Z7437 u80 80),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4803,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1072,(R Z5721 u107 107),Z1072,Z1072⟩,⟨Z1931,Z6880,Z1931,Z1931⟩,⟨(R u57 Z3034 57),Z7663,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z476,Z5008,Z476,Z476⟩,⟨(R u120 Z1228 120),Z6090,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7042,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3472⟩,⟨⟨Z631,Z5348,Z631,Z631⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6630,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z7193 u80 80),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3974⟩⟩,⟨⟨⟨Z159,(R Z4518 u107 107),Z159,Z159⟩,⟨Z907,(R Z5570 u124 124),Z907,Z907⟩,⟨Z1765,Z6811,Z1765,Z1765⟩,⟨(R u120 Z2854 120),(R Z7470 u80 80),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4842 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,(R Z5772 u124 124),Z1114,Z1114⟩,⟨(R Z1974 u110 110),Z6898,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7723,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z493,(R (R Z5042 u114 114) u115 115),Z493,Z493⟩,⟨(R u121 Z1280 121),Z6214,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,(R Z7071 u80 80),Z2194,Z2194⟩,Z3545⟩,⟨⟨Z683,Z5375,Z683,Z683⟩,⟨Z1558,Z6723,Z1558,Z1558⟩,⟨Z2472,(R Z7249 u28 28),Z2472,Z2472⟩,(R Z4041 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4060,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5384 u107 107) u114 114),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u63 Z1566 63),Z6728,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2485,Z7267,Z2485,Z2485⟩⟩,⟨⟨(R u84 Z179 84),Z4562,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z935,(R Z5591 u100 100),Z935,Z935⟩,⟨Z1773,Z6817,Z1773,Z1773⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7494,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4864,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1128 u94 94),(R (R Z5781 u115 115) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1984 7),Z6912,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3321,(R Z7741 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z515,Z5195,Z515,Z515⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z6310 u28 28) u80 80),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2204,(R Z7077 u80 80),Z2204,Z2204⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4245 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z749 71),(R Z5429 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1614,Z6750,Z1614,Z1614⟩,⟨(R u57 Z2524 57),(R Z7300 u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z269,(R (R Z4685 u114 114) u124 124),Z269,Z269⟩,⟨(R u84 Z1007 84),(R Z5639 u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1829,(R Z6841 u28 28),Z1829,Z1829⟩,⟨(R u57 Z2945 57),(R Z7588 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4933,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R (R Z5864 u115 115) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),(R Z6939 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3378,Z7776,Z3378,Z3378⟩⟩,⟨⟨Z555,Z5264,Z555,Z555⟩,⟨Z1372,Z6438,Z1372,Z1372⟩,⟨Z2252,Z7123,Z2252,Z2252⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4308 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z783,(R (R Z5479 u107 107) u124 124),Z783,Z783⟩,⟨(R u65 Z1692 65),(R Z6779 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,(R Z7404 u80 80),Z2735,Z2735⟩⟩,⟨⟨Z298,Z4747,Z298,Z298⟩,⟨Z1047,(R (R (R Z5678 u100 100) u107 107) u124 124),Z1047,Z1047⟩,⟨Z1900,Z6860,Z1900,Z1900⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7614,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z456,(R Z4985 u114 114),Z456,Z456⟩,⟨(R u120 (R u84 Z1215 84) 120),Z6018,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u120 Z2072 120),(R Z6997 u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3427,Z7829,Z3427,Z3427⟩⟩,⟨⟨(R Z595 u80 80),(R Z5308 u124 124),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1426,(R Z6566 u28 28),Z1426,Z1426⟩,⟨(R (R Z2290 u100 100) u107 107),Z7158,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3825⟩⟩,⟨⟨⟨Z88,(R Z4473 u100 100),Z88,Z88⟩,⟨Z873,(R (R Z5530 u100 100) u124 124),Z873,Z873⟩,⟨Z1734,Z6797,Z1734,Z1734⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R Z7446 u28 28) u80 80),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4816,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1077,(R Z5739 u114 114),Z1077,Z1077⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6887,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7690 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z482,(R Z5016 u115 115),Z482,Z482⟩,⟨(R u57 Z1245 57),(R Z6130 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7049,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3498⟩,⟨⟨(R u109 Z644 109),(R Z5356 u100 100),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1487,Z6662,Z1487,Z1487⟩,⟨(R u63 Z2411 63),Z7210,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4094,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z713 7),Z5399,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1580,(R Z6733 u80 80),Z1580,Z1580⟩,⟨(R Z2501 u110 110),Z7273,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4582 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,Z5604,Z943,Z943⟩,⟨Z1790,Z6823,Z1790,Z1790⟩,⟨(R u120 Z2913 120),Z7531,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4883 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R (R Z5800 u107 107) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z6920,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3327,(R Z7748 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z525,Z5204,Z525,Z525⟩,⟨(R Z1337 u94 94),(R Z6330 u80 80),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2210 u171 171),Z7084,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4260,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z764,(R Z5437 u114 114),Z764,Z764⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6756,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2570,Z7325,Z2570,Z2570⟩⟩,⟨⟨Z286,(R (R Z4701 u115 115) u124 124),Z286,Z286⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5657 u100 100) u114 114),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z6847 u28 28),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u121 Z2949 121),(R Z7592 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4941,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R Z5970 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2035,Z6954,Z2035,Z2035⟩,⟨Z3385,Z7787,Z3385,Z3385⟩⟩,⟨⟨Z564,(R Z5271 u114 114),Z564,Z564⟩,⟨Z1379,Z6502,Z1379,Z1379⟩,⟨Z2256,(R Z7132 u28 28),Z2256,Z2256⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4363 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z823 1),(R (R Z5497 u114 114) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R (R Z6783 u28 28) u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2748,(R (R Z7413 u28 28) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z309 7),(R Z4790 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1054,(R (R Z5691 u100 100) u124 124),Z1054,Z1054⟩,⟨(R u109 Z1908 109),Z6866,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u57 Z3021 57),Z7629,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z461,(R Z4992 u100 100),Z461,Z461⟩,⟨(R u120 (R u84 Z1221 84) 120),Z6038,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u57 Z2086 57),Z7017,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3443⟩,⟨⟨Z620,Z5336,Z620,Z620⟩,⟨(R u84 Z1434 84),Z6582,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7167,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4488 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z887 u20 20),Z5547,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1743,Z6801,Z1743,Z1743⟩,⟨(R u63 Z2836 63),(R Z7454 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4829 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5748 u124 124),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1957,(R Z6891 u28 28),Z1957,Z1957⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7707,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z486,(R (R Z5023 u107 107) u114 114),Z486,Z486⟩,⟨(R u121 Z1268 121),Z6146,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2166,(R Z7058 u28 28),Z2166,Z2166⟩,Z3505⟩,⟨⟨Z654,(R (R Z5361 u100 100) u124 124),Z654,Z654⟩,⟨(R (R Z1497 u94 94) u125 125),Z6713,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u109 Z2429 109),Z7222,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4114 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z720 7),(R (R Z5406 u114 114) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1591,Z6740,Z1591,Z1591⟩,⟨(R (R Z2506 u80 80) u110 110),Z7283,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4614 u107 107) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z998 84),(R Z5615 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z6831,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7547,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4892 u114 114) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),(R (R Z5812 u107 107) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z6927,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3353,(R Z7753 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z544 u107 107),(R Z5233 u124 124),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1341,Z6370,Z1341,Z1341⟩,⟨Z2244,Z7099,Z2244,Z2244⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4286,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z772,(R (R Z5445 u100 100) u107 107),Z772,Z772⟩,⟨(R (R Z1656 u80 80) u94 94),Z6761,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7370,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z290,(R Z4715 u124 124),Z290,Z290⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5666 u100 100) u114 114),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1877,Z6851,Z1877,Z1877⟩,⟨(R u121 Z2955 121),Z7597,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4948,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1196,Z5986,Z1196,Z1196⟩,⟨Z2048,Z6965,Z2048,Z2048⟩,⟨Z3412,Z7799,Z3412,Z3412⟩⟩,⟨⟨Z580,(R (R Z5283 u107 107) u124 124),Z580,Z580⟩,⟨Z1389,Z6522,Z1389,Z1389⟩,⟨Z2260,Z7145,Z2260,Z2260⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4423 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z845 65),(R Z5512 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R Z6787 u80 80),Z1706,Z1706⟩,⟨Z2761,(R Z7427 u80 80),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z316 7),(R Z4797 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1064,(R (R Z5703 u100 100) u124 124),Z1064,Z1064⟩,⟨Z1924,Z6875,Z1924,Z1924⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7652,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z469,(R (R Z5000 u100 100) u124 124),Z469,Z469⟩,⟨(R u84 Z1225 84),Z6074,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2117 121),(R Z7038 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3469⟩,⟨⟨(R Z625 u45 45),Z5342,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1461,Z6614,Z1461,Z1461⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z7181,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4506 u100 100) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z901 84),(R (R Z5557 u107 107) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6808 u28 28),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u63 Z2842 63),(R Z7465 u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4836 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1103,(R (R Z5759 u107 107) u124 124),Z1103,Z1103⟩,⟨Z1969,Z6895,Z1969,Z1969⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z7714,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z490,(R Z5037 u115 115),Z490,Z490⟩,⟨(R u121 Z1276 121),(R Z6194 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2186,(R Z7068 u80 80),Z2186,Z2186⟩,Z3521⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5369,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1554,Z6718,Z1554,Z1554⟩,⟨Z2459,Z7243,Z2459,Z2459⟩,(R Z4026 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4196,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z742 71),(R Z5422 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1603 u127 127),Z6744,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2515 57),(R Z7295 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z247,Z4658,Z247,Z247⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5623 u107 107) u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1822,Z6835,Z1822,Z1822⟩,⟨(R u120 Z2928 120),(R Z7568 u28 28),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4926,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R (R Z5845 u115 115) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R Z6935 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3372,Z7769,Z3372,Z3372⟩⟩,⟨⟨Z548,(R Z5248 u100 100),Z548,Z548⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6410 u28 28),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2248,Z7106,Z2248,Z2248⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4299,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z778,Z5466,Z778,Z778⟩,⟨(R u1 Z1666 1),Z6771,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2633,(R Z7399 u80 80),Z2633,Z2633⟩⟩,⟨⟨Z294,(R Z4739 u100 100),Z294,Z294⟩,⟨Z1024,(R (R Z5673 u100 100) u107 107),Z1024,Z1024⟩,⟨(R Z1895 u45 45),Z6856,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u121 Z2962 121),Z7609,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,(R Z4973 u114 114),Z440,Z440⟩,⟨(R (R Z1207 u20 20) u56 56),Z6002,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2055 u56 56),Z6985,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3420,Z7812,Z3420,Z3420⟩⟩,⟨⟨Z587,(R (R Z5298 u114 114) u115 115),Z587,Z587⟩,⟨Z1393,(R Z6542 u28 28),Z1393,Z1393⟩,⟨Z2267,Z7153,Z2267,Z2267⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4461 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),(R Z5519 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1723,(R Z6792 u80 80),Z1723,Z1723⟩,⟨(R Z2770 u125 125),(R Z7439 u80 80),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4804 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1073,(R (R Z5723 u107 107) u124 124),Z1073,Z1073⟩,⟨Z1937,Z6882,Z1937,Z1937⟩,⟨(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127),Z7667,(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127),(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127)⟩⟩,⟨⟨Z478,(R Z5010 u124 124),Z478,Z478⟩,⟨Z1235,Z6102,Z1235,Z1235⟩,⟨Z2136,(R Z7043 u28 28),Z2136,Z2136⟩,Z3473⟩,⟨⟨(R u109 Z632 109),(R Z5350 u124 124),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6634,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7195 u80 80),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3976⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4530 u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z915 u114 114),(R (R Z5575 u114 114) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1767,Z6812,Z1767,Z1767⟩,⟨(R u120 Z2855 120),(R Z7471 u80 80),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4847 u100 100) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1123 u94 94),(R (R Z5774 u114 114) u115 115),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1975 u110 110),Z6900,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3306 126),Z7729,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z497,(R Z5043 u114 114),Z497,Z497⟩,⟨Z1288,Z6218,Z1288,Z1288⟩,⟨Z2196,(R (R Z7072 u28 28) u80 80),Z2196,Z2196⟩,Z3546⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5376 u114 114),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u63 Z1560 63),Z6724,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7250 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R Z4042 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4062,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z705,(R Z5386 u107 107),Z705,Z705⟩,⟨(R u63 Z1568 63),Z6730,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2486,Z7268,Z2486,Z2486⟩⟩,⟨⟨(R u84 Z184 84),(R Z4566 u114 114),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z938 u20 20),(R (R Z5592 u100 100) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1779,(R Z6819 u28 28),Z1779,Z1779⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7517,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4866 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,(R Z5784 u124 124),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z6913,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3322,(R Z7743 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z518,Z5197,Z518,Z518⟩,⟨Z1322,(R Z6318 u80 80),Z1322,Z1322⟩,⟨Z2207,(R Z7078 u80 80),Z2207,Z2207⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4246 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z751 71),Z5433,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6751,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2550 121),(R Z7302 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z270,(R (R Z4686 u114 114) u124 124),Z270,Z270⟩,⟨(R u84 Z1008 84),(R (R Z5641 u114 114) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1831,(R Z6843 u28 28),Z1831,Z1831⟩,⟨(R u57 Z2946 57),(R Z7589 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4935 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1169 71),Z5954,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),(R Z6940 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3380,Z7777,Z3380,Z3380⟩⟩,⟨⟨Z557,(R Z5266 u124 124),Z557,Z557⟩,⟨Z1373,Z6446,Z1373,Z1373⟩,⟨Z2253,Z7124,Z2253,Z2253⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4316,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,(R Z5488 u114 114),Z811,Z811⟩,⟨(R u65 Z1694 65),(R Z6780 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7406 u80 80),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4749 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1049,(R (R Z5687 u100 100) u114 114),Z1049,Z1049⟩,⟨(R u109 Z1902 109),Z6862,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z3018,Z7615,Z3018,Z3018⟩⟩,⟨⟨Z457,(R Z4986 u115 115),Z457,Z457⟩,⟨(R u120 Z1217 120),Z6026,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2076 120),Z7001,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3428⟩,⟨⟨(R Z597 u80 80),(R Z5325 u124 124),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u84 Z1428 84),Z6570,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2291 u107 107) u124 124),Z7163,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4474 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,(R Z5540 u124 124),Z882,Z882⟩,⟨Z1735,Z6798,Z1735,Z1735⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z7448 u28 28) u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4817 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1079,(R (R Z5741 u114 114) u124 124),Z1079,Z1079⟩,⟨Z1951,Z6888,Z1951,Z1951⟩,⟨(R u126 Z3200 126),(R Z7693 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z483,Z5017,Z483,Z483⟩,⟨(R u57 Z1248 57),Z6134,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7054,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3500⟩,⟨⟨Z646,(R (R Z5357 u100 100) u114 114),Z646,Z646⟩,⟨Z1490,Z6674,Z1490,Z1490⟩,⟨(R u63 Z2418 63),Z7211,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4098 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z714 7),(R Z5401 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1581,Z6735,Z1581,Z1581⟩,⟨(R (R Z2502 u80 80) u110 110),Z7274,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4583 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z945 84),(R Z5606 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1791,Z6824,Z1791,Z1791⟩,⟨(R u120 Z2914 120),Z7539,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4884 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R (R Z5803 u107 107) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z6922 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3328,(R Z7749 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z540,(R Z5206 u124 124),Z540,Z540⟩,⟨Z1338,(R Z6334 u80 80),Z1338,Z1338⟩,⟨(R Z2212 u171 171),Z7090,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4262,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z768,(R Z5438 u115 115),Z768,Z768⟩,⟨Z1637,Z6757,Z1637,Z1637⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7346,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z287,(R (R Z4703 u115 115) u124 124),Z287,Z287⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5661 u100 100) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1843 u52 52) u164 164),Z6848,(R (R Z1843 u52 52) u164 164),(R (R Z1843 u52 52) u164 164)⟩,⟨(R u121 Z2951 121),(R Z7593 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4942,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),Z5974,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,(R Z6961 u28 28),Z2041,Z2041⟩,⟨Z3386,Z7790,Z3386,Z3386⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z5273,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1384,Z6506,Z1384,Z1384⟩,⟨Z2257,(R Z7133 u28 28),Z2257,Z2257⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4364 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z825 1),(R (R Z5501 u115 115) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1701 65),(R Z6784 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2755,(R Z7415 u80 80),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z312 7),(R Z4793 u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1056,(R (R Z5694 u100 100) u114 114),Z1056,Z1056⟩,⟨(R u109 Z1911 109),Z6869,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u57 Z3022 57),Z7636,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z462,(R (R Z4993 u100 100) u107 107),Z462,Z462⟩,⟨Z1222,Z6050,Z1222,Z1222⟩,⟨(R u57 Z2097 57),Z7018,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3445⟩,⟨⟨(R Z621 u45 45),(R Z5338 u124 124),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u84 Z1437 84),Z6602,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u109 Z2334 109),(R Z7173 u80 80),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4490 u100 100) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z891 84),(R Z5549 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,Z6802,Z1756,Z1756⟩,⟨Z2838,(R Z7461 u80 80),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z330 71),Z4831,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5754 u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1962,Z6892,Z1962,Z1962⟩,⟨(R u63 Z3231 63),Z7708,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z487,(R Z5025 u107 107),Z487,Z487⟩,⟨(R u121 Z1270 121),Z6150,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,Z7059,Z2177,Z2177⟩,Z3506⟩,⟨⟨Z657,Z5363,Z657,Z657⟩,⟨(R (R Z1498 u94 94) u125 125),Z6714,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2431 109),Z7230,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4115 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z722 7),(R (R Z5410 u115 115) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1600,Z6741,Z1600,Z1600⟩,⟨Z2507,Z7289,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4616 u107 107) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z999 84),(R Z5618 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z6832,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7548,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4896 u115 115) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z5839 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z6932 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3355,(R Z7755 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z545 u107 107),(R Z5241 u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1355,Z6374,Z1355,Z1355⟩,⟨Z2245,Z7100,Z2245,Z2245⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4290 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z774,(R Z5447 u100 100),Z774,Z774⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6764 u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2629,Z7377,Z2629,Z2629⟩⟩,⟨⟨Z291,Z4736,Z291,Z291⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5667 u100 100) u115 115),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1883,Z6852,Z1883,Z1883⟩,⟨(R u121 Z2956 121),Z7598,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4950 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1203 u20 20),(R Z5990 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2052,Z6968,Z2052,Z2052⟩,⟨Z3413,Z7800,Z3413,Z3413⟩⟩,⟨⟨Z581,(R Z5292 u114 114),Z581,Z581⟩,⟨Z1390,Z6530,Z1390,Z1390⟩,⟨Z2261,Z7147,Z2261,Z2261⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4430,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z847 65),Z5514,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R Z6788 u80 80),Z1712,Z1712⟩,⟨(R Z2766 u125 125),(R (R Z7434 u28 28) u80 80),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4799,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1067,Z5713,Z1067,Z1067⟩,⟨Z1925,Z6877,Z1925,Z1925⟩,⟨(R u57 Z3032 57),Z7656,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z472,(R Z5006 u114 114),Z472,Z472⟩,⟨(R u120 (R u84 Z1226 84) 120),Z6082,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2119 121),Z7039,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3470⟩,⟨⟨Z628,Z5345,Z628,Z628⟩,⟨Z1464,Z6618,Z1464,Z1464⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z7189 u80 80),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z4508 u100 100) u124 124),Z141,Z141⟩,⟨(R u84 Z902 84),(R Z5566 u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6809,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u63 Z2843 63),(R Z7468 u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z334,(R Z4839 u100 100),Z334,Z334⟩,⟨Z1105,(R Z5768 u114 114),Z1105,Z1105⟩,⟨(R Z1971 u110 110),Z6896,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7715,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z491,Z5038,Z491,Z491⟩,⟨(R u121 Z1277 121),Z6202,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2187 u110 110),(R Z7069 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3524⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5371 u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1555,Z6720,Z1555,Z1555⟩,⟨Z2461,Z7244,Z2461,Z2461⟩,(R Z4028 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4216,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z745 71),Z5424,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1604 u127 127),Z6745,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2516 57),(R Z7296 u80 80),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z265,(R Z4666 u124 124),Z265,Z265⟩,⟨(R u84 Z1004 84),(R Z5632 u114 114),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1823,Z6836,Z1823,Z1823⟩,⟨(R u57 Z2939 57),(R Z7578 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4927,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5848 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),(R (R Z6936 u28 28) u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3373,Z7771,Z3373,Z3373⟩⟩,⟨⟨Z550,(R Z5251 u100 100),Z550,Z550⟩,⟨(R (R Z1364 u28 28) u155 155),Z6418,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2249,Z7120,Z2249,Z2249⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4305 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z779,(R Z5471 u124 124),Z779,Z779⟩,⟨(R u1 Z1672 1),Z6772,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7400 u80 80),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨Z295,Z4741,Z295,Z295⟩,⟨Z1032,(R (R (R Z5674 u100 100) u107 107) u114 114),Z1032,Z1032⟩,⟨(R Z1896 u45 45),Z6857,(R Z1896 u45 45),(R Z1896 u45 45)⟩,⟨(R u121 Z2963 121),Z7611,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z446,Z4975,Z446,Z446⟩,⟨(R u84 Z1209 84),Z6006,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u120 Z2059 120),Z6989,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3422,Z7822,Z3422,Z3422⟩⟩,⟨⟨Z588,(R Z5299 u114 114),Z588,Z588⟩,⟨(R u84 Z1422 84),(R Z6550 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2268,Z7154,Z2268,Z2268⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4462 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z859,(R Z5525 u100 100),Z859,Z859⟩,⟨Z1724,Z6794,Z1724,Z1724⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7440 u80 80),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4806,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1074,(R Z5732 u114 114),Z1074,Z1074⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6884,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7668,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z479,(R Z5012 u107 107),Z479,Z479⟩,⟨(R u57 Z1239 57),(R Z6110 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,Z7045,Z2145,Z2145⟩,Z3475⟩,⟨⟨(R u109 Z635 109),(R Z5352 u100 100),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6638,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2401,(R Z7197 u80 80),Z2401,Z2401⟩,Z3982⟩⟩,⟨⟨⟨Z163,(R Z4545 u124 124),Z163,Z163⟩,⟨Z917,(R (R Z5579 u115 115) u124 124),Z917,Z917⟩,⟨Z1768,Z6813,Z1768,Z1768⟩,⟨(R (R Z2877 u115 115) u127 127),(R Z7474 u80 80),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4857 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1124 u94 94),(R Z5775 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1976 u110 110),Z6901,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3317,(R Z7736 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z500,(R (R Z5045 u114 114) u124 124),Z500,Z500⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6222,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2198,(R Z7073 u80 80),Z2198,Z2198⟩,Z3547⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5377 u115 115),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u63 Z1562 63),Z6725,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7252 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4043 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33266 ok33266)
